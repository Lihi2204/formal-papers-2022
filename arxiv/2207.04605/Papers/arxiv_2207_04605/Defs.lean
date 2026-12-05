module

/- Source paper attribution (adapted work):
   Adapted from: Kyung Soo Rim, "Analytic Implicit Functions", arXiv:2207.04605 (v1),
   https://arxiv.org/abs/2207.04605.
   Copyright (c) 2022 Kyung Soo Rim, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensors is implied.
-/

public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Core Definitions for Analytic Implicit Functions

This file defines the foundational geometric, measure-theoretic, and functional-analytic objects
used to formalize Kyung Soo Rim's *Analytic Implicit Functions* (`arXiv:2207.04605v1`): compact
axis-aligned rectangles in `ℝ^n`, the vertical signum and Heaviside step functions, the single
jump discontinuity condition (Assumption 1) and its boundary-inclusive relaxation, the jump
orientation sign, the Heaviside volume element, uniform grid partitions of a rectangle, and the
canonical weak-star embedding of `L^∞(R)` into `WeakDual ℝ (L¹(R))`.

## Main declarations

* `boxRect`: compact axis-aligned rectangle `∏ k, [ξ k, η k]` in `Fin n → ℝ`,
  together with compactness, measurability, convexity, nonemptiness, and Lebesgue volume formulas
  (`volume_boxRect`, `measureReal_boxRect`, `isFiniteMeasure_restrict_boxRect`).
* `signY`, `heavisideY`: vertical signum and Heaviside step
  functions in the dependent variable `y`, together with algebraic and reflection identities.
* `IsOrientedCrossAt`, `HasSingleJumpOn`,
  `HasOrientedUniqueRootOn`: single jump discontinuity and oriented unique root
  conditions on `R × [c, d]`, uniqueness of the crossing root and orientation, and monotonicity and
  discontinuity characterizations of `signY f x` on `[c, d]`.
* `pointwiseJumpSign`, `jumpOrientation`,
  `volumeElement`: pointwise and rectangle jump orientation `n_y(f)` and the
  Heaviside volume integral `v_{R' × I}`.
* `gridStep`, `gridBlock`: uniform axis-aligned grid partition
  of a rectangle `boxRect ξ η`, covering, volume, a.e.-disjointness, and set-integral additivity
  (`sum_setIntegral_gridBlock`).
* `toWeakStarL1Dual`, `tendsto_toWeakStarL1Dual_iff`: canonical
  embedding of `MemLp g ⊤ (volume.restrict R)` into `WeakDual ℝ (Lp ℝ 1 (volume.restrict R))` and
  characterization of weak-star convergence via integration against `L¹(R)` test functions.

## Source correspondence

Formalizes the definitions and standing setup from `Implicit_function_theorem2022-v12_final.tex`
(`arXiv:2207.04605v1`):
* Section 2 (`\label{implicit functions}`): `\sign_y f(x, y)`, Assumption 1, `n_y(f)`,
  `\Theta_y f(x, y)`, and the volume element `\eqref{volume integration in poly}`.
* Section 3 (`\label{pif}`): grid partition `\Delta_k` and grid blocks `R_\alpha`
  `\eqref{block decomposition}` (0-indexed in Lean via `Fin (N k)`).
* Section 4 (`\label{aif}`): weak-star convergence in `L^\infty(R)` (`\label{uniform limit}`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2207_04605

/-! ### Compact Rectangles in `ℝ^n` -/

section BoxRect

variable {n : ℕ}

/-- Compact axis-aligned rectangle `∏ k, [ξ k, η k]` in `Fin n → ℝ`. -/
def boxRect (ξ η : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun k ↦ Icc (ξ k) (η k)

theorem boxRect_def (ξ η : Fin n → ℝ) :
    boxRect ξ η = Set.univ.pi fun k ↦ Icc (ξ k) (η k) :=
  rfl

@[simp, grind =]
theorem mem_boxRect {ξ η x : Fin n → ℝ} :
    x ∈ boxRect ξ η ↔ ∀ k, ξ k ≤ x k ∧ x k ≤ η k := by
  simp only [boxRect_def, Set.mem_univ_pi, Set.mem_Icc]

theorem isCompact_boxRect (ξ η : Fin n → ℝ) : IsCompact (boxRect ξ η) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem measurableSet_boxRect (ξ η : Fin n → ℝ) : MeasurableSet (boxRect ξ η) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

theorem convex_boxRect (ξ η : Fin n → ℝ) : Convex ℝ (boxRect ξ η) :=
  convex_pi fun _ _ ↦ convex_Icc _ _

theorem left_mem_boxRect {ξ η : Fin n → ℝ} (hξη : ∀ k, ξ k ≤ η k) :
    ξ ∈ boxRect ξ η :=
  mem_boxRect.mpr fun k ↦ ⟨le_rfl, hξη k⟩

theorem right_mem_boxRect {ξ η : Fin n → ℝ} (hξη : ∀ k, ξ k ≤ η k) :
    η ∈ boxRect ξ η :=
  mem_boxRect.mpr fun k ↦ ⟨hξη k, le_rfl⟩

theorem center_mem_boxRect {ξ η : Fin n → ℝ} (hξη : ∀ k, ξ k ≤ η k) :
    (fun k ↦ (ξ k + η k) / 2) ∈ boxRect ξ η :=
  mem_boxRect.mpr fun k ↦ ⟨by linarith [hξη k], by linarith [hξη k]⟩

theorem nonempty_boxRect {ξ η : Fin n → ℝ} (hξη : ∀ k, ξ k ≤ η k) :
    (boxRect ξ η).Nonempty :=
  ⟨ξ, left_mem_boxRect hξη⟩

/-- Lebesgue measure of a compact rectangle `boxRect ξ η` in `Fin n → ℝ`. -/
theorem volume_boxRect (ξ η : Fin n → ℝ) :
    volume (boxRect ξ η) = ∏ k, ENNReal.ofReal (η k - ξ k) := by
  rw [boxRect_def, volume_pi_pi]
  simp only [Real.volume_Icc]

/-- Real Lebesgue volume of a compact rectangle `boxRect ξ η` when `ξ ≤ η` coordinatewise. -/
theorem measureReal_boxRect {ξ η : Fin n → ℝ} (hξη : ∀ k, ξ k ≤ η k) :
    volume.real (boxRect ξ η) = ∏ k, (η k - ξ k) := by
  rw [Measure.real, volume_boxRect, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr (hξη k))

/-- Real Lebesgue volume of a non-degenerate compact rectangle is strictly positive. -/
theorem measureReal_boxRect_pos {ξ η : Fin n → ℝ} (hξη : ∀ k, ξ k < η k) :
    0 < volume.real (boxRect ξ η) := by
  rw [measureReal_boxRect fun k ↦ (hξη k).le]
  exact Finset.prod_pos fun k _ ↦ sub_pos.mpr (hξη k)

/-- The Lebesgue measure restricted to a compact rectangle `boxRect ξ η` is finite. -/
theorem isFiniteMeasure_restrict_boxRect (ξ η : Fin n → ℝ) :
    IsFiniteMeasure (volume.restrict (boxRect ξ η)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, volume_boxRect]
  exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

end BoxRect

/-! ### Vertical Signum and Heaviside Step Functions -/

section SignAndHeaviside

variable {X : Type*}

/-- Vertical signum function `\sign_y f(x, y)`: `1` if `f (x, y) ≥ 0`, and `-1` otherwise. -/
noncomputable def signY (f : X × ℝ → ℝ) (x : X) (y : ℝ) : ℝ :=
  if 0 ≤ f (x, y) then 1 else -1

/-- Vertical Heaviside step function `\Theta_y f(x, y)`: `1` if `f (x, y) ≥ 0`, and `0`
otherwise. -/
noncomputable def heavisideY (f : X × ℝ → ℝ) (x : X) (y : ℝ) : ℝ :=
  if 0 ≤ f (x, y) then 1 else 0

theorem signY_def (f : X × ℝ → ℝ) (x : X) (y : ℝ) :
    signY f x y = if 0 ≤ f (x, y) then 1 else -1 :=
  rfl

theorem heavisideY_def (f : X × ℝ → ℝ) (x : X) (y : ℝ) :
    heavisideY f x y = if 0 ≤ f (x, y) then 1 else 0 :=
  rfl

@[simp]
theorem signY_of_nonneg {f : X × ℝ → ℝ} {x : X} {y : ℝ} (h : 0 ≤ f (x, y)) :
    signY f x y = 1 := by
  simp [signY_def, h]

@[simp]
theorem signY_of_neg {f : X × ℝ → ℝ} {x : X} {y : ℝ} (h : f (x, y) < 0) :
    signY f x y = -1 := by
  simp [signY_def, not_le.mpr h]

@[simp]
theorem heavisideY_of_nonneg {f : X × ℝ → ℝ} {x : X} {y : ℝ} (h : 0 ≤ f (x, y)) :
    heavisideY f x y = 1 := by
  simp [heavisideY_def, h]

@[simp]
theorem heavisideY_of_neg {f : X × ℝ → ℝ} {x : X} {y : ℝ} (h : f (x, y) < 0) :
    heavisideY f x y = 0 := by
  simp [heavisideY_def, not_le.mpr h]

theorem signY_eq_two_mul_heavisideY_sub_one (f : X × ℝ → ℝ) (x : X) (y : ℝ) :
    signY f x y = 2 * heavisideY f x y - 1 := by
  by_cases h : 0 ≤ f (x, y)
  · rw [signY_of_nonneg h, heavisideY_of_nonneg h]
    norm_num
  · rw [signY_of_neg (not_le.mp h), heavisideY_of_neg (not_le.mp h)]
    norm_num

theorem heavisideY_eq_signY_add_one_div_two (f : X × ℝ → ℝ) (x : X) (y : ℝ) :
    heavisideY f x y = (signY f x y + 1) / 2 := by
  rw [signY_eq_two_mul_heavisideY_sub_one]
  ring

@[simp]
theorem abs_signY (f : X × ℝ → ℝ) (x : X) (y : ℝ) :
    |signY f x y| = 1 := by
  by_cases h : 0 ≤ f (x, y)
  · simp [h]
  · simp [not_le.mp h]

theorem heavisideY_nonneg (f : X × ℝ → ℝ) (x : X) (y : ℝ) :
    0 ≤ heavisideY f x y := by
  by_cases h : 0 ≤ f (x, y)
  · simp [h]
  · simp [not_le.mp h]

theorem heavisideY_le_one (f : X × ℝ → ℝ) (x : X) (y : ℝ) :
    heavisideY f x y ≤ 1 := by
  by_cases h : 0 ≤ f (x, y)
  · simp [h]
  · simp [not_le.mp h]

theorem signY_comp_neg_snd (f : X × ℝ → ℝ) (x : X) (y : ℝ) :
    signY (fun p : X × ℝ ↦ f (p.1, -p.2)) x y = signY f x (-y) :=
  rfl

theorem heavisideY_comp_neg_snd (f : X × ℝ → ℝ) (x : X) (y : ℝ) :
    heavisideY (fun p : X × ℝ ↦ f (p.1, -p.2)) x y = heavisideY f x (-y) :=
  rfl

end SignAndHeaviside

/-! ### Single Jump Discontinuity and Oriented Crossing Roots -/

section JumpCondition

variable {X : Type*}

/-- Pointwise oriented crossing condition at `y₀` on `[c, d]`: `s ∈ {1, -1}`, `s * f (x, y) < 0`
for `y ∈ [c, y₀)`, `f (x, y₀) = 0`, and `0 < s * f (x, y)` for `y ∈ (y₀, d]`. -/
def IsOrientedCrossAt (f : X × ℝ → ℝ) (c d : ℝ) (x : X) (s y₀ : ℝ) : Prop :=
  (s = 1 ∨ s = -1) ∧
    (∀ y ∈ Ico c y₀, s * f (x, y) < 0) ∧
    f (x, y₀) = 0 ∧
    (∀ y ∈ Ioc y₀ d, 0 < s * f (x, y))

theorem isOrientedCrossAt_def (f : X × ℝ → ℝ) (c d : ℝ) (x : X) (s y₀ : ℝ) :
    IsOrientedCrossAt f c d x s y₀ ↔
      (s = 1 ∨ s = -1) ∧
        (∀ y ∈ Ico c y₀, s * f (x, y) < 0) ∧
        f (x, y₀) = 0 ∧
        (∀ y ∈ Ioc y₀ d, 0 < s * f (x, y)) :=
  Iff.rfl

/-- Exact single jump discontinuity condition (Assumption 1) on `R × [c, d]`: `c < d` and for
every `x ∈ R`, `f (x, ·)` has an oriented crossing root `y₀` in the open interval `(c, d)`. -/
def HasSingleJumpOn (f : X × ℝ → ℝ) (R : Set X) (c d : ℝ) : Prop :=
  c < d ∧ ∀ x ∈ R, ∃ y₀ ∈ Ioo c d, ∃ s : ℝ, IsOrientedCrossAt f c d x s y₀

/-- Boundary-inclusive oriented unique root condition on `R × [c, d]`: `c < d` and for every
`x ∈ R`, `f (x, ·)` has an oriented crossing root `y₀ ∈ [c, d]`. -/
def HasOrientedUniqueRootOn (f : X × ℝ → ℝ) (R : Set X) (c d : ℝ) : Prop :=
  c < d ∧ ∀ x ∈ R, ∃ y₀ ∈ Icc c d, ∃ s : ℝ, IsOrientedCrossAt f c d x s y₀

theorem hasSingleJumpOn_def (f : X × ℝ → ℝ) (R : Set X) (c d : ℝ) :
    HasSingleJumpOn f R c d ↔
      c < d ∧ ∀ x ∈ R, ∃ y₀ ∈ Ioo c d, ∃ s : ℝ, IsOrientedCrossAt f c d x s y₀ :=
  Iff.rfl

theorem hasOrientedUniqueRootOn_def (f : X × ℝ → ℝ) (R : Set X) (c d : ℝ) :
    HasOrientedUniqueRootOn f R c d ↔
      c < d ∧ ∀ x ∈ R, ∃ y₀ ∈ Icc c d, ∃ s : ℝ, IsOrientedCrossAt f c d x s y₀ :=
  Iff.rfl

/-- An interior single jump on `R × [c, d]` implies the boundary-inclusive oriented unique root
condition on `R × [c, d]`. -/
theorem HasSingleJumpOn.hasOrientedUniqueRootOn {f : X × ℝ → ℝ} {R : Set X} {c d : ℝ}
    (h : HasSingleJumpOn f R c d) : HasOrientedUniqueRootOn f R c d := by
  refine ⟨h.1, fun x hx ↦ ?_⟩
  obtain ⟨y₀, hy₀, s, hcross⟩ := h.2 x hx
  exact ⟨y₀, Ioo_subset_Icc_self hy₀, s, hcross⟩

/-- When `c < d`, the crossing root `y₀ ∈ [c, d]` and orientation `s ∈ {1, -1}` in
`IsOrientedCrossAt` are uniquely determined. -/
theorem IsOrientedCrossAt.unique {f : X × ℝ → ℝ} {c d : ℝ} {x : X} {s₁ s₂ y₁ y₂ : ℝ}
    (hcd : c < d) (hy₁ : y₁ ∈ Icc c d) (hy₂ : y₂ ∈ Icc c d)
    (h₁ : IsOrientedCrossAt f c d x s₁ y₁) (h₂ : IsOrientedCrossAt f c d x s₂ y₂) :
    y₁ = y₂ ∧ s₁ = s₂ := by
  have hy_eq : y₁ = y₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hneg := h₂.2.1 y₁ ⟨hy₁.1, hlt⟩
      rw [h₁.2.2.1, mul_zero] at hneg
      exact lt_irrefl 0 hneg
    · have hneg := h₁.2.1 y₂ ⟨hy₂.1, hgt⟩
      rw [h₂.2.2.1, mul_zero] at hneg
      exact lt_irrefl 0 hneg
  refine ⟨hy_eq, ?_⟩
  subst hy_eq
  rcases eq_or_lt_of_le hy₁.1 with hcy | hcy
  · have hpos₁ := h₁.2.2.2 d ⟨hcy ▸ hcd, le_rfl⟩
    have hpos₂ := h₂.2.2.2 d ⟨hcy ▸ hcd, le_rfl⟩
    rcases h₁.1 with rfl | rfl <;> rcases h₂.1 with rfl | rfl <;> linarith
  · have hneg₁ := h₁.2.1 c ⟨le_rfl, hcy⟩
    have hneg₂ := h₂.2.1 c ⟨le_rfl, hcy⟩
    rcases h₁.1 with rfl | rfl <;> rcases h₂.1 with rfl | rfl <;> linarith

/-- Under an increasing crossing `s = 1` at `y₀`, `signY f x` equals `-1` on `[c, y₀)`. -/
theorem IsOrientedCrossAt.signY_eq_neg_one_of_one {f : X × ℝ → ℝ} {c d : ℝ} {x : X} {y₀ y : ℝ}
    (h : IsOrientedCrossAt f c d x 1 y₀) (hy : y ∈ Ico c y₀) :
    signY f x y = -1 := by
  have hlt : f (x, y) < 0 := by simpa using h.2.1 y hy
  exact signY_of_neg hlt

/-- Under an increasing crossing `s = 1` at `y₀`, `signY f x` equals `1` on `[y₀, d]`. -/
theorem IsOrientedCrossAt.signY_eq_one_of_one {f : X × ℝ → ℝ} {c d : ℝ} {x : X} {y₀ y : ℝ}
    (h : IsOrientedCrossAt f c d x 1 y₀) (hy : y ∈ Icc y₀ d) :
    signY f x y = 1 := by
  rcases eq_or_lt_of_le hy.1 with rfl | hlt
  · exact signY_of_nonneg (le_of_eq h.2.2.1.symm)
  · have hpos : 0 < f (x, y) := by simpa using h.2.2.2 y ⟨hlt, hy.2⟩
    exact signY_of_nonneg hpos.le

/-- Under an increasing crossing `s = 1` at `y₀`, `signY f x` is monotone on `[c, d]`. -/
theorem IsOrientedCrossAt.monotoneOn_signY {f : X × ℝ → ℝ} {c d : ℝ} {x : X} {y₀ : ℝ}
    (h : IsOrientedCrossAt f c d x 1 y₀) :
    MonotoneOn (signY f x) (Icc c d) := by
  intro y₁ hy₁ y₂ hy₂ hle
  by_cases h₁ : y₁ < y₀
  · rw [h.signY_eq_neg_one_of_one ⟨hy₁.1, h₁⟩]
    by_cases h₂ : y₂ < y₀
    · rw [h.signY_eq_neg_one_of_one ⟨hy₂.1, h₂⟩]
    · rw [h.signY_eq_one_of_one ⟨not_lt.mp h₂, hy₂.2⟩]
      norm_num
  · have h₂ : y₀ ≤ y₂ := le_trans (not_lt.mp h₁) hle
    rw [h.signY_eq_one_of_one ⟨not_lt.mp h₁, hy₁.2⟩, h.signY_eq_one_of_one ⟨h₂, hy₂.2⟩]

/-- Under a decreasing crossing `s = -1` at `y₀`, `signY f x` equals `1` on `[c, y₀]`. -/
theorem IsOrientedCrossAt.signY_eq_one_of_neg_one {f : X × ℝ → ℝ} {c d : ℝ} {x : X} {y₀ y : ℝ}
    (h : IsOrientedCrossAt f c d x (-1) y₀) (hy : y ∈ Icc c y₀) :
    signY f x y = 1 := by
  rcases eq_or_lt_of_le hy.2 with rfl | hlt
  · exact signY_of_nonneg (le_of_eq h.2.2.1.symm)
  · have hneg : -1 * f (x, y) < 0 := h.2.1 y ⟨hy.1, hlt⟩
    exact signY_of_nonneg (by linarith)

/-- Under a decreasing crossing `s = -1` at `y₀`, `signY f x` equals `-1` on `(y₀, d]`. -/
theorem IsOrientedCrossAt.signY_eq_neg_one_of_neg_one {f : X × ℝ → ℝ} {c d : ℝ} {x : X}
    {y₀ y : ℝ} (h : IsOrientedCrossAt f c d x (-1) y₀) (hy : y ∈ Ioc y₀ d) :
    signY f x y = -1 := by
  have hpos : 0 < -1 * f (x, y) := h.2.2.2 y hy
  exact signY_of_neg (by linarith)

/-- Under a decreasing crossing `s = -1` at `y₀`, `signY f x` is antitone on `[c, d]`. -/
theorem IsOrientedCrossAt.antitoneOn_signY {f : X × ℝ → ℝ} {c d : ℝ} {x : X} {y₀ : ℝ}
    (h : IsOrientedCrossAt f c d x (-1) y₀) :
    AntitoneOn (signY f x) (Icc c d) := by
  intro y₁ hy₁ y₂ hy₂ hle
  by_cases h₂ : y₂ ≤ y₀
  · have h₁ : y₁ ≤ y₀ := le_trans hle h₂
    rw [h.signY_eq_one_of_neg_one ⟨hy₁.1, h₁⟩, h.signY_eq_one_of_neg_one ⟨hy₂.1, h₂⟩]
  · rw [h.signY_eq_neg_one_of_neg_one ⟨not_le.mp h₂, hy₂.2⟩]
    by_cases h₁ : y₁ ≤ y₀
    · rw [h.signY_eq_one_of_neg_one ⟨hy₁.1, h₁⟩]
      norm_num
    · rw [h.signY_eq_neg_one_of_neg_one ⟨not_le.mp h₁, hy₁.2⟩]

/-- Under an interior crossing `y₀ ∈ (c, d)`, `signY f x` is discontinuous within `[c, d]` at
`y₀`. -/
theorem IsOrientedCrossAt.not_continuousWithinAt_signY {f : X × ℝ → ℝ} {c d : ℝ} {x : X}
    {s y₀ : ℝ} (h : IsOrientedCrossAt f c d x s y₀) (hy₀ : y₀ ∈ Ioo c d) :
    ¬ ContinuousWithinAt (signY f x) (Icc c d) y₀ := by
  intro hcont
  have hval : signY f x y₀ = 1 := signY_of_nonneg (le_of_eq h.2.2.1.symm)
  rw [ContinuousWithinAt, hval, Metric.tendsto_nhdsWithin_nhds] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont 1 one_pos
  rcases h.1 with rfl | rfl
  · set y := max c (y₀ - δ / 2)
    have hy_lt : y < y₀ := max_lt hy₀.1 (by linarith)
    have hy_mem : y ∈ Icc c d := ⟨le_max_left _ _, le_trans hy_lt.le hy₀.2.le⟩
    have hy_dist : dist y y₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)]
      have hge : y₀ - δ / 2 ≤ y := le_max_right _ _
      linarith
    have hstep := hball hy_mem hy_dist
    rw [h.signY_eq_neg_one_of_one ⟨le_max_left _ _, hy_lt⟩, Real.dist_eq] at hstep
    norm_num at hstep
  · set y := min d (y₀ + δ / 2)
    have hy_gt : y₀ < y := lt_min hy₀.2 (by linarith)
    have hy_mem : y ∈ Icc c d := ⟨le_trans hy₀.1.le hy_gt.le, min_le_left _ _⟩
    have hy_dist : dist y y₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy_gt)]
      have hle : y ≤ y₀ + δ / 2 := min_le_right _ _
      linarith
    have hstep := hball hy_mem hy_dist
    rw [h.signY_eq_neg_one_of_neg_one ⟨hy_gt, min_le_left _ _⟩, Real.dist_eq] at hstep
    norm_num at hstep

/-- Under an oriented crossing at `y₀`, `signY f x` is locally constant and hence continuous within
`[c, d]` at every `y ∈ [c, d] \ {y₀}`. -/
theorem IsOrientedCrossAt.continuousWithinAt_signY_of_ne {f : X × ℝ → ℝ} {c d : ℝ} {x : X}
    {s y₀ y : ℝ} (h : IsOrientedCrossAt f c d x s y₀) (hy : y ∈ Icc c d) (hne : y ≠ y₀) :
    ContinuousWithinAt (signY f x) (Icc c d) y := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev : signY f x =ᶠ[𝓝[Icc c d] y] fun _ ↦ signY f x y := by
      filter_upwards [inter_mem_nhdsWithin (Icc c d) (Iio_mem_nhds hlt)] with z hz
      rcases h.1 with rfl | rfl
      · rw [h.signY_eq_neg_one_of_one ⟨hz.1.1, hz.2⟩, h.signY_eq_neg_one_of_one ⟨hy.1, hlt⟩]
      · rw [h.signY_eq_one_of_neg_one ⟨hz.1.1, hz.2.le⟩,
          h.signY_eq_one_of_neg_one ⟨hy.1, hlt.le⟩]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl
  · have hev : signY f x =ᶠ[𝓝[Icc c d] y] fun _ ↦ signY f x y := by
      filter_upwards [inter_mem_nhdsWithin (Icc c d) (Ioi_mem_nhds hgt)] with z hz
      rcases h.1 with rfl | rfl
      · rw [h.signY_eq_one_of_one ⟨hz.2.le, hz.1.2⟩, h.signY_eq_one_of_one ⟨hgt.le, hy.2⟩]
      · rw [h.signY_eq_neg_one_of_neg_one ⟨hz.2, hz.1.2⟩,
          h.signY_eq_neg_one_of_neg_one ⟨hgt, hy.2⟩]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl

end JumpCondition

/-! ### Jump Orientation and Heaviside Volume Element -/

section OrientationAndVolume

variable {X : Type*}

/-- Pointwise jump orientation `n_y(f)(x)`: `1` if `f (x, ·)` has an increasing crossing on
`[c, d]`, `-1` if it has a decreasing crossing on `[c, d]`, and `0` otherwise. -/
noncomputable def pointwiseJumpSign (f : X × ℝ → ℝ) (c d : ℝ) (x : X) : ℝ :=
  @ite _ (∃ y₀ ∈ Icc c d, IsOrientedCrossAt f c d x 1 y₀) (Classical.propDecidable _) 1
    (@ite _ (∃ y₀ ∈ Icc c d, IsOrientedCrossAt f c d x (-1) y₀) (Classical.propDecidable _)
      (-1) 0)

theorem pointwiseJumpSign_def (f : X × ℝ → ℝ) (c d : ℝ) (x : X) :
    pointwiseJumpSign f c d x =
      @ite _ (∃ y₀ ∈ Icc c d, IsOrientedCrossAt f c d x 1 y₀) (Classical.propDecidable _) 1
        (@ite _ (∃ y₀ ∈ Icc c d, IsOrientedCrossAt f c d x (-1) y₀) (Classical.propDecidable _)
          (-1) 0) :=
  rfl

/-- Whenever `c < d` and `f (x, ·)` has an oriented crossing with sign `s` at `y₀ ∈ [c, d]`,
`pointwiseJumpSign f c d x` equals `s`. -/
theorem pointwiseJumpSign_eq_of_isOrientedCrossAt {f : X × ℝ → ℝ} {c d : ℝ} {x : X} {s y₀ : ℝ}
    (hcd : c < d) (hy₀ : y₀ ∈ Icc c d) (h : IsOrientedCrossAt f c d x s y₀) :
    pointwiseJumpSign f c d x = s := by
  rw [pointwiseJumpSign_def]
  rcases h.1 with rfl | rfl
  · exact ite_eq_left_of_eq_true _ _ (eq_true ⟨y₀, hy₀, h⟩)
  · have hno : ¬ ∃ y₁ ∈ Icc c d, IsOrientedCrossAt f c d x 1 y₁ := by
      rintro ⟨y₁, hy₁, h₁⟩
      have hs := (h.unique hcd hy₀ hy₁ h₁).2
      norm_num at hs
    rw [ite_eq_right_of_eq_false _ _ (eq_false hno),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨y₀, hy₀, h⟩)]

/-- Rectangle jump orientation `n_y(f)` evaluated at the base corner `ξ` of `boxRect ξ η`. -/
noncomputable def jumpOrientation {n : ℕ} (f : (Fin n → ℝ) × ℝ → ℝ)
    (ξ _η : Fin n → ℝ) (c d : ℝ) : ℝ :=
  pointwiseJumpSign f c d ξ

theorem jumpOrientation_def {n : ℕ} (f : (Fin n → ℝ) × ℝ → ℝ)
    (ξ η : Fin n → ℝ) (c d : ℝ) :
    jumpOrientation f ξ η c d = pointwiseJumpSign f c d ξ :=
  rfl

/-- Heaviside volume element `v_{R' × I} = ∬_{R' × [c, d]} \Theta_y f(x, y) dx dy`. -/
noncomputable def volumeElement {n : ℕ} (f : (Fin n → ℝ) × ℝ → ℝ)
    (R' : Set (Fin n → ℝ)) (c d : ℝ) : ℝ :=
  ∫ p in R' ×ˢ Icc c d, heavisideY f p.1 p.2

theorem volumeElement_def {n : ℕ} (f : (Fin n → ℝ) × ℝ → ℝ)
    (R' : Set (Fin n → ℝ)) (c d : ℝ) :
    volumeElement f R' c d = ∫ p in R' ×ˢ Icc c d, heavisideY f p.1 p.2 :=
  rfl

/-- If `f` is measurable and `R'` has finite Lebesgue measure, then `(x, y) ↦ heavisideY f x y` is
integrable on `R' × [c, d]`. -/
theorem integrableOn_heavisideY_prod {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ}
    {R' : Set (Fin n → ℝ)} {c d : ℝ} (hf : Measurable f) (hR' : volume R' ≠ ⊤) :
    IntegrableOn (fun p : (Fin n → ℝ) × ℝ ↦ heavisideY f p.1 p.2) (R' ×ˢ Icc c d) volume := by
  have hmeas_set : MeasurableSet {p : (Fin n → ℝ) × ℝ | 0 ≤ f p} :=
    hf measurableSet_Ici
  have hmeas : Measurable (fun p : (Fin n → ℝ) × ℝ ↦ heavisideY f p.1 p.2) := by
    have heq : (fun p : (Fin n → ℝ) × ℝ ↦ heavisideY f p.1 p.2) =
        Set.indicator {p | 0 ≤ f p} (fun _ ↦ (1 : ℝ)) := by
      ext p
      by_cases hp : 0 ≤ f p
      · simp [hp]
      · simp [not_le.mp hp, hp]
    rw [heq]
    exact measurable_const.indicator hmeas_set
  have hfin : volume (R' ×ˢ Icc c d) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hR'.lt_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have : IsFiniteMeasure (volume.restrict (R' ×ˢ Icc c d)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  refine (memLp_top_of_bound hmeas.aestronglyMeasurable 1
    (Eventually.of_forall fun p ↦ ?_)).integrable le_top
  rw [Real.norm_eq_abs, abs_of_nonneg (heavisideY_nonneg f p.1 p.2)]
  exact heavisideY_le_one f p.1 p.2

end OrientationAndVolume

/-! ### Uniform Grid Partitions -/

section GridPartition

variable {n : ℕ}

/-- Coordinate grid step `\Delta_k = (\eta_k - \xi_k) / N_k` for the uniform partition of
`boxRect ξ η` with `N k` subintervals along axis `k`. -/
noncomputable def gridStep (ξ η : Fin n → ℝ) (N : Fin n → ℕ) (k : Fin n) : ℝ :=
  (η k - ξ k) / (N k : ℝ)

/-- Uniform grid block `R_\alpha` indexed by `α : ∀ k : Fin n, Fin (N k)`.
Whereas the source paper uses 1-based multi-indices `1 ≤ α_k ≤ N_k` with edges
`[ξ_k + (α_k - 1) Δ_k, ξ_k + α_k Δ_k]`, here `α k : Fin (N k)` is 0-indexed (`0 ≤ α k < N k`),
corresponding to `(α_paper)_k = (α k : ℕ) + 1`. -/
noncomputable def gridBlock (ξ η : Fin n → ℝ) (N : Fin n → ℕ)
    (α : ∀ k, Fin (N k)) : Set (Fin n → ℝ) :=
  boxRect (fun k ↦ ξ k + (α k : ℝ) * gridStep ξ η N k)
    (fun k ↦ ξ k + ((α k : ℝ) + 1) * gridStep ξ η N k)

theorem gridStep_def (ξ η : Fin n → ℝ) (N : Fin n → ℕ) (k : Fin n) :
    gridStep ξ η N k = (η k - ξ k) / (N k : ℝ) :=
  rfl

theorem gridBlock_def (ξ η : Fin n → ℝ) (N : Fin n → ℕ) (α : ∀ k, Fin (N k)) :
    gridBlock ξ η N α =
      boxRect (fun k ↦ ξ k + (α k : ℝ) * gridStep ξ η N k)
        (fun k ↦ ξ k + ((α k : ℝ) + 1) * gridStep ξ η N k) :=
  rfl

theorem gridStep_nonneg {ξ η : Fin n → ℝ} (hξη : ∀ k, ξ k ≤ η k) (N : Fin n → ℕ) (k : Fin n) :
    0 ≤ gridStep ξ η N k :=
  div_nonneg (sub_nonneg.mpr (hξη k)) (Nat.cast_nonneg _)

theorem gridStep_pos {ξ η : Fin n → ℝ} {N : Fin n → ℕ}
    (hξη : ∀ k, ξ k < η k) (hN : ∀ k, 0 < N k) (k : Fin n) :
    0 < gridStep ξ η N k :=
  div_pos (sub_pos.mpr (hξη k)) (Nat.cast_pos.mpr (hN k))

/-- Each grid block `gridBlock ξ η N α` is contained in `boxRect ξ η`. -/
theorem gridBlock_subset_boxRect {ξ η : Fin n → ℝ} {N : Fin n → ℕ}
    (hξη : ∀ k, ξ k ≤ η k) (hN : ∀ k, 0 < N k) (α : ∀ k, Fin (N k)) :
    gridBlock ξ η N α ⊆ boxRect ξ η := by
  intro x hx
  rw [gridBlock_def, mem_boxRect] at hx
  rw [mem_boxRect]
  intro k
  have hstep : 0 ≤ gridStep ξ η N k := gridStep_nonneg hξη N k
  have hNpos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (hN k)
  have hα_le : ((α k : ℝ) + 1) ≤ (N k : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (α k).isLt
  have hlow : ξ k ≤ ξ k + (α k : ℝ) * gridStep ξ η N k :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hstep)
  have hhigh : ξ k + ((α k : ℝ) + 1) * gridStep ξ η N k ≤ η k := by
    have hmul : ((α k : ℝ) + 1) * gridStep ξ η N k ≤ η k - ξ k := by
      calc ((α k : ℝ) + 1) * gridStep ξ η N k
          ≤ (N k : ℝ) * gridStep ξ η N k := mul_le_mul_of_nonneg_right hα_le hstep
        _ = η k - ξ k := by rw [gridStep_def, mul_div_cancel₀ _ hNpos.ne']
    linarith
  exact ⟨le_trans hlow (hx k).1, le_trans (hx k).2 hhigh⟩

/-- The union of all grid blocks `gridBlock ξ η N α` equals the full rectangle `boxRect ξ η`. -/
theorem iUnion_gridBlock {ξ η : Fin n → ℝ} {N : Fin n → ℕ}
    (hξη : ∀ k, ξ k ≤ η k) (hN : ∀ k, 0 < N k) :
    (⋃ α : ∀ k, Fin (N k), gridBlock ξ η N α) = boxRect ξ η := by
  refine subset_antisymm (iUnion_subset fun α ↦ gridBlock_subset_boxRect hξη hN α) ?_
  intro x hx
  rw [mem_boxRect] at hx
  have hcoord : ∀ k, ∃ j : Fin (N k),
      ξ k + (j : ℝ) * gridStep ξ η N k ≤ x k ∧
      x k ≤ ξ k + ((j : ℝ) + 1) * gridStep ξ η N k := by
    intro k
    have hNpos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (hN k)
    rcases eq_or_lt_of_le (hξη k) with heq | hlt
    · have hxk : x k = η k := le_antisymm (hx k).2 (heq ▸ (hx k).1)
      refine ⟨⟨0, hN k⟩, ?_, ?_⟩ <;> simp [gridStep_def, heq, hxk]
    · have hstep : 0 < gridStep ξ η N k := div_pos (sub_pos.mpr hlt) hNpos
      set t : ℝ := (x k - ξ k) / gridStep ξ η N k
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hx k).1) hstep.le
      have htN : t ≤ (N k : ℝ) := by
        rw [div_le_iff₀ hstep, gridStep_def, mul_div_cancel₀ _ hNpos.ne']
        linarith [(hx k).2]
      by_cases htop : t = (N k : ℝ)
      · refine ⟨⟨N k - 1, Nat.sub_lt (hN k) Nat.one_pos⟩, ?_, ?_⟩
        · have hcast : ((N k - 1 : ℕ) : ℝ) = (N k : ℝ) - 1 := by
            rw [Nat.cast_sub (hN k), Nat.cast_one]
          have hxe : x k = η k := by
            have : (x k - ξ k) = (N k : ℝ) * gridStep ξ η N k := by
              rw [← htop]; exact (div_mul_cancel₀ _ hstep.ne').symm
            rw [gridStep_def, mul_div_cancel₀ _ hNpos.ne'] at this
            linarith
          rw [hcast, hxe]
          have : (N k : ℝ) * gridStep ξ η N k = η k - ξ k := by
            rw [gridStep_def, mul_div_cancel₀ _ hNpos.ne']
          nlinarith
        · have hcast : (((N k - 1 : ℕ) : ℝ) + 1) = (N k : ℝ) := by
            rw [Nat.cast_sub (hN k), Nat.cast_one]; ring
          rw [hcast, gridStep_def, mul_div_cancel₀ _ hNpos.ne']
          linarith [(hx k).2]
      · have ht_lt : t < (N k : ℝ) := lt_of_le_of_ne htN htop
        have hfl_lt : ⌊t⌋₊ < N k := (Nat.floor_lt ht0).mpr ht_lt
        refine ⟨⟨⌊t⌋₊, hfl_lt⟩, ?_, ?_⟩
        · have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
          have h2 := mul_le_mul_of_nonneg_right h1 hstep.le
          rw [div_mul_cancel₀ _ hstep.ne'] at h2
          linarith
        · have h1 : t ≤ (⌊t⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one t).le
          have h2 := mul_le_mul_of_nonneg_right h1 hstep.le
          rw [div_mul_cancel₀ _ hstep.ne'] at h2
          linarith
  choose α hα using hcoord
  exact mem_iUnion.mpr ⟨α, by rw [gridBlock_def, mem_boxRect]; exact hα⟩

/-- Real Lebesgue volume of every grid block `gridBlock ξ η N α`. -/
theorem measureReal_gridBlock {ξ η : Fin n → ℝ} {N : Fin n → ℕ}
    (hξη : ∀ k, ξ k ≤ η k) (hN : ∀ k, 0 < N k) (α : ∀ k, Fin (N k)) :
    volume.real (gridBlock ξ η N α) = ∏ k, ((η k - ξ k) / (N k : ℝ)) := by
  have hle : ∀ k, ξ k + (α k : ℝ) * gridStep ξ η N k ≤
      ξ k + ((α k : ℝ) + 1) * gridStep ξ η N k := by
    intro k
    have hstep : 0 ≤ gridStep ξ η N k :=
      div_nonneg (sub_nonneg.mpr (hξη k)) (Nat.cast_pos.mpr (hN k)).le
    linarith
  rw [gridBlock_def, measureReal_boxRect hle]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [gridStep_def]
  ring

/-- Distinct grid blocks intersect in a set of Lebesgue measure zero. -/
theorem aeDisjoint_gridBlock {ξ η : Fin n → ℝ} {N : Fin n → ℕ}
    {α β : ∀ k, Fin (N k)} (hξη : ∀ k, ξ k ≤ η k) (hab : α ≠ β) :
    AEDisjoint volume (gridBlock ξ η N α) (gridBlock ξ η N β) := by
  change volume (gridBlock ξ η N α ∩ gridBlock ξ η N β) = 0
  have hex : ∃ k, α k ≠ β k := by
    by_contra hall
    push Not at hall
    exact hab (funext hall)
  obtain ⟨k₀, hk₀⟩ := hex
  have hsub : gridBlock ξ η N α ∩ gridBlock ξ η N β ⊆
      boxRect
        (fun k ↦ max (ξ k + (α k : ℝ) * gridStep ξ η N k) (ξ k + (β k : ℝ) * gridStep ξ η N k))
        (fun k ↦ min (ξ k + ((α k : ℝ) + 1) * gridStep ξ η N k)
          (ξ k + ((β k : ℝ) + 1) * gridStep ξ η N k)) := by
    intro x ⟨hxα, hxβ⟩
    rw [gridBlock_def, mem_boxRect] at hxα hxβ
    rw [mem_boxRect]
    intro k
    exact ⟨max_le (hxα k).1 (hxβ k).1, le_min (hxα k).2 (hxβ k).2⟩
  refine measure_mono_null hsub ?_
  rw [volume_boxRect]
  refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
  rw [ENNReal.ofReal_eq_zero, sub_nonpos]
  have hstep : 0 ≤ gridStep ξ η N k₀ := gridStep_nonneg hξη N k₀
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk₀) with hlt | hgt
  · have hsucc : ((α k₀ : ℝ) + 1) ≤ (β k₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have h1 : min (ξ k₀ + ((α k₀ : ℝ) + 1) * gridStep ξ η N k₀)
        (ξ k₀ + ((β k₀ : ℝ) + 1) * gridStep ξ η N k₀) ≤
        ξ k₀ + ((α k₀ : ℝ) + 1) * gridStep ξ η N k₀ := min_le_left _ _
    have h2 : ξ k₀ + ((α k₀ : ℝ) + 1) * gridStep ξ η N k₀ ≤
        ξ k₀ + (β k₀ : ℝ) * gridStep ξ η N k₀ := by
      have := mul_le_mul_of_nonneg_right hsucc hstep
      linarith
    exact le_trans (le_trans h1 h2) (le_max_right _ _)
  · have hsucc : ((β k₀ : ℝ) + 1) ≤ (α k₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have h1 : min (ξ k₀ + ((α k₀ : ℝ) + 1) * gridStep ξ η N k₀)
        (ξ k₀ + ((β k₀ : ℝ) + 1) * gridStep ξ η N k₀) ≤
        ξ k₀ + ((β k₀ : ℝ) + 1) * gridStep ξ η N k₀ := min_le_right _ _
    have h2 : ξ k₀ + ((β k₀ : ℝ) + 1) * gridStep ξ η N k₀ ≤
        ξ k₀ + (α k₀ : ℝ) * gridStep ξ η N k₀ := by
      have := mul_le_mul_of_nonneg_right hsucc hstep
      linarith
    exact le_trans (le_trans h1 h2) (le_max_left _ _)

/-- The sum of the integrals of an integrable function over all grid blocks equals its integral
over the full rectangle `boxRect ξ η`. -/
theorem sum_setIntegral_gridBlock {ξ η : Fin n → ℝ} {N : Fin n → ℕ}
    {h : (Fin n → ℝ) → ℝ} (hξη : ∀ k, ξ k ≤ η k) (hN : ∀ k, 0 < N k)
    (hh : IntegrableOn h (boxRect ξ η) volume) :
    ∑ α : (∀ k, Fin (N k)), (∫ x in gridBlock ξ η N α, h x) = ∫ x in boxRect ξ η, h x := by
  have hm : ∀ α : ∀ k, Fin (N k), NullMeasurableSet (gridBlock ξ η N α) volume :=
    fun α ↦ (measurableSet_boxRect _ _).nullMeasurableSet
  have hd : Pairwise (Function.onFun (AEDisjoint volume) (gridBlock ξ η N)) :=
    fun _ _ hab ↦ aeDisjoint_gridBlock hξη hab
  have hunion : IntegrableOn h (⋃ α : ∀ k, Fin (N k), gridBlock ξ η N α) volume := by
    rwa [iUnion_gridBlock hξη hN]
  rw [← iUnion_gridBlock hξη hN, integral_iUnion_ae hm hd hunion, tsum_fintype]

end GridPartition

/-! ### Canonical Weak-Star Embedding of `L^∞(R)` into `(L¹(R))*` -/

section WeakStarL1Dual

variable {n : ℕ}

/-- Canonical weak-star embedding of an essentially bounded function `g ∈ L^∞(R)` into
`WeakDual ℝ (Lp ℝ 1 (volume.restrict R))`, sending `φ ∈ L¹(R)` to `∫ x in R, g x * φ x`. -/
noncomputable def toWeakStarL1Dual (R : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ)
    (hg : MemLp g ⊤ (volume.restrict R)) :
    WeakDual ℝ (Lp ℝ 1 (volume.restrict R)) :=
  StrongDual.toWeakDual (MeasureTheory.Lp.toDual ℝ (volume.restrict R) ⊤ 1 (hg.toLp g))

theorem toWeakStarL1Dual_def (R : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ)
    (hg : MemLp g ⊤ (volume.restrict R)) :
    toWeakStarL1Dual R g hg =
      StrongDual.toWeakDual (MeasureTheory.Lp.toDual ℝ (volume.restrict R) ⊤ 1 (hg.toLp g)) :=
  rfl

@[simp]
theorem toWeakStarL1Dual_apply (R : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ)
    (hg : MemLp g ⊤ (volume.restrict R)) (φ : Lp ℝ 1 (volume.restrict R)) :
    toWeakStarL1Dual R g hg φ = ∫ x in R, g x * φ x := by
  rw [toWeakStarL1Dual_def, StrongDual.toWeakDual_apply, MeasureTheory.Lp.toDual_apply]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

/-- Weak-star convergence in `WeakDual ℝ (Lp ℝ 1 (volume.restrict R))` of a family of essentially
bounded functions `gSeq` to `g` is equivalent to convergence of `∫ x in R, gSeq m x * φ x` to
`∫ x in R, g x * φ x` for every `φ ∈ L¹(R)`. -/
theorem tendsto_toWeakStarL1Dual_iff {ι : Type*} {l : Filter ι}
    {R : Set (Fin n → ℝ)} {gSeq : ι → (Fin n → ℝ) → ℝ}
    {hgSeq : ∀ m, MemLp (gSeq m) ⊤ (volume.restrict R)}
    {g : (Fin n → ℝ) → ℝ} {hg : MemLp g ⊤ (volume.restrict R)} :
    Tendsto (fun m ↦ toWeakStarL1Dual R (gSeq m) (hgSeq m)) l
        (𝓝 (toWeakStarL1Dual R g hg)) ↔
      ∀ φ : Lp ℝ 1 (volume.restrict R),
        Tendsto (fun m ↦ ∫ x in R, gSeq m x * φ x) l (𝓝 (∫ x in R, g x * φ x)) := by
  rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
  refine forall_congr' fun φ ↦ ?_
  have hL : (fun m ↦ topDualPairing ℝ (Lp ℝ 1 (volume.restrict R))
      (toWeakStarL1Dual R (gSeq m) (hgSeq m)) φ) =
      fun m ↦ ∫ x in R, gSeq m x * φ x := by
    ext m
    exact toWeakStarL1Dual_apply R (gSeq m) (hgSeq m) φ
  have hR : topDualPairing ℝ (Lp ℝ 1 (volume.restrict R)) (toWeakStarL1Dual R g hg) φ =
      ∫ x in R, g x * φ x :=
    toWeakStarL1Dual_apply R g hg φ
  rw [hL, hR]

/-- Every function continuous on a compact rectangle `boxRect ξ η` belongs to
`L^∞(volume.restrict (boxRect ξ η))`. -/
theorem memLp_top_of_continuousOn_boxRect {ξ η : Fin n → ℝ} {g : (Fin n → ℝ) → ℝ}
    (hg : ContinuousOn g (boxRect ξ η)) :
    MemLp g ⊤ (volume.restrict (boxRect ξ η)) := by
  have haes : AEStronglyMeasurable g (volume.restrict (boxRect ξ η)) :=
    hg.aestronglyMeasurable (measurableSet_boxRect ξ η)
  obtain ⟨C, hC⟩ := ((isCompact_boxRect ξ η).image_of_continuousOn hg).isBounded.subset_closedBall 0
  refine memLp_top_of_bound haes C ?_
  filter_upwards [ae_restrict_mem (measurableSet_boxRect ξ η)] with x hx
  have hmem : g x ∈ Metric.closedBall (0 : ℝ) C := hC ⟨x, hx, rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hmem

end WeakStarL1Dual

end Papers.arxiv_2207_04605
