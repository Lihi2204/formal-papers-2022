module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Isha Slavin and Daniel McKenzie, "Adapting Zeroth Order Algorithms for Comparison-Based
Optimization", arXiv:2210.05824 (2022), https://arxiv.org/abs/2210.05824. Original paper copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, algorithms, statements, and proofs formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Deterministic and Noisy Comparison Oracles

Formalization of the deterministic and noisy comparison oracle models and benchmarking utilities
from Sections 1 and 3 of Isha Slavin and Daniel McKenzie, *Adapting Zeroth Order Algorithms for
Comparison-Based Optimization* (`arXiv:2210.05824`, `main.tex`).

## Main declarations

- **Deterministic comparison oracle**:
  - `Papers.arxiv_2210_05824.comparisonOracle`: three-valued comparison oracle matching
    Algorithm 3.1 (`1` if `f x < f y`, `-1` if `f y < f x`, `0` if `f x = f y`), with
    `comparisonOracle_def`, `comparisonOracle_eq_one_iff`, `comparisonOracle_eq_neg_one_iff`,
    `comparisonOracle_eq_zero_iff`, `comparisonOracle_eq_real_sign`, `comparisonOracle_self`,
    `comparisonOracle_skew`, `comparisonOracle_mem_range`, `comparisonOracle_comp_strictMono`,
    `comparisonOracle_comp_strictMonoOn`, `comparisonOracle_euclidean_norm_sq`, and a concrete
    witness on `EuclideanSpace ℝ (Fin 2)`.
  - `Papers.arxiv_2210_05824.IsStrictComparisonOracle` and
    `Papers.arxiv_2210_05824.strictComparisonOracle`: predicate and canonical witness for
    `{-1, 1}`-valued comparison oracles with arbitrary tie-breaking.
- **Noisy comparison oracle**:
  - `Papers.arxiv_2210_05824.unitUniform`: Lebesgue measure restricted to `[0, 1)`, equipped
    with `IsProbabilityMeasure`.
  - `Papers.arxiv_2210_05824.noisyOracleSample`: Algorithm 3.2 sampling rule, with
    `noisyOracleSample_measurable`, `unitUniform_noisyOracleSample_eq_true`,
    `unitUniform_real_noisyOracleSample_eq_true`, `unitUniform_noisyOracleSample_eq_neg`,
    `unitUniform_noisyOracleSample_eq_zero_of_eq`, `unitUniform_noisyOracleSample_one_ae`, and
    pushforward law `unitUniform_map_noisyOracleSample`.
  - `Papers.arxiv_2210_05824.IsNoisyComparisonOracle` and
    `Papers.arxiv_2210_05824.isNoisyComparisonOracle_noisyOracleSample`: general predicate for
    noisy comparison oracles and verification that Algorithm 3.2 satisfies it for all `p ∈ [0, 1]`,
    plus a concrete witness on `EuclideanSpace ℝ (Fin 2)` at `p = 7 / 10`.
- **Source discrepancy witnesses**:
  - `Papers.arxiv_2210_05824.real_sign_diag_notMem_neg_one_one` and
    `Papers.arxiv_2210_05824.comparisonOracle_diag_notMem_neg_one_one`: codomain discrepancy
    witnesses on diagonal/tied pairs.
  - `Papers.arxiv_2210_05824.noisyOracleSample_tie_prob_zero_ne`,
    `Papers.arxiv_2210_05824.noisyOracleSample_euclidean_tie_witness`, and
    `Papers.arxiv_2210_05824.strict_noisy_oracle_tie_prob_zero`: tie discrepancy witnesses for
    the noisy comparison oracle.

## Source correspondence

- `main.tex` (`arXiv:2210.05824`):
  - Section 1, Definition 1.1 (`Comparison Oracle`, lines 96–101):
    `Papers.arxiv_2210_05824.comparisonOracle`,
    `Papers.arxiv_2210_05824.comparisonOracle_eq_real_sign`,
    `Papers.arxiv_2210_05824.IsStrictComparisonOracle`,
    `Papers.arxiv_2210_05824.real_sign_diag_notMem_neg_one_one`.
  - Section 1, Definition 1.2 (`\label{def:Noisy_Oracle}`, lines 105–111):
    `Papers.arxiv_2210_05824.IsNoisyComparisonOracle`,
    `Papers.arxiv_2210_05824.strict_noisy_oracle_tie_prob_zero`.
  - Section 3, Algorithm 3.1
    (`\label{alg:comparison oracle utility}`, lines 396–410):
    `Papers.arxiv_2210_05824.comparisonOracle` and its API.
  - Section 3, Algorithm 3.2 (`\label{alg:noisy oracle}`,
    lines 412–438): `Papers.arxiv_2210_05824.unitUniform`,
    `Papers.arxiv_2210_05824.noisyOracleSample`,
    `Papers.arxiv_2210_05824.isNoisyComparisonOracle_noisyOracleSample`,
    `Papers.arxiv_2210_05824.noisyOracleSample_tie_prob_zero_ne`.

## Formalization Notes

- **Codomain discrepancy on ties (Section 1, Definition 1.1 vs. Section 3, Algorithm 3.1)**:
  Definition 1.1 declares $\mathcal{C}_f \colon \mathbb{R}^d \times \mathbb{R}^d \to \{-1, +1\}$
  with $\mathcal{C}_f(x, y) = \mathrm{sign}(f(y) - f(x))$. Whenever $f(x) = f(y)$ (in particular
  when $x = y$), $\mathrm{sign}(f(y) - f(x)) = 0 \notin \{-1, +1\}$
  (`real_sign_diag_notMem_neg_one_one`), matching Algorithm 3.1's explicit `0` branch. The repaired
  formalization models Algorithm 3.1 directly into `{-1, 0, 1}` (`comparisonOracle`) and separately
  captures arbitrary tie-breaking into `{-1, 1}` via `IsStrictComparisonOracle`.
- **Tie probability discrepancy (Section 1, Definition 1.2 vs. Section 3, Algorithm 3.2)**:
  Definition 1.2 declares $\mathcal{C}_f \colon \mathbb{R}^d \times \mathbb{R}^d \to \{-1, +1\}$
  with $\mathbb{P}[\mathcal{C}_f(x, y) = \mathrm{sign}(f(y) - f(x))] = p$ for $p \in [0.5, 1]$.
  On any tied pair $f(x) = f(y)$, Algorithm 3.2 returns $0 \notin \{-1, +1\}$ deterministically, so
  $\mathbb{P}[\text{Alg. 3.2}(x, y) = \mathrm{sign}(f(y) - f(x))] = 1 \neq p$ whenever $p < 1$
  (`noisyOracleSample_tie_prob_zero_ne`); conversely, any $\{-1, +1\}$-valued oracle matches
  $\mathrm{sign}(0) = 0$ with probability $0 \neq p$ (`strict_noisy_oracle_tie_prob_zero`). The
  repaired predicate `IsNoisyComparisonOracle` requires codomain `{-1, 0, 1}` and restricts the
  probability-$p$ condition to pairs with `f x ≠ f y`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2210_05824

/-! ### 1. Deterministic Comparison Oracle -/

/-- Deterministic comparison oracle for an objective `f : E → ℝ`: returns `1` if `f x < f y`,
`-1` if `f y < f x`, and `0` if `f x = f y`. -/
def comparisonOracle {E : Type*} (f : E → ℝ) (x y : E) : ℤ :=
  if f x < f y then 1 else if f y < f x then -1 else 0

/-- Definitional unfolding of `comparisonOracle`. -/
theorem comparisonOracle_def {E : Type*} (f : E → ℝ) (x y : E) :
    comparisonOracle f x y = if f x < f y then 1 else if f y < f x then -1 else 0 := by
  unfold comparisonOracle
  rfl

/-- `comparisonOracle f x y = 1` if and only if `f x < f y`. -/
@[simp, grind =]
theorem comparisonOracle_eq_one_iff {E : Type*} (f : E → ℝ) (x y : E) :
    comparisonOracle f x y = 1 ↔ f x < f y := by
  rw [comparisonOracle_def]
  rcases lt_trichotomy (f x) (f y) with h | h | h
  · simp [h]
  · simp [h]
  · simp [h, h.not_gt]

/-- `comparisonOracle f x y = -1` if and only if `f y < f x`. -/
@[simp, grind =]
theorem comparisonOracle_eq_neg_one_iff {E : Type*} (f : E → ℝ) (x y : E) :
    comparisonOracle f x y = -1 ↔ f y < f x := by
  rw [comparisonOracle_def]
  rcases lt_trichotomy (f x) (f y) with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

/-- `comparisonOracle f x y = 0` if and only if `f x = f y`. -/
@[simp, grind =]
theorem comparisonOracle_eq_zero_iff {E : Type*} (f : E → ℝ) (x y : E) :
    comparisonOracle f x y = 0 ↔ f x = f y := by
  rw [comparisonOracle_def]
  rcases lt_trichotomy (f x) (f y) with h | h | h
  · simp [h, h.ne]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

/-- Diagonal evaluation of the deterministic comparison oracle vanishes. -/
@[simp, grind =]
theorem comparisonOracle_self {E : Type*} (f : E → ℝ) (x : E) :
    comparisonOracle f x x = 0 :=
  (comparisonOracle_eq_zero_iff f x x).2 rfl

/-- When `f x < f y`, `comparisonOracle f x y = 1`. -/
theorem comparisonOracle_of_lt {E : Type*} (f : E → ℝ) {x y : E} (h : f x < f y) :
    comparisonOracle f x y = 1 :=
  (comparisonOracle_eq_one_iff f x y).2 h

/-- When `f y < f x`, `comparisonOracle f x y = -1`. -/
theorem comparisonOracle_of_gt {E : Type*} (f : E → ℝ) {x y : E} (h : f y < f x) :
    comparisonOracle f x y = -1 :=
  (comparisonOracle_eq_neg_one_iff f x y).2 h

/-- When `f x = f y`, `comparisonOracle f x y = 0`. -/
theorem comparisonOracle_of_eq {E : Type*} (f : E → ℝ) {x y : E} (h : f x = f y) :
    comparisonOracle f x y = 0 :=
  (comparisonOracle_eq_zero_iff f x y).2 h

/-- Casting `comparisonOracle f x y` to `ℝ` equals `Real.sign (f y - f x)`. -/
theorem comparisonOracle_eq_real_sign {E : Type*} (f : E → ℝ) (x y : E) :
    (comparisonOracle f x y : ℝ) = Real.sign (f y - f x) := by
  rcases lt_trichotomy (f x) (f y) with h | h | h
  · rw [comparisonOracle_of_lt f h, Int.cast_one, Real.sign_of_pos (sub_pos.2 h)]
  · rw [comparisonOracle_of_eq f h, Int.cast_zero, h, sub_self, Real.sign_zero]
  · rw [comparisonOracle_of_gt f h, Int.cast_neg, Int.cast_one, Real.sign_of_neg (sub_neg.2 h)]

/-- Swapping the two arguments negates the deterministic comparison oracle. -/
theorem comparisonOracle_skew {E : Type*} (f : E → ℝ) (x y : E) :
    comparisonOracle f y x = -comparisonOracle f x y := by
  rcases lt_trichotomy (f x) (f y) with h | h | h
  · rw [comparisonOracle_of_gt f h, comparisonOracle_of_lt f h]
  · rw [comparisonOracle_of_eq f h.symm, comparisonOracle_of_eq f h, neg_zero]
  · rw [comparisonOracle_of_lt f h, comparisonOracle_of_gt f h, neg_neg]

/-- Every value of `comparisonOracle f x y` lies in `{-1, 0, 1}`. -/
theorem comparisonOracle_mem_range {E : Type*} (f : E → ℝ) (x y : E) :
    comparisonOracle f x y ∈ ({-1, 0, 1} : Set ℤ) := by
  rcases lt_trichotomy (f x) (f y) with h | h | h
  · simp [comparisonOracle_of_lt f h]
  · simp [comparisonOracle_of_eq f h]
  · simp [comparisonOracle_of_gt f h]

/-- `comparisonOracle f x y` is nonzero if and only if `f x ≠ f y`. -/
theorem comparisonOracle_ne_zero_iff {E : Type*} (f : E → ℝ) (x y : E) :
    comparisonOracle f x y ≠ 0 ↔ f x ≠ f y :=
  not_congr (comparisonOracle_eq_zero_iff f x y)

/-- When `f x ≠ f y`, negating `comparisonOracle f x y` yields a strictly distinct integer. -/
theorem neg_comparisonOracle_ne_self {E : Type*} (f : E → ℝ) {x y : E} (hxy : f x ≠ f y) :
    -comparisonOracle f x y ≠ comparisonOracle f x y := by
  rcases hxy.lt_or_gt with h | h
  · rw [comparisonOracle_of_lt f h]; decide
  · rw [comparisonOracle_of_gt f h]; decide

/-- Composing `f : E → ℝ` with a strictly monotone map `φ : ℝ → ℝ` on a set containing the range
of `f` preserves the deterministic comparison oracle. -/
theorem comparisonOracle_comp_strictMonoOn {E : Type*} (f : E → ℝ) {φ : ℝ → ℝ} {s : Set ℝ}
    (hφ : StrictMonoOn φ s) (hfs : ∀ z, f z ∈ s) :
    comparisonOracle (φ ∘ f) = comparisonOracle f := by
  funext x y
  simp only [comparisonOracle_def, Function.comp_apply,
    hφ.lt_iff_lt (hfs x) (hfs y), hφ.lt_iff_lt (hfs y) (hfs x)]

/-- Composing `f : E → ℝ` with a globally strictly monotone map `φ : ℝ → ℝ` preserves the
deterministic comparison oracle. -/
theorem comparisonOracle_comp_strictMono {E : Type*} (f : E → ℝ) {φ : ℝ → ℝ}
    (hφ : StrictMono φ) :
    comparisonOracle (φ ∘ f) = comparisonOracle f :=
  comparisonOracle_comp_strictMonoOn f (hφ.strictMonoOn Set.univ) fun _ ↦ Set.mem_univ _

/-- Euclidean specialization: on `EuclideanSpace ℝ (Fin d)`, comparing the squared Euclidean norm
`z ↦ ‖z‖ ^ 2` agrees identically with comparing the Euclidean norm `z ↦ ‖z‖`. -/
theorem comparisonOracle_euclidean_norm_sq (d : ℕ) :
    comparisonOracle (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) =
      comparisonOracle (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖) := by
  have hmono : StrictMonoOn (fun t : ℝ ↦ t ^ 2) (Set.Ici 0) :=
    fun a ha b _ hab ↦ by nlinarith [Set.mem_Ici.1 ha]
  exact comparisonOracle_comp_strictMonoOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖)
    hmono fun z ↦ Set.mem_Ici.2 (norm_nonneg z)

/-- Concrete non-trivial witness on `EuclideanSpace ℝ (Fin 2)` with the squared-norm objective
`f z = ‖z‖ ^ 2`: distinct points `(1, 0)` and `(0, 1)` yield a tie `0`, while comparing `(1, 0)`
against `(1, 1)` yields `1` and `(1, 1)` against `(1, 0)` yields `-1`. -/
theorem comparisonOracle_euclidean_fin2_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    x₀ ≠ x₁ ∧
      comparisonOracle f x₀ x₂ = 1 ∧
      comparisonOracle f x₂ x₀ = -1 ∧
      comparisonOracle f x₀ x₁ = 0 := by
  intro f x₀ x₁ x₂
  have h01 : x₀ ≠ x₁ := by
    intro h
    have hcoord := congrFun (congrArg WithLp.ofLp h) 0
    norm_num [x₀, x₁] at hcoord
  have hf0 : f x₀ = 1 := by
    simp [f, x₀, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hf1 : f x₁ = 1 := by
    simp [f, x₁, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hf2 : f x₂ = 2 := by
    simp [f, x₂, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  refine ⟨h01, ?_, ?_, ?_⟩
  · exact comparisonOracle_of_lt f (by linarith)
  · exact comparisonOracle_of_gt f (by linarith)
  · exact comparisonOracle_of_eq f (by linarith)

/-! ### 2. Codomain Discrepancy Witness and Strict Comparison Oracles -/

/-- Diagonal sign evaluation lies outside `{-1, 1}`: for every `f : E → ℝ` and `x : E`,
`Real.sign (f x - f x) = 0`, which does not belong to `{-1, 1}`. -/
theorem real_sign_diag_notMem_neg_one_one {E : Type*} (f : E → ℝ) (x : E) :
    Real.sign (f x - f x) ∉ ({-1, 1} : Set ℝ) := by
  simp

/-- Diagonal evaluation of `comparisonOracle` lies outside `{-1, 1}`. -/
theorem comparisonOracle_diag_notMem_neg_one_one {E : Type*} (f : E → ℝ) (x : E) :
    comparisonOracle f x x ∉ ({-1, 1} : Set ℤ) := by
  simp

/-- Predicate characterizing a strict `{-1, 1}`-valued comparison oracle for `f : E → ℝ` that
agrees with `comparisonOracle f` whenever `f x ≠ f y` and breaks ties arbitrarily into `{-1, 1}`. -/
def IsStrictComparisonOracle {E : Type*} (f : E → ℝ) (C : E → E → ℤ) : Prop :=
  (∀ x y, C x y ∈ ({-1, 1} : Set ℤ)) ∧
  (∀ x y, f x ≠ f y → C x y = comparisonOracle f x y)

/-- Definitional unfolding of `IsStrictComparisonOracle`. -/
theorem isStrictComparisonOracle_def {E : Type*} {f : E → ℝ} {C : E → E → ℤ} :
    IsStrictComparisonOracle f C ↔
      (∀ x y, C x y ∈ ({-1, 1} : Set ℤ)) ∧
      (∀ x y, f x ≠ f y → C x y = comparisonOracle f x y) :=
  Iff.rfl

/-- Characterization of `IsStrictComparisonOracle`. -/
@[simp, grind =]
theorem isStrictComparisonOracle_iff {E : Type*} {f : E → ℝ} {C : E → E → ℤ} :
    IsStrictComparisonOracle f C ↔
      (∀ x y, C x y ∈ ({-1, 1} : Set ℤ)) ∧
      (∀ x y, f x ≠ f y → C x y = comparisonOracle f x y) :=
  Iff.rfl

namespace IsStrictComparisonOracle

/-- Every output of a strict comparison oracle lies in `{-1, 1}`. -/
theorem mem_pair {E : Type*} {f : E → ℝ} {C : E → E → ℤ}
    (hC : IsStrictComparisonOracle f C) (x y : E) :
    C x y ∈ ({-1, 1} : Set ℤ) :=
  hC.1 x y

/-- On unequal objective values, a strict comparison oracle agrees with `comparisonOracle f`. -/
theorem eq_of_ne {E : Type*} {f : E → ℝ} {C : E → E → ℤ}
    (hC : IsStrictComparisonOracle f C) {x y : E} (hxy : f x ≠ f y) :
    C x y = comparisonOracle f x y :=
  hC.2 x y hxy

/-- When `f x < f y`, a strict comparison oracle returns `1`. -/
theorem eq_one_of_lt {E : Type*} {f : E → ℝ} {C : E → E → ℤ}
    (hC : IsStrictComparisonOracle f C) {x y : E} (hxy : f x < f y) :
    C x y = 1 := by
  rw [hC.eq_of_ne hxy.ne, comparisonOracle_of_lt f hxy]

/-- When `f y < f x`, a strict comparison oracle returns `-1`. -/
theorem eq_neg_one_of_lt {E : Type*} {f : E → ℝ} {C : E → E → ℤ}
    (hC : IsStrictComparisonOracle f C) {x y : E} (hxy : f y < f x) :
    C x y = -1 := by
  rw [hC.eq_of_ne hxy.ne', comparisonOracle_of_gt f hxy]

/-- Any strict `{-1, 1}`-valued comparison oracle fails skew-symmetry on every diagonal pair
`(x, x)`. -/
theorem not_skew_diag {E : Type*} {f : E → ℝ} {C : E → E → ℤ}
    (hC : IsStrictComparisonOracle f C) (x : E) :
    C x x ≠ -C x x := by
  have hmem := hC.mem_pair x x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  omega

end IsStrictComparisonOracle

/-- Canonical `{-1, 1}`-valued strict comparison oracle breaking ties in favor of `1`. -/
def strictComparisonOracle {E : Type*} (f : E → ℝ) (x y : E) : ℤ :=
  if f x ≤ f y then 1 else -1

/-- Definitional unfolding of `strictComparisonOracle`. -/
theorem strictComparisonOracle_def {E : Type*} (f : E → ℝ) (x y : E) :
    strictComparisonOracle f x y = if f x ≤ f y then 1 else -1 := by
  unfold strictComparisonOracle
  rfl

/-- `strictComparisonOracle f` is a valid strict comparison oracle for `f`. -/
theorem isStrictComparisonOracle_strictComparisonOracle {E : Type*} (f : E → ℝ) :
    IsStrictComparisonOracle f (strictComparisonOracle f) := by
  refine ⟨fun x y ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [strictComparisonOracle_def]
    split_ifs <;> simp
  · rw [strictComparisonOracle_def]
    rcases hxy.lt_or_gt with h | h
    · simp [h.le, comparisonOracle_of_lt f h]
    · simp [not_le_of_gt h, comparisonOracle_of_gt f h]

/-- Every real-valued function `f : E → ℝ` admits a strict `{-1, 1}`-valued comparison oracle. -/
theorem exists_isStrictComparisonOracle {E : Type*} (f : E → ℝ) :
    ∃ C : E → E → ℤ, IsStrictComparisonOracle f C :=
  ⟨strictComparisonOracle f, isStrictComparisonOracle_strictComparisonOracle f⟩

/-- Over any nonempty domain, `comparisonOracle f` is not a strict `{-1, 1}`-valued comparison
oracle because it returns `0` on the diagonal. -/
theorem not_isStrictComparisonOracle_comparisonOracle {E : Type*} [Nonempty E] (f : E → ℝ) :
    ¬ IsStrictComparisonOracle f (comparisonOracle f) := by
  intro hC
  obtain ⟨x⟩ := ‹Nonempty E›
  exact comparisonOracle_diag_notMem_neg_one_one f x (hC.mem_pair x x)

/-! ### 3. Noisy Comparison Oracle -/

/-- Canonical uniform probability measure on `[0, 1)`, defined as Lebesgue measure restricted to
`Set.Ico (0 : ℝ) 1`. -/
def unitUniform : Measure ℝ := MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)

/-- Definitional unfolding of `unitUniform`. -/
theorem unitUniform_def : unitUniform = MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1) := by
  unfold unitUniform
  rfl

/-- `unitUniform` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnitUniform : IsProbabilityMeasure unitUniform where
  measure_univ := by
    rw [unitUniform_def, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

/-- `unitUniform` is atomless (`NullSingletonClass`). -/
instance instNullSingletonClassUnitUniform : NullSingletonClass unitUniform where
  measure_singleton r := by
    rw [unitUniform_def, Measure.restrict_apply (measurableSet_singleton r)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton r)

/-- For `p ∈ [0, 1]`, the `unitUniform` measure of `(-∞, p)` equals `ENNReal.ofReal p`. -/
theorem unitUniform_Iio {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    unitUniform (Set.Iio p) = ENNReal.ofReal p := by
  rw [unitUniform_def, Measure.restrict_apply measurableSet_Iio]
  have hinter : Set.Iio p ∩ Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) p := by
    ext r
    simp only [mem_inter_iff, mem_Iio, mem_Ico]
    exact ⟨fun ⟨hrp, h0, _⟩ ↦ ⟨h0, hrp⟩, fun ⟨h0, hrp⟩ ↦ ⟨hrp, h0, hrp.trans_le hp.2⟩⟩
  rw [hinter, Real.volume_Ico, sub_zero]

/-- For `p ∈ [0, 1]`, the `unitUniform` measure of `[p, ∞)` equals `ENNReal.ofReal (1 - p)`. -/
theorem unitUniform_Ici {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    unitUniform (Set.Ici p) = ENNReal.ofReal (1 - p) := by
  rw [unitUniform_def, Measure.restrict_apply measurableSet_Ici]
  have hinter : Set.Ici p ∩ Set.Ico (0 : ℝ) 1 = Set.Ico p 1 := by
    ext r
    simp only [mem_inter_iff, mem_Ici, mem_Ico]
    exact ⟨fun ⟨hpr, _, hr1⟩ ↦ ⟨hpr, hr1⟩, fun ⟨hpr, hr1⟩ ↦ ⟨hpr, hp.1.trans hpr, hr1⟩⟩
  rw [hinter, Real.volume_Ico]

/-- Uniform-threshold noisy comparison rule: given objective `f : E → ℝ`, parameter `p : ℝ`, query
points `x y : E`, and threshold draw `r : ℝ`, returns `comparisonOracle f x y` if `r < p` and
`-comparisonOracle f x y` otherwise. -/
def noisyOracleSample {E : Type*} (f : E → ℝ) (p : ℝ) (x y : E) (r : ℝ) : ℤ :=
  if r < p then comparisonOracle f x y else -comparisonOracle f x y

/-- Definitional unfolding of `noisyOracleSample`. -/
theorem noisyOracleSample_def {E : Type*} (f : E → ℝ) (p : ℝ) (x y : E) (r : ℝ) :
    noisyOracleSample f p x y r =
      if r < p then comparisonOracle f x y else -comparisonOracle f x y := by
  unfold noisyOracleSample
  rfl

/-- Every output of `noisyOracleSample f p x y r` belongs to `{-1, 0, 1}`. -/
theorem noisyOracleSample_mem_range {E : Type*} (f : E → ℝ) (p : ℝ) (x y : E) (r : ℝ) :
    noisyOracleSample f p x y r ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [noisyOracleSample_def]
  have hmem := comparisonOracle_mem_range f x y
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
  split_ifs <;> omega

/-- When `f x = f y`, `noisyOracleSample f p x y r = 0` for every sample `r : ℝ`. -/
theorem noisyOracleSample_of_eq {E : Type*} (f : E → ℝ) (p : ℝ) {x y : E}
    (hxy : f x = f y) (r : ℝ) :
    noisyOracleSample f p x y r = 0 := by
  rw [noisyOracleSample_def, comparisonOracle_of_eq f hxy, neg_zero, ite_self]

/-- On distinct objective values `f x ≠ f y`, `noisyOracleSample f p x y r` equals
`comparisonOracle f x y` if and only if `r < p`. -/
theorem noisyOracleSample_eq_comparisonOracle_iff {E : Type*} (f : E → ℝ) (p : ℝ) {x y : E}
    (hxy : f x ≠ f y) (r : ℝ) :
    noisyOracleSample f p x y r = comparisonOracle f x y ↔ r < p := by
  rw [noisyOracleSample_def]
  by_cases hr : r < p
  · simp [hr]
  · simp [hr, neg_comparisonOracle_ne_self f hxy]

/-- On distinct objective values `f x ≠ f y`, `noisyOracleSample f p x y r` equals
`-comparisonOracle f x y` if and only if `p ≤ r`. -/
theorem noisyOracleSample_eq_neg_comparisonOracle_iff {E : Type*} (f : E → ℝ) (p : ℝ) {x y : E}
    (hxy : f x ≠ f y) (r : ℝ) :
    noisyOracleSample f p x y r = -comparisonOracle f x y ↔ p ≤ r := by
  rw [noisyOracleSample_def]
  by_cases hr : r < p
  · simp [hr, hr.not_ge, (neg_comparisonOracle_ne_self f hxy).symm]
  · simp [hr, le_of_not_gt hr]

/-- For every fixed `f`, `p`, `x`, and `y`, `r ↦ noisyOracleSample f p x y r` is Borel
measurable. -/
theorem noisyOracleSample_measurable {E : Type*} (f : E → ℝ) (p : ℝ) (x y : E) :
    Measurable (noisyOracleSample f p x y) := by
  have hfun : noisyOracleSample f p x y =
      fun r ↦ if r < p then comparisonOracle f x y else -comparisonOracle f x y := rfl
  rw [hfun]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const

/-- For `p ∈ [0, 1]` and `f x ≠ f y`, `noisyOracleSample f p x y` agrees with
`comparisonOracle f x y` with `unitUniform` measure `ENNReal.ofReal p`. -/
theorem unitUniform_noisyOracleSample_eq_true {E : Type*} (f : E → ℝ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {x y : E} (hxy : f x ≠ f y) :
    unitUniform {r | noisyOracleSample f p x y r = comparisonOracle f x y} = ENNReal.ofReal p := by
  have hset : {r | noisyOracleSample f p x y r = comparisonOracle f x y} = Set.Iio p := by
    ext r
    exact noisyOracleSample_eq_comparisonOracle_iff f p hxy r
  rw [hset, unitUniform_Iio hp]

/-- Real-valued probability version of `unitUniform_noisyOracleSample_eq_true`: for `p ∈ [0, 1]`
and `f x ≠ f y`,
`unitUniform.real {r | noisyOracleSample f p x y r = comparisonOracle f x y} = p`. -/
theorem unitUniform_real_noisyOracleSample_eq_true {E : Type*} (f : E → ℝ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {x y : E} (hxy : f x ≠ f y) :
    unitUniform.real {r | noisyOracleSample f p x y r = comparisonOracle f x y} = p := by
  rw [Measure.real, unitUniform_noisyOracleSample_eq_true f hp hxy, ENNReal.toReal_ofReal hp.1]

/-- For `p ∈ [0, 1]` and `f x ≠ f y`, `noisyOracleSample f p x y` returns the flipped sign
`-comparisonOracle f x y` with `unitUniform` measure `ENNReal.ofReal (1 - p)`. -/
theorem unitUniform_ennreal_noisyOracleSample_eq_neg {E : Type*} (f : E → ℝ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {x y : E} (hxy : f x ≠ f y) :
    unitUniform {r | noisyOracleSample f p x y r = -comparisonOracle f x y} =
      ENNReal.ofReal (1 - p) := by
  have hset : {r | noisyOracleSample f p x y r = -comparisonOracle f x y} = Set.Ici p := by
    ext r
    exact noisyOracleSample_eq_neg_comparisonOracle_iff f p hxy r
  rw [hset, unitUniform_Ici hp]

/-- For `p ∈ [0, 1]` and `f x ≠ f y`, `noisyOracleSample f p x y` returns the flipped sign
`-comparisonOracle f x y` with real-valued `unitUniform` probability `1 - p`. -/
theorem unitUniform_noisyOracleSample_eq_neg {E : Type*} (f : E → ℝ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {x y : E} (hxy : f x ≠ f y) :
    unitUniform.real {r | noisyOracleSample f p x y r = -comparisonOracle f x y} = 1 - p := by
  rw [Measure.real, unitUniform_ennreal_noisyOracleSample_eq_neg f hp hxy,
    ENNReal.toReal_ofReal (sub_nonneg.2 hp.2)]

/-- On tied pairs `f x = f y`, `noisyOracleSample f p x y` returns `0` with `unitUniform`
probability `1`. -/
theorem unitUniform_noisyOracleSample_eq_zero_of_eq {E : Type*} (f : E → ℝ) (p : ℝ) {x y : E}
    (hxy : f x = f y) :
    unitUniform {r | noisyOracleSample f p x y r = 0} = 1 := by
  have hset : {r | noisyOracleSample f p x y r = 0} = Set.univ :=
    Set.eq_univ_of_forall fun r ↦ noisyOracleSample_of_eq f p hxy r
  rw [hset, measure_univ]

/-- Real-valued probability version of `unitUniform_noisyOracleSample_eq_zero_of_eq`. -/
theorem unitUniform_real_noisyOracleSample_eq_zero_of_eq {E : Type*} (f : E → ℝ) (p : ℝ) {x y : E}
    (hxy : f x = f y) :
    unitUniform.real {r | noisyOracleSample f p x y r = 0} = 1 := by
  rw [Measure.real, unitUniform_noisyOracleSample_eq_zero_of_eq f p hxy, ENNReal.toReal_one]

/-- When `p = 1`, `noisyOracleSample f 1 x y` agrees `unitUniform`-almost everywhere with
`comparisonOracle f x y` for all `x, y : E`. -/
theorem unitUniform_noisyOracleSample_one_ae {E : Type*} (f : E → ℝ) (x y : E) :
    ∀ᵐ r ∂unitUniform, noisyOracleSample f 1 x y r = comparisonOracle f x y := by
  rw [unitUniform_def]
  filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
  simp [noisyOracleSample_def, hr.2]

/-- When `p = 0`, `noisyOracleSample f 0 x y` agrees `unitUniform`-almost everywhere with
`-comparisonOracle f x y` for all `x, y : E`. -/
theorem unitUniform_noisyOracleSample_zero_ae {E : Type*} (f : E → ℝ) (x y : E) :
    ∀ᵐ r ∂unitUniform, noisyOracleSample f 0 x y r = -comparisonOracle f x y := by
  rw [unitUniform_def]
  filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
  simp [noisyOracleSample_def, hr.1.not_gt]

/-- Exact pushforward distribution of `noisyOracleSample f p x y` under `unitUniform` for
`p ∈ [0, 1]` and any query pair `x, y : E`: the weighted sum of Dirac masses at
`±comparisonOracle f x y` with weights `p` and `1 - p`. -/
theorem unitUniform_map_noisyOracleSample {E : Type*} (f : E → ℝ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (x y : E) :
    unitUniform.map (noisyOracleSample f p x y) =
      ENNReal.ofReal p • Measure.dirac (comparisonOracle f x y) +
        ENNReal.ofReal (1 - p) • Measure.dirac (-comparisonOracle f x y) := by
  classical
  ext s hs
  rw [Measure.map_apply (noisyOracleSample_measurable f p x y) hs]
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  by_cases h1 : comparisonOracle f x y ∈ s <;> by_cases h2 : -comparisonOracle f x y ∈ s
  · have hpre : noisyOracleSample f p x y ⁻¹' s = Set.univ := by
      ext r
      simp only [Set.mem_preimage, Set.mem_univ, iff_true, noisyOracleSample_def]
      split_ifs <;> assumption
    rw [hpre, measure_univ]
    simp [h1, h2, ← ENNReal.ofReal_add hp.1 (sub_nonneg.2 hp.2)]
  · have hpre : noisyOracleSample f p x y ⁻¹' s = Set.Iio p := by
      ext r
      rw [Set.mem_preimage, Set.mem_Iio, noisyOracleSample_def]
      by_cases hr : r < p
      · simp [hr, h1]
      · simp [hr, h2]
    rw [hpre, unitUniform_Iio hp]
    simp [h1, h2]
  · have hpre : noisyOracleSample f p x y ⁻¹' s = Set.Ici p := by
      ext r
      rw [Set.mem_preimage, Set.mem_Ici, noisyOracleSample_def]
      by_cases hr : r < p
      · simp [hr, h1, hr.not_ge]
      · simp [hr, h2, le_of_not_gt hr]
    rw [hpre, unitUniform_Ici hp]
    simp [h1, h2]
  · have hpre : noisyOracleSample f p x y ⁻¹' s = ∅ := by
      ext r
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, noisyOracleSample_def]
      split_ifs <;> assumption
    rw [hpre, measure_empty]
    simp [h1, h2]

/-- Predicate for a `p`-noisy comparison oracle `C : Ω → E → E → ℤ` of `f : E → ℝ` over a
measure space `(Ω, μ)`: each query `(x, y)` is measurable, takes values in `{-1, 0, 1}`, and
agrees with `comparisonOracle f x y` with probability `p` whenever `f x ≠ f y`. -/
def IsNoisyComparisonOracle {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : E → ℝ) (p : ℝ) (C : Ω → E → E → ℤ) : Prop :=
  (∀ x y, Measurable (fun ω ↦ C ω x y)) ∧
  (∀ ω x y, C ω x y ∈ ({-1, 0, 1} : Set ℤ)) ∧
  (∀ x y, f x ≠ f y → μ.real {ω | C ω x y = comparisonOracle f x y} = p)

/-- Definitional unfolding of `IsNoisyComparisonOracle`. -/
theorem isNoisyComparisonOracle_def {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : E → ℝ} {p : ℝ} {C : Ω → E → E → ℤ} :
    IsNoisyComparisonOracle μ f p C ↔
      (∀ x y, Measurable (fun ω ↦ C ω x y)) ∧
      (∀ ω x y, C ω x y ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∀ x y, f x ≠ f y → μ.real {ω | C ω x y = comparisonOracle f x y} = p) :=
  Iff.rfl

/-- Characterization of `IsNoisyComparisonOracle`. -/
@[simp, grind =]
theorem isNoisyComparisonOracle_iff {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : E → ℝ} {p : ℝ} {C : Ω → E → E → ℤ} :
    IsNoisyComparisonOracle μ f p C ↔
      (∀ x y, Measurable (fun ω ↦ C ω x y)) ∧
      (∀ ω x y, C ω x y ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∀ x y, f x ≠ f y → μ.real {ω | C ω x y = comparisonOracle f x y} = p) :=
  Iff.rfl

namespace IsNoisyComparisonOracle

/-- Every query `ω ↦ C ω x y` of a noisy comparison oracle is measurable. -/
theorem measurable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : E → ℝ} {p : ℝ}
    {C : Ω → E → E → ℤ} (hC : IsNoisyComparisonOracle μ f p C) (x y : E) :
    Measurable (fun ω ↦ C ω x y) :=
  hC.1 x y

/-- Every sample value `C ω x y` of a noisy comparison oracle lies in `{-1, 0, 1}`. -/
theorem mem_range {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : E → ℝ} {p : ℝ}
    {C : Ω → E → E → ℤ} (hC : IsNoisyComparisonOracle μ f p C) (ω : Ω) (x y : E) :
    C ω x y ∈ ({-1, 0, 1} : Set ℤ) :=
  hC.2.1 ω x y

/-- On unequal objective values `f x ≠ f y`, a `p`-noisy comparison oracle matches
`comparisonOracle f x y` with probability `p`. -/
theorem prob_eq {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : E → ℝ} {p : ℝ}
    {C : Ω → E → E → ℤ} (hC : IsNoisyComparisonOracle μ f p C) {x y : E} (hxy : f x ≠ f y) :
    μ.real {ω | C ω x y = comparisonOracle f x y} = p :=
  hC.2.2 x y hxy

end IsNoisyComparisonOracle

/-- For any objective `f : E → ℝ` and any `p ∈ [0, 1]`, `noisyOracleSample` under `unitUniform`
is a `p`-noisy comparison oracle in the sense of `IsNoisyComparisonOracle`. -/
theorem isNoisyComparisonOracle_noisyOracleSample {E : Type*} (f : E → ℝ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsNoisyComparisonOracle unitUniform f p (fun r x y ↦ noisyOracleSample f p x y r) :=
  ⟨fun x y ↦ noisyOracleSample_measurable f p x y,
    fun r x y ↦ noisyOracleSample_mem_range f p x y r,
    fun _ _ hxy ↦ unitUniform_real_noisyOracleSample_eq_true f hp hxy⟩

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with `p = 7 / 10`:
`noisyOracleSample` defines a `(7 / 10)`-noisy comparison oracle for `f z = ‖z‖ ^ 2`, and
evaluates exact outcome probabilities on `(1, 0)` vs `(1, 1)`. -/
theorem noisyOracleSample_euclidean_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    (7 / 10 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
      IsNoisyComparisonOracle unitUniform f (7 / 10)
        (fun r x y ↦ noisyOracleSample f (7 / 10) x y r) ∧
      unitUniform.real {r | noisyOracleSample f (7 / 10) x₀ x₂ r = 1} = 7 / 10 ∧
      unitUniform.real {r | noisyOracleSample f (7 / 10) x₀ x₂ r = -1} = 3 / 10 := by
  intro f x₀ x₂
  have hp : (7 / 10 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hf0 : f x₀ = 1 := by
    simp [f, x₀, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hf2 : f x₂ = 2 := by
    simp [f, x₂, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hlt : f x₀ < f x₂ := by linarith
  have h1 : comparisonOracle f x₀ x₂ = 1 := comparisonOracle_of_lt f hlt
  have hneg1 : -comparisonOracle f x₀ x₂ = -1 := by rw [h1]
  refine ⟨⟨by norm_num, by norm_num⟩, isNoisyComparisonOracle_noisyOracleSample f hp, ?_, ?_⟩
  · simpa [h1] using unitUniform_real_noisyOracleSample_eq_true f hp hlt.ne
  · have h3 := unitUniform_noisyOracleSample_eq_neg f hp hlt.ne
    rw [hneg1] at h3
    linarith

/-! ### 4. Tie Probability Discrepancy Witnesses for Noisy Oracles -/

/-- Tie discrepancy witness for the three-valued noisy oracle: whenever `f x = f y` and `p < 1`,
`noisyOracleSample f p x y r` returns `0 ∉ {-1, 1}` for every draw `r : ℝ`, and matches
`comparisonOracle f x y` with `unitUniform` probability `1 ≠ p`. -/
theorem noisyOracleSample_tie_prob_zero_ne {E : Type*} (f : E → ℝ) {p : ℝ} (hp : p < 1)
    {x y : E} (hxy : f x = f y) :
    (0 : ℤ) ∉ ({-1, 1} : Set ℤ) ∧
    (∀ r : ℝ, noisyOracleSample f p x y r = 0) ∧
    unitUniform.real {r | noisyOracleSample f p x y r = comparisonOracle f x y} = 1 ∧
    unitUniform.real {r | noisyOracleSample f p x y r = comparisonOracle f x y} ≠ p := by
  have hzero : ∀ r : ℝ, noisyOracleSample f p x y r = 0 :=
    fun r ↦ noisyOracleSample_of_eq f p hxy r
  have hc : comparisonOracle f x y = 0 := comparisonOracle_of_eq f hxy
  have hprob : unitUniform.real {r | noisyOracleSample f p x y r = comparisonOracle f x y} = 1 := by
    simpa [hc] using unitUniform_real_noisyOracleSample_eq_zero_of_eq f p hxy
  refine ⟨by decide, hzero, hprob, ?_⟩
  rw [hprob]
  exact hp.ne'

/-- Concrete tie discrepancy witness on `EuclideanSpace ℝ (Fin 2)` with `p = 7 / 10 ∈ [0.5, 1]`,
`f z = ‖z‖ ^ 2`, and distinct tied points `x₀ = (1, 0) ≠ x₁ = (0, 1)`. -/
theorem noisyOracleSample_euclidean_tie_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    x₀ ≠ x₁ ∧
      (7 / 10 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
      (0 : ℤ) ∉ ({-1, 1} : Set ℤ) ∧
      (∀ r : ℝ, noisyOracleSample f (7 / 10) x₀ x₁ r = 0) ∧
      unitUniform.real {r | noisyOracleSample f (7 / 10) x₀ x₁ r = comparisonOracle f x₀ x₁} = 1 ∧
      unitUniform.real {r | noisyOracleSample f (7 / 10) x₀ x₁ r = comparisonOracle f x₀ x₁} ≠
        (7 / 10 : ℝ) := by
  intro f x₀ x₁
  have h01 : x₀ ≠ x₁ := by
    intro h
    have hcoord := congrFun (congrArg WithLp.ofLp h) 0
    norm_num [x₀, x₁] at hcoord
  have hf0 : f x₀ = 1 := by
    simp [f, x₀, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hf1 : f x₁ = 1 := by
    simp [f, x₁, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have htie := noisyOracleSample_tie_prob_zero_ne f (p := 7 / 10) (by norm_num) (hf0.trans hf1.symm)
  exact ⟨h01, ⟨by norm_num, by norm_num⟩, htie⟩

/-- Converse tie discrepancy for strict noisy oracles: any `{-1, 1}`-valued oracle
`C : Ω → E → E → ℤ` over a measure space `(Ω, μ)` matches `Real.sign (f y - f x)` with
probability `0 ≠ p` whenever `f x = f y` and `p ∈ [0.5, 1]`. -/
theorem strict_noisy_oracle_tie_prob_zero {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : E → ℝ) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) (C : Ω → E → E → ℤ)
    (hC : ∀ ω x y, C ω x y ∈ ({-1, 1} : Set ℤ)) {x y : E} (hxy : f x = f y) :
    μ.real {ω | (C ω x y : ℝ) = Real.sign (f y - f x)} = 0 ∧
      μ.real {ω | (C ω x y : ℝ) = Real.sign (f y - f x)} ≠ p := by
  have hemp : {ω | (C ω x y : ℝ) = Real.sign (f y - f x)} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
    rw [Set.mem_ofPred_eq, hxy, sub_self, Real.sign_zero] at hω
    have hmem := hC ω x y
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h <;> norm_num [h] at hω
  have h0 : μ.real {ω | (C ω x y : ℝ) = Real.sign (f y - f x)} = 0 := by
    simp [hemp, Measure.real]
  refine ⟨h0, ?_⟩
  rw [h0]
  linarith [hp.1]

end Papers.arxiv_2210_05824
