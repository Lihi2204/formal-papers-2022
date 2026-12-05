module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Phaseless
   sampling on square-root lattices", arXiv:2209.11127, https://arxiv.org/abs/2209.11127, DOI:
   https://doi.org/10.1007/s10208-024-09640-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FockSpace.ExponentialType
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Pi.Basis
import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Anisotropic Quadratic-Growth Entire Function Spaces

This module formalizes the anisotropic entire function spaces $\mathcal{O}_a^b(\mathbb{C}^d)$ and
the isotropic quadratic-order entire function spaces $\mathcal{O}^b(\mathbb{C}^d)$ for
phaseless sampling of the short-time Fourier transform, establishing their algebraic closure
properties, exponential-type perturbation stability, monotonicity, equal-weight one-dimensional
Gaussian characterization, coordinatewise `b j₀ < a j₀` Liouville triviality,
infinite-dimensionality when `a < b`, real-restriction embeddings into $L^p(\mathbb{R}^d)$,
injectivity via the multivariate identity principle from $\mathbb{R}^d$, and norm density in
$L^2(\mathbb{R}^d)$ via dilated tensor-product Hermite functions.

## Main declarations

- **Quadratic-growth entire function predicates and shift stability**:
  - `Papers.«arxiv-2209.11127».MemAnisotropicEntire`,
    `Papers.«arxiv-2209.11127».memAnisotropicEntire_def`,
    `Papers.«arxiv-2209.11127».memAnisotropicEntire_iff`,
    `Papers.«arxiv-2209.11127».memAnisotropicEntire_iff_forall_complex`.
  - `Papers.«arxiv-2209.11127».MemQuadraticEntire`,
    `Papers.«arxiv-2209.11127».memQuadraticEntire_def`,
    `Papers.«arxiv-2209.11127».memQuadraticEntire_iff`,
    `Papers.«arxiv-2209.11127».memQuadraticEntire_iff_memAnisotropicEntire`,
    `Papers.«arxiv-2209.11127».MemAnisotropicEntire.memQuadraticEntire`,
    `Papers.«arxiv-2209.11127».MemAnisotropicEntire.memQuadraticEntire_of_pos`.
  - `Papers.«arxiv-2209.11127».MemAnisotropicEntire.comp_add_real`,
    `Papers.«arxiv-2209.11127».MemQuadraticEntire.comp_add`,
    `Papers.«arxiv-2209.11127».MemQuadraticEntire.comp_add_const`.
- **Exponential-type subalgebra and perturbation**:
  - `Papers.«arxiv-2209.11127».exponentialTypeSubalgebra`,
    `Papers.«arxiv-2209.11127».isExponentialType_eval_mvPolynomial`,
    `Papers.«arxiv-2209.11127».isExponentialType_aeval_polynomial`.
  - `Papers.«arxiv-2209.11127».MemAnisotropicEntire.mul_of_isExponentialType`,
    `Papers.«arxiv-2209.11127».MemAnisotropicEntire.mul_of_isExponentialType_right`,
    `Papers.«arxiv-2209.11127».MemQuadraticEntire.mul_of_isExponentialType`.
- **Submodules, monotonicity, Liouville triviality, and anisotropic Gaussians**:
  - `Papers.«arxiv-2209.11127».anisotropicEntireSubmodule`,
    `Papers.«arxiv-2209.11127».quadraticEntireSubmodule`,
    `Papers.«arxiv-2209.11127».anisotropicEntireSubmodule_le_quadraticEntireSubmodule`,
    `Papers.«arxiv-2209.11127».not_finite_anisotropicEntireSubmodule`.
  - `Papers.«arxiv-2209.11127».MemAnisotropicEntire.mono`,
    `Papers.«arxiv-2209.11127».anisotropicEntireSubmodule_mono`,
    `Papers.«arxiv-2209.11127».eq_zero_of_memAnisotropicEntire_of_lt_zero`,
    `Papers.«arxiv-2209.11127».anisotropicEntireSubmodule_eq_bot_of_lt_zero`,
    `Papers.«arxiv-2209.11127».eq_zero_of_memAnisotropicEntire_of_lt`,
    `Papers.«arxiv-2209.11127».anisotropicEntireSubmodule_eq_bot_of_lt`,
    `Papers.«arxiv-2209.11127».eq_zero_of_memQuadraticEntire_of_lt_zero`,
    `Papers.«arxiv-2209.11127».quadraticEntireSubmodule_eq_bot_of_lt_zero`.
  - `Papers.«arxiv-2209.11127».anisotropicGaussian`,
    `Papers.«arxiv-2209.11127».anisotropicGaussian_eq_prod`,
    `Papers.«arxiv-2209.11127».memAnisotropicEntire_anisotropicGaussian`,
    `Papers.«arxiv-2209.11127».anisotropicGaussian_mem_anisotropicEntireSubmodule`,
    `Papers.«arxiv-2209.11127».memAnisotropicEntire_self_iff`,
    `Papers.«arxiv-2209.11127».anisotropicEntireSubmodule_self_eq_span`.
- **Real restriction, $L^p(\mathbb{R}^d)$ membership, injectivity, and $L^2(\mathbb{R}^d)$
  density**:
  - `Papers.«arxiv-2209.11127».realRestriction`,
    `Papers.«arxiv-2209.11127».eq_zero_of_differentiable_of_realRestriction_eq_zero`,
    `Papers.«arxiv-2209.11127».eq_zero_of_differentiable_of_realRestriction_ae_eq_zero`.
  - `Papers.«arxiv-2209.11127».MemAnisotropicEntire.memLp_realRestriction`,
    `Papers.«arxiv-2209.11127».MemAnisotropicEntire.integrable_realRestriction`.
  - `Papers.«arxiv-2209.11127».anisotropicEntireToLp`,
    `Papers.«arxiv-2209.11127».injective_anisotropicEntireToLp`,
    `Papers.«arxiv-2209.11127».dense_range_anisotropicEntireToLp`,
    `Papers.«arxiv-2209.11127».topologicalClosure_range_anisotropicEntireToLp`.
- **Non-vacuity, strict inclusion, and sharpness witnesses**:
  - `Papers.«arxiv-2209.11127».nontrivial_anisotropicEntireSubmodule`,
    `Papers.«arxiv-2209.11127».nontrivial_quadraticEntireSubmodule`,
    `Papers.«arxiv-2209.11127».not_memAnisotropicEntire_const_one`,
    `Papers.«arxiv-2209.11127».anisotropicEntireSubmodule_lt_quadraticEntireSubmodule`,
    `Papers.«arxiv-2209.11127».not_memQuadraticEntire_exp_cube`,
    `Papers.«arxiv-2209.11127».anisotropicEntireSubmodule_ne_bot_of_neg_neg`.

## Source correspondence

In `main.tex` (Section 1.2, `\label{sec:main_results}`, lines
202–207, and Section 2.1, `\label{sec:function_space_properties}`, lines 300–388):

- Function space definitions $\mathcal{O}_a^b(\mathbb{C}^d)$ and $\mathcal{O}^b(\mathbb{C}^d)$
  (lines 202–206, 302–310): `MemAnisotropicEntire`, `MemQuadraticEntire`,
  `memQuadraticEntire_iff_memAnisotropicEntire`, `MemAnisotropicEntire.memQuadraticEntire`,
  `MemAnisotropicEntire.memQuadraticEntire_of_pos`, `anisotropicEntireSubmodule`,
  `quadraticEntireSubmodule`, `anisotropicEntireSubmodule_le_quadraticEntireSubmodule`.
- `\label{lemma:expType}` (lines 329–342):
  `MemAnisotropicEntire.mul_of_isExponentialType`,
  `MemAnisotropicEntire.mul_of_isExponentialType_right`,
  `MemQuadraticEntire.mul_of_isExponentialType`,
  `isExponentialType_eval_mvPolynomial`, `isExponentialType_aeval_polynomial`.
- `\label{prop:O_properies}` (1) (lines 349, 360):
  `anisotropicEntireSubmodule`, `quadraticEntireSubmodule`, `realRestriction`,
  `MemAnisotropicEntire.memLp_realRestriction`,
  `MemAnisotropicEntire.integrable_realRestriction`, `anisotropicEntireToLp`,
  `injective_anisotropicEntireToLp`.
- `\label{prop:O_properies}` (2) (lines 350–353, 360–361):
  `MemAnisotropicEntire.mono`, `anisotropicEntireSubmodule_mono`.
- `\label{prop:O_properies}` (3) (lines 354, 362–370):
  `not_finite_anisotropicEntireSubmodule`, `dense_range_anisotropicEntireToLp`,
  `topologicalClosure_range_anisotropicEntireToLp`.
- `\label{prop:O_properies}` (4) (lines 355, 371–378):
  `anisotropicGaussian`, `anisotropicGaussian_eq_prod`,
  `memAnisotropicEntire_anisotropicGaussian`,
  `anisotropicGaussian_mem_anisotropicEntireSubmodule`,
  `memAnisotropicEntire_self_iff`, `anisotropicEntireSubmodule_self_eq_span`,
  `nontrivial_anisotropicEntireSubmodule`.
- `\label{prop:O_properies}` (5) (lines 356, 378–387):
  `eq_zero_of_memAnisotropicEntire_of_lt`, `anisotropicEntireSubmodule_eq_bot_of_lt`,
  `eq_zero_of_memAnisotropicEntire_of_lt_zero`,
  `anisotropicEntireSubmodule_eq_bot_of_lt_zero`,
  `anisotropicEntireSubmodule_ne_bot_of_neg_neg`.

-/

public section

namespace Papers.arxiv_2209_11127

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### 1. Anisotropic and Quadratic-Order Entire Function Classes -/

section Definitions

/-- Membership in the anisotropic entire function space $\mathcal{O}_a^b(\mathbb{C}^d)$:
`F : (Fin d → ℂ) → ℂ` is entire and satisfies
`‖F (x + i y)‖ ≤ C * Real.exp (∑ j, (-a j * x j ^ 2 + b j * y j ^ 2))` for some `C > 0` and all
`x, y : Fin d → ℝ`. -/
def MemAnisotropicEntire {d : ℕ} (a b : Fin d → ℝ) (F : (Fin d → ℂ) → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∃ C > 0, ∀ x y : Fin d → ℝ,
    ‖F (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I)‖ ≤
      C * Real.exp (∑ j, (-a j * x j ^ 2 + b j * y j ^ 2))

/-- Definitional unfolding of `Papers.«arxiv-2209.11127».MemAnisotropicEntire`. -/
theorem memAnisotropicEntire_def {d : ℕ} (a b : Fin d → ℝ) (F : (Fin d → ℂ) → ℂ) :
    MemAnisotropicEntire a b F ↔
      Differentiable ℂ F ∧ ∃ C > 0, ∀ x y : Fin d → ℝ,
        ‖F (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I)‖ ≤
          C * Real.exp (∑ j, (-a j * x j ^ 2 + b j * y j ^ 2)) := by
  rw [MemAnisotropicEntire]

@[simp, grind =]
theorem memAnisotropicEntire_iff {d : ℕ} {a b : Fin d → ℝ} {F : (Fin d → ℂ) → ℂ} :
    MemAnisotropicEntire a b F ↔
      Differentiable ℂ F ∧ ∃ C > 0, ∀ x y : Fin d → ℝ,
        ‖F (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I)‖ ≤
          C * Real.exp (∑ j, (-a j * x j ^ 2 + b j * y j ^ 2)) := by
  rw [MemAnisotropicEntire]

/-- Every element of `MemAnisotropicEntire a b` is entire on `ℂ^d`. -/
theorem MemAnisotropicEntire.differentiable {d : ℕ} {a b : Fin d → ℝ} {F : (Fin d → ℂ) → ℂ}
    (hF : MemAnisotropicEntire a b F) : Differentiable ℂ F :=
  hF.1

/-- Characterization of `MemAnisotropicEntire a b F` directly in terms of complex coordinates
`z : Fin d → ℂ` via `(z j).re` and `(z j).im`. -/
theorem memAnisotropicEntire_iff_forall_complex {d : ℕ} (a b : Fin d → ℝ)
    (F : (Fin d → ℂ) → ℂ) :
    MemAnisotropicEntire a b F ↔
      Differentiable ℂ F ∧ ∃ C > 0, ∀ z : Fin d → ℂ,
        ‖F z‖ ≤ C * Real.exp (∑ j, (-a j * (z j).re ^ 2 + b j * (z j).im ^ 2)) := by
  rw [memAnisotropicEntire_def]
  refine and_congr_right fun _ ↦ exists_congr fun C ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h z
    have hz : (fun j ↦ (((z j).re : ℂ) + ((z j).im : ℂ) * Complex.I)) = z := by
      ext j; exact Complex.re_add_im (z j)
    simpa only [hz] using h (fun j ↦ (z j).re) (fun j ↦ (z j).im)
  · intro h x y
    simpa using h (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I)

/-- Membership in the quadratic-growth entire function space $\mathcal{O}^b(\mathbb{C}^d)$:
`F : (Fin d → ℂ) → ℂ` is entire and satisfies
`‖F z‖ ≤ C * Real.exp (∑ j, b j * ‖z j‖ ^ 2)` for some `C > 0` and all `z : Fin d → ℂ`. -/
def MemQuadraticEntire {d : ℕ} (b : Fin d → ℝ) (F : (Fin d → ℂ) → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∃ C > 0, ∀ z : Fin d → ℂ,
    ‖F z‖ ≤ C * Real.exp (∑ j, b j * ‖z j‖ ^ 2)

/-- Definitional unfolding of `Papers.«arxiv-2209.11127».MemQuadraticEntire`. -/
theorem memQuadraticEntire_def {d : ℕ} (b : Fin d → ℝ) (F : (Fin d → ℂ) → ℂ) :
    MemQuadraticEntire b F ↔
      Differentiable ℂ F ∧ ∃ C > 0, ∀ z : Fin d → ℂ,
        ‖F z‖ ≤ C * Real.exp (∑ j, b j * ‖z j‖ ^ 2) := by
  rw [MemQuadraticEntire]

@[simp, grind =]
theorem memQuadraticEntire_iff {d : ℕ} {b : Fin d → ℝ} {F : (Fin d → ℂ) → ℂ} :
    MemQuadraticEntire b F ↔
      Differentiable ℂ F ∧ ∃ C > 0, ∀ z : Fin d → ℂ,
        ‖F z‖ ≤ C * Real.exp (∑ j, b j * ‖z j‖ ^ 2) := by
  rw [MemQuadraticEntire]

/-- Every element of `MemQuadraticEntire b` is entire on `ℂ^d`. -/
theorem MemQuadraticEntire.differentiable {d : ℕ} {b : Fin d → ℝ} {F : (Fin d → ℂ) → ℂ}
    (hF : MemQuadraticEntire b F) : Differentiable ℂ F :=
  hF.1

/-- Equivalence $\mathcal{O}^b(\mathbb{C}^d) = \mathcal{O}_{-b}^b(\mathbb{C}^d)$:
`MemQuadraticEntire b F` holds if and only if `MemAnisotropicEntire (-b) b F`. -/
theorem memQuadraticEntire_iff_memAnisotropicEntire {d : ℕ} (b : Fin d → ℝ)
    (F : (Fin d → ℂ) → ℂ) :
    MemQuadraticEntire b F ↔ MemAnisotropicEntire (-b) b F := by
  rw [memQuadraticEntire_def, memAnisotropicEntire_iff_forall_complex]
  refine and_congr_right fun _ ↦ exists_congr fun C ↦ and_congr_right fun _ ↦
    forall_congr' fun z ↦ ?_
  have hsq (j : Fin d) : -(-b) j * (z j).re ^ 2 + b j * (z j).im ^ 2 = b j * ‖z j‖ ^ 2 := by
    have hnorm : (z j).re ^ 2 + (z j).im ^ 2 = ‖z j‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [Pi.neg_apply, neg_neg, ← mul_add, hnorm]
  simp only [hsq]

/-- Inclusion $\mathcal{O}_a^b(\mathbb{C}^d) \subseteq \mathcal{O}^b(\mathbb{C}^d)$ whenever
`-b j ≤ a j` coordinatewise. -/
theorem MemAnisotropicEntire.memQuadraticEntire {d : ℕ} {a b : Fin d → ℝ}
    {F : (Fin d → ℂ) → ℂ} (hab : ∀ j, -b j ≤ a j) (hF : MemAnisotropicEntire a b F) :
    MemQuadraticEntire b F := by
  rw [memAnisotropicEntire_iff_forall_complex] at hF
  rcases hF with ⟨hd, C, hC, hb⟩
  refine ⟨hd, C, hC, fun z ↦ (hb z).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Finset.sum_le_sum fun j _ ↦ ?_)) hC.le
  have hre : -a j * (z j).re ^ 2 ≤ b j * (z j).re ^ 2 :=
    mul_le_mul_of_nonneg_right (neg_le.mp (hab j)) (sq_nonneg _)
  have hnorm : (z j).re ^ 2 + (z j).im ^ 2 = ‖z j‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  calc -a j * (z j).re ^ 2 + b j * (z j).im ^ 2
      ≤ b j * (z j).re ^ 2 + b j * (z j).im ^ 2 := by linarith [hre]
    _ = b j * ((z j).re ^ 2 + (z j).im ^ 2) := (mul_add _ _ _).symm
    _ = b j * ‖z j‖ ^ 2 := by rw [hnorm]

/-- Inclusion $\mathcal{O}_a^b(\mathbb{C}^d) \subseteq \mathcal{O}^b(\mathbb{C}^d)$ for positive
weight vectors `a, b : Fin d → ℝ`. -/
theorem MemAnisotropicEntire.memQuadraticEntire_of_pos {d : ℕ} {a b : Fin d → ℝ}
    {F : (Fin d → ℂ) → ℂ} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (hF : MemAnisotropicEntire a b F) : MemQuadraticEntire b F :=
  hF.memQuadraticEntire fun j ↦ by linarith [ha j, hb j]

/-- Real-translation invariance of $\mathcal{O}_0^b(\mathbb{C}^d)$: shifting the argument by a
real vector `r₀ : Fin d → ℝ` preserves `MemAnisotropicEntire 0 b`. -/
theorem MemAnisotropicEntire.comp_add_real {d : ℕ} {b : Fin d → ℝ} {F : (Fin d → ℂ) → ℂ}
    (hF : MemAnisotropicEntire 0 b F) (r₀ : Fin d → ℝ) :
    MemAnisotropicEntire 0 b (fun z ↦ F (fun j ↦ z j + (r₀ j : ℂ))) := by
  rw [memAnisotropicEntire_iff_forall_complex] at hF ⊢
  rcases hF with ⟨hd, C, hC, hb⟩
  have hd' : Differentiable ℂ (fun z : Fin d → ℂ ↦ F (fun j ↦ z j + (r₀ j : ℂ))) :=
    hd.comp (differentiable_pi.mpr fun j ↦ (differentiable_apply j).add (differentiable_const _))
  refine ⟨hd', C, hC, fun z ↦ ?_⟩
  simpa using hb (fun j ↦ z j + (r₀ j : ℂ))

/-- Complex-translation stability of $\mathcal{O}^b(\mathbb{C}^d)$: if `b ≥ 0` and `ε > 0`
coordinatewise, shifting `F ∈ MemQuadraticEntire b` by any `z₀ : Fin d → ℂ` yields a function in
`MemQuadraticEntire (b + ε)`. -/
theorem MemQuadraticEntire.comp_add {d : ℕ} {b ε : Fin d → ℝ} {F : (Fin d → ℂ) → ℂ}
    (hb : ∀ j, 0 ≤ b j) (hε : ∀ j, 0 < ε j) (hF : MemQuadraticEntire b F)
    (z₀ : Fin d → ℂ) :
    MemQuadraticEntire (b + ε) (fun z ↦ F (z + z₀)) := by
  rw [memQuadraticEntire_def] at hF ⊢
  rcases hF with ⟨hd, C, hC, hbound⟩
  let M : ℝ := ∑ j, (b j + b j ^ 2 / ε j) * ‖z₀ j‖ ^ 2
  refine ⟨hd.comp (differentiable_id.add (differentiable_const z₀)),
    C * Real.exp M, mul_pos hC (Real.exp_pos M), fun z ↦ ?_⟩
  have hpt (j : Fin d) :
      b j * ‖z j + z₀ j‖ ^ 2 ≤
        (b j + ε j) * ‖z j‖ ^ 2 + (b j + b j ^ 2 / ε j) * ‖z₀ j‖ ^ 2 := by
    have htri : ‖z j + z₀ j‖ ^ 2 ≤ (‖z j‖ + ‖z₀ j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    have hquad : 2 * b j * ‖z j‖ * ‖z₀ j‖ ≤ ε j * ‖z j‖ ^ 2 + (b j ^ 2 / ε j) * ‖z₀ j‖ ^ 2 := by
      have hsq : 0 ≤ (ε j * ‖z j‖ - b j * ‖z₀ j‖) ^ 2 := sq_nonneg _
      have hdiv := div_nonneg hsq (hε j).le
      have hident : (ε j * ‖z j‖ - b j * ‖z₀ j‖) ^ 2 / ε j =
          ε j * ‖z j‖ ^ 2 - 2 * b j * ‖z j‖ * ‖z₀ j‖ + (b j ^ 2 / ε j) * ‖z₀ j‖ ^ 2 := by
        field_simp [(hε j).ne']; ring
      linarith
    calc b j * ‖z j + z₀ j‖ ^ 2
        ≤ b j * (‖z j‖ + ‖z₀ j‖) ^ 2 := mul_le_mul_of_nonneg_left htri (hb j)
      _ = b j * ‖z j‖ ^ 2 + 2 * b j * ‖z j‖ * ‖z₀ j‖ + b j * ‖z₀ j‖ ^ 2 := by ring
      _ ≤ (b j + ε j) * ‖z j‖ ^ 2 + (b j + b j ^ 2 / ε j) * ‖z₀ j‖ ^ 2 := by linarith
  calc ‖F (z + z₀)‖
      ≤ C * Real.exp (∑ j, b j * ‖z j + z₀ j‖ ^ 2) := hbound (z + z₀)
    _ ≤ C * Real.exp (∑ j, ((b j + ε j) * ‖z j‖ ^ 2 + (b j + b j ^ 2 / ε j) * ‖z₀ j‖ ^ 2)) := by
        gcongr with j; exact hpt j
    _ = C * Real.exp M * Real.exp (∑ j, (b + ε) j * ‖z j‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Real.exp_add]
        simp only [Pi.add_apply, M]
        ring

/-- Scalar-perturbation form of `MemQuadraticEntire.comp_add` for `ε : ℝ` with `0 < ε`. -/
theorem MemQuadraticEntire.comp_add_const {d : ℕ} {b : Fin d → ℝ} {ε : ℝ} {F : (Fin d → ℂ) → ℂ}
    (hb : ∀ j, 0 ≤ b j) (hε : 0 < ε) (hF : MemQuadraticEntire b F) (z₀ : Fin d → ℂ) :
    MemQuadraticEntire (fun j ↦ b j + ε) (fun z ↦ F (z + z₀)) :=
  hF.comp_add hb (fun _ ↦ hε) z₀

end Definitions

/-! ### 2. Exponential-Type Closure and Perturbation -/

section ExponentialTypePerturbation

/-- Every constant function on `ℂ^d` is of exponential type. -/
theorem isExponentialType_const {d : ℕ} (w : ℂ) :
    Complex.IsExponentialType (fun _ : Fin d → ℂ ↦ w) := by
  rw [Complex.isExponentialType_def]
  refine ⟨differentiable_const w, ‖w‖ + 1, by positivity, 1, zero_lt_one, fun z ↦ ?_⟩
  have hexp : 1 ≤ Real.exp (1 * ∑ j, ‖z j‖) :=
    Real.one_le_exp (mul_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  nlinarith [norm_nonneg w]

/-- Every coordinate projection `z ↦ z j` on `ℂ^d` is of exponential type. -/
theorem isExponentialType_coord {d : ℕ} (j : Fin d) :
    Complex.IsExponentialType (fun z : Fin d → ℂ ↦ z j) := by
  rw [Complex.isExponentialType_def]
  refine ⟨differentiable_apply j, 1, zero_lt_one, 1, zero_lt_one, fun z ↦ ?_⟩
  rw [one_mul, one_mul]
  have hle : ‖z j‖ ≤ ∑ i, ‖z i‖ :=
    Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
  exact hle.trans (( by linarith : ∑ i, ‖z i‖ ≤ ∑ i, ‖z i‖ + 1).trans (Real.add_one_le_exp _))

/-- Sum closure for `Complex.IsExponentialType`. -/
theorem isExponentialType_add {d : ℕ} {U V : (Fin d → ℂ) → ℂ}
    (hU : Complex.IsExponentialType U) (hV : Complex.IsExponentialType V) :
    Complex.IsExponentialType (U + V) := by
  rw [Complex.isExponentialType_iff_exists_hasFiniteDerivTypeNorm] at hU hV ⊢
  rcases hU with ⟨r, hr, hUr⟩
  rcases hV with ⟨s, hs, hVs⟩
  refine ⟨max r s, lt_max_of_lt_left hr, Complex.hasFiniteDerivTypeNorm_add (lt_max_of_lt_left hr)
    (Complex.hasFiniteDerivTypeNorm_mono hr (le_max_left r s) hUr)
    (Complex.hasFiniteDerivTypeNorm_mono hs (le_max_right r s) hVs)⟩

/-- Product closure for `Complex.IsExponentialType`. -/
theorem isExponentialType_mul {d : ℕ} {U V : (Fin d → ℂ) → ℂ}
    (hU : Complex.IsExponentialType U) (hV : Complex.IsExponentialType V) :
    Complex.IsExponentialType (U * V) := by
  rw [Complex.isExponentialType_iff_exists_hasFiniteDerivTypeNorm] at hU hV ⊢
  rcases hU with ⟨r, hr, hUr⟩
  rcases hV with ⟨s, hs, hVs⟩
  exact ⟨r + s, add_pos hr hs, Complex.hasFiniteDerivTypeNorm_mul hr hs hUr hVs⟩

/-- Scalar-multiplication closure for `Complex.IsExponentialType`. -/
theorem isExponentialType_smul {d : ℕ} (c : ℂ) {U : (Fin d → ℂ) → ℂ}
    (hU : Complex.IsExponentialType U) : Complex.IsExponentialType (c • U) := by
  rw [Complex.isExponentialType_iff_exists_hasFiniteDerivTypeNorm] at hU ⊢
  rcases hU with ⟨r, hr, hUr⟩
  exact ⟨r, hr, Complex.hasFiniteDerivTypeNorm_smul hr c hUr⟩

/-- The `ℂ`-subalgebra of entire functions of exponential type on `ℂ^d`. -/
def exponentialTypeSubalgebra (d : ℕ) : Subalgebra ℂ ((Fin d → ℂ) → ℂ) where
  carrier := {U | Complex.IsExponentialType U}
  mul_mem' hU hV := isExponentialType_mul hU hV
  one_mem' := isExponentialType_const 1
  add_mem' hU hV := isExponentialType_add hU hV
  zero_mem' := isExponentialType_const 0
  algebraMap_mem' c := isExponentialType_const c

/-- Definitional unfolding of `Papers.«arxiv-2209.11127».exponentialTypeSubalgebra`. -/
theorem exponentialTypeSubalgebra_def (d : ℕ) :
    (exponentialTypeSubalgebra d : Set ((Fin d → ℂ) → ℂ)) = {U | Complex.IsExponentialType U} := by
  rw [exponentialTypeSubalgebra]; rfl

@[simp, grind =]
theorem mem_exponentialTypeSubalgebra {d : ℕ} {U : (Fin d → ℂ) → ℂ} :
    U ∈ exponentialTypeSubalgebra d ↔ Complex.IsExponentialType U := by
  rw [exponentialTypeSubalgebra]; rfl

/-- Every multivariate polynomial on `ℂ^d` defines an entire function of exponential type. -/
theorem isExponentialType_eval_mvPolynomial {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    Complex.IsExponentialType (fun z : Fin d → ℂ ↦ MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simpa only [MvPolynomial.eval_C] using isExponentialType_const c
  | add p q hp hq =>
    simpa only [map_add, ← Pi.add_def] using isExponentialType_add hp hq
  | mul_X p j hp =>
    simpa only [map_mul, MvPolynomial.eval_X, ← Pi.mul_def] using
      isExponentialType_mul hp (isExponentialType_coord j)

/-- Evaluating any polynomial `q : Polynomial R` along an exponential-type entire function produces
an entire function of exponential type. -/
theorem isExponentialType_aeval_polynomial {d : ℕ} {R : Type*} [CommSemiring R] [Algebra R ℂ]
    (q : Polynomial R) {g : (Fin d → ℂ) → ℂ} (hg : Complex.IsExponentialType g) :
    Complex.IsExponentialType (fun z ↦ Polynomial.aeval (g z) q) := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    simpa only [map_add, ← Pi.add_def] using isExponentialType_add hp hr
  | monomial n c =>
    have hpow : Complex.IsExponentialType (g ^ n) :=
      mem_exponentialTypeSubalgebra.mp
        ((exponentialTypeSubalgebra d).pow_mem (mem_exponentialTypeSubalgebra.mpr hg) n)
    have hfun : (fun z ↦ Polynomial.aeval (g z) (Polynomial.monomial n c)) =
        algebraMap R ℂ c • g ^ n := by
      ext z
      simp [Polynomial.aeval_monomial]
    rw [hfun]
    exact isExponentialType_smul (algebraMap R ℂ c) hpow

/-- **Exponential-type perturbation of $\mathcal{O}_a^b(\mathbb{C}^d)$**: if `G` is of exponential
type, `F ∈ MemAnisotropicEntire a b`, and `ε > 0` coordinatewise, then the product `G * F` lies in
`MemAnisotropicEntire (a - ε) (b + ε)`. -/
theorem MemAnisotropicEntire.mul_of_isExponentialType {d : ℕ} {a b ε : Fin d → ℝ}
    {G F : (Fin d → ℂ) → ℂ} (hε : ∀ j, 0 < ε j) (hG : Complex.IsExponentialType G)
    (hF : MemAnisotropicEntire a b F) :
    MemAnisotropicEntire (a - ε) (b + ε) (G * F) := by
  rw [Complex.isExponentialType_def] at hG
  rw [memAnisotropicEntire_def] at hF ⊢
  rcases hG with ⟨hdG, C₁, hC₁, α, hα, hbG⟩
  rcases hF with ⟨hdF, C₂, hC₂, hbF⟩
  let K : ℝ := ∑ j, α ^ 2 / (2 * ε j)
  refine ⟨hdG.mul hdF, C₁ * C₂ * Real.exp K, by positivity, fun x y ↦ ?_⟩
  let z : Fin d → ℂ := fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I
  have hpt (j : Fin d) :
      α * ‖z j‖ + (-a j * x j ^ 2 + b j * y j ^ 2) ≤
        -(a - ε) j * x j ^ 2 + (b + ε) j * y j ^ 2 + α ^ 2 / (2 * ε j) := by
    have hnorm : ‖z j‖ ≤ |x j| + |y j| := by
      calc ‖(x j : ℂ) + (y j : ℂ) * Complex.I‖
          ≤ ‖(x j : ℂ)‖ + ‖(y j : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |x j| + |y j| := by simp [Complex.norm_real]
    have hεj : 0 < ε j := hε j
    have hx : α * |x j| ≤ ε j * x j ^ 2 + α ^ 2 / (4 * ε j) := by
      have hsq : 0 ≤ (2 * ε j * |x j| - α) ^ 2 / (4 * ε j) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hid : (2 * ε j * |x j| - α) ^ 2 / (4 * ε j) =
          ε j * |x j| ^ 2 - α * |x j| + α ^ 2 / (4 * ε j) := by
        field_simp [hεj.ne']; ring
      rw [sq_abs] at hid
      linarith
    have hy : α * |y j| ≤ ε j * y j ^ 2 + α ^ 2 / (4 * ε j) := by
      have hsq : 0 ≤ (2 * ε j * |y j| - α) ^ 2 / (4 * ε j) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hid : (2 * ε j * |y j| - α) ^ 2 / (4 * ε j) =
          ε j * |y j| ^ 2 - α * |y j| + α ^ 2 / (4 * ε j) := by
        field_simp [hεj.ne']; ring
      rw [sq_abs] at hid
      linarith
    have hmul : α * ‖z j‖ ≤ α * |x j| + α * |y j| := by
      linarith [mul_le_mul_of_nonneg_left hnorm hα.le]
    simp only [Pi.sub_apply, Pi.add_apply]
    have hhalf : α ^ 2 / (4 * ε j) + α ^ 2 / (4 * ε j) = α ^ 2 / (2 * ε j) := by ring
    linarith
  calc ‖(G * F) z‖
      = ‖G z‖ * ‖F z‖ := norm_mul _ _
    _ ≤ (C₁ * Real.exp (α * ∑ j, ‖z j‖)) *
          (C₂ * Real.exp (∑ j, (-a j * x j ^ 2 + b j * y j ^ 2))) :=
        mul_le_mul (hbG z) (hbF x y) (norm_nonneg _) (by positivity)
    _ = C₁ * C₂ * Real.exp (∑ j, (α * ‖z j‖ + (-a j * x j ^ 2 + b j * y j ^ 2))) := by
        rw [Finset.mul_sum, show C₁ * Real.exp (∑ i, α * ‖z i‖) *
            (C₂ * Real.exp (∑ j, (-a j * x j ^ 2 + b j * y j ^ 2))) =
            C₁ * C₂ * (Real.exp (∑ i, α * ‖z i‖) *
              Real.exp (∑ j, (-a j * x j ^ 2 + b j * y j ^ 2))) by ring,
          ← Real.exp_add, ← Finset.sum_add_distrib]
    _ ≤ C₁ * C₂ * Real.exp
          (∑ j, (-(a - ε) j * x j ^ 2 + (b + ε) j * y j ^ 2 + α ^ 2 / (2 * ε j))) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (Finset.sum_le_sum fun j _ ↦ hpt j)) (by positivity)
    _ = C₁ * C₂ * Real.exp K *
          Real.exp (∑ j, (-(a - ε) j * x j ^ 2 + (b + ε) j * y j ^ 2)) := by
        rw [Finset.sum_add_distrib, Real.exp_add]; ring

/-- Right-factor form of `MemAnisotropicEntire.mul_of_isExponentialType`. -/
theorem MemAnisotropicEntire.mul_of_isExponentialType_right {d : ℕ} {a b ε : Fin d → ℝ}
    {F G : (Fin d → ℂ) → ℂ} (hε : ∀ j, 0 < ε j) (hF : MemAnisotropicEntire a b F)
    (hG : Complex.IsExponentialType G) :
    MemAnisotropicEntire (a - ε) (b + ε) (F * G) := by
  rw [mul_comm]
  exact hF.mul_of_isExponentialType hε hG

/-- Exponential-type perturbation of $\mathcal{O}^b(\mathbb{C}^d)$: if `G` is of exponential type,
`F ∈ MemQuadraticEntire b`, and `ε > 0` coordinatewise, then `G * F` lies in
`MemQuadraticEntire (b + ε)`. -/
theorem MemQuadraticEntire.mul_of_isExponentialType {d : ℕ} {b ε : Fin d → ℝ}
    {G F : (Fin d → ℂ) → ℂ} (hε : ∀ j, 0 < ε j) (hG : Complex.IsExponentialType G)
    (hF : MemQuadraticEntire b F) :
    MemQuadraticEntire (b + ε) (G * F) := by
  rw [memQuadraticEntire_iff_memAnisotropicEntire] at hF ⊢
  have hneg : -(b + ε) = -b - ε := by ext j; simp; ring
  rw [hneg]
  exact hF.mul_of_isExponentialType hε hG

end ExponentialTypePerturbation

/-! ### 3. Vector-Space Structure, Monotonicity, Triviality, and Anisotropic Gaussians -/

section StructuralProperties

/-- The zero function belongs to `MemAnisotropicEntire a b` for all `a, b : Fin d → ℝ`. -/
theorem memAnisotropicEntire_zero {d : ℕ} (a b : Fin d → ℝ) :
    MemAnisotropicEntire a b (0 : (Fin d → ℂ) → ℂ) :=
  ⟨differentiable_const 0, 1, zero_lt_one, fun _ _ ↦ by simp [(Real.exp_pos _).le]⟩

/-- Addition closure of `MemAnisotropicEntire a b`. -/
theorem MemAnisotropicEntire.add {d : ℕ} {a b : Fin d → ℝ} {F₁ F₂ : (Fin d → ℂ) → ℂ}
    (hF₁ : MemAnisotropicEntire a b F₁) (hF₂ : MemAnisotropicEntire a b F₂) :
    MemAnisotropicEntire a b (F₁ + F₂) := by
  rw [memAnisotropicEntire_def] at hF₁ hF₂ ⊢
  rcases hF₁ with ⟨hd₁, C₁, hC₁, hb₁⟩
  rcases hF₂ with ⟨hd₂, C₂, hC₂, hb₂⟩
  refine ⟨hd₁.add hd₂, C₁ + C₂, add_pos hC₁ hC₂, fun x y ↦ ?_⟩
  calc ‖(F₁ + F₂) (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I)‖
      ≤ ‖F₁ (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I)‖ +
          ‖F₂ (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I)‖ := norm_add_le _ _
    _ ≤ (C₁ + C₂) * Real.exp (∑ j, (-a j * x j ^ 2 + b j * y j ^ 2)) := by
        linarith [hb₁ x y, hb₂ x y]

/-- Complex scalar-multiplication closure of `MemAnisotropicEntire a b`. -/
theorem MemAnisotropicEntire.smul {d : ℕ} {a b : Fin d → ℝ} (c : ℂ) {F : (Fin d → ℂ) → ℂ}
    (hF : MemAnisotropicEntire a b F) : MemAnisotropicEntire a b (c • F) := by
  rw [memAnisotropicEntire_def] at hF ⊢
  rcases hF with ⟨hd, C, hC, hb⟩
  refine ⟨hd.const_smul c, (‖c‖ + 1) * C, mul_pos (by positivity) hC, fun x y ↦ ?_⟩
  rw [Pi.smul_apply, norm_smul]
  calc ‖c‖ * ‖F (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I)‖
      ≤ ‖c‖ * (C * Real.exp (∑ j, (-a j * x j ^ 2 + b j * y j ^ 2))) :=
        mul_le_mul_of_nonneg_left (hb x y) (norm_nonneg c)
    _ ≤ ((‖c‖ + 1) * C) * Real.exp (∑ j, (-a j * x j ^ 2 + b j * y j ^ 2)) := by
        have hexp : 0 ≤ C * Real.exp (∑ j, (-a j * x j ^ 2 + b j * y j ^ 2)) := by positivity
        nlinarith

/-- Negation closure of `MemAnisotropicEntire a b`. -/
theorem MemAnisotropicEntire.neg {d : ℕ} {a b : Fin d → ℝ} {F : (Fin d → ℂ) → ℂ}
    (hF : MemAnisotropicEntire a b F) : MemAnisotropicEntire a b (-F) := by
  simpa using hF.smul (-1 : ℂ)

/-- Subtraction closure of `MemAnisotropicEntire a b`. -/
theorem MemAnisotropicEntire.sub {d : ℕ} {a b : Fin d → ℝ} {F₁ F₂ : (Fin d → ℂ) → ℂ}
    (hF₁ : MemAnisotropicEntire a b F₁) (hF₂ : MemAnisotropicEntire a b F₂) :
    MemAnisotropicEntire a b (F₁ - F₂) := by
  rw [sub_eq_add_neg]
  exact hF₁.add hF₂.neg

/-- Pointwise multiplication adds weight parameters: if `F₁ ∈ MemAnisotropicEntire a₁ b₁` and
`F₂ ∈ MemAnisotropicEntire a₂ b₂`, then `F₁ * F₂ ∈ MemAnisotropicEntire (a₁ + a₂) (b₁ + b₂)`. -/
theorem MemAnisotropicEntire.mul {d : ℕ} {a₁ b₁ a₂ b₂ : Fin d → ℝ}
    {F₁ F₂ : (Fin d → ℂ) → ℂ} (hF₁ : MemAnisotropicEntire a₁ b₁ F₁)
    (hF₂ : MemAnisotropicEntire a₂ b₂ F₂) :
    MemAnisotropicEntire (a₁ + a₂) (b₁ + b₂) (F₁ * F₂) := by
  rw [memAnisotropicEntire_def] at hF₁ hF₂ ⊢
  rcases hF₁ with ⟨hd₁, C₁, hC₁, hb₁⟩
  rcases hF₂ with ⟨hd₂, C₂, hC₂, hb₂⟩
  refine ⟨hd₁.mul hd₂, C₁ * C₂, mul_pos hC₁ hC₂, fun x y ↦ ?_⟩
  rw [Pi.mul_apply, norm_mul]
  calc ‖F₁ (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I)‖ *
          ‖F₂ (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I)‖
      ≤ (C₁ * Real.exp (∑ j, (-a₁ j * x j ^ 2 + b₁ j * y j ^ 2))) *
          (C₂ * Real.exp (∑ j, (-a₂ j * x j ^ 2 + b₂ j * y j ^ 2))) :=
        mul_le_mul (hb₁ x y) (hb₂ x y) (norm_nonneg _) (by positivity)
    _ = C₁ * C₂ * Real.exp (∑ j, (-(a₁ + a₂) j * x j ^ 2 + (b₁ + b₂) j * y j ^ 2)) := by
        rw [show (∑ j, (-(a₁ + a₂) j * x j ^ 2 + (b₁ + b₂) j * y j ^ 2)) =
            (∑ j, (-a₁ j * x j ^ 2 + b₁ j * y j ^ 2)) +
              ∑ j, (-a₂ j * x j ^ 2 + b₂ j * y j ^ 2) by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [Pi.add_apply]; ring,
          Real.exp_add]
        ring

/-- The complex vector space $\mathcal{O}_a^b(\mathbb{C}^d)$ realized as a `ℂ`-submodule of
`(Fin d → ℂ) → ℂ`. -/
def anisotropicEntireSubmodule {d : ℕ} (a b : Fin d → ℝ) :
    Submodule ℂ ((Fin d → ℂ) → ℂ) where
  carrier := {F | MemAnisotropicEntire a b F}
  add_mem' hF₁ hF₂ := hF₁.add hF₂
  zero_mem' := memAnisotropicEntire_zero a b
  smul_mem' c _ hF := hF.smul c

/-- Definitional unfolding of `Papers.«arxiv-2209.11127».anisotropicEntireSubmodule`. -/
theorem anisotropicEntireSubmodule_def {d : ℕ} (a b : Fin d → ℝ) :
    (anisotropicEntireSubmodule a b : Set ((Fin d → ℂ) → ℂ)) =
      {F | MemAnisotropicEntire a b F} := by
  rw [anisotropicEntireSubmodule]; rfl

@[simp, grind =]
theorem mem_anisotropicEntireSubmodule {d : ℕ} {a b : Fin d → ℝ} {F : (Fin d → ℂ) → ℂ} :
    F ∈ anisotropicEntireSubmodule a b ↔ MemAnisotropicEntire a b F := by
  rw [anisotropicEntireSubmodule]; rfl

/-- The zero function belongs to `MemQuadraticEntire b` for all `b : Fin d → ℝ`. -/
theorem memQuadraticEntire_zero {d : ℕ} (b : Fin d → ℝ) :
    MemQuadraticEntire b (0 : (Fin d → ℂ) → ℂ) :=
  (memQuadraticEntire_iff_memAnisotropicEntire b 0).mpr (memAnisotropicEntire_zero (-b) b)

/-- Addition closure of `MemQuadraticEntire b`. -/
theorem MemQuadraticEntire.add {d : ℕ} {b : Fin d → ℝ} {F₁ F₂ : (Fin d → ℂ) → ℂ}
    (hF₁ : MemQuadraticEntire b F₁) (hF₂ : MemQuadraticEntire b F₂) :
    MemQuadraticEntire b (F₁ + F₂) := by
  rw [memQuadraticEntire_iff_memAnisotropicEntire] at hF₁ hF₂ ⊢
  exact hF₁.add hF₂

/-- Complex scalar-multiplication closure of `MemQuadraticEntire b`. -/
theorem MemQuadraticEntire.smul {d : ℕ} {b : Fin d → ℝ} (c : ℂ) {F : (Fin d → ℂ) → ℂ}
    (hF : MemQuadraticEntire b F) : MemQuadraticEntire b (c • F) := by
  rw [memQuadraticEntire_iff_memAnisotropicEntire] at hF ⊢
  exact hF.smul c

/-- Negation closure of `MemQuadraticEntire b`. -/
theorem MemQuadraticEntire.neg {d : ℕ} {b : Fin d → ℝ} {F : (Fin d → ℂ) → ℂ}
    (hF : MemQuadraticEntire b F) : MemQuadraticEntire b (-F) := by
  simpa using hF.smul (-1 : ℂ)

/-- Subtraction closure of `MemQuadraticEntire b`. -/
theorem MemQuadraticEntire.sub {d : ℕ} {b : Fin d → ℝ} {F₁ F₂ : (Fin d → ℂ) → ℂ}
    (hF₁ : MemQuadraticEntire b F₁) (hF₂ : MemQuadraticEntire b F₂) :
    MemQuadraticEntire b (F₁ - F₂) := by
  rw [sub_eq_add_neg]
  exact hF₁.add hF₂.neg

/-- Pointwise multiplication in `MemQuadraticEntire`: `b₁` and `b₂` add under products. -/
theorem MemQuadraticEntire.mul {d : ℕ} {b₁ b₂ : Fin d → ℝ} {F₁ F₂ : (Fin d → ℂ) → ℂ}
    (hF₁ : MemQuadraticEntire b₁ F₁) (hF₂ : MemQuadraticEntire b₂ F₂) :
    MemQuadraticEntire (b₁ + b₂) (F₁ * F₂) := by
  rw [memQuadraticEntire_iff_memAnisotropicEntire] at hF₁ hF₂ ⊢
  have hneg : -(b₁ + b₂) = -b₁ + -b₂ := neg_add b₁ b₂
  rw [hneg]
  exact hF₁.mul hF₂

/-- The complex vector space $\mathcal{O}^b(\mathbb{C}^d)$ realized as a `ℂ`-submodule of
`(Fin d → ℂ) → ℂ`. -/
def quadraticEntireSubmodule {d : ℕ} (b : Fin d → ℝ) :
    Submodule ℂ ((Fin d → ℂ) → ℂ) where
  carrier := {F | MemQuadraticEntire b F}
  add_mem' hF₁ hF₂ := hF₁.add hF₂
  zero_mem' := memQuadraticEntire_zero b
  smul_mem' c _ hF := hF.smul c

/-- Definitional unfolding of `Papers.«arxiv-2209.11127».quadraticEntireSubmodule`. -/
theorem quadraticEntireSubmodule_def {d : ℕ} (b : Fin d → ℝ) :
    (quadraticEntireSubmodule b : Set ((Fin d → ℂ) → ℂ)) = {F | MemQuadraticEntire b F} := by
  rw [quadraticEntireSubmodule]; rfl

@[simp, grind =]
theorem mem_quadraticEntireSubmodule {d : ℕ} {b : Fin d → ℝ} {F : (Fin d → ℂ) → ℂ} :
    F ∈ quadraticEntireSubmodule b ↔ MemQuadraticEntire b F := by
  rw [quadraticEntireSubmodule]; rfl

/-- Submodule inclusion $\mathcal{O}_a^b(\mathbb{C}^d) \le \mathcal{O}^b(\mathbb{C}^d)$ when
`-b j ≤ a j` coordinatewise. -/
theorem anisotropicEntireSubmodule_le_quadraticEntireSubmodule {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ j, -b j ≤ a j) :
    anisotropicEntireSubmodule a b ≤ quadraticEntireSubmodule b :=
  fun _ hF ↦ mem_quadraticEntireSubmodule.mpr
    ((mem_anisotropicEntireSubmodule.mp hF).memQuadraticEntire hab)

/-- **Monotonicity of $\mathcal{O}_a^b(\mathbb{C}^d)$**: if `a' ≤ a` and `b ≤ b'` coordinatewise,
then `MemAnisotropicEntire a b F → MemAnisotropicEntire a' b' F`. -/
theorem MemAnisotropicEntire.mono {d : ℕ} {a a' b b' : Fin d → ℝ} {F : (Fin d → ℂ) → ℂ}
    (ha : ∀ j, a' j ≤ a j) (hb : ∀ j, b j ≤ b' j) (hF : MemAnisotropicEntire a b F) :
    MemAnisotropicEntire a' b' F := by
  rw [memAnisotropicEntire_def] at hF ⊢
  rcases hF with ⟨hd, C, hC, hbound⟩
  refine ⟨hd, C, hC, fun x y ↦ (hbound x y).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Finset.sum_le_sum fun j _ ↦ ?_)) hC.le
  nlinarith [ha j, hb j, sq_nonneg (x j), sq_nonneg (y j)]

/-- Submodule monotonicity $\mathcal{O}_a^b(\mathbb{C}^d) \le \mathcal{O}_{a'}^{b'}(\mathbb{C}^d)$
when `a' ≤ a` and `b ≤ b'` coordinatewise. -/
theorem anisotropicEntireSubmodule_mono {d : ℕ} {a a' b b' : Fin d → ℝ}
    (ha : ∀ j, a' j ≤ a j) (hb : ∀ j, b j ≤ b' j) :
    anisotropicEntireSubmodule a b ≤ anisotropicEntireSubmodule a' b' :=
  fun _ hF ↦ mem_anisotropicEntireSubmodule.mpr
    ((mem_anisotropicEntireSubmodule.mp hF).mono ha hb)

/-- Monotonicity of $\mathcal{O}^b(\mathbb{C}^d)$: if `b ≤ b'` coordinatewise, then
`MemQuadraticEntire b F → MemQuadraticEntire b' F`. -/
theorem MemQuadraticEntire.mono {d : ℕ} {b b' : Fin d → ℝ} {F : (Fin d → ℂ) → ℂ}
    (hb : ∀ j, b j ≤ b' j) (hF : MemQuadraticEntire b F) : MemQuadraticEntire b' F := by
  rw [memQuadraticEntire_iff_memAnisotropicEntire] at hF ⊢
  exact hF.mono (fun j ↦ neg_le_neg (hb j)) hb

/-- Submodule monotonicity $\mathcal{O}^b(\mathbb{C}^d) \le \mathcal{O}^{b'}(\mathbb{C}^d)$ when
`b ≤ b'` coordinatewise. -/
theorem quadraticEntireSubmodule_mono {d : ℕ} {b b' : Fin d → ℝ} (hb : ∀ j, b j ≤ b' j) :
    quadraticEntireSubmodule b ≤ quadraticEntireSubmodule b' :=
  fun _ hF ↦ mem_quadraticEntireSubmodule.mpr ((mem_quadraticEntireSubmodule.mp hF).mono hb)

private lemma differentiable_update_coord {d : ℕ} (z : Fin d → ℂ) (j₀ : Fin d) :
    Differentiable ℂ (fun w : ℂ ↦ Function.update z j₀ w) := by
  rw [differentiable_pi]
  intro j
  by_cases hj : j = j₀
  · subst hj
    simpa only [Function.update_self] using differentiable_fun_id
  · simpa only [Function.update_of_ne hj] using differentiable_const (z j)

/-- **Triviality of $\mathcal{O}_a^b(\mathbb{C}^d)$ under a negative imaginary-growth weight**:
if for some coordinate `j₀ : Fin d` we have `0 ≤ a j₀` and `b j₀ < 0`, then every
`F ∈ MemAnisotropicEntire a b` vanishes identically, proved by slicing along the `j₀`-th complex
coordinate, applying Liouville's theorem, and letting the imaginary part tend to infinity. -/
theorem eq_zero_of_memAnisotropicEntire_of_lt_zero {d : ℕ} {a b : Fin d → ℝ}
    {F : (Fin d → ℂ) → ℂ} {j₀ : Fin d} (ha₀ : 0 ≤ a j₀) (hb₀ : b j₀ < 0)
    (hF : MemAnisotropicEntire a b F) : F = 0 := by
  rw [memAnisotropicEntire_iff_forall_complex] at hF
  rcases hF with ⟨hd, C, hC, hbound⟩
  ext z
  let g : ℂ → ℂ := fun w ↦ F (Function.update z j₀ w)
  have hg : Differentiable ℂ g := hd.comp (differentiable_update_coord z j₀)
  let M : ℝ := ∑ j ∈ Finset.univ.erase j₀, (-a j * (z j).re ^ 2 + b j * (z j).im ^ 2)
  have hg_bound (w : ℂ) : ‖g w‖ ≤ C * Real.exp M *
      Real.exp (-a j₀ * w.re ^ 2 + b j₀ * w.im ^ 2) := by
    have hsum : ∑ j, (-a j * (Function.update z j₀ w j).re ^ 2 +
        b j * (Function.update z j₀ w j).im ^ 2) =
        (-a j₀ * w.re ^ 2 + b j₀ * w.im ^ 2) + M := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    calc ‖g w‖
        ≤ C * Real.exp (∑ j, (-a j * (Function.update z j₀ w j).re ^ 2 +
            b j * (Function.update z j₀ w j).im ^ 2)) := hbound _
      _ = C * Real.exp M * Real.exp (-a j₀ * w.re ^ 2 + b j₀ * w.im ^ 2) := by
          rw [hsum, Real.exp_add]; ring
  have hbounded : Bornology.IsBounded (Set.range g) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨C * Real.exp M, ?_⟩
    rintro _ ⟨w, rfl⟩
    rw [mem_closedBall_zero_iff]
    have hneg : -a j₀ * w.re ^ 2 + b j₀ * w.im ^ 2 ≤ 0 :=
      by nlinarith [sq_nonneg w.re, sq_nonneg w.im]
    exact (hg_bound w).trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr hneg))
  have hconst (t : ℝ) : g (z j₀) = g ((t : ℂ) * Complex.I) :=
    hg.apply_eq_apply_of_bounded hbounded (z j₀) ((t : ℂ) * Complex.I)
  have hle_t (t : ℝ) (ht : 0 ≤ t) : ‖F z‖ ≤ C * Real.exp M * Real.exp (b j₀ * t) := by
    have hgj : g (z j₀) = F z := by simp [g]
    rw [← hgj, hconst (Real.sqrt t)]
    have him : (((Real.sqrt t : ℝ) : ℂ) * Complex.I).im = Real.sqrt t := by simp
    have hre : (((Real.sqrt t : ℝ) : ℂ) * Complex.I).re = 0 := by simp
    have hb_sqrt := hg_bound ((Real.sqrt t : ℂ) * Complex.I)
    rwa [hre, him, zero_pow two_ne_zero, mul_zero, zero_add, Real.sq_sqrt ht] at hb_sqrt
  have htend : Tendsto (fun t : ℝ ↦ C * Real.exp M * Real.exp (b j₀ * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hb₀)).const_mul
        (C * Real.exp M)
  have hnorm0 : ‖F z‖ ≤ 0 :=
    ge_of_tendsto htend (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hle_t t ht)
  exact norm_le_zero_iff.mp hnorm0

/-- Submodule triviality $\mathcal{O}_a^b(\mathbb{C}^d) = \{0\}$ when `0 ≤ a j₀` and `b j₀ < 0`
for some coordinate `j₀ : Fin d`. -/
theorem anisotropicEntireSubmodule_eq_bot_of_lt_zero {d : ℕ} {a b : Fin d → ℝ} {j₀ : Fin d}
    (ha₀ : 0 ≤ a j₀) (hb₀ : b j₀ < 0) :
    anisotropicEntireSubmodule a b = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun _ hF ↦
    eq_zero_of_memAnisotropicEntire_of_lt_zero ha₀ hb₀ (mem_anisotropicEntireSubmodule.mp hF)

/-- Triviality of $\mathcal{O}^b(\mathbb{C}^d)$ when `b j₀ < 0` for some coordinate `j₀ : Fin d`. -/
theorem eq_zero_of_memQuadraticEntire_of_lt_zero {d : ℕ} {b : Fin d → ℝ}
    {F : (Fin d → ℂ) → ℂ} {j₀ : Fin d} (hb₀ : b j₀ < 0) (hF : MemQuadraticEntire b F) :
    F = 0 := by
  rw [memQuadraticEntire_iff_memAnisotropicEntire] at hF
  exact eq_zero_of_memAnisotropicEntire_of_lt_zero (j₀ := j₀) (by simp [hb₀.le]) hb₀ hF

/-- Submodule triviality $\mathcal{O}^b(\mathbb{C}^d) = \{0\}$ when `b j₀ < 0` for some `j₀`. -/
theorem quadraticEntireSubmodule_eq_bot_of_lt_zero {d : ℕ} {b : Fin d → ℝ} {j₀ : Fin d}
    (hb₀ : b j₀ < 0) : quadraticEntireSubmodule b = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun _ hF ↦
    eq_zero_of_memQuadraticEntire_of_lt_zero hb₀ (mem_quadraticEntireSubmodule.mp hF)

/-- The $d$-dimensional anisotropic Gaussian
$G_c(z) = \exp\bigl(-\sum_{j=1}^d c_j z_j^2\bigr) = \prod_{j=1}^d e^{-c_j z_j^2}$ on
$\mathbb{C}^d$. -/
noncomputable def anisotropicGaussian {d : ℕ} (c : Fin d → ℝ) (z : Fin d → ℂ) : ℂ :=
  Complex.exp (-∑ j, (c j : ℂ) * z j ^ 2)

/-- Definitional unfolding of `Papers.«arxiv-2209.11127».anisotropicGaussian`. -/
theorem anisotropicGaussian_def {d : ℕ} (c : Fin d → ℝ) :
    anisotropicGaussian c = fun z ↦ Complex.exp (-∑ j, (c j : ℂ) * z j ^ 2) := by
  ext z; rw [anisotropicGaussian]

@[simp, grind =]
theorem anisotropicGaussian_apply {d : ℕ} (c : Fin d → ℝ) (z : Fin d → ℂ) :
    anisotropicGaussian c z = Complex.exp (-∑ j, (c j : ℂ) * z j ^ 2) := by
  rw [anisotropicGaussian]

/-- Product factorization `anisotropicGaussian c z = ∏ j, Complex.exp (-(c j : ℂ) * z j ^ 2)`. -/
theorem anisotropicGaussian_eq_prod {d : ℕ} (c : Fin d → ℝ) (z : Fin d → ℂ) :
    anisotropicGaussian c z = ∏ j, Complex.exp (-(c j : ℂ) * z j ^ 2) := by
  rw [anisotropicGaussian_apply, ← Finset.sum_neg_distrib, Complex.exp_sum]
  simp only [neg_mul]

/-- Every anisotropic Gaussian `anisotropicGaussian c` evaluates to `1` at `0`. -/
theorem anisotropicGaussian_zero {d : ℕ} (c : Fin d → ℝ) :
    anisotropicGaussian c 0 = 1 := by
  simp [anisotropicGaussian_apply]

/-- Every anisotropic Gaussian `anisotropicGaussian c` is entire on `ℂ^d`. -/
theorem differentiable_anisotropicGaussian {d : ℕ} (c : Fin d → ℝ) :
    Differentiable ℂ (anisotropicGaussian c) := by
  rw [anisotropicGaussian_def]
  fun_prop

/-- Pointwise non-vanishing of `anisotropicGaussian c`. -/
theorem anisotropicGaussian_apply_ne_zero {d : ℕ} (c : Fin d → ℝ) (z : Fin d → ℂ) :
    anisotropicGaussian c z ≠ 0 :=
  Complex.exp_ne_zero _

/-- The anisotropic Gaussian `anisotropicGaussian c` is not the zero function. -/
theorem anisotropicGaussian_ne_zero {d : ℕ} (c : Fin d → ℝ) :
    anisotropicGaussian c ≠ 0 := by
  intro h
  have h0 : anisotropicGaussian c 0 = 0 := congr_fun h 0
  rw [anisotropicGaussian_zero] at h0
  exact one_ne_zero h0

/-- Exact modulus formula for `anisotropicGaussian c` at `x + i y`:
`‖anisotropicGaussian c (x + i y)‖ = Real.exp (∑ j, (-c j * x j ^ 2 + c j * y j ^ 2))`. -/
theorem norm_anisotropicGaussian {d : ℕ} (c x y : Fin d → ℝ) :
    ‖anisotropicGaussian c (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I)‖ =
      Real.exp (∑ j, (-c j * x j ^ 2 + c j * y j ^ 2)) := by
  rw [anisotropicGaussian_apply, Complex.norm_exp]
  congr 1
  rw [Complex.neg_re, Complex.re_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq : (((x j : ℂ) + (y j : ℂ) * Complex.I) ^ 2).re = x j ^ 2 - y j ^ 2 := by
    simp [sq, Complex.mul_re]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hsq]
  ring

/-- Every anisotropic Gaussian `anisotropicGaussian c` belongs to `MemAnisotropicEntire c c`. -/
theorem memAnisotropicEntire_anisotropicGaussian {d : ℕ} (c : Fin d → ℝ) :
    MemAnisotropicEntire c c (anisotropicGaussian c) := by
  refine ⟨differentiable_anisotropicGaussian c, 1, zero_lt_one, fun x y ↦ ?_⟩
  rw [one_mul, norm_anisotropicGaussian]

/-- Whenever `a ≤ c` and `c ≤ b` coordinatewise, `anisotropicGaussian c` belongs to
`anisotropicEntireSubmodule a b`. -/
theorem anisotropicGaussian_mem_anisotropicEntireSubmodule {d : ℕ} {a b c : Fin d → ℝ}
    (hac : ∀ j, a j ≤ c j) (hcb : ∀ j, c j ≤ b j) :
    anisotropicGaussian c ∈ anisotropicEntireSubmodule a b :=
  mem_anisotropicEntireSubmodule.mpr ((memAnisotropicEntire_anisotropicGaussian c).mono hac hcb)

/-- Whenever `a ≤ b` coordinatewise, `anisotropicEntireSubmodule a b` contains a nonzero entire
function, namely `anisotropicGaussian (fun j ↦ (a j + b j) / 2)`. -/
theorem exists_memAnisotropicEntire_ne_zero {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j ≤ b j) :
    ∃ F : (Fin d → ℂ) → ℂ, MemAnisotropicEntire a b F ∧ F ≠ 0 :=
  ⟨anisotropicGaussian fun j ↦ (a j + b j) / 2,
    mem_anisotropicEntireSubmodule.mp (anisotropicGaussian_mem_anisotropicEntireSubmodule
      (fun j ↦ by linarith [hab j]) (fun j ↦ by linarith [hab j])),
    anisotropicGaussian_ne_zero _⟩

/-- **Equal-weight Gaussian characterization of $\mathcal{O}_a^a(\mathbb{C}^d)$**: for any weight
vector `a : Fin d → ℝ`, an entire function `F` belongs to `MemAnisotropicEntire a a` if and only if
`F = c • anisotropicGaussian a` for some `c : ℂ`. -/
theorem memAnisotropicEntire_self_iff {d : ℕ} {a : Fin d → ℝ} {F : (Fin d → ℂ) → ℂ} :
    MemAnisotropicEntire a a F ↔ ∃ c : ℂ, F = c • anisotropicGaussian a := by
  constructor
  · intro hF
    have hprod : MemAnisotropicEntire 0 0 (F * anisotropicGaussian (-a)) := by
      simpa only [add_neg_cancel] using hF.mul (memAnisotropicEntire_anisotropicGaussian (-a))
    rcases (memAnisotropicEntire_iff_forall_complex 0 0 _).mp hprod with ⟨hd, C, _, hbound⟩
    have hbounded : Bornology.IsBounded (Set.range (F * anisotropicGaussian (-a))) := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨C, ?_⟩
      rintro _ ⟨z, rfl⟩
      rw [mem_closedBall_zero_iff]
      simpa using hbound z
    have hconst (z : Fin d → ℂ) :
        (F * anisotropicGaussian (-a)) z = (F * anisotropicGaussian (-a)) 0 :=
      hd.apply_eq_apply_of_bounded hbounded z 0
    refine ⟨(F * anisotropicGaussian (-a)) 0, ?_⟩
    ext z
    have hinv : anisotropicGaussian (-a) z * anisotropicGaussian a z = 1 := by
      rw [anisotropicGaussian_apply, anisotropicGaussian_apply, ← Complex.exp_add]
      suffices (-∑ j, ((-a) j : ℂ) * z j ^ 2) + (-∑ j, (a j : ℂ) * z j ^ 2) = 0 by
        rw [this, Complex.exp_zero]
      simp
    calc F z = F z * (anisotropicGaussian (-a) z * anisotropicGaussian a z) := by rw [hinv, mul_one]
      _ = (F * anisotropicGaussian (-a)) z * anisotropicGaussian a z := (mul_assoc _ _ _).symm
      _ = ((F * anisotropicGaussian (-a)) 0 • anisotropicGaussian a) z := by
          rw [hconst z, Pi.smul_apply, smul_eq_mul]
  · rintro ⟨c, rfl⟩
    exact (memAnisotropicEntire_anisotropicGaussian a).smul c

/-- **One-dimensional Gaussian span of $\mathcal{O}_a^a(\mathbb{C}^d)$**: for any weight vector
`a : Fin d → ℝ`, `anisotropicEntireSubmodule a a = Submodule.span ℂ {anisotropicGaussian a}`. -/
theorem anisotropicEntireSubmodule_self_eq_span {d : ℕ} (a : Fin d → ℝ) :
    anisotropicEntireSubmodule a a = Submodule.span ℂ {anisotropicGaussian a} := by
  ext F
  rw [mem_anisotropicEntireSubmodule, memAnisotropicEntire_self_iff, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

/-- **Triviality of $\mathcal{O}_a^b(\mathbb{C}^d)$ when $b_{j_0} < a_{j_0}$**: if `b j₀ < a j₀`
for some coordinate `j₀ : Fin d`, then every `F ∈ MemAnisotropicEntire a b` vanishes identically. -/
theorem eq_zero_of_memAnisotropicEntire_of_lt {d : ℕ} {a b : Fin d → ℝ}
    {F : (Fin d → ℂ) → ℂ} {j₀ : Fin d} (hab : b j₀ < a j₀)
    (hF : MemAnisotropicEntire a b F) : F = 0 := by
  let m : Fin d → ℝ := fun j ↦ -(a j + b j) / 2
  have hprod : F * anisotropicGaussian m = 0 :=
    eq_zero_of_memAnisotropicEntire_of_lt_zero (j₀ := j₀)
      (by simp only [Pi.add_apply, m]; linarith)
      (by simp only [Pi.add_apply, m]; linarith)
      (hF.mul (memAnisotropicEntire_anisotropicGaussian m))
  ext z
  exact (mul_eq_zero.mp (congr_fun hprod z)).resolve_right (anisotropicGaussian_apply_ne_zero m z)

/-- **Submodule triviality $\mathcal{O}_a^b(\mathbb{C}^d) = \{0\}$ when $b_{j_0} < a_{j_0}$**: if
`b j₀ < a j₀` for some coordinate `j₀ : Fin d`, then `anisotropicEntireSubmodule a b = ⊥`. -/
theorem anisotropicEntireSubmodule_eq_bot_of_lt {d : ℕ} {a b : Fin d → ℝ} {j₀ : Fin d}
    (hab : b j₀ < a j₀) :
    anisotropicEntireSubmodule a b = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun _ hF ↦
    eq_zero_of_memAnisotropicEntire_of_lt hab (mem_anisotropicEntireSubmodule.mp hF)

/-- **Infinite-dimensionality of $\mathcal{O}_a^b(\mathbb{C}^d)$ when $a < b$**: in positive
dimension (`[NeZero d]`), if `a j < b j` for every coordinate `j : Fin d`, then
`anisotropicEntireSubmodule a b` is not finitely generated over `ℂ`. -/
theorem not_finite_anisotropicEntireSubmodule {d : ℕ} [NeZero d] {a b : Fin d → ℝ}
    (hab : ∀ j, a j < b j) :
    ¬ Module.Finite ℂ (anisotropicEntireSubmodule a b) := by
  let c : Fin d → ℝ := fun j ↦ (a j + b j) / 2
  let ε : Fin d → ℝ := fun j ↦ (b j - a j) / 4
  have hε (j : Fin d) : 0 < ε j := by dsimp [ε]; linarith [hab j]
  let g : ℕ → (Fin d → ℂ) → ℂ := fun n z ↦ z 0 ^ n * anisotropicGaussian c z
  have hg_mem (n : ℕ) : g n ∈ anisotropicEntireSubmodule a b := by
    have hexp : Complex.IsExponentialType (fun z : Fin d → ℂ ↦ z 0 ^ n) := by
      simpa using isExponentialType_eval_mvPolynomial (MvPolynomial.X (0 : Fin d) ^ n)
    have hpert : MemAnisotropicEntire (c - ε) (c + ε) (g n) :=
      (memAnisotropicEntire_anisotropicGaussian c).mul_of_isExponentialType hε hexp
    exact mem_anisotropicEntireSubmodule.mpr
      (hpert.mono (fun j ↦ by dsimp [c, ε]; linarith [hab j])
        (fun j ↦ by dsimp [c, ε]; linarith [hab j]))
  let v : ℕ → anisotropicEntireSubmodule a b := fun n ↦ ⟨g n, hg_mem n⟩
  have hlin : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro s α hsum m hm
    let p : Polynomial ℂ := ∑ n ∈ s, Polynomial.monomial n (α n)
    have hp_eval (w : ℂ) : p.eval w = 0 := by
      have hz := congr_fun (congr_arg Subtype.val hsum) (Function.update 0 0 w)
      simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero, Finset.sum_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul, v, g, Function.update_self, ← mul_assoc,
        ← Finset.sum_mul] at hz
      have hpoly := (mul_eq_zero.mp hz).resolve_right (anisotropicGaussian_apply_ne_zero c _)
      rw [← Polynomial.coe_evalRingHom]
      simpa [p] using hpoly
    have hp0 : p = 0 := Polynomial.funext fun w ↦ by simp [hp_eval w]
    have hcoeff : p.coeff m = 0 := by rw [hp0, Polynomial.coeff_zero]
    simpa [p, Polynomial.coeff_monomial, Finsupp.single_apply, hm] using hcoeff
  intro hfin
  exact Module.Finite.not_linearIndependent_of_infinite v hlin

end StructuralProperties

/-! ### 4. Real Restriction, $L^p(\mathbb{R}^d)$ Inclusion, and $L^2(\mathbb{R}^d)$ Density -/

section RealRestrictionAndLp

/-- Restriction of a function `F : (Fin d → ℂ) → ℂ` to the real subspace `ℝ^d ↪ ℂ^d`. -/
def realRestriction {d : ℕ} (F : (Fin d → ℂ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  F (fun j ↦ (x j : ℂ))

/-- Definitional unfolding of `Papers.«arxiv-2209.11127».realRestriction`. -/
theorem realRestriction_def {d : ℕ} (F : (Fin d → ℂ) → ℂ) :
    realRestriction F = fun x ↦ F (fun j ↦ (x j : ℂ)) := by
  ext x; rw [realRestriction]

@[simp, grind =]
theorem realRestriction_apply {d : ℕ} (F : (Fin d → ℂ) → ℂ) (x : Fin d → ℝ) :
    realRestriction F x = F (fun j ↦ (x j : ℂ)) := by
  rw [realRestriction]

@[simp]
theorem realRestriction_zero {d : ℕ} :
    realRestriction (0 : (Fin d → ℂ) → ℂ) = 0 := by
  ext x; simp [realRestriction_apply]

@[simp]
theorem realRestriction_one {d : ℕ} :
    realRestriction (1 : (Fin d → ℂ) → ℂ) = 1 := by
  ext x; simp [realRestriction_apply]

@[simp]
theorem realRestriction_add {d : ℕ} (F G : (Fin d → ℂ) → ℂ) :
    realRestriction (F + G) = realRestriction F + realRestriction G := by
  ext x; simp [realRestriction_apply]

@[simp]
theorem realRestriction_sub {d : ℕ} (F G : (Fin d → ℂ) → ℂ) :
    realRestriction (F - G) = realRestriction F - realRestriction G := by
  ext x; simp [realRestriction_apply]

@[simp]
theorem realRestriction_neg {d : ℕ} (F : (Fin d → ℂ) → ℂ) :
    realRestriction (-F) = -realRestriction F := by
  ext x; simp [realRestriction_apply]

@[simp]
theorem realRestriction_smul {d : ℕ} (c : ℂ) (F : (Fin d → ℂ) → ℂ) :
    realRestriction (c • F) = c • realRestriction F := by
  ext x; simp [realRestriction_apply]

@[simp]
theorem realRestriction_mul {d : ℕ} (F G : (Fin d → ℂ) → ℂ) :
    realRestriction (F * G) = realRestriction F * realRestriction G := by
  ext x; simp [realRestriction_apply]

/-- Real restriction of `anisotropicGaussian c` is `x ↦ Real.exp (-∑ j, c j * x j ^ 2)`. -/
theorem realRestriction_anisotropicGaussian {d : ℕ} (c : Fin d → ℝ) (x : Fin d → ℝ) :
    realRestriction (anisotropicGaussian c) x =
      ((Real.exp (-∑ j, c j * x j ^ 2) : ℝ) : ℂ) := by
  rw [realRestriction_apply, anisotropicGaussian_apply, Complex.ofReal_exp]
  congr 1
  push_cast
  rfl

/-- Continuity of `realRestriction F` whenever `F` is continuous on `ℂ^d`. -/
theorem continuous_realRestriction {d : ℕ} {F : (Fin d → ℂ) → ℂ} (hF : Continuous F) :
    Continuous (realRestriction F) := by
  rw [realRestriction_def]
  exact hF.comp (continuous_pi fun j ↦ Complex.continuous_ofReal.comp (continuous_apply j))

/-- **Multivariate identity principle from $\mathbb{R}^d$ to $\mathbb{C}^d$**: if an entire
function `F : (Fin d → ℂ) → ℂ` vanishes identically on `ℝ^d`, then `F = 0` on `ℂ^d`. -/
theorem eq_zero_of_differentiable_of_realRestriction_eq_zero {d : ℕ} {F : (Fin d → ℂ) → ℂ}
    (hF : Differentiable ℂ F) (hreal : realRestriction F = 0) : F = 0 := by
  suffices key : ∀ S : Finset (Fin d), ∀ z : Fin d → ℂ,
      (∀ j ∉ S, (z j).im = 0) → F z = 0 by
    ext z
    exact key Finset.univ z (by simp)
  intro S
  induction S using Finset.induction with
  | empty =>
    intro z hz
    have hzeq : z = fun j ↦ (((z j).re : ℂ)) := by
      ext j
      exact Complex.ext rfl (by simpa using hz j (Finset.notMem_empty j))
    have hzr : F z = realRestriction F (fun j ↦ (z j).re) := by
      rw [realRestriction_apply, ← hzeq]
    rw [hzr, hreal, Pi.zero_apply]
  | insert j₀ S hj₀ ih =>
    intro z hz
    let g : ℂ → ℂ := fun w ↦ F (Function.update z j₀ w)
    have hg_diff : Differentiable ℂ g := hF.comp (differentiable_update_coord z j₀)
    have hg_ana : AnalyticOnNhd ℂ g Set.univ :=
      Complex.analyticOnNhd_univ_iff_differentiable.mpr hg_diff
    have hg_real (t : ℝ) : g (t : ℂ) = 0 := by
      refine ih (Function.update z j₀ (t : ℂ)) fun j hj ↦ ?_
      by_cases hjj₀ : j = j₀
      · subst hjj₀; simp
      · rw [Function.update_of_ne hjj₀]
        exact hz j fun hmem ↦ (Finset.mem_insert.mp hmem).elim hjj₀ hj
    let u : ℕ → ℂ := fun n ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hu_tend : Tendsto u atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · simpa only [Function.comp_def, Complex.ofReal_zero] using
          (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      · rw [mem_compl_singleton_iff, Complex.ofReal_ne_zero]
        positivity
    have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), g w = 0 :=
      hu_tend.frequently (Frequently.of_forall fun n ↦ hg_real _)
    have hg_zero : EqOn g 0 Set.univ :=
      hg_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ 0) hfreq
    simpa [g] using hg_zero (mem_univ (z j₀))

/-- If `F : (Fin d → ℂ) → ℂ` is entire and `realRestriction F =ᵐ[volume] 0`, then `F = 0`. -/
theorem eq_zero_of_differentiable_of_realRestriction_ae_eq_zero {d : ℕ} {F : (Fin d → ℂ) → ℂ}
    (hF : Differentiable ℂ F) (hae : realRestriction F =ᵐ[volume] 0) : F = 0 :=
  eq_zero_of_differentiable_of_realRestriction_eq_zero hF
    ((continuous_realRestriction hF.continuous).ae_eq_iff_eq volume continuous_zero |>.mp hae)

/-- **$L^p(\mathbb{R}^d)$ membership of real restrictions**: for any `p : ℝ≥0∞` (in particular
for every $p \in [1, \infty]$) and positive real-decay weights `a : Fin d → ℝ` (`∀ j, 0 < a j`),
every `F ∈ MemAnisotropicEntire a b` satisfies `MemLp (realRestriction F) p volume`. -/
theorem MemAnisotropicEntire.memLp_realRestriction {d : ℕ} {a b : Fin d → ℝ}
    {F : (Fin d → ℂ) → ℂ} (p : ℝ≥0∞) (ha : ∀ j, 0 < a j)
    (hF : MemAnisotropicEntire a b F) :
    MemLp (realRestriction F) p (volume : Measure (Fin d → ℝ)) := by
  rcases (memAnisotropicEntire_def a b F).mp hF with ⟨hd, C, hC, hbound⟩
  have hmeas : AEStronglyMeasurable (realRestriction F) volume :=
    (continuous_realRestriction hd.continuous).aestronglyMeasurable
  have hpt (x : Fin d → ℝ) : ‖realRestriction F x‖ ≤ C * Real.exp (∑ j, -a j * x j ^ 2) := by
    simpa [realRestriction_apply] using hbound x 0
  by_cases hp0 : p = 0
  · subst hp0
    exact memLp_zero_iff_aestronglyMeasurable.mpr hmeas
  by_cases hptop : p = ∞
  · subst hptop
    refine memLp_top_of_bound hmeas C (Eventually.of_forall fun x ↦ (hpt x).trans ?_)
    have hsum_nonpos : ∑ j, -a j * x j ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ by nlinarith [ha j, sq_nonneg (x j)]
    exact mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr hsum_nonpos)
  rw [← integrable_norm_rpow_iff hmeas hp0 hptop]
  let q : ℝ := p.toReal
  have hq : 0 < q := ENNReal.toReal_pos hp0 hptop
  have hint_prod : Integrable (fun x : Fin d → ℝ ↦
      C ^ q * ∏ j, Real.exp (-(q * a j) * x j ^ 2)) volume := by
    have hcoord (j : Fin d) :
        Integrable (fun t : ℝ ↦ Real.exp (-(q * a j) * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq (mul_pos hq (ha j))
    exact (Integrable.fintype_prod (μ := fun _ : Fin d ↦ (volume : Measure ℝ)) hcoord).const_mul _
  have hmeas_rpow : AEStronglyMeasurable (fun x ↦ ‖realRestriction F x‖ ^ q) volume :=
    ((continuous_realRestriction hd.continuous).norm.rpow_const
      fun _ ↦ Or.inr hq.le).aestronglyMeasurable
  refine hint_prod.mono' hmeas_rpow (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
  calc ‖realRestriction F x‖ ^ q
      ≤ (C * Real.exp (∑ j, -a j * x j ^ 2)) ^ q :=
        Real.rpow_le_rpow (norm_nonneg _) (hpt x) hq.le
    _ = C ^ q * (Real.exp (∑ j, -a j * x j ^ 2)) ^ q :=
        Real.mul_rpow hC.le (Real.exp_nonneg _)
    _ = C ^ q * ∏ j, Real.exp (-(q * a j) * x j ^ 2) := by
        rw [← Real.exp_mul, Finset.sum_mul, ← Real.exp_sum]
        congr 2
        exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Lebesgue integrability (`L¹(ℝ^d)`) of `realRestriction F` for `F ∈ MemAnisotropicEntire a b`
when `∀ j, 0 < a j`. -/
theorem MemAnisotropicEntire.integrable_realRestriction {d : ℕ} {a b : Fin d → ℝ}
    {F : (Fin d → ℂ) → ℂ} (ha : ∀ j, 0 < a j) (hF : MemAnisotropicEntire a b F) :
    Integrable (realRestriction F) (volume : Measure (Fin d → ℝ)) :=
  memLp_one_iff_integrable.mp (hF.memLp_realRestriction 1 ha)

private lemma anisotropicEntireToLp_map_add {d : ℕ} {a b : Fin d → ℝ} (ha : ∀ j, 0 < a j)
    (F₁ F₂ : anisotropicEntireSubmodule a b) :
    ((mem_anisotropicEntireSubmodule.mp (F₁ + F₂).2).memLp_realRestriction 2 ha).toLp
        (realRestriction (F₁ + F₂).1) =
      ((mem_anisotropicEntireSubmodule.mp F₁.2).memLp_realRestriction 2 ha).toLp
          (realRestriction F₁.1) +
        ((mem_anisotropicEntireSubmodule.mp F₂.2).memLp_realRestriction 2 ha).toLp
          (realRestriction F₂.1) := by
  apply Lp.ext
  filter_upwards [
    MemLp.coeFn_toLp ((mem_anisotropicEntireSubmodule.mp (F₁ + F₂).2).memLp_realRestriction 2 ha),
    Lp.coeFn_add (((mem_anisotropicEntireSubmodule.mp F₁.2).memLp_realRestriction 2 ha).toLp _)
      (((mem_anisotropicEntireSubmodule.mp F₂.2).memLp_realRestriction 2 ha).toLp _),
    MemLp.coeFn_toLp ((mem_anisotropicEntireSubmodule.mp F₁.2).memLp_realRestriction 2 ha),
    MemLp.coeFn_toLp ((mem_anisotropicEntireSubmodule.mp F₂.2).memLp_realRestriction 2 ha)]
    with x hx hadd hx₁ hx₂
  rw [hx, hadd, Pi.add_apply, hx₁, hx₂, Submodule.coe_add, realRestriction_add, Pi.add_apply]

private lemma anisotropicEntireToLp_map_smul {d : ℕ} {a b : Fin d → ℝ} (ha : ∀ j, 0 < a j)
    (c : ℂ) (F : anisotropicEntireSubmodule a b) :
    ((mem_anisotropicEntireSubmodule.mp (c • F).2).memLp_realRestriction 2 ha).toLp
        (realRestriction (c • F).1) =
      (RingHom.id ℂ c) •
        ((mem_anisotropicEntireSubmodule.mp F.2).memLp_realRestriction 2 ha).toLp
          (realRestriction F.1) := by
  rw [RingHom.id_apply]
  apply Lp.ext
  filter_upwards [
    MemLp.coeFn_toLp ((mem_anisotropicEntireSubmodule.mp (c • F).2).memLp_realRestriction 2 ha),
    Lp.coeFn_smul c (((mem_anisotropicEntireSubmodule.mp F.2).memLp_realRestriction 2 ha).toLp _),
    MemLp.coeFn_toLp ((mem_anisotropicEntireSubmodule.mp F.2).memLp_realRestriction 2 ha)]
    with x hx hsmul hx₁
  rw [hx, hsmul, Pi.smul_apply, hx₁, SetLike.val_smul, realRestriction_smul, Pi.smul_apply]

/-- The `ℂ`-linear restriction map sending `F ∈ anisotropicEntireSubmodule a b` (with
`∀ j, 0 < a j`) to its equivalence class in `Lp ℂ 2 (volume : Measure (Fin d → ℝ))`. -/
noncomputable def anisotropicEntireToLp {d : ℕ} {a b : Fin d → ℝ} (ha : ∀ j, 0 < a j) :
    anisotropicEntireSubmodule a b →ₗ[ℂ] Lp ℂ 2 (volume : Measure (Fin d → ℝ)) where
  toFun F := ((mem_anisotropicEntireSubmodule.mp F.2).memLp_realRestriction 2 ha).toLp
    (realRestriction F.1)
  map_add' := anisotropicEntireToLp_map_add ha
  map_smul' := anisotropicEntireToLp_map_smul ha

/-- Definitional unfolding of `Papers.«arxiv-2209.11127».anisotropicEntireToLp`. -/
theorem anisotropicEntireToLp_def {d : ℕ} {a b : Fin d → ℝ} (ha : ∀ j, 0 < a j)
    (F : anisotropicEntireSubmodule a b) :
    anisotropicEntireToLp ha F =
      ((mem_anisotropicEntireSubmodule.mp F.2).memLp_realRestriction 2 ha).toLp
        (realRestriction F.1) := by
  rw [anisotropicEntireToLp]; rfl

/-- Almost-everywhere representative of `anisotropicEntireToLp ha F` is `realRestriction F.1`. -/
theorem coeFn_anisotropicEntireToLp {d : ℕ} {a b : Fin d → ℝ} (ha : ∀ j, 0 < a j)
    (F : anisotropicEntireSubmodule a b) :
    ⇑(anisotropicEntireToLp ha F) =ᵐ[volume] realRestriction F.1 := by
  rw [anisotropicEntireToLp_def]
  exact MemLp.coeFn_toLp _

/-- **Injectivity of real restriction to $L^2(\mathbb{R}^d)$**: for `∀ j, 0 < a j`, the linear
embedding `anisotropicEntireToLp ha` is injective (`F = G` in `L²(ℝ^d)` implies `F = G` on
`ℂ^d`). -/
theorem injective_anisotropicEntireToLp {d : ℕ} {a b : Fin d → ℝ} (ha : ∀ j, 0 < a j) :
    Function.Injective (anisotropicEntireToLp (b := b) ha) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro F hF
  rw [LinearMap.mem_ker] at hF
  have hae : realRestriction F.1 =ᵐ[volume] 0 :=
    (coeFn_anisotropicEntireToLp ha F).symm.trans
      (hF ▸ Lp.coeFn_zero ℂ 2 (volume : Measure (Fin d → ℝ)))
  exact Subtype.ext (eq_zero_of_differentiable_of_realRestriction_ae_eq_zero
    (mem_anisotropicEntireSubmodule.mp F.2).1 hae)

/-- Holomorphic lifting of the dilated tensor-product Hermite function
`x ↦ ∏ j, ψ_{k j}(√(2 c j) x j)` on `ℂ^d`, used to prove density of
`anisotropicEntireSubmodule a b` in `L²(ℝ^d)`. -/
private noncomputable def scaledHermiteEntire {d : ℕ} (c : Fin d → ℝ) (k : Fin d → ℕ)
    (z : Fin d → ℂ) : ℂ :=
  (∏ j, (((Real.sqrt (((k j).factorial : ℝ) * Real.sqrt Real.pi))⁻¹ : ℝ) : ℂ) *
      Polynomial.aeval (z j * ((Real.sqrt (2 * c j) * Real.sqrt 2 : ℝ) : ℂ))
        (Polynomial.hermite (k j))) *
    anisotropicGaussian c z

private lemma isExponentialType_scaledHermitePoly {d : ℕ} (c : Fin d → ℝ) (k : Fin d → ℕ) :
    Complex.IsExponentialType (fun z : Fin d → ℂ ↦
      ∏ j, (((Real.sqrt (((k j).factorial : ℝ) * Real.sqrt Real.pi))⁻¹ : ℝ) : ℂ) *
        Polynomial.aeval (z j * ((Real.sqrt (2 * c j) * Real.sqrt 2 : ℝ) : ℂ))
          (Polynomial.hermite (k j))) := by
  let factor : Fin d → (Fin d → ℂ) → ℂ := fun j z ↦
    (((Real.sqrt (((k j).factorial : ℝ) * Real.sqrt Real.pi))⁻¹ : ℝ) : ℂ) *
      Polynomial.aeval (z j * ((Real.sqrt (2 * c j) * Real.sqrt 2 : ℝ) : ℂ))
        (Polynomial.hermite (k j))
  have hmem : (∏ j : Fin d, factor j) ∈ exponentialTypeSubalgebra d := by
    refine (exponentialTypeSubalgebra d).prod_mem fun j _ ↦
      (exponentialTypeSubalgebra d).mul_mem
        (mem_exponentialTypeSubalgebra.mpr (isExponentialType_const _)) ?_
    have hlin : Complex.IsExponentialType
        (fun z : Fin d → ℂ ↦ z j * ((Real.sqrt (2 * c j) * Real.sqrt 2 : ℝ) : ℂ)) :=
      isExponentialType_mul (isExponentialType_coord j) (isExponentialType_const _)
    exact mem_exponentialTypeSubalgebra.mpr
      (isExponentialType_aeval_polynomial (Polynomial.hermite (k j)) hlin)
  have hfun : (fun z : Fin d → ℂ ↦ ∏ j, factor j z) = ∏ j : Fin d, factor j := by
    ext z; simp [Finset.prod_apply]
  rw [hfun]
  exact mem_exponentialTypeSubalgebra.mp hmem

private lemma scaledHermiteEntire_mem_anisotropicEntireSubmodule {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ j, a j < b j) (k : Fin d → ℕ) :
    scaledHermiteEntire (fun j ↦ (a j + b j) / 2) k ∈ anisotropicEntireSubmodule a b := by
  let c : Fin d → ℝ := fun j ↦ (a j + b j) / 2
  let ε : Fin d → ℝ := fun j ↦ (b j - a j) / 4
  have hε (j : Fin d) : 0 < ε j := by dsimp [ε]; linarith [hab j]
  have hpert : MemAnisotropicEntire (c - ε) (c + ε) (scaledHermiteEntire c k) :=
    (memAnisotropicEntire_anisotropicGaussian c).mul_of_isExponentialType hε
      (isExponentialType_scaledHermitePoly c k)
  exact mem_anisotropicEntireSubmodule.mpr
    (hpert.mono (fun j ↦ by dsimp [c, ε]; linarith [hab j])
      (fun j ↦ by dsimp [c, ε]; linarith [hab j]))

private lemma ofReal_aeval_int (p : Polynomial ℤ) (r : ℝ) :
    ((Polynomial.aeval r p : ℝ) : ℂ) = Polynomial.aeval (r : ℂ) p := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp [map_add, hf, hg]
  | monomial n m => simp [Polynomial.aeval_monomial]

private lemma realRestriction_scaledHermiteEntire {d : ℕ} {c : Fin d → ℝ} (hc : ∀ j, 0 ≤ c j)
    (k : Fin d → ℕ) (x : Fin d → ℝ) :
    realRestriction (scaledHermiteEntire c k) x =
      ∏ j, ((TauCeti.hermiteFunction (k j) (Real.sqrt (2 * c j) * x j) : ℝ) : ℂ) := by
  rw [realRestriction_apply, scaledHermiteEntire, anisotropicGaussian_eq_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [TauCeti.hermiteFunction_def]
  have hsq : -((Real.sqrt (2 * c j) * x j) ^ 2 / 2) = -(c j * x j ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by linarith [hc j])]; ring
  have haeval : Polynomial.aeval ((x j : ℂ) * ((Real.sqrt (2 * c j) * Real.sqrt 2 : ℝ) : ℂ))
      (Polynomial.hermite (k j)) =
      ((Polynomial.aeval (Real.sqrt (2 * c j) * x j * Real.sqrt 2)
        (Polynomial.hermite (k j)) : ℝ) : ℂ) := by
    rw [ofReal_aeval_int]
    congr 2
    push_cast; ring
  have hexp : Complex.exp (-(c j : ℂ) * (x j : ℂ) ^ 2) =
      ((Real.exp (-(c j * x j ^ 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast; ring
  rw [haeval, hexp, hsq]
  push_cast
  ring

/-- **Norm density of $\mathcal{O}_a^b(\mathbb{C}^d)$ in $L^2(\mathbb{R}^d)$**: if `0 < a j < b j`
coordinatewise, then the image of `anisotropicEntireToLp ha` is dense in
`Lp ℂ 2 (volume : Measure (Fin d → ℝ))`. -/
theorem dense_range_anisotropicEntireToLp {d : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j) :
    Dense (Set.range (anisotropicEntireToLp (b := b) ha)) := by
  let c : Fin d → ℝ := fun j ↦ (a j + b j) / 2
  have hc (j : Fin d) : 0 < c j := by dsimp [c]; linarith [ha j, hab j]
  let s : Fin d → ℝ := fun j ↦ Real.sqrt (2 * c j)
  have hs (j : Fin d) : s j ≠ 0 := (Real.sqrt_pos.mpr (by linarith [hc j])).ne'
  let φEquiv : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.piCongrRight fun j ↦ LinearEquiv.smulOfNeZero ℝ ℝ (s j) (hs j)
  have hφ_meas : Measurable (φEquiv : (Fin d → ℝ) → (Fin d → ℝ)) :=
    (continuous_pi fun j ↦ continuous_const.mul (continuous_apply j)).measurable
  have hψ_meas : Measurable (φEquiv.symm : (Fin d → ℝ) → (Fin d → ℝ)) :=
    (continuous_pi fun j ↦ continuous_const.mul (continuous_apply j)).measurable
  have hdet_φ : LinearMap.det (φEquiv : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ≠ 0 :=
    (LinearEquiv.isUnit_det' φEquiv).ne_zero
  have hdet_ψ : LinearMap.det (φEquiv.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ≠ 0 :=
    (LinearEquiv.isUnit_det' φEquiv.symm).ne_zero
  let ν : Measure (Fin d → ℝ) := Measure.pi fun _ ↦ volume
  have hvol_eq : (volume : Measure (Fin d → ℝ)) = ν := volume_pi
  have hmap_φ : (volume : Measure (Fin d → ℝ)).map φEquiv =
      ENNReal.ofReal |(LinearMap.det (φEquiv : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))⁻¹| • ν := by
    rw [← hvol_eq]
    exact Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hdet_φ volume
  have hmap_ψ : ν.map φEquiv.symm =
      ENNReal.ofReal |(LinearMap.det (φEquiv.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))⁻¹| •
        (volume : Measure (Fin d → ℝ)) := by
    rw [← hvol_eq]
    exact Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hdet_ψ volume
  let E : Lp ℂ 2 ν ≃L[ℂ] Lp ℂ 2 (volume : Measure (Fin d → ℝ)) :=
    Lp.compEquivOfMapLeSmul ℂ hφ_meas ENNReal.ofReal_ne_top hmap_φ.le
      hψ_meas ENNReal.ofReal_ne_top hmap_ψ.le φEquiv.left_inv φEquiv.right_inv
  let B := TauCeti.hermiteFunctionPiBasis ℂ (Fin d)
  have hEB_mem (k : Fin d → ℕ) :
      E (B k) ∈ LinearMap.range (anisotropicEntireToLp (b := b) ha) := by
    refine ⟨⟨scaledHermiteEntire c k, scaledHermiteEntire_mem_anisotropicEntireSubmodule hab k⟩, ?_⟩
    apply Lp.ext
    have hqmp : QuasiMeasurePreserving (φEquiv : (Fin d → ℝ) → (Fin d → ℝ)) volume ν :=
      QuasiMeasurePreserving.of_map_le_smul hφ_meas hmap_φ.le
    have hB_ae : (fun x : Fin d → ℝ ↦ B k (φEquiv x)) =ᵐ[volume]
        fun x : Fin d → ℝ ↦ ∏ j, ((TauCeti.hermiteFunction (k j) (s j * x j) : ℝ) : ℂ) := by
      filter_upwards [hqmp.ae_eq_comp (TauCeti.coeFn_hermiteFunctionPiBasis ℂ (Fin d) k)]
        with x hx
      have harg (j : Fin d) : φEquiv x j = s j * x j := by
        simp [φEquiv]
      have hcoe (r : ℝ) : algebraMap ℝ ℂ r = (r : ℂ) := by simp
      change (TauCeti.hermiteFunctionPiBasis ℂ (Fin d) k) (φEquiv x) = _
      simpa only [Function.comp_def, hcoe, harg] using hx
    have hE_ae : ⇑(E (B k)) =ᵐ[volume] fun x ↦ B k (φEquiv x) := by
      rw [show E (B k) = Lp.compOfMapLeSmul ℂ hφ_meas ENNReal.ofReal_ne_top hmap_φ.le (B k) from
        Lp.compEquivOfMapLeSmul_apply ..]
      exact Lp.coeFn_compOfMapLeSmul hφ_meas ENNReal.ofReal_ne_top hmap_φ.le (B k)
    filter_upwards [coeFn_anisotropicEntireToLp ha
        ⟨scaledHermiteEntire c k, scaledHermiteEntire_mem_anisotropicEntireSubmodule hab k⟩,
      hE_ae, hB_ae] with x hrest hEx hBx
    rw [hrest, realRestriction_scaledHermiteEntire (fun j ↦ (hc j).le) k x, hEx, hBx]
  have hspan_le : (E '' (Submodule.span ℂ (Set.range B) : Set (Lp ℂ 2 ν))) ⊆
      Set.range (anisotropicEntireToLp (b := b) ha) := by
    rintro _ ⟨v, hv, rfl⟩
    change E v ∈ (LinearMap.range (anisotropicEntireToLp (b := b) ha) : Set _)
    induction hv using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨k, rfl⟩
      exact hEB_mem k
    | zero =>
      rw [map_zero]
      exact (LinearMap.range (anisotropicEntireToLp (b := b) ha)).zero_mem
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      rw [map_add]
      exact (LinearMap.range (anisotropicEntireToLp (b := b) ha)).add_mem ih₁ ih₂
    | smul α u _ ih =>
      rw [map_smul]
      exact (LinearMap.range (anisotropicEntireToLp (b := b) ha)).smul_mem α ih
  have hdense_B : Dense (Submodule.span ℂ (Set.range B) : Set (Lp ℂ 2 ν)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr B.dense_span
  have hdense_EB : Dense (E '' (Submodule.span ℂ (Set.range B) : Set (Lp ℂ 2 ν))) :=
    E.surjective.denseRange.dense_image E.continuous hdense_B
  exact hdense_EB.mono hspan_le

/-- Submodule closure formulation of $L^2(\mathbb{R}^d)$ density: for `0 < a < b` coordinatewise,
the topological closure of `LinearMap.range (anisotropicEntireToLp ha)` is `⊤`. -/
theorem topologicalClosure_range_anisotropicEntireToLp {d : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ j, 0 < a j) (hab : ∀ j, a j < b j) :
    (LinearMap.range (anisotropicEntireToLp (b := b) ha)).topologicalClosure = ⊤ :=
  Submodule.dense_iff_topologicalClosure_eq_top.mp (dense_range_anisotropicEntireToLp ha hab)

end RealRestrictionAndLp

/-! ### 5. Non-Vacuity, Strict Inclusion, and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Whenever `a ≤ b` coordinatewise, the complex vector space `anisotropicEntireSubmodule a b`
is nontrivial. -/
theorem nontrivial_anisotropicEntireSubmodule {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ j, a j ≤ b j) : Nontrivial (anisotropicEntireSubmodule a b) := by
  obtain ⟨F, hF, hne⟩ := exists_memAnisotropicEntire_ne_zero hab
  exact ⟨⟨F, mem_anisotropicEntireSubmodule.mpr hF⟩, 0, fun heq ↦ hne (congr_arg Subtype.val heq)⟩

/-- Typeclass witness of nontriviality for `anisotropicEntireSubmodule a b` under
`[Fact (∀ j, a j ≤ b j)]`. -/
scoped instance instNontrivialAnisotropicEntireSubmodule {d : ℕ} (a b : Fin d → ℝ)
    [hab : Fact (∀ j, a j ≤ b j)] : Nontrivial (anisotropicEntireSubmodule a b) :=
  nontrivial_anisotropicEntireSubmodule hab.out

/-- Whenever `0 ≤ b` coordinatewise, the complex vector space `quadraticEntireSubmodule b` is
nontrivial. -/
theorem nontrivial_quadraticEntireSubmodule {d : ℕ} {b : Fin d → ℝ}
    (hb : ∀ j, 0 ≤ b j) : Nontrivial (quadraticEntireSubmodule b) := by
  refine ⟨⟨1, mem_quadraticEntireSubmodule.mpr ?_⟩, 0, fun heq ↦ ?_⟩
  · refine ⟨differentiable_const 1, 1, zero_lt_one, fun z ↦ ?_⟩
    rw [Pi.one_apply, norm_one, one_mul]
    exact Real.one_le_exp (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hb j) (sq_nonneg _))
  · have h0 : (1 : (Fin d → ℂ) → ℂ) 0 = 0 := congr_fun (congr_arg Subtype.val heq) 0
    exact one_ne_zero h0

/-- Typeclass witness of nontriviality for `quadraticEntireSubmodule b` under
`[Fact (∀ j, 0 ≤ b j)]`. -/
scoped instance instNontrivialQuadraticEntireSubmodule {d : ℕ} (b : Fin d → ℝ)
    [hb : Fact (∀ j, 0 ≤ b j)] : Nontrivial (quadraticEntireSubmodule b) :=
  nontrivial_quadraticEntireSubmodule hb.out

/-- Negative witness for `MemAnisotropicEntire`: if `0 < a j₀` at some coordinate `j₀ : Fin d`,
the nonzero constant function `1` does not belong to `MemAnisotropicEntire a b`, because it fails
to decay along the `j₀`-th real axis. -/
theorem not_memAnisotropicEntire_const_one {d : ℕ} {a b : Fin d → ℝ} {j₀ : Fin d}
    (ha₀ : 0 < a j₀) : ¬ MemAnisotropicEntire a b (1 : (Fin d → ℂ) → ℂ) := by
  rw [memAnisotropicEntire_def]
  rintro ⟨_, C, _, hbound⟩
  have hle (t : ℝ) (ht : 0 ≤ t) : (1 : ℝ) ≤ C * Real.exp (-a j₀ * t) := by
    have hb := hbound (Function.update 0 j₀ (Real.sqrt t)) 0
    have hsum : ∑ j, (-a j * (Function.update (0 : Fin d → ℝ) j₀ (Real.sqrt t) j) ^ 2 +
        b j * (0 : Fin d → ℝ) j ^ 2) = -a j₀ * t := by
      rw [Finset.sum_eq_single j₀]
      · simp [Real.sq_sqrt ht]
      · intro j _ hj; simp [Function.update_of_ne hj]
      · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
    rw [hsum] at hb
    simpa only [Pi.one_apply, norm_one] using hb
  have htend : Tendsto (fun t : ℝ ↦ C * Real.exp (-a j₀ * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (neg_lt_zero.mpr ha₀))).const_mul C
  have h10 : (1 : ℝ) ≤ 0 :=
    ge_of_tendsto htend (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hle t ht)
  linarith

/-- **Strict inclusion $\mathcal{O}_a^b(\mathbb{C}^d) \subsetneq \mathcal{O}^b(\mathbb{C}^d)$** in
positive dimension (`[NeZero d]`): when `0 < a` and `0 ≤ b` coordinatewise,
`anisotropicEntireSubmodule a b < quadraticEntireSubmodule b`, witnessed by the constant function
`1`. -/
theorem anisotropicEntireSubmodule_lt_quadraticEntireSubmodule {d : ℕ} [NeZero d]
    {a b : Fin d → ℝ} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 ≤ b j) :
    anisotropicEntireSubmodule a b < quadraticEntireSubmodule b := by
  refine lt_of_le_not_ge
    (anisotropicEntireSubmodule_le_quadraticEntireSubmodule fun j ↦ by linarith [ha j, hb j])
    fun hge ↦ not_memAnisotropicEntire_const_one (ha 0)
      (mem_anisotropicEntireSubmodule.mp (hge (mem_quadraticEntireSubmodule.mpr ?_)))
  refine ⟨differentiable_const 1, 1, zero_lt_one, fun z ↦ ?_⟩
  rw [Pi.one_apply, norm_one, one_mul]
  exact Real.one_le_exp (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hb j) (sq_nonneg _))

/-- Cubic-exponential negative witness for `MemQuadraticEntire`: for any coordinate `j₀ : Fin d`
and any weight `b : Fin d → ℝ`, the entire function `z ↦ Complex.exp (z j₀ ^ 3)` of order `3` does
not belong to `MemQuadraticEntire b`. -/
theorem not_memQuadraticEntire_exp_cube {d : ℕ} (b : Fin d → ℝ) (j₀ : Fin d) :
    Differentiable ℂ (fun z : Fin d → ℂ ↦ Complex.exp (z j₀ ^ 3)) ∧
      ¬ MemQuadraticEntire b (fun z : Fin d → ℂ ↦ Complex.exp (z j₀ ^ 3)) := by
  refine ⟨((differentiable_apply j₀).pow 3).cexp, ?_⟩
  rw [memQuadraticEntire_def]
  rintro ⟨_, C, hC, hbound⟩
  let t : ℝ := max 1 (|b j₀| + max 0 (Real.log C) + 2)
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hb_t := hbound (Function.update 0 j₀ (t : ℂ))
  have hsum : ∑ j, b j * ‖Function.update (0 : Fin d → ℂ) j₀ (t : ℂ) j‖ ^ 2 = b j₀ * t ^ 2 := by
    rw [Finset.sum_eq_single j₀]
    · simp [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    · intro j _ hj; simp [Function.update_of_ne hj]
    · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
  have hnorm_lhs : ‖Complex.exp ((Function.update (0 : Fin d → ℂ) j₀ (t : ℂ) j₀) ^ 3)‖ =
      Real.exp (t ^ 3) := by
    rw [Function.update_self, show ((t : ℂ) ^ 3) = ((t ^ 3 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal]
  rw [hnorm_lhs, hsum, ← Real.exp_log hC, ← Real.exp_add, Real.exp_le_exp] at hb_t
  have hlin : |b j₀| + max 0 (Real.log C) + 2 ≤ t := le_max_right _ _
  have hlog : Real.log C ≤ max 0 (Real.log C) := le_max_right _ _
  have hmax0 : 0 ≤ max 0 (Real.log C) := le_max_left _ _
  have hb_abs : b j₀ ≤ |b j₀| := le_abs_self (b j₀)
  have hb_sq : b j₀ * t ^ 2 ≤ |b j₀| * t ^ 2 :=
    mul_le_mul_of_nonneg_right hb_abs (sq_nonneg t)
  nlinarith [sq_nonneg (t - 1)]

/-- Sharpness witness for the hypothesis `0 ≤ a j₀` in
`anisotropicEntireSubmodule_eq_bot_of_lt_zero`: when both `a` and `b` are `-1` coordinatewise,
`b < 0` holds, yet `anisotropicEntireSubmodule (-1) (-1)` is nontrivial because
`anisotropicGaussian (-1)` belongs to it and is nonzero. -/
theorem anisotropicEntireSubmodule_ne_bot_of_neg_neg (d : ℕ) :
    anisotropicEntireSubmodule (fun _ : Fin d ↦ (-1 : ℝ)) (fun _ ↦ (-1 : ℝ)) ≠ ⊥ := by
  intro hbot
  have hmem : anisotropicGaussian (fun _ : Fin d ↦ (-1 : ℝ)) ∈
      anisotropicEntireSubmodule (fun _ : Fin d ↦ (-1 : ℝ)) (fun _ ↦ (-1 : ℝ)) :=
    mem_anisotropicEntireSubmodule.mpr (memAnisotropicEntire_anisotropicGaussian _)
  rw [hbot, Submodule.mem_bot] at hmem
  exact anisotropicGaussian_ne_zero _ hmem

end Witnesses

end Papers.arxiv_2209_11127
