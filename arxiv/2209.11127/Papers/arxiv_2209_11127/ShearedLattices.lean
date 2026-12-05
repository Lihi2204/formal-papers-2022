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

public import Papers.arxiv_2209_11127.ChirpGaussianDeformed

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Sheared Square-Root Lattices, Critical Cubic Root, and Erratum Witness

This module completes the formalization of Section 4 (`\label{sec4}`, lines 725–803) of Philipp
Grohs and Lukas Liehr, *Phaseless sampling on square-root lattices* (`arXiv:2209.11127`) on top of
`Papers.«arxiv-2209.11127».ChirpGaussianDeformed`, establishing:
1. Planar horizontal shear matrices $A_\sigma = \begin{pmatrix} 1 & \sigma \\ 0 & 1
   \end{pmatrix} \in \mathrm{SL}_2(\mathbb{R})$, their group laws and pullback invariants, the
   unique positive root `shearCriticalRoot` of $r^3 + r = 1$ ($0.68 < r < 0.69$) characterizing
   $(1 + \sigma^2)^{-1} - |\sigma| > 0$, sharp $|\sigma| < 1$ and $(-r, r)$ shear uniqueness, the
   concrete $\sigma = 1/2$ specialization, and unconditional shear uniqueness for all
   $\sigma \in \mathbb{R}$.
2. A compiling rational counterexample in $\mathrm{SL}_2(\mathbb{R})$ refuting the literal formula
   in `\label{gen}`, together with a positive non-rectangular sheared non-vacuity witness at
   $\sigma = 1/2$.

## Main declarations

- **Sheared square-root lattices and critical cubic root**:
  `Papers.«arxiv-2209.11127».sl2Shear`, `Papers.«arxiv-2209.11127».sl2Shear_def`,
  `Papers.«arxiv-2209.11127».sl2Shear_zero`, `Papers.«arxiv-2209.11127».sl2Shear_add`,
  `Papers.«arxiv-2209.11127».sl2Shear_neg`,
  `Papers.«arxiv-2209.11127».sl2PullbackWidth_sl2Shear`,
  `Papers.«arxiv-2209.11127».sl2PullbackShear_sl2Shear`,
  `Papers.«arxiv-2209.11127».shearCriticalRoot`,
  `Papers.«arxiv-2209.11127».shearCriticalRoot_spec`,
  `Papers.«arxiv-2209.11127».shearCriticalRoot_bounds`,
  `Papers.«arxiv-2209.11127».inv_one_add_sq_sub_abs_pos_iff_mem_Ioo_shearCriticalRoot`,
  `Papers.«arxiv-2209.11127».norm_stft_eqOn_sl2Shear_of_abs_lt_one_iff_lpPhaseEquiv`,
  `Papers.«arxiv-2209.11127».norm_stft_eqOn_sl2Shear_of_mem_Ioo_shearCriticalRoot_iff_lpPhaseEquiv`,
  `Papers.«arxiv-2209.11127».norm_stft_eqOn_sl2Shear_half_iff_lpPhaseEquiv`,
  `Papers.«arxiv-2209.11127».norm_stft_eqOn_sl2Shear_unconditional_iff_lpPhaseEquiv`.
- **Erratum counterexample and non-vacuity witness**:
  `Papers.«arxiv-2209.11127».exists_sl2_literal_bound_not_lpPhaseEquiv`,
  `Papers.«arxiv-2209.11127».exists_ne_norm_stft_sl2Shear_half_eqOn_and_lpPhaseEquiv`.

## Source correspondence

In `main.tex` (Section 4, `\label{sec4}`, lines 725–803):
- `\label{gen}` and `\eqref{bound_cond}` erratum refutation (lines 727–770):
  `exists_sl2_literal_bound_not_lpPhaseEquiv`.
- Sheared square-root lattices (lines 790–803):
  `sl2Shear`, `shearCriticalRoot`, `shearCriticalRoot_bounds`,
  `inv_one_add_sq_sub_abs_pos_iff_mem_Ioo_shearCriticalRoot`,
  `norm_stft_eqOn_sl2Shear_of_abs_lt_one_iff_lpPhaseEquiv`,
  `norm_stft_eqOn_sl2Shear_of_mem_Ioo_shearCriticalRoot_iff_lpPhaseEquiv`,
  `norm_stft_eqOn_sl2Shear_half_iff_lpPhaseEquiv`,
  `norm_stft_eqOn_sl2Shear_unconditional_iff_lpPhaseEquiv`,
  `exists_ne_norm_stft_sl2Shear_half_eqOn_and_lpPhaseEquiv`.

## Formalization notes

In `main.tex` (lines 727–770, `\label{gen}` and
`\eqref{bound_cond}`), three algebraic slips combine so that the literal statement is false on
$\mathrm{SL}_2(\mathbb{R})$:
1. Pulling back sampling on $\alpha S(\sqrt{\mathbb{Z}})^2$ to $\alpha(\sqrt{\mathbb{Z}})^2$ uses
   the inverse metaplectic operator $U^{-1}$, replacing
   $S = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ by
   $S^{-1} = \begin{pmatrix} d & -b \\ -c & a \end{pmatrix}$ and yielding chirp parameter
   $(b^2 + d^2)^{-1}(1 + i(ab + cd))$ rather than $(a^2 + b^2)^{-1}(1 + i(ac + bd))$ (note that
   for the shear $A_\sigma$ in line 800, both $a^2 + b^2$ and $b^2 + d^2$ equal $1 + \sigma^2$).
2. In line 763, expanding $-\pi p (x + iy)^2 (1 + i(ab + cd))$ gives cross-term
   $2 \pi x y \, p |ab + cd|$, whereas line 733 omits the factor $p$ from $q = |ac + bd|$ (valid as
   an upper bound when $p \le 1$, i.e. $b^2 + d^2 \ge 1$, but invalid when $b^2 + d^2 < 1$).
3. Inheriting the subscript/superscript swap of `\label{thm:main_result}` (Erratum #1),
   `\eqref{bound_cond}` (line 737) writes $\min\{1/\sqrt{p - q}, \sqrt{p + q}\}$ instead of
   $\min\{1/\sqrt{p + q}, \sqrt{p - q}\}$.
`Papers.«arxiv-2209.11127».exists_sl2_literal_bound_not_lpPhaseEquiv` constructs an explicit
rational matrix $S \in \mathrm{SL}_2(\mathbb{R})$ with $a^2 + c^2 = b^2 + d^2$ satisfying
$p_{\mathrm{lit}} > 0$, $q_{\mathrm{lit}} > 0$, $p_{\mathrm{lit}} - q_{\mathrm{lit}} > 0$, and step
size $\alpha = 2$ strictly below the literal bound in `\eqref{bound_cond}`, together with signals
$f, h \in L^2(\mathbb{R})$ having equal STFT magnitudes on $2 S(\sqrt{\mathbb{Z}})^2$ while
`¬ Gabor.LpPhaseEquiv f h`.
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Real Set Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate NNReal Matrix

namespace Papers.arxiv_2209_11127

/-! ### 1. Sheared Square-Root Lattices and Critical Cubic Root -/

section ShearedLattices

/-- Planar horizontal shear matrix
$A_\sigma = \begin{pmatrix} 1 & \sigma \\ 0 & 1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{R})$. -/
def sl2Shear (σ : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![1, σ], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩

/-- Definitional formula for `sl2Shear`. -/
theorem sl2Shear_def (σ : ℝ) :
    (sl2Shear σ : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, σ], ![0, 1]] := rfl

@[simp, grind =]
theorem sl2Shear_zero : sl2Shear 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2Shear_def]

@[simp, grind =]
theorem sl2Shear_add (σ₁ σ₂ : ℝ) :
    sl2Shear (σ₁ + σ₂) = sl2Shear σ₁ * sl2Shear σ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Shear_def, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

@[simp, grind =]
theorem sl2Shear_neg (σ : ℝ) : sl2Shear (-σ) = (sl2Shear σ)⁻¹ := by
  refine mul_eq_one_iff_eq_inv.mp ?_
  rw [← sl2Shear_add, neg_add_cancel, sl2Shear_zero]

@[simp, grind =]
theorem sl2PullbackWidth_sl2Shear (σ : ℝ) :
    sl2PullbackWidth (sl2Shear σ) = (1 + σ ^ 2)⁻¹ := by
  rw [sl2PullbackWidth_def]
  have h01 : sl2Shear σ 0 1 = σ := rfl
  have h11 : sl2Shear σ 1 1 = 1 := rfl
  rw [h01, h11, one_pow, add_comm]

@[simp, grind =]
theorem sl2PullbackShear_sl2Shear (σ : ℝ) :
    sl2PullbackShear (sl2Shear σ) = |σ| / (1 + σ ^ 2) := by
  rw [sl2PullbackShear_def, sl2PullbackWidth_sl2Shear]
  have h00 : sl2Shear σ 0 0 = 1 := rfl
  have h01 : sl2Shear σ 0 1 = σ := rfl
  have h10 : sl2Shear σ 1 0 = 0 := rfl
  have h11 : sl2Shear σ 1 1 = 1 := rfl
  rw [h00, h01, h10, h11, one_mul, zero_mul, add_zero, inv_mul_eq_div]

/-- Unconditional sharp shear uniqueness (`|σ| < 1`): for every `σ : ℝ` with `|σ| < 1` and step
size `0 < α < (1 / √(2πe)) * min (√((1 + σ²) / (1 + |σ|))) (√((1 - |σ|) / (1 + σ²)))`,
Gaussian STFT magnitudes on `sl2SquareRootLattice α (sl2Shear σ)` determine signals in `L²(ℝ)`
up to global phase. -/
theorem norm_stft_eqOn_sl2Shear_of_abs_lt_one_iff_lpPhaseEquiv {σ : ℝ} (hσ : |σ| < 1)
    {α : ℝ} (hα : 0 < α)
    (hα_lt : α < (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) *
      min (Real.sqrt ((1 + σ ^ 2) / (1 + |σ|))) (Real.sqrt ((1 - |σ|) / (1 + σ ^ 2))))
    (f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    (∀ z ∈ sl2SquareRootLattice α (sl2Shear σ),
      ‖Gabor.Euclidean.stft (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) f
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖ =
        ‖Gabor.Euclidean.stft (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) h
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖) ↔
      Gabor.LpPhaseEquiv f h := by
  have hpq : 0 < sl2PullbackWidth (sl2Shear σ) - sl2PullbackShear (sl2Shear σ) := by
    rw [sl2PullbackWidth_sub_sl2PullbackShear_pos_iff]
    have h00 : sl2Shear σ 0 0 = 1 := rfl
    have h01 : sl2Shear σ 0 1 = σ := rfl
    have h10 : sl2Shear σ 1 0 = 0 := rfl
    have h11 : sl2Shear σ 1 1 = 1 := rfl
    simpa [h00, h01, h10, h11] using hσ
  refine norm_stft_eqOn_sl2SquareRootLattice_iff_lpPhaseEquiv (sl2Shear σ) hpq hα ?_ f h
  have h1 : 1 / Real.sqrt (sl2PullbackWidth (sl2Shear σ) + sl2PullbackShear (sl2Shear σ)) =
      Real.sqrt ((1 + σ ^ 2) / (1 + |σ|)) := by
    rw [sl2PullbackWidth_sl2Shear, sl2PullbackShear_sl2Shear, one_div, ← Real.sqrt_inv]
    congr 1
    have hden : 0 < 1 + σ ^ 2 := by positivity
    have hnum : 0 < 1 + |σ| := by positivity
    rw [inv_eq_one_div]
    field_simp [hden.ne', hnum.ne']
  have h2 : Real.sqrt (sl2PullbackWidth (sl2Shear σ) - sl2PullbackShear (sl2Shear σ)) =
      Real.sqrt ((1 - |σ|) / (1 + σ ^ 2)) := by
    rw [sl2PullbackWidth_sl2Shear, sl2PullbackShear_sl2Shear]
    congr 1
    have hden : 0 < 1 + σ ^ 2 := by positivity
    rw [inv_eq_one_div]
    field_simp [hden.ne']
  rwa [h1, h2]

private lemma strictMonoOn_cubic_add_id :
    StrictMonoOn (fun x : ℝ ↦ x ^ 3 + x) (Ici 0) := by
  intro x hx y hy hxy
  have h1 : x ^ 3 < y ^ 3 := pow_lt_pow_left₀ hxy hx (by norm_num)
  linarith

/-- Unique positive real root `r` of the cubic $r^3 + r = 1$ (`0.68 < r < 0.69`), characterizing
the paper's shear condition `(1 + σ²)⁻¹ - |σ| > 0`. -/
def shearCriticalRoot : ℝ :=
  Classical.choose <|
    (intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
      (by fun_prop : ContinuousOn (fun x : ℝ ↦ x ^ 3 + x) (Icc 0 1)))
      (by norm_num : (1 : ℝ) ∈ Icc ((0 : ℝ) ^ 3 + 0) ((1 : ℝ) ^ 3 + 1))

/-- Defining properties of `shearCriticalRoot`: `0 ≤ r ≤ 1` and `r^3 + r = 1`. -/
theorem shearCriticalRoot_spec :
    shearCriticalRoot ∈ Icc (0 : ℝ) 1 ∧ shearCriticalRoot ^ 3 + shearCriticalRoot = 1 :=
  Classical.choose_spec <|
    (intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
      (by fun_prop : ContinuousOn (fun x : ℝ ↦ x ^ 3 + x) (Icc 0 1)))
      (by norm_num : (1 : ℝ) ∈ Icc ((0 : ℝ) ^ 3 + 0) ((1 : ℝ) ^ 3 + 1))

/-- Explicit numerical enclosure `0.68 < shearCriticalRoot ∧ shearCriticalRoot < 0.69` for the
unique positive root of `r^3 + r = 1`. -/
theorem shearCriticalRoot_bounds :
    (0.68 : ℝ) < shearCriticalRoot ∧ shearCriticalRoot < (0.69 : ℝ) := by
  obtain ⟨hr_mem, hr_eq⟩ := shearCriticalRoot_spec
  constructor
  · by_contra hle
    push Not at hle
    have hle' : shearCriticalRoot ^ 3 + shearCriticalRoot ≤ (0.68 : ℝ) ^ 3 + 0.68 :=
      strictMonoOn_cubic_add_id.monotoneOn hr_mem.1 (by norm_num) hle
    rw [hr_eq] at hle'
    norm_num at hle'
  · by_contra hge
    push Not at hge
    have hge' : (0.69 : ℝ) ^ 3 + 0.69 ≤ shearCriticalRoot ^ 3 + shearCriticalRoot :=
      strictMonoOn_cubic_add_id.monotoneOn (by norm_num) hr_mem.1 hge
    rw [hr_eq] at hge'
    norm_num at hge'

/-- Exact equivalence `(1 + σ²)⁻¹ - |σ| > 0 ↔ σ ∈ Ioo (-shearCriticalRoot) shearCriticalRoot`. -/
theorem inv_one_add_sq_sub_abs_pos_iff_mem_Ioo_shearCriticalRoot (σ : ℝ) :
    0 < (1 + σ ^ 2)⁻¹ - |σ| ↔ σ ∈ Ioo (-shearCriticalRoot) shearCriticalRoot := by
  have hden : 0 < 1 + σ ^ 2 := by positivity
  have h1 : 0 < (1 + σ ^ 2)⁻¹ - |σ| ↔ |σ| ^ 3 + |σ| < 1 := by
    rw [sub_pos, inv_eq_one_div, lt_div_iff₀ hden, ← sq_abs σ]
    constructor <;> intro h <;> linarith
  have hmem := shearCriticalRoot_spec.1
  have hr_eq := shearCriticalRoot_spec.2
  have h2 : |σ| ^ 3 + |σ| < 1 ↔ |σ| < shearCriticalRoot := by
    rw [← hr_eq]
    exact strictMonoOn_cubic_add_id.lt_iff_lt (abs_nonneg σ) hmem.1
  rw [h1, h2, abs_lt, mem_Ioo]

/-- **Sheared square-root lattice uniqueness on `Ioo (-r) r`**:
whenever `σ ∈ Ioo (-shearCriticalRoot) shearCriticalRoot` and
`0 < α < (1 / √(2πe)) * min (1 / √((1 + σ²)⁻¹ + |σ|)) (√((1 + σ²)⁻¹ - |σ|))`, Gaussian STFT
magnitudes on `sl2SquareRootLattice α (sl2Shear σ)` determine signals in `L²(ℝ)` up to global
phase. -/
theorem norm_stft_eqOn_sl2Shear_of_mem_Ioo_shearCriticalRoot_iff_lpPhaseEquiv
    {σ : ℝ} (hσ : σ ∈ Ioo (-shearCriticalRoot) shearCriticalRoot) {α : ℝ} (hα : 0 < α)
    (hα_lt : α < (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) *
      min (1 / Real.sqrt ((1 + σ ^ 2)⁻¹ + |σ|)) (Real.sqrt ((1 + σ ^ 2)⁻¹ - |σ|)))
    (f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    (∀ z ∈ sl2SquareRootLattice α (sl2Shear σ),
      ‖Gabor.Euclidean.stft (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) f
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖ =
        ‖Gabor.Euclidean.stft (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) h
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖) ↔
      Gabor.LpPhaseEquiv f h := by
  have hpq₀ : 0 < (sl2Shear σ 0 1 ^ 2 + sl2Shear σ 1 1 ^ 2)⁻¹ -
      |sl2Shear σ 0 0 * sl2Shear σ 0 1 + sl2Shear σ 1 0 * sl2Shear σ 1 1| := by
    have h00 : sl2Shear σ 0 0 = 1 := rfl
    have h01 : sl2Shear σ 0 1 = σ := rfl
    have h10 : sl2Shear σ 1 0 = 0 := rfl
    have h11 : sl2Shear σ 1 1 = 1 := rfl
    rw [h00, h01, h10, h11, one_mul, zero_mul, add_zero, one_pow, add_comm]
    exact (inv_one_add_sq_sub_abs_pos_iff_mem_Ioo_shearCriticalRoot σ).mpr hσ
  have hcol : 1 ≤ sl2Shear σ 0 1 ^ 2 + sl2Shear σ 1 1 ^ 2 := by
    have h01 : sl2Shear σ 0 1 = σ := rfl
    have h11 : sl2Shear σ 1 1 = 1 := rfl
    rw [h01, h11, one_pow]
    linarith [sq_nonneg σ]
  refine norm_stft_eqOn_sl2SquareRootLattice_of_colNorm_ge_one_iff_lpPhaseEquiv (sl2Shear σ)
    hcol hpq₀ hα ?_ f h
  have h00 : sl2Shear σ 0 0 = 1 := rfl
  have h01 : sl2Shear σ 0 1 = σ := rfl
  have h10 : sl2Shear σ 1 0 = 0 := rfl
  have h11 : sl2Shear σ 1 1 = 1 := rfl
  simpa [h00, h01, h10, h11, add_comm] using hα_lt

/-- **Concrete `σ = 1/2` shear specialization**: for
`0 < α < (1 / √(2πe)) * √(3 / 10)` (hence e.g. `α = 1 / 10`), Gaussian STFT magnitudes on
`sl2SquareRootLattice α (sl2Shear (1 / 2))` determine signals in `L²(ℝ)` up to global phase. -/
theorem norm_stft_eqOn_sl2Shear_half_iff_lpPhaseEquiv {α : ℝ} (hα : 0 < α)
    (hα_lt : α < (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) * Real.sqrt (3 / 10))
    (f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    (∀ z ∈ sl2SquareRootLattice α (sl2Shear (1 / 2)),
      ‖Gabor.Euclidean.stft (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) f
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖ =
        ‖Gabor.Euclidean.stft (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) h
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖) ↔
      Gabor.LpPhaseEquiv f h := by
  have hhalf : |(1 / 2 : ℝ)| < 1 := by norm_num
  refine norm_stft_eqOn_sl2Shear_of_abs_lt_one_iff_lpPhaseEquiv hhalf hα ?_ f h
  have hnum1 : (1 + (1 / 2 : ℝ) ^ 2) / (1 + |(1 / 2 : ℝ)|) = (5 / 6 : ℝ) := by norm_num
  have hnum2 : (1 - |(1 / 2 : ℝ)|) / (1 + (1 / 2 : ℝ) ^ 2) = (2 / 5 : ℝ) := by norm_num
  rw [hnum1, hnum2, min_eq_right (Real.sqrt_le_sqrt (by norm_num))]
  exact lt_of_lt_of_le hα_lt
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by norm_num)) (by positivity))

/-- **Unconditional sheared square-root lattice uniqueness**: for *every* `σ : ℝ` (including
large shears `|σ| ≥ 1`) and `0 < α < sl2UnconditionalStepBound (sl2Shear σ)`, Gaussian STFT
magnitudes on `sl2SquareRootLattice α (sl2Shear σ)` determine signals in `L²(ℝ)` up to global
phase. -/
theorem norm_stft_eqOn_sl2Shear_unconditional_iff_lpPhaseEquiv (σ : ℝ) {α : ℝ} (hα : 0 < α)
    (hα_lt : α < sl2UnconditionalStepBound (sl2Shear σ))
    (f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :
    (∀ z ∈ sl2SquareRootLattice α (sl2Shear σ),
      ‖Gabor.Euclidean.stft (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) f
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖ =
        ‖Gabor.Euclidean.stft (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) h
          (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖) ↔
      Gabor.LpPhaseEquiv f h :=
  norm_stft_eqOn_sl2SquareRootLattice_unconditional_iff_lpPhaseEquiv (sl2Shear σ) hα hα_lt f h

end ShearedLattices

/-! ### 2. Erratum Counterexample and Non-Vacuity Witness -/

section Witnesses

private lemma stft_chirpGaussianOneLp_right {γ α : ℂ} (hγ : 0 < γ.re) (hα : 0 < α.re)
    (x ω : Fin 1 → ℝ) :
    Gabor.Euclidean.stft (chirpGaussianOneLp hγ) (chirpGaussianOneLp hα)
        (WithLp.toLp 2 x) (WithLp.toLp 2 ω) =
      ((2 * γ.re) ^ (1 / 4 : ℝ) : ℝ) * ((2 * α.re) ^ (1 / 4 : ℝ) : ℝ) *
        ((α + star γ)⁻¹) ^ (1 / 2 : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * star γ * (x 0 : ℂ) ^ 2 +
          (Real.pi : ℂ) * (star γ * (x 0 : ℂ) - Complex.I * (ω 0 : ℂ)) ^ 2 / (α + star γ)) := by
  rw [chirpGaussianOneLp_def, chirpGaussianOneLp_def,
    Gabor.Euclidean.stft_toLp_eq_stftFun (memLp_chirpGaussianOneFun hγ)
      (memLp_chirpGaussianOneFun hα),
    Gabor.Euclidean.stftFun_apply]
  let bq : ℂ := -(Real.pi : ℂ) * (α + star γ)
  let cq : ℂ := 2 * (Real.pi : ℂ) * (star γ * (x 0 : ℂ) - Complex.I * (ω 0 : ℂ))
  let dq : ℂ := -(Real.pi : ℂ) * star γ * (x 0 : ℂ) ^ 2
  have hbq_re : bq.re < 0 := by
    have h1 : (-(Real.pi : ℂ) * (α + star γ)).re = -Real.pi * (α.re + γ.re) := by
      rw [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.add_re, Complex.star_def, Complex.conj_re]
      ring
    rw [show bq = -(Real.pi : ℂ) * (α + star γ) from rfl, h1]
    nlinarith [Real.pi_pos]
  have hden : α + star γ ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre; linarith
  let e1 : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hint_eq : (∫ t : EuclideanSpace ℝ (Fin 1),
      chirpGaussianOneFun α t *
        star (chirpGaussianOneFun γ (t - WithLp.toLp 2 x)) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪t, WithLp.toLp 2 ω⟫_ℝ : ℂ))) =
      ((((2 * γ.re) ^ (1 / 4 : ℝ) * (2 * α.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ)) *
        ∫ t : EuclideanSpace ℝ (Fin 1),
          Complex.exp (bq * (e1 t : ℂ) ^ 2 + cq * (e1 t : ℂ) + dq) := by
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have he1 : e1 t = t.ofLp 0 := rfl
    have hsub0 : (t - WithLp.toLp 2 x).ofLp 0 = e1 t - x 0 := rfl
    have hstar : star (chirpGaussianOneFun γ (t - WithLp.toLp 2 x)) =
        (((2 * γ.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * star γ * ((e1 t : ℂ) - (x 0 : ℂ)) ^ 2) := by
      rw [chirpGaussianOneFun_apply, star_mul', RCLike.star_def, Complex.conj_ofReal,
        ← Complex.exp_conj, hsub0]
      congr 2; simp only [map_mul, map_neg, Complex.conj_ofReal, map_pow]; push_cast; rfl
    have hinner : (⟪t, WithLp.toLp 2 ω⟫_ℝ : ℂ) = (e1 t : ℂ) * (ω 0 : ℂ) := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]
      have h0 : t.ofLp 0 = e1 t := rfl
      rw [RCLike.inner_apply, conj_trivial, h0]; push_cast; ring
    dsimp only; rw [hstar, hinner, chirpGaussianOneFun_apply]
    have ht0 : t.ofLp 0 = e1 t := rfl; rw [ht0]
    calc ((((2 * α.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(Real.pi : ℂ) * α * (e1 t : ℂ) ^ 2)) *
          ((((2 * γ.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(Real.pi : ℂ) * star γ * ((e1 t : ℂ) - (x 0 : ℂ)) ^ 2)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((e1 t : ℂ) * (ω 0 : ℂ)))
        = (((2 * γ.re) ^ (1 / 4 : ℝ) * (2 * α.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
            (Complex.exp (-(Real.pi : ℂ) * α * (e1 t : ℂ) ^ 2) *
              Complex.exp (-(Real.pi : ℂ) * star γ * ((e1 t : ℂ) - (x 0 : ℂ)) ^ 2) *
              Complex.exp (-2 * Real.pi * Complex.I * ((e1 t : ℂ) * (ω 0 : ℂ)))) := by
          push_cast; ring
      _ = _ := by rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; dsimp [bq, cq, dq]; ring
  rw [hint_eq, (show MeasurePreserving e1 volume volume from
      (volume_preserving_funUnique (Fin 1) ℝ).comp
        (PiLp.volume_preserving_ofLp (ι := Fin 1))).integral_comp e1.measurableEmbedding
      (fun s : ℝ ↦ Complex.exp (bq * (s : ℂ) ^ 2 + cq * (s : ℂ) + dq)),
    integral_cexp_quadratic hbq_re cq dq]
  have hnbq : -bq = (Real.pi : ℂ) * (α + star γ) := by dsimp [bq]; ring
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hnbq]
  have hdiv1 : (Real.pi : ℂ) / ((Real.pi : ℂ) * (α + star γ)) = (α + star γ)⁻¹ := by
    field_simp [hpi_ne, hden]
  have hsq : dq - cq ^ 2 / (4 * bq) =
      -(Real.pi : ℂ) * star γ * (x 0 : ℂ) ^ 2 +
        (Real.pi : ℂ) * (star γ * (x 0 : ℂ) - Complex.I * (ω 0 : ℂ)) ^ 2 / (α + star γ) := by
    dsimp [bq, cq, dq]; field_simp [hpi_ne, hden]; ring
  rw [hsq, hdiv1]; push_cast; ring

private lemma chirpGaussian_interference_im {γ : ℂ} (hγ_re : 0 < γ.re) (hγ_norm : ‖γ‖ = 1)
    (x ω : Fin 1 → ℝ) :
    ((Real.pi : ℂ) * Complex.I * ((1 / (4 * γ.re) : ℝ) : ℂ) * γ *
      (star γ * (x 0 : ℂ) - Complex.I * (ω 0 : ℂ)) ^ 2).im =
      (Real.pi / 4) * ((x 0) ^ 2 - (ω 0) ^ 2) := by
  let r : ℝ := γ.re
  let δ : ℝ := 1 / (4 * r)
  have hr : 0 < r := hγ_re
  have hgs : γ * star γ = (1 : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hγ_norm, one_pow,
      Complex.ofReal_one]
  have hgs2 : γ * (star γ * (x 0 : ℂ) - Complex.I * (ω 0 : ℂ)) ^ 2 =
      star γ * (x 0 : ℂ) ^ 2 - 2 * Complex.I * (x 0 : ℂ) * (ω 0 : ℂ) -
        γ * (ω 0 : ℂ) ^ 2 := by
    calc γ * (star γ * (x 0 : ℂ) - Complex.I * (ω 0 : ℂ)) ^ 2
        = (γ * star γ) * (star γ * (x 0 : ℂ) ^ 2) -
            2 * Complex.I * (γ * star γ) * (x 0 : ℂ) * (ω 0 : ℂ) +
            Complex.I ^ 2 * γ * (ω 0 : ℂ) ^ 2 := by ring
      _ = _ := by rw [hgs, Complex.I_sq]; ring
  have hmul : (Real.pi : ℂ) * Complex.I * (δ : ℂ) * γ *
      (star γ * (x 0 : ℂ) - Complex.I * (ω 0 : ℂ)) ^ 2 =
      ((Real.pi * δ : ℝ) : ℂ) * Complex.I *
        (star γ * (x 0 : ℂ) ^ 2 - 2 * Complex.I * (x 0 : ℂ) * (ω 0 : ℂ) -
          γ * (ω 0 : ℂ) ^ 2) := by
    rw [← hgs2]; push_cast; ring
  change ((Real.pi : ℂ) * Complex.I * (δ : ℂ) * γ *
    (star γ * (x 0 : ℂ) - Complex.I * (ω 0 : ℂ)) ^ 2).im = _
  rw [hmul, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  simp only [mul_zero, zero_mul, sub_zero, mul_one, zero_add]
  have hre_expr : (star γ * (x 0 : ℂ) ^ 2 - 2 * Complex.I * (x 0 : ℂ) * (ω 0 : ℂ) -
      γ * (ω 0 : ℂ) ^ 2).re = r * ((x 0) ^ 2 - (ω 0) ^ 2) := by
    have hsqx : (x 0 : ℂ) ^ 2 = ((x 0 ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    have hsqw : (ω 0 : ℂ) ^ 2 = ((ω 0 ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    have hmid : (2 * Complex.I * (x 0 : ℂ) * (ω 0 : ℂ)).re = 0 := by
      have : 2 * Complex.I * (x 0 : ℂ) * (ω 0 : ℂ) =
          ((2 * x 0 * ω 0 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [Complex.sub_re, Complex.sub_re, hsqx, hsqw, hmid, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    dsimp [r]; ring
  rw [hre_expr]
  have him_c : (((Real.pi * δ : ℝ) : ℂ) * Complex.I).im = Real.pi * δ := by simp
  rw [him_c]; dsimp [δ]; field_simp [hr.ne']

private lemma exists_chirpGaussian_interference_pair {γ : ℂ} (hγ_re : 0 < γ.re)
    (hγ_norm : ‖γ‖ = 1) :
    let δ : ℝ := 1 / (4 * γ.re)
    let E : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℂ := fun x ω ↦
      Complex.exp ((Real.pi : ℂ) * Complex.I * (δ : ℂ) * γ *
        (star γ * (x 0 : ℂ) - Complex.I * (ω 0 : ℂ)) ^ 2)
    ∃ f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
      (∀ x ω : Fin 1 → ℝ,
        Gabor.Euclidean.stft (chirpGaussianOneLp hγ_re) f (WithLp.toLp 2 x) (WithLp.toLp 2 ω) =
          Gabor.Euclidean.stft (chirpGaussianOneLp hγ_re) (chirpGaussianOneLp hγ_re)
            (WithLp.toLp 2 x) (WithLp.toLp 2 ω) * (1 + Complex.I * E x ω)) ∧
      (∀ x ω : Fin 1 → ℝ,
        Gabor.Euclidean.stft (chirpGaussianOneLp hγ_re) h (WithLp.toLp 2 x) (WithLp.toLp 2 ω) =
          Gabor.Euclidean.stft (chirpGaussianOneLp hγ_re) (chirpGaussianOneLp hγ_re)
            (WithLp.toLp 2 x) (WithLp.toLp 2 ω) * (1 - Complex.I * E x ω)) := by
  let r : ℝ := γ.re
  let s : ℝ := γ.im
  have hr : 0 < r := hγ_re
  have hrs : r ^ 2 + s ^ 2 = 1 := by
    have h1 := congrArg (fun x : ℝ ↦ x ^ 2) hγ_norm
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity), one_pow] at h1
    exact h1
  let δ : ℝ := 1 / (4 * r)
  let ζ : ℂ := ((1 / (2 * r) : ℝ) : ℂ) + Complex.I * (δ : ℂ) * γ
  have hζ_re : ζ.re = 1 / (2 * r) - δ * s := by
    dsimp [ζ]; rw [mul_assoc, Complex.I_mul_re]; simp [r, s]; ring
  have hζ_im : ζ.im = δ * r := by
    dsimp [ζ]; rw [mul_assoc, Complex.I_mul_im]; simp [r]
  have hζ_norm_sq : Complex.normSq ζ = 1 / (4 * r ^ 2) - δ * s / r + δ ^ 2 := by
    rw [Complex.normSq_apply, hζ_re, hζ_im]
    calc (1 / (2 * r) - δ * s) * (1 / (2 * r) - δ * s) + (δ * r) * (δ * r)
        = 1 / (4 * r ^ 2) - δ * s / r + δ ^ 2 * (r ^ 2 + s ^ 2) := by field_simp [hr.ne']; ring
      _ = 1 / (4 * r ^ 2) - δ * s / r + δ ^ 2 := by rw [hrs, mul_one]
  have hζ_ne : ζ ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; rw [hζ_im, Complex.zero_im] at him
    have hpos : 0 < δ * r := by dsimp [δ]; positivity
    linarith
  let α₀ : ℂ := ζ⁻¹ - star γ
  have hα₀_re : 0 < α₀.re := by
    rw [Complex.sub_re, Complex.inv_re, Complex.star_def, Complex.conj_re, hζ_re, hζ_norm_sq]
    have hns_pos : 0 < 1 / (4 * r ^ 2) - δ * s / r + δ ^ 2 := by
      rw [← hζ_norm_sq]; exact Complex.normSq_pos.mpr hζ_ne
    rw [sub_pos, lt_div_iff₀ hns_pos]
    have hdiff : (1 / (2 * r) - δ * s) - r * (1 / (4 * r ^ 2) - δ * s / r + δ ^ 2) =
        3 / (16 * r) := by dsimp [δ]; field_simp [hr.ne']; ring
    linarith [show (0 : ℝ) < 3 / (16 * r) by positivity]
  have hsum_α₀ : α₀ + star γ = ζ⁻¹ := sub_add_cancel _ _
  have hsum_γ : γ + star γ = ((2 * r : ℝ) : ℂ) := by apply Complex.ext <;> simp [r, two_mul]
  have h2r_ne : ((2 * r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  let c₁ : ℂ := (((2 * α₀.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((α₀ + star γ)⁻¹) ^ (1 / 2 : ℂ)
  let c₂ : ℂ := (((2 * r) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((γ + star γ)⁻¹) ^ (1 / 2 : ℂ)
  have hc₁_ne : c₁ ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne')
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (inv_ne_zero (by rw [hsum_α₀]; exact inv_ne_zero hζ_ne))))
  have hc₂_ne : c₂ ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne')
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (inv_ne_zero (by rw [hsum_γ]; exact h2r_ne))))
  let κ : ℂ := c₁ / c₂
  have hκ_ne : κ ≠ 0 := div_ne_zero hc₁_ne hc₂_ne
  let E : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℂ := fun x ω ↦
    Complex.exp ((Real.pi : ℂ) * Complex.I * (δ : ℂ) * γ *
      (star γ * (x 0 : ℂ) - Complex.I * (ω 0 : ℂ)) ^ 2)
  have hratio : ∀ x ω : Fin 1 → ℝ,
      Gabor.Euclidean.stft (chirpGaussianOneLp hγ_re) (chirpGaussianOneLp hα₀_re)
          (WithLp.toLp 2 x) (WithLp.toLp 2 ω) =
        κ * E x ω * Gabor.Euclidean.stft (chirpGaussianOneLp hγ_re) (chirpGaussianOneLp hγ_re)
          (WithLp.toLp 2 x) (WithLp.toLp 2 ω) := fun x ω ↦ by
    rw [stft_chirpGaussianOneLp_right hγ_re hα₀_re, stft_chirpGaussianOneLp_right hγ_re hγ_re]
    have hexp_diff : -(Real.pi : ℂ) * star γ * (x 0 : ℂ) ^ 2 +
          (Real.pi : ℂ) * (star γ * (x 0 : ℂ) - Complex.I * (ω 0 : ℂ)) ^ 2 / (α₀ + star γ) =
        (Real.pi : ℂ) * Complex.I * (δ : ℂ) * γ *
            (star γ * (x 0 : ℂ) - Complex.I * (ω 0 : ℂ)) ^ 2 +
          (-(Real.pi : ℂ) * star γ * (x 0 : ℂ) ^ 2 +
            (Real.pi : ℂ) * (star γ * (x 0 : ℂ) - Complex.I * (ω 0 : ℂ)) ^ 2 / (γ + star γ)) := by
      rw [hsum_α₀, hsum_γ, div_inv_eq_mul, div_eq_mul_inv _ ((2 * r : ℝ) : ℂ)]
      dsimp [ζ]; push_cast; ring
    have hpref : (((2 * γ.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (((2 * α₀.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          ((α₀ + star γ)⁻¹) ^ (1 / 2 : ℂ) =
        κ * ((((2 * γ.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (((2 * r) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          ((γ + star γ)⁻¹) ^ (1 / 2 : ℂ)) := by
      rw [mul_assoc, mul_assoc ((((2 * γ.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ))]
      change (((2 * γ.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * c₁ =
        (c₁ / c₂) * ((((2 * γ.re) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * c₂)
      field_simp [hc₂_ne]
    rw [hpref, hexp_diff, Complex.exp_add]; change _ = κ * E x ω * _; dsimp [E, r]; ring
  refine ⟨chirpGaussianOneLp hγ_re + (Complex.I * κ⁻¹) • chirpGaussianOneLp hα₀_re,
    chirpGaussianOneLp hγ_re - (Complex.I * κ⁻¹) • chirpGaussianOneLp hα₀_re,
    fun x ω ↦ ?_, fun x ω ↦ ?_⟩
  · rw [Gabor.Euclidean.stft_add_right, Gabor.Euclidean.stft_smul_right, hratio x ω]
    have hk : Complex.I * κ⁻¹ * (κ * E x ω) = Complex.I * E x ω := by
      rw [mul_assoc, ← mul_assoc κ⁻¹, inv_mul_cancel₀ hκ_ne, one_mul]
    linear_combination Gabor.Euclidean.stft (chirpGaussianOneLp hγ_re) (chirpGaussianOneLp hγ_re)
      (WithLp.toLp 2 x) (WithLp.toLp 2 ω) * hk
  · rw [Gabor.Euclidean.stft_sub_right, Gabor.Euclidean.stft_smul_right, hratio x ω]
    have hk : Complex.I * κ⁻¹ * (κ * E x ω) = Complex.I * E x ω := by
      rw [mul_assoc, ← mul_assoc κ⁻¹, inv_mul_cancel₀ hκ_ne, one_mul]
    linear_combination -Gabor.Euclidean.stft (chirpGaussianOneLp hγ_re) (chirpGaussianOneLp hγ_re)
      (WithLp.toLp 2 x) (WithLp.toLp 2 ω) * hk

private lemma exists_step_two_unit_chirpGaussian_counterexample {γ : ℂ} (hγ_re : 0 < γ.re)
    (hγ_norm : ‖γ‖ = 1) :
    ∃ f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
      (∀ p ∈ phaseIsoSquareRootLattice 1 2,
        ‖Gabor.Euclidean.stft (chirpGaussianOneLp hγ_re) f
            (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2)‖ =
          ‖Gabor.Euclidean.stft (chirpGaussianOneLp hγ_re) h
            (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2)‖) ∧
        ¬ Gabor.LpPhaseEquiv f h := by
  let δ : ℝ := 1 / (4 * γ.re)
  let E : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℂ := fun x ω ↦
    Complex.exp ((Real.pi : ℂ) * Complex.I * (δ : ℂ) * γ *
      (star γ * (x 0 : ℂ) - Complex.I * (ω 0 : ℂ)) ^ 2)
  obtain ⟨f, h, hstft_f, hstft_h⟩ := exists_chirpGaussian_interference_pair hγ_re hγ_norm
  have hsum_γ : γ + star γ = ((2 * γ.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [two_mul]
  have h2r_ne : ((2 * γ.re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  refine ⟨f, h, ?_, ?_⟩
  · intro p hp; rw [mem_phaseIsoSquareRootLattice_iff] at hp; rcases hp with ⟨hp1, hp2⟩
    have hn1 := hp1 0; have hn2 := hp2 0
    simp only [Set.mem_image, mem_sqrtInt_iff_sq_eq_nat] at hn1 hn2
    obtain ⟨t₁, ⟨m₁, hm₁⟩, ht₁⟩ := hn1; obtain ⟨t₂, ⟨m₂, hm₂⟩, ht₂⟩ := hn2
    have hp1sq : (p.1 0) ^ 2 = 4 * (m₁ : ℝ) := by rw [← ht₁, mul_pow, hm₁]; ring
    have hp2sq : (p.2 0) ^ 2 = 4 * (m₂ : ℝ) := by rw [← ht₂, mul_pow, hm₂]; ring
    rw [hstft_f, hstft_h, norm_mul, norm_mul]; congr 1
    have him : ((Real.pi : ℂ) * Complex.I * (δ : ℂ) * γ *
        (star γ * (p.1 0 : ℂ) - Complex.I * (p.2 0 : ℂ)) ^ 2).im =
        (((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * Real.pi := by
      rw [chirpGaussian_interference_im hγ_re hγ_norm, hp1sq, hp2sq]; push_cast; ring
    have hE_real : E p.1 p.2 =
        ((-1 : ℝ) ^ ((m₁ : ℤ) - (m₂ : ℤ)) * Real.exp ((Real.pi : ℂ) * Complex.I * (δ : ℂ) * γ *
          (star γ * (p.1 0 : ℂ) - Complex.I * (p.2 0 : ℂ)) ^ 2).re : ℝ) := by
      let zE := (Real.pi : ℂ) * Complex.I * (δ : ℂ) * γ *
        (star γ * (p.1 0 : ℂ) - Complex.I * (p.2 0 : ℂ)) ^ 2
      have hsplit : E p.1 p.2 =
          Complex.exp (zE.re : ℂ) * Complex.exp ((zE.im : ℂ) * Complex.I) := by
        dsimp [E, zE]; rw [← Complex.exp_add]; congr 1; exact (Complex.re_add_im zE).symm
      rw [hsplit, him, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_int_mul_pi, Real.sin_int_mul_pi, Complex.ofReal_zero, zero_mul, add_zero,
        ← Complex.ofReal_exp]; push_cast; ring
    change ‖1 + Complex.I * E p.1 p.2‖ = ‖1 - Complex.I * E p.1 p.2‖; rw [hE_real]
    let eR : ℝ := Real.exp ((Real.pi : ℂ) * Complex.I * (δ : ℂ) * γ *
      (star γ * (p.1 0 : ℂ) - Complex.I * (p.2 0 : ℂ)) ^ 2).re
    have hconj : star (1 + Complex.I * (((-1 : ℝ) ^ ((m₁ : ℤ) - (m₂ : ℤ)) * eR : ℝ) : ℂ)) =
        1 - Complex.I * (((-1 : ℝ) ^ ((m₁ : ℤ) - (m₂ : ℤ)) * eR : ℝ) : ℂ) := by
      simp [← sub_eq_add_neg]
    rw [← hconj, norm_star]
  · intro hph
    have hnorm_eq : ‖Gabor.Euclidean.stft (chirpGaussianOneLp hγ_re) f
          (WithLp.toLp 2 (fun _ ↦ Real.sqrt 2)) (WithLp.toLp 2 (fun _ ↦ 0))‖ =
        ‖Gabor.Euclidean.stft (chirpGaussianOneLp hγ_re) h
          (WithLp.toLp 2 (fun _ ↦ Real.sqrt 2)) (WithLp.toLp 2 (fun _ ↦ 0))‖ := by
      obtain ⟨θ, hθ⟩ := Gabor.lpPhaseEquiv_iff.mp hph
      rw [hθ, Gabor.Euclidean.stft_smul_right, norm_mul, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hstft_f, hstft_h, norm_mul, norm_mul] at hnorm_eq
    have hgg_ne : Gabor.Euclidean.stft (chirpGaussianOneLp hγ_re) (chirpGaussianOneLp hγ_re)
        (WithLp.toLp 2 (fun _ ↦ Real.sqrt 2)) (WithLp.toLp 2 (fun _ ↦ 0)) ≠ 0 := by
      rw [stft_chirpGaussianOneLp_right hγ_re hγ_re]; refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
      exact mul_ne_zero (mul_ne_zero
        (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne')
        (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'))
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (inv_ne_zero (by rw [hsum_γ]; exact h2r_ne))))
    have hfactor : ‖1 + Complex.I * E (fun _ ↦ Real.sqrt 2) (fun _ ↦ 0)‖ =
        ‖1 - Complex.I * E (fun _ ↦ Real.sqrt 2) (fun _ ↦ 0)‖ :=
      mul_left_cancel₀ (norm_ne_zero_iff.mpr hgg_ne) hnorm_eq
    let zE := (Real.pi : ℂ) * Complex.I * (δ : ℂ) * γ *
      (star γ * ((Real.sqrt 2 : ℝ) : ℂ) - Complex.I * ((0 : ℝ) : ℂ)) ^ 2
    have hE_im_bad : zE.im = Real.pi / 2 := by
      have h1 := chirpGaussian_interference_im hγ_re hγ_norm (fun _ ↦ Real.sqrt 2) (fun _ ↦ 0)
      change zE.im = Real.pi / 4 * (Real.sqrt 2 ^ 2 - 0 ^ 2) at h1
      rw [h1, Real.sq_sqrt zero_le_two]; ring
    have hE_val : E (fun _ ↦ Real.sqrt 2) (fun _ ↦ 0) =
        ((Real.exp zE.re : ℝ) : ℂ) * Complex.I := by
      have hsplit : E (fun _ ↦ Real.sqrt 2) (fun _ ↦ 0) =
          Complex.exp (zE.re : ℂ) * Complex.exp ((zE.im : ℂ) * Complex.I) := by
        dsimp [E, zE]; rw [← Complex.exp_add]; congr 1; exact (Complex.re_add_im zE).symm
      rw [hsplit, hE_im_bad, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    have hR : 0 < Real.exp zE.re := Real.exp_pos zE.re
    rw [hE_val] at hfactor
    have h1 : (1 : ℂ) + Complex.I * (((Real.exp zE.re : ℝ) : ℂ) * Complex.I) =
        ((1 - Real.exp zE.re : ℝ) : ℂ) := by
      calc (1 : ℂ) + Complex.I * (((Real.exp zE.re : ℝ) : ℂ) * Complex.I)
          = 1 + ((Real.exp zE.re : ℝ) : ℂ) * Complex.I ^ 2 := by ring
        _ = ((1 - Real.exp zE.re : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    have h2 : (1 : ℂ) - Complex.I * (((Real.exp zE.re : ℝ) : ℂ) * Complex.I) =
        ((1 + Real.exp zE.re : ℝ) : ℂ) := by
      calc (1 : ℂ) - Complex.I * (((Real.exp zE.re : ℝ) : ℂ) * Complex.I)
          = 1 - ((Real.exp zE.re : ℝ) : ℂ) * Complex.I ^ 2 := by ring
        _ = ((1 + Real.exp zE.re : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    rw [h1, h2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      at hfactor
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hfactor; rw [sq_abs, sq_abs] at hsq; linarith

/-- **Counterexample to the unscaled row-norm step-size bound**: there exists an explicit rational
matrix `S : Matrix.SpecialLinearGroup (Fin 2) ℝ` with `p_lit = (a² + b²)⁻¹ > 0`,
`q_lit = |a c + b d| > 0`, `p_lit - q_lit > 0`, and step size `α = 2` strictly satisfying
`α < (1 / √(2πe)) * min (1 / √(p_lit - q_lit)) (√(p_lit + q_lit))`, together with
`f, h : Lp ℂ 2 volume` whose Gaussian STFT magnitudes agree on `sl2SquareRootLattice α S` while
`¬ Gabor.LpPhaseEquiv f h`. -/
theorem exists_sl2_literal_bound_not_lpPhaseEquiv :
    ∃ (S : Matrix.SpecialLinearGroup (Fin 2) ℝ) (α : ℝ),
      let a := S 0 0
      let b := S 0 1
      let c := S 1 0
      let d := S 1 1
      let p_lit := (a ^ 2 + b ^ 2)⁻¹
      let q_lit := |a * c + b * d|
      0 < p_lit ∧ 0 < q_lit ∧ 0 < p_lit - q_lit ∧ 0 < α ∧
        α < (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) *
          min (1 / Real.sqrt (p_lit - q_lit)) (Real.sqrt (p_lit + q_lit)) ∧
        ∃ f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
          (∀ z ∈ sl2SquareRootLattice α S,
            ‖Gabor.Euclidean.stft
                (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) f
                (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖ =
              ‖Gabor.Euclidean.stft
                  (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) h
                  (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖) ∧
            ¬ Gabor.LpPhaseEquiv f h := by
  let a : ℝ := 1275260 / 12505001
  let b : ℝ := 1225240 / 12505001
  let c : ℝ := 1563124994999 / 6252500500
  let d : ℝ := 1563125005001 / 6252500500
  let S : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
    ⟨Matrix.of ![![a, b], ![c, d]], by rw [Matrix.det_fin_two]; dsimp [a, b, c, d]; norm_num⟩
  have ha : S 0 0 = a := rfl
  have hb : S 0 1 = b := rfl
  have hc : S 1 0 = c := rfl
  have hd : S 1 1 = d := rfl
  have hcol_eq : S 0 0 ^ 2 + S 1 0 ^ 2 = S 0 1 ^ 2 + S 1 1 ^ 2 := by
    rw [ha, hb, hc, hd]; dsimp [a, b, c, d]; norm_num
  have hpb_norm : ‖sl2PullbackChirp S‖ = 1 := by
    have hnsq : Complex.normSq (sl2PullbackChirp S) = 1 := by
      rw [Complex.normSq_apply, re_sl2PullbackChirp, im_sl2PullbackChirp]
      have hden_pos : 0 < S 0 1 ^ 2 + S 1 1 ^ 2 := by
        rw [hb, hd]; dsimp [b, d]; positivity
      have hdet := Matrix.det_fin_two (S : Matrix (Fin 2) (Fin 2) ℝ)
      have hdet1 : (S : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := S.2
      rw [hdet1] at hdet
      have hid : (S 0 0 ^ 2 + S 1 0 ^ 2) * (S 0 1 ^ 2 + S 1 1 ^ 2) =
          (S 0 0 * S 1 1 - S 0 1 * S 1 0) ^ 2 + (S 0 0 * S 0 1 + S 1 0 * S 1 1) ^ 2 := by ring
      rw [← hdet, one_pow, hcol_eq] at hid
      field_simp [hden_pos.ne']
      linarith
    rw [Complex.norm_def, hnsq, Real.sqrt_one]
  have hdiff_num : (S 0 0 ^ 2 + S 0 1 ^ 2)⁻¹ - |S 0 0 * S 1 0 + S 0 1 * S 1 1| < 0.011 := by
    rw [ha, hb, hc, hd]; dsimp [a, b, c, d]; norm_num
  have hdiff_pos : 0 < (S 0 0 ^ 2 + S 0 1 ^ 2)⁻¹ - |S 0 0 * S 1 0 + S 0 1 * S 1 1| := by
    rw [ha, hb, hc, hd]; dsimp [a, b, c, d]; norm_num
  have hq_pos : 0 < |S 0 0 * S 1 0 + S 0 1 * S 1 1| := by
    rw [ha, hb, hc, hd]; dsimp [a, b, c, d]; norm_num
  have hp_pos : 0 < (S 0 0 ^ 2 + S 0 1 ^ 2)⁻¹ := by linarith
  have hsum_gt : 95 < (S 0 0 ^ 2 + S 0 1 ^ 2)⁻¹ + |S 0 0 * S 1 0 + S 0 1 * S 1 1| := by
    rw [ha, hb, hc, hd]; dsimp [a, b, c, d]; norm_num
  have h2pe_lt : 2 * Real.pi * Real.exp 1 < 22 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hexp : Real.exp 1 < 2.75 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith [Real.pi_pos, Real.exp_pos 1]
  have hlt_bound : (2 : ℝ) < (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) *
      min (1 / Real.sqrt ((S 0 0 ^ 2 + S 0 1 ^ 2)⁻¹ - |S 0 0 * S 1 0 + S 0 1 * S 1 1|))
        (Real.sqrt ((S 0 0 ^ 2 + S 0 1 ^ 2)⁻¹ + |S 0 0 * S 1 0 + S 0 1 * S 1 1|)) := by
    have hmin1 : 9.5 <
        1 / Real.sqrt ((S 0 0 ^ 2 + S 0 1 ^ 2)⁻¹ - |S 0 0 * S 1 0 + S 0 1 * S 1 1|) := by
      have hsq : Real.sqrt ((S 0 0 ^ 2 + S 0 1 ^ 2)⁻¹ - |S 0 0 * S 1 0 + S 0 1 * S 1 1|) <
          1 / 9.5 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 9.5)]
        exact Real.sqrt_lt_sqrt hdiff_pos.le
          (by linarith [show (1 / 9.5 : ℝ) ^ 2 > 0.011 by norm_num])
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr hdiff_pos),
        ← lt_div_iff₀' (by norm_num : (0 : ℝ) < 9.5)]
      simpa using hsq
    have hmin2 : 9.5 <
        Real.sqrt ((S 0 0 ^ 2 + S 0 1 ^ 2)⁻¹ + |S 0 0 * S 1 0 + S 0 1 * S 1 1|) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9.5)]
      exact Real.sqrt_lt_sqrt (by positivity)
        (by linarith [show (9.5 : ℝ) ^ 2 = 90.25 by norm_num])
    have hden_lt : Real.sqrt (2 * Real.pi * Real.exp 1) < 4.7 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4.7)]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith [show (4.7 : ℝ) ^ 2 = 22.09 by norm_num])
    have hinv_gt : 1 / 4.7 < 1 / Real.sqrt (2 * Real.pi * Real.exp 1) :=
      one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity)) hden_lt
    exact (by norm_num : (2 : ℝ) < (1 / 4.7) * 9.5).trans
      (mul_lt_mul hinv_gt (lt_min hmin1 hmin2).le (by norm_num) (by positivity))
  let MS := sl2MulEquivSymplecticGroupOne S
  let U := metaplecticLift MS
  have hU := isMetaplecticLift_metaplecticLift MS
  have hph_g := lpPhaseEquiv_symm_isMetaplecticLift_sl2_gaussianWindowLp S hU
  obtain ⟨f₀, h₀, heq₀, hne₀⟩ :=
    exists_step_two_unit_chirpGaussian_counterexample (re_sl2PullbackChirp_pos S) hpb_norm
  refine ⟨S, 2, hp_pos, hq_pos, hdiff_pos, by norm_num, hlt_bound, U f₀, U h₀, ?_, ?_⟩
  · rw [norm_stft_eqOn_sl2SquareRootLattice_iff_pullback 2 S hU
      (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) (U f₀) (U h₀),
      LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
    intro p hp
    rw [norm_stft_of_lpPhaseEquiv_left hph_g, norm_stft_of_lpPhaseEquiv_left hph_g]
    exact heq₀ p hp
  · rwa [lpPhaseEquiv_linearIsometryEquiv_iff U]

/-- **Positive non-vacuity witness for non-rectangular sheared square-root lattices**: at `σ = 1/2`
and `α = 1/10`, there exist distinct signals `f ≠ h` in `L²(ℝ)` whose Gaussian STFT magnitudes agree
on `sl2SquareRootLattice (1/10) (sl2Shear (1/2))` and which satisfy `Gabor.LpPhaseEquiv f h`. -/
theorem exists_ne_norm_stft_sl2Shear_half_eqOn_and_lpPhaseEquiv :
    ∃ f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
      f ≠ h ∧
        (∀ z ∈ sl2SquareRootLattice (1 / 10) (sl2Shear (1 / 2)),
          ‖Gabor.Euclidean.stft (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) f
              (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖ =
            ‖Gabor.Euclidean.stft (Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))) h
              (WithLp.toLp 2 (fun _ ↦ z.1)) (WithLp.toLp 2 (fun _ ↦ z.2))‖) ∧
        Gabor.LpPhaseEquiv f h := by
  let g₀ := Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin 1))
  have hg₀_ne : g₀ ≠ 0 := Gabor.Euclidean.gaussianWindowLp_ne_zero (E := EuclideanSpace ℝ (Fin 1))
  have hph : Gabor.LpPhaseEquiv (Complex.I • g₀) g₀ := by
    refine Gabor.lpPhaseEquiv_iff.mpr ⟨Real.pi / 2, ?_⟩
    have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [hexp]
  have h2pe_lt : 2 * Real.pi * Real.exp 1 < 22 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hexp : Real.exp 1 < 2.75 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith [Real.pi_pos, Real.exp_pos 1]
  have hα_lt : (1 / 10 : ℝ) < (1 / Real.sqrt (2 * Real.pi * Real.exp 1)) * Real.sqrt (3 / 10) := by
    have hden_lt : Real.sqrt (2 * Real.pi * Real.exp 1) < 4.7 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4.7)]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith [show (4.7 : ℝ) ^ 2 = 22.09 by norm_num])
    have hinv_gt : 1 / 4.7 < 1 / Real.sqrt (2 * Real.pi * Real.exp 1) :=
      one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity)) hden_lt
    have hsqrt_gt : 0.5 < Real.sqrt (3 / 10) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.5)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    exact (by norm_num : (1 / 10 : ℝ) < (1 / 4.7) * 0.5).trans
      (mul_lt_mul hinv_gt hsqrt_gt.le (by norm_num) (by positivity))
  refine ⟨Complex.I • g₀, g₀, ?_,
    (norm_stft_eqOn_sl2Shear_half_iff_lpPhaseEquiv (by norm_num) hα_lt (Complex.I • g₀) g₀).mpr hph,
    hph⟩
  intro heq
  rcases smul_eq_zero.mp (show (Complex.I - 1) • g₀ = 0 by
    rw [sub_smul, one_smul, heq, sub_self]) with hI | hzero
  · have him := congrArg Complex.im hI; simp at him
  · exact hg₀_ne hzero

end Witnesses

end Papers.arxiv_2209_11127
