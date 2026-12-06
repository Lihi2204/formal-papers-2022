module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Fanaskov, Ivan Oseledets,
   "Spectral Neural Operators", arXiv:2205.10573 (v2), https://arxiv.org/abs/2205.10573.
   Dedicated to the public domain (2022) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2205_10573.ChebyshevDuality

import Papers.arxiv_2205_10573.FourierDuality
import Mathlib.Topology.Algebra.Polynomial

/-!
# Spectral Neural Operators, Truncated-Sequence Linear Algebra, and Duality Conjugation

Architecture, truncated-sequence ("quasimatrix") Chebyshev linear algebra, and
grid-versus-coefficient duality conjugation of Spectral Neural Operators (SNO) from
V. Fanaskov and I. Oseledets, *Spectral Neural Operators* (`arXiv:2205.10573v2`):

1. **Chebyshev quasimatrix / truncated-sequence linear algebra**:
   * Finite-band Chebyshev polynomial synthesis `chebSynthesis` (`|\psi\rangle`) and
     Lobatto-weighted dual covector `chebBra` (`\langle\chi|`).
   * Zero-padded sequence extension `zeroPadSeq` and unequal-length vector addition `zeroPadAdd`,
     proving `chebSynthesis_zeroPadAdd`.
   * Truncated weighted inner product `chebWeightedInner`, proving exact `L^2([-1, 1], measureT)`
     isometry `integral_chebSynthesis_mul_measureT`.
   * Low-rank spectral integral operator `chebLowRankIntegralOp`, proving equivalence with a
     rank-`d` integral operator against `measureT` (`chebSynthesis_chebLowRankIntegralOp`) and its
     factorized matrix-vector representation (`chebLowRankIntegralOp_eq_mulVec`).
2. **SNO layers & grid/spectral duality conjugation**:
   * Feature-mixing layers `snoChannelLayer` (coefficient-space bias zero-padded at `i = 0`),
     `snoModeChannelLayer` (general constant-mode index `i₀`), `snoGridChannelLayer` (grid-space
     uniform constant-function broadcasting), and spectral integral layers `snoSpectralLayer` on
     tall function-column matrices `Matrix (Fin k) (Fin l) \mathbb{K}`, plus residual `xcSNO`
     blocks (`xcsnoResidualBlock`).
   * Column-wise linear transformation `transformCols` and exact conjugation theorems
     `transformCols_snoSpectralLayer` and `transformCols_snoSpectralLayer_id`, specialized to
     Chebyshev `SNO(Ch) \leftrightarrow xSNO(Ch)` via `dct1Equiv` and Fourier
     `SNO(F) \leftrightarrow xSNO(F)` via `trigSamplingEquiv`, plus a non-vacuity witness on
     `(m = 5, n \in \{4, 8, 6\}, r = 6, d = 2)`.

## Main declarations

* `chebSynthesis`, `chebSynthesis_def`, `chebSynthesis_apply`, `chebSynthesis_zero`,
  `chebSynthesis_add`, `chebSynthesis_smul`, `zeroPadSeq`, `zeroPadSeq_def`, `zeroPadSeq_apply`,
  `zeroPadSeq_of_lt`, `zeroPadSeq_of_ge`, `zeroPadAdd`, `zeroPadAdd_def`, `zeroPadAdd_apply`,
  `chebSynthesis_zeroPadAdd`, `chebBra`, `chebBra_def`, `chebBra_apply`, `chebWeightedInner`,
  `chebWeightedInner_def`, `chebWeightedInner_apply`, `chebWeightedInner_eq_sum_chebBra`,
  `integral_chebSynthesis_mul_measureT`, `chebLowRankIntegralOp`, `chebLowRankIntegralOp_def`,
  `chebLowRankIntegralOp_apply`, `chebLowRankIntegralOp_eq_mulVec`,
  `chebSynthesis_chebLowRankIntegralOp`.
* `snoChannelLayer`, `snoChannelLayer_def`, `snoChannelLayer_apply`,
  `snoChannelLayer_eq_snoSpectralLayer`, `snoChannelLayer_id_eq_zeroPadAdd`,
  `chebSynthesis_snoChannelLayer_id`, `snoModeChannelLayer`, `snoModeChannelLayer_def`,
  `snoModeChannelLayer_apply`, `snoModeChannelLayer_eq_snoSpectralLayer`,
  `snoModeChannelLayer_zero_eq_snoChannelLayer`, `snoGridChannelLayer`, `snoGridChannelLayer_def`,
  `snoGridChannelLayer_apply`, `snoGridChannelLayer_eq_snoSpectralLayer`, `snoSpectralLayer`,
  `snoSpectralLayer_def`, `snoSpectralLayer_apply`, `transformCols`, `transformCols_def`,
  `transformCols_apply`, `transformCols_mul_right`, `transformCols_mul_left`,
  `transformCols_snoSpectralLayer`, `transformCols_snoSpectralLayer_id`, `xcsnoResidualBlock`,
  `xcsnoResidualBlock_linear`, `dct1Equiv_transformCols_snoSpectralLayer`,
  `dct1Equiv_transformCols_snoSpectralLayer_id`, `dct1Equiv_transformCols_snoChannelLayer`,
  `dct1Equiv_transformCols_snoChannelLayer_id`, `fourierModeEquiv`, `trigSamplingFinEquiv`,
  `trigSamplingEquiv_transformCols_snoSpectralLayer`,
  `trigSamplingEquiv_transformCols_snoSpectralLayer_id`,
  `trigSamplingEquiv_transformCols_snoModeChannelLayer`,
  `trigSamplingEquiv_transformCols_snoModeChannelLayer_id`,
  `chebyshev_quasimatrix_dimensions_witness`.

## Source correspondence

* V. Fanaskov and I. Oseledets, *Spectral Neural Operators*, `arXiv:2205.10573v2`
  (`https://arxiv.org/abs/2205.10573`, CC0 1.0): Section 4 (Spectral neural operator, Eq. (3)),
  Figure 3 (`Tikz_pictures/Chebyshev_LA.tex`), and Appendix C.1.3 (Details on training and
  architectures, Eqs. (19)–(23), `main.tex` lines 479–550).

## Formalization Notes

`snoChannelLayer` adds the `1 × m` bias `b` by zero-padding to the constant-mode row `i = 0`
(`if (i : ℕ) = 0 then b j else 0`), matching Chebyshev coefficient indexing (`T_0 = 1`) and the
sequence-padding rule of Appendix C.1.3 (`main.tex` lines 500–505). Under `dct1Equiv`, this
transforms to uniform row broadcasting `snoGridChannelLayer` in Chebyshev grid space (`xSNO(Ch)`).
For centered Fourier indexing on `Fin (2 * N + 1)` (`fourierModeEquiv N`), the zero-frequency
constant mode sits at `i₀ = ⟨N, _⟩`, handled by `snoModeChannelLayer` and conjugated to
`snoGridChannelLayer` via `trigSamplingEquiv_transformCols_snoModeChannelLayer`.
-/

public section

namespace Papers.arxiv_2205_10573

open Polynomial.Chebyshev Polynomial MeasureTheory

/-! ### Section 1: Chebyshev Quasimatrix and Truncated-Sequence Linear Algebra -/

/-- Finite Chebyshev series synthesis `\sum_{i=0}^{m-1} \psi_i T_i(x)`. -/
@[nolint defsWithUnderscore]
noncomputable def chebSynthesis {m : ℕ} (ψ : Fin m → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin m, ψ i * (T ℝ (i : ℕ)).eval x

/-- Definitional unfolding of `chebSynthesis`. -/
theorem chebSynthesis_def {m : ℕ} (ψ : Fin m → ℝ) :
    chebSynthesis ψ = fun x : ℝ ↦ ∑ i : Fin m, ψ i * (T ℝ (i : ℕ)).eval x := by rfl

/-- Pointwise evaluation of `chebSynthesis`. -/
@[simp, grind =] theorem chebSynthesis_apply {m : ℕ} (ψ : Fin m → ℝ) (x : ℝ) :
    chebSynthesis ψ x = ∑ i : Fin m, ψ i * (T ℝ (i : ℕ)).eval x := by rfl

/-- Zero coefficients synthesize to `0`. -/
theorem chebSynthesis_zero (m : ℕ) (x : ℝ) : chebSynthesis (0 : Fin m → ℝ) x = 0 := by
  simp [chebSynthesis_apply]

/-- Chebyshev synthesis is additive in the coefficient vector. -/
theorem chebSynthesis_add {m : ℕ} (χ ψ : Fin m → ℝ) (x : ℝ) :
    chebSynthesis (χ + ψ) x = chebSynthesis χ x + chebSynthesis ψ x := by
  simp [chebSynthesis_apply, add_mul, Finset.sum_add_distrib]

/-- Chebyshev synthesis commutes with scalar multiplication. -/
theorem chebSynthesis_smul {m : ℕ} (c : ℝ) (ψ : Fin m → ℝ) (x : ℝ) :
    chebSynthesis (c • ψ) x = c * chebSynthesis ψ x := by
  simp [chebSynthesis_apply, Finset.mul_sum, mul_assoc]

/-- Extension of `v : Fin m \to \mathbb{R}` to `\mathbb{N} \to \mathbb{R}` by trailing zeros. -/
@[nolint defsWithUnderscore]
def zeroPadSeq {m : ℕ} (v : Fin m → ℝ) (i : ℕ) : ℝ :=
  if h : i < m then v ⟨i, h⟩ else 0

/-- Definitional unfolding of `zeroPadSeq`. -/
theorem zeroPadSeq_def {m : ℕ} (v : Fin m → ℝ) :
    zeroPadSeq v = fun i : ℕ ↦ if h : i < m then v ⟨i, h⟩ else 0 := by rfl

/-- Pointwise evaluation of `zeroPadSeq`. -/
@[simp, grind =] theorem zeroPadSeq_apply {m : ℕ} (v : Fin m → ℝ) (i : ℕ) :
    zeroPadSeq v i = if h : i < m then v ⟨i, h⟩ else 0 := by rfl

/-- `zeroPadSeq v i` agrees with `v \langle i, hi \rangle` for `i < m`. -/
theorem zeroPadSeq_of_lt {m : ℕ} (v : Fin m → ℝ) {i : ℕ} (hi : i < m) :
    zeroPadSeq v i = v ⟨i, hi⟩ := by rw [zeroPadSeq_apply]; split_ifs; rfl

/-- `zeroPadSeq v i` vanishes for all indices `i \ge m`. -/
theorem zeroPadSeq_of_ge {m : ℕ} (v : Fin m → ℝ) {i : ℕ} (hi : m ≤ i) :
    zeroPadSeq v i = 0 := by rw [zeroPadSeq_apply]; split_ifs with h <;> [omega; rfl]

/-- Addition of finite vectors `\chi : Fin m \to \mathbb{R}` and `\psi : Fin n \to \mathbb{R}`
by zero-padding to length `\max(m, n)`. -/
@[nolint defsWithUnderscore]
def zeroPadAdd {m n : ℕ} (χ : Fin m → ℝ) (ψ : Fin n → ℝ) : Fin (max m n) → ℝ :=
  fun i ↦ zeroPadSeq χ (i : ℕ) + zeroPadSeq ψ (i : ℕ)

/-- Definitional unfolding of `zeroPadAdd`. -/
theorem zeroPadAdd_def {m n : ℕ} (χ : Fin m → ℝ) (ψ : Fin n → ℝ) :
    zeroPadAdd χ ψ = fun i : Fin (max m n) ↦ zeroPadSeq χ (i : ℕ) + zeroPadSeq ψ (i : ℕ) := by rfl

/-- Pointwise evaluation of `zeroPadAdd`. -/
@[simp, grind =] theorem zeroPadAdd_apply {m n : ℕ} (χ : Fin m → ℝ) (ψ : Fin n → ℝ)
    (i : Fin (max m n)) :
    zeroPadAdd χ ψ i = zeroPadSeq χ (i : ℕ) + zeroPadSeq ψ (i : ℕ) := by rfl

private lemma sum_range_zeroPadSeq_mul_eval_T {m M : ℕ} (hm : m ≤ M) (v : Fin m → ℝ) (x : ℝ) :
    ∑ i ∈ Finset.range M, zeroPadSeq v i * (T ℝ i).eval x = chebSynthesis v x := by
  have hsub : Finset.range m ⊆ Finset.range M := Finset.range_mono hm
  rw [← Finset.sum_subset hsub (fun i _ hi ↦ by
      rw [zeroPadSeq_of_ge v (Nat.not_lt.mp (by simpa [Finset.mem_range] using hi)), zero_mul]),
    chebSynthesis_apply, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [zeroPadSeq_of_lt v i.isLt]

/-- Adding unequal-length vectors via `zeroPadAdd` synthesizes to the sum of their expansions. -/
theorem chebSynthesis_zeroPadAdd {m n : ℕ} (χ : Fin m → ℝ) (ψ : Fin n → ℝ) (x : ℝ) :
    chebSynthesis (zeroPadAdd χ ψ) x = chebSynthesis χ x + chebSynthesis ψ x := by
  have hrange : chebSynthesis (zeroPadAdd χ ψ) x =
      ∑ i ∈ Finset.range (max m n), (zeroPadSeq χ i + zeroPadSeq ψ i) * (T ℝ i).eval x := by
    rw [chebSynthesis_apply,
      ← Fin.sum_univ_eq_sum_range
        (fun i ↦ (zeroPadSeq χ i + zeroPadSeq ψ i) * (T ℝ i).eval x) (max m n)]
    rfl
  rw [hrange]
  have hsplit : ∑ i ∈ Finset.range (max m n),
      (zeroPadSeq χ i + zeroPadSeq ψ i) * (T ℝ i).eval x =
      (∑ i ∈ Finset.range (max m n), zeroPadSeq χ i * (T ℝ i).eval x) +
      (∑ i ∈ Finset.range (max m n), zeroPadSeq ψ i * (T ℝ i).eval x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ add_mul _ _ _
  rw [hsplit, sum_range_zeroPadSeq_mul_eval_T (Nat.le_max_left m n) χ x,
    sum_range_zeroPadSeq_mul_eval_T (Nat.le_max_right m n) ψ x]

/-- Dual covector `\langle \chi | = \frac{\pi}{2}(2\chi_0, \chi_1, \dots, \chi_{m-1})` encoding
the Chebyshev `L^2([-1, 1], measureT)` normalization weights. -/
@[nolint defsWithUnderscore]
noncomputable def chebBra {m : ℕ} (χ : Fin m → ℝ) (i : Fin m) : ℝ :=
  (Real.pi / 2) * (if (i : ℕ) = 0 then 2 else 1) * χ i

/-- Definitional unfolding of `chebBra`. -/
theorem chebBra_def {m : ℕ} (χ : Fin m → ℝ) :
    chebBra χ = fun i : Fin m ↦ (Real.pi / 2) * (if (i : ℕ) = 0 then 2 else 1) * χ i := by rfl

/-- Pointwise evaluation of `chebBra`. -/
@[simp, grind =] theorem chebBra_apply {m : ℕ} (χ : Fin m → ℝ) (i : Fin m) :
    chebBra χ i = (Real.pi / 2) * (if (i : ℕ) = 0 then 2 else 1) * χ i := by rfl

/-- Truncated weighted Chebyshev inner product summed over overlapping indices `i < \min(m, n)`. -/
@[nolint defsWithUnderscore]
noncomputable def chebWeightedInner {m n : ℕ} (χ : Fin m → ℝ) (ψ : Fin n → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (min m n),
    (if i = 0 then Real.pi else Real.pi / 2) * zeroPadSeq χ i * zeroPadSeq ψ i

/-- Definitional unfolding of `chebWeightedInner`. -/
theorem chebWeightedInner_def {m n : ℕ} (χ : Fin m → ℝ) (ψ : Fin n → ℝ) :
    chebWeightedInner χ ψ = ∑ i ∈ Finset.range (min m n),
      (if i = 0 then Real.pi else Real.pi / 2) * zeroPadSeq χ i * zeroPadSeq ψ i := by rfl

/-- Pointwise evaluation of `chebWeightedInner`. -/
@[simp, grind =] theorem chebWeightedInner_apply {m n : ℕ} (χ : Fin m → ℝ) (ψ : Fin n → ℝ) :
    chebWeightedInner χ ψ = ∑ i ∈ Finset.range (min m n),
      (if i = 0 then Real.pi else Real.pi / 2) * zeroPadSeq χ i * zeroPadSeq ψ i := by rfl

/-- `chebWeightedInner` equals the contraction of `chebBra \chi` with `\psi` over overlapping
indices `i < \min(m, n)`. -/
theorem chebWeightedInner_eq_sum_chebBra {m n : ℕ} (χ : Fin m → ℝ) (ψ : Fin n → ℝ) :
    chebWeightedInner χ ψ =
      ∑ i : Fin (min m n),
        chebBra χ ⟨i, lt_of_lt_of_le i.isLt (Nat.min_le_left m n)⟩ *
          ψ ⟨i, lt_of_lt_of_le i.isLt (Nat.min_le_right m n)⟩ := by
  rw [chebWeightedInner_apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have him : (i : ℕ) < m := lt_of_lt_of_le i.isLt (Nat.min_le_left m n)
  have hin : (i : ℕ) < n := lt_of_lt_of_le i.isLt (Nat.min_le_right m n)
  rw [zeroPadSeq_of_lt χ him, zeroPadSeq_of_lt ψ hin, chebBra_apply]
  split_ifs <;> ring

private lemma chebWeightedInner_eq_sum_fin {m n : ℕ} (χ : Fin m → ℝ) (ψ : Fin n → ℝ) :
    chebWeightedInner χ ψ =
      ∑ i : Fin m, if h : (i : ℕ) < n then
        (if (i : ℕ) = 0 then Real.pi else Real.pi / 2) * χ i * ψ ⟨i, h⟩ else 0 := by
  have hrhs : (∑ i : Fin m, if h : (i : ℕ) < n then
      (if (i : ℕ) = 0 then Real.pi else Real.pi / 2) * χ i * ψ ⟨i, h⟩ else 0) =
      ∑ k ∈ Finset.range m, if h : k < n then
        (if k = 0 then Real.pi else Real.pi / 2) * zeroPadSeq χ k * ψ ⟨k, h⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [chebWeightedInner_apply, hrhs,
    ← Finset.sum_subset (Finset.range_mono (Nat.min_le_left m n)) (fun k hk hnot ↦ by
      have hkm : k < m := Finset.mem_range.mp hk
      have hkn : ¬ k < n := fun hkn ↦ hnot (Finset.mem_range.mpr (lt_min hkm hkn))
      simp [hkn])]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkmin : k < min m n := Finset.mem_range.mp hk
  have hkn : k < n := lt_of_lt_of_le hkmin (Nat.min_le_right m n)
  simp [hkn]

private lemma integrable_sum_fin {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (hf : ∀ i : ι, Integrable (f i) measureT) :
    Integrable (fun x : ℝ ↦ ∑ i : ι, f i x) measureT := by
  classical
  have haux : ∀ s : Finset ι, Integrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) measureT := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hf a).add ih
  exact haux Finset.univ

private lemma continuous_chebSynthesis {m : ℕ} (ψ : Fin m → ℝ) : Continuous (chebSynthesis ψ) := by
  classical
  have haux : ∀ s : Finset (Fin m),
      Continuous (fun x : ℝ ↦ ∑ i ∈ s, ψ i * (T ℝ (i : ℕ)).eval x) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuous_const.mul (T ℝ (a : ℕ)).continuous).add ih
  exact haux Finset.univ

/-- Exact `L^2([-1, 1], measureT)` inner product of two finite Chebyshev expansions equals the
truncated weighted inner product `chebWeightedInner`. -/
theorem integral_chebSynthesis_mul_measureT {m n : ℕ} (χ : Fin m → ℝ) (ψ : Fin n → ℝ) :
    ∫ x, chebSynthesis χ x * chebSynthesis ψ x ∂measureT = chebWeightedInner χ ψ := by
  have hint_pair : ∀ (i : Fin m) (j : Fin n),
      Integrable (fun x : ℝ ↦ χ i * ψ j * ((T ℝ (i : ℕ)).eval x * (T ℝ (j : ℕ)).eval x))
        measureT := fun i j ↦
    (integrable_measureT
      (((T ℝ (i : ℕ)).continuous.mul (T ℝ (j : ℕ)).continuous).continuousOn)).const_mul _
  have hint_row : ∀ i : Fin m,
      Integrable (fun x : ℝ ↦
        ∑ j : Fin n, χ i * ψ j * ((T ℝ (i : ℕ)).eval x * (T ℝ (j : ℕ)).eval x))
        measureT := fun i ↦ integrable_sum_fin _ fun j ↦ hint_pair i j
  have hrewrite : (fun x : ℝ ↦ chebSynthesis χ x * chebSynthesis ψ x) =
      fun x : ℝ ↦ ∑ i : Fin m, ∑ j : Fin n,
        χ i * ψ j * ((T ℝ (i : ℕ)).eval x * (T ℝ (j : ℕ)).eval x) := by
    ext x; simp only [chebSynthesis_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrewrite, MeasureTheory.integral_finsetSum Finset.univ (fun i _ ↦ hint_row i),
    chebWeightedInner_eq_sum_fin]
  simp_rw [MeasureTheory.integral_finsetSum Finset.univ (fun j _ ↦ hint_pair _ j),
    MeasureTheory.integral_const_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hin h0
  · rw [Finset.sum_eq_single ⟨i, hin⟩]
    · simp only [h0, Nat.cast_zero, integral_eval_T_real_mul_self_measureT_zero]; ring
    · intro j _ hji
      rw [integral_eval_T_real_mul_eval_T_real_measureT_of_ne (fun h ↦ hji (Fin.ext h.symm)),
        mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [Finset.sum_eq_single ⟨i, hin⟩]
    · rw [integral_T_real_mul_self_measureT_of_ne_zero h0]; ring
    · intro j _ hji
      rw [integral_eval_T_real_mul_eval_T_real_measureT_of_ne (fun h ↦ hji (Fin.ext h.symm)),
        mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hin (h ▸ j.isLt)
    rw [integral_eval_T_real_mul_eval_T_real_measureT_of_ne hval, mul_zero]

/-- Rank-`d` Chebyshev integral operator `k \mapsto \sum_{l=0}^{d-1} \Phi_{k,l}
\langle \chi_l \mid \psi \rangle`. -/
@[nolint defsWithUnderscore]
noncomputable def chebLowRankIntegralOp {r d m n : ℕ}
    (Φ : Matrix (Fin r) (Fin d) ℝ) (Χ : Matrix (Fin d) (Fin m) ℝ)
    (ψ : Fin n → ℝ) : Fin r → ℝ :=
  fun k ↦ ∑ l : Fin d, Φ k l * chebWeightedInner (fun j ↦ Χ l j) ψ

/-- Definitional unfolding of `chebLowRankIntegralOp`. -/
theorem chebLowRankIntegralOp_def {r d m n : ℕ}
    (Φ : Matrix (Fin r) (Fin d) ℝ) (Χ : Matrix (Fin d) (Fin m) ℝ) (ψ : Fin n → ℝ) :
    chebLowRankIntegralOp Φ Χ ψ =
      fun k ↦ ∑ l : Fin d, Φ k l * chebWeightedInner (fun j ↦ Χ l j) ψ := by rfl

/-- Pointwise evaluation of `chebLowRankIntegralOp`. -/
@[simp, grind =] theorem chebLowRankIntegralOp_apply {r d m n : ℕ}
    (Φ : Matrix (Fin r) (Fin d) ℝ) (Χ : Matrix (Fin d) (Fin m) ℝ)
    (ψ : Fin n → ℝ) (k : Fin r) :
    chebLowRankIntegralOp Φ Χ ψ k =
      ∑ l : Fin d, Φ k l * chebWeightedInner (fun j ↦ Χ l j) ψ := by rfl

/-- Matrix-vector product factorization `(\Phi * B_{\mathrm{X}}) *ᵥ \psi` for `n = m`. -/
theorem chebLowRankIntegralOp_eq_mulVec {r d m : ℕ}
    (Φ : Matrix (Fin r) (Fin d) ℝ) (Χ : Matrix (Fin d) (Fin m) ℝ) (ψ : Fin m → ℝ) :
    chebLowRankIntegralOp Φ Χ ψ =
      (Φ * Matrix.of (fun l j ↦ chebBra (fun j' ↦ Χ l j') j)).mulVec ψ := by
  ext k; rw [chebLowRankIntegralOp_apply, Matrix.mulVec, dotProduct]
  have hrhs : (∑ j : Fin m,
      (Φ * Matrix.of (fun l j' ↦ chebBra (fun j'' ↦ Χ l j'') j')) k j * ψ j) =
      ∑ l : Fin d, Φ k l * ∑ j : Fin m, chebBra (fun j'' ↦ Χ l j'') j * ψ j := by
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrhs]; refine Finset.sum_congr rfl fun l _ ↦ ?_; congr 1
  rw [chebWeightedInner_apply, min_self, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zeroPadSeq_of_lt _ j.isLt, zeroPadSeq_of_lt _ j.isLt, chebBra_apply]
  split_ifs <;> ring

/-- Function-space realization of `chebLowRankIntegralOp` against `measureT`. -/
theorem chebSynthesis_chebLowRankIntegralOp {r d m n : ℕ}
    (Φ : Matrix (Fin r) (Fin d) ℝ) (Χ : Matrix (Fin d) (Fin m) ℝ)
    (ψ : Fin n → ℝ) (x : ℝ) :
    chebSynthesis (chebLowRankIntegralOp Φ Χ ψ) x =
      ∫ y, (∑ l : Fin d,
        chebSynthesis (fun k ↦ Φ k l) x * chebSynthesis (fun j ↦ Χ l j) y) *
        chebSynthesis ψ y ∂measureT := by
  have hint : ∀ l : Fin d,
      Integrable (fun y : ℝ ↦
        chebSynthesis (fun k ↦ Φ k l) x *
          (chebSynthesis (fun j ↦ Χ l j) y * chebSynthesis ψ y)) measureT := fun l ↦
    (integrable_measureT
      ((continuous_chebSynthesis _).mul (continuous_chebSynthesis ψ)).continuousOn).const_mul _
  calc
    chebSynthesis (chebLowRankIntegralOp Φ Χ ψ) x
      = ∑ k : Fin r,
          (∑ l : Fin d, Φ k l * chebWeightedInner (fun j ↦ Χ l j) ψ) * (T ℝ k).eval x := by rfl
    _ = ∑ l : Fin d,
          chebSynthesis (fun k ↦ Φ k l) x * chebWeightedInner (fun j ↦ Χ l j) ψ := by
        simp only [chebSynthesis_apply, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ l : Fin d,
          chebSynthesis (fun k ↦ Φ k l) x *
            ∫ y, chebSynthesis (fun j ↦ Χ l j) y * chebSynthesis ψ y ∂measureT := by
        simp_rw [integral_chebSynthesis_mul_measureT]
    _ = ∑ l : Fin d,
          ∫ y, chebSynthesis (fun k ↦ Φ k l) x *
            (chebSynthesis (fun j ↦ Χ l j) y * chebSynthesis ψ y) ∂measureT := by
        simp_rw [MeasureTheory.integral_const_mul]
    _ = ∫ y, ∑ l : Fin d,
          chebSynthesis (fun k ↦ Φ k l) x *
            (chebSynthesis (fun j ↦ Χ l j) y * chebSynthesis ψ y) ∂measureT := by
        rw [MeasureTheory.integral_finsetSum Finset.univ (fun l _ ↦ hint l)]
    _ = ∫ y, (∑ l : Fin d,
          chebSynthesis (fun k ↦ Φ k l) x * chebSynthesis (fun j ↦ Χ l j) y) *
          chebSynthesis ψ y ∂measureT := by
        congr 1; ext y; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

/-! ### Section 2: SNO Layers, Duality Conjugation, and Parameter Counts -/

/-- Feature-mixing lifting/projection SNO layer in spectral coefficient space (Appendix C.1.3,
Eq. (21)): `(i, j) ↦ σ ((U * A) i j + if (i : ℕ) = 0 then b j else 0)`, zero-padding the
non-conformable bias `b ∈ ℂ^{1 × m}` to `k` rows so it adds the constant mode `b j` at `i = 0`. -/
@[nolint defsWithUnderscore]
def snoChannelLayer {𝕜 : Type*} [Semiring 𝕜] {k l m : ℕ}
    (σ : 𝕜 → 𝕜) (U : Matrix (Fin k) (Fin l) 𝕜) (A : Matrix (Fin l) (Fin m) 𝕜)
    (b : Fin m → 𝕜) : Matrix (Fin k) (Fin m) 𝕜 :=
  fun i j ↦ σ ((U * A) i j + if (i : ℕ) = 0 then b j else 0)

/-- Definitional unfolding of `snoChannelLayer`. -/
theorem snoChannelLayer_def {𝕜 : Type*} [Semiring 𝕜] {k l m : ℕ}
    (σ : 𝕜 → 𝕜) (U : Matrix (Fin k) (Fin l) 𝕜) (A : Matrix (Fin l) (Fin m) 𝕜)
    (b : Fin m → 𝕜) :
    snoChannelLayer σ U A b =
      fun i j ↦ σ ((U * A) i j + if (i : ℕ) = 0 then b j else 0) := by rfl

/-- Entrywise evaluation of `snoChannelLayer`. -/
@[simp, grind =] theorem snoChannelLayer_apply {𝕜 : Type*} [Semiring 𝕜] {k l m : ℕ}
    (σ : 𝕜 → 𝕜) (U : Matrix (Fin k) (Fin l) 𝕜) (A : Matrix (Fin l) (Fin m) 𝕜)
    (b : Fin m → 𝕜) (i : Fin k) (j : Fin m) :
    snoChannelLayer σ U A b i j = σ ((U * A) i j + if (i : ℕ) = 0 then b j else 0) := by rfl

/-- Generalized constant-mode SNO channel layer with constant-mode row index `i₀ : Fin k`:
`(i, j) ↦ σ ((U * A) i j + if i = i₀ then b j else 0)` (specializing to `snoChannelLayer` at
`i₀ = 0` and to centered Fourier `SNO(F)` at `i₀ = N` under `fourierModeEquiv N`). -/
@[nolint defsWithUnderscore]
def snoModeChannelLayer {𝕜 : Type*} [Semiring 𝕜] {k l m : ℕ} (i₀ : Fin k)
    (σ : 𝕜 → 𝕜) (U : Matrix (Fin k) (Fin l) 𝕜) (A : Matrix (Fin l) (Fin m) 𝕜)
    (b : Fin m → 𝕜) : Matrix (Fin k) (Fin m) 𝕜 :=
  fun i j ↦ σ ((U * A) i j + if i = i₀ then b j else 0)

/-- Definitional unfolding of `snoModeChannelLayer`. -/
theorem snoModeChannelLayer_def {𝕜 : Type*} [Semiring 𝕜] {k l m : ℕ} (i₀ : Fin k)
    (σ : 𝕜 → 𝕜) (U : Matrix (Fin k) (Fin l) 𝕜) (A : Matrix (Fin l) (Fin m) 𝕜)
    (b : Fin m → 𝕜) :
    snoModeChannelLayer i₀ σ U A b =
      fun i j ↦ σ ((U * A) i j + if i = i₀ then b j else 0) := by rfl

/-- Entrywise evaluation of `snoModeChannelLayer`. -/
@[simp, grind =] theorem snoModeChannelLayer_apply {𝕜 : Type*} [Semiring 𝕜] {k l m : ℕ}
    (i₀ : Fin k) (σ : 𝕜 → 𝕜) (U : Matrix (Fin k) (Fin l) 𝕜) (A : Matrix (Fin l) (Fin m) 𝕜)
    (b : Fin m → 𝕜) (i : Fin k) (j : Fin m) :
    snoModeChannelLayer i₀ σ U A b i j = σ ((U * A) i j + if i = i₀ then b j else 0) := by rfl

/-- For `0 < k`, `snoModeChannelLayer ⟨0, hk⟩` coincides with `snoChannelLayer`. -/
theorem snoModeChannelLayer_zero_eq_snoChannelLayer {𝕜 : Type*} [Semiring 𝕜] {k l m : ℕ}
    (hk : 0 < k) (σ : 𝕜 → 𝕜) (U : Matrix (Fin k) (Fin l) 𝕜) (A : Matrix (Fin l) (Fin m) 𝕜)
    (b : Fin m → 𝕜) :
    snoModeChannelLayer ⟨0, hk⟩ σ U A b = snoChannelLayer σ U A b := by
  ext i j
  simp only [snoModeChannelLayer_apply, snoChannelLayer_apply, Fin.ext_iff]

/-- Grid-space feature-mixing SNO layer (`xSNO(Ch)` / `xSNO(F)`), where adding the constant
function `b_j` on grid nodes yields uniform row broadcasting `(i, j) ↦ σ ((U * A) i j + b j)`. -/
@[nolint defsWithUnderscore]
def snoGridChannelLayer {𝕜 : Type*} [Semiring 𝕜] {k l m : ℕ}
    (σ : 𝕜 → 𝕜) (U : Matrix (Fin k) (Fin l) 𝕜) (A : Matrix (Fin l) (Fin m) 𝕜)
    (b : Fin m → 𝕜) : Matrix (Fin k) (Fin m) 𝕜 :=
  fun i j ↦ σ ((U * A) i j + b j)

/-- Definitional unfolding of `snoGridChannelLayer`. -/
theorem snoGridChannelLayer_def {𝕜 : Type*} [Semiring 𝕜] {k l m : ℕ}
    (σ : 𝕜 → 𝕜) (U : Matrix (Fin k) (Fin l) 𝕜) (A : Matrix (Fin l) (Fin m) 𝕜)
    (b : Fin m → 𝕜) :
    snoGridChannelLayer σ U A b = fun i j ↦ σ ((U * A) i j + b j) := by rfl

/-- Entrywise evaluation of `snoGridChannelLayer`. -/
@[simp, grind =] theorem snoGridChannelLayer_apply {𝕜 : Type*} [Semiring 𝕜] {k l m : ℕ}
    (σ : 𝕜 → 𝕜) (U : Matrix (Fin k) (Fin l) 𝕜) (A : Matrix (Fin l) (Fin m) 𝕜)
    (b : Fin m → 𝕜) (i : Fin k) (j : Fin m) :
    snoGridChannelLayer σ U A b i j = σ ((U * A) i j + b j) := by rfl

/-- Core SNO spectral integral layer `(i, j) \mapsto \sigma((B U A + b)_{i,j})`. -/
@[nolint defsWithUnderscore]
def snoSpectralLayer {𝕜 : Type*} [Semiring 𝕜] {r k l m : ℕ}
    (σ : 𝕜 → 𝕜) (B : Matrix (Fin r) (Fin k) 𝕜) (U : Matrix (Fin k) (Fin l) 𝕜)
    (A : Matrix (Fin l) (Fin m) 𝕜) (b : Matrix (Fin r) (Fin m) 𝕜) :
    Matrix (Fin r) (Fin m) 𝕜 :=
  fun i j ↦ σ ((B * U * A + b) i j)

/-- Definitional unfolding of `snoSpectralLayer`. -/
theorem snoSpectralLayer_def {𝕜 : Type*} [Semiring 𝕜] {r k l m : ℕ}
    (σ : 𝕜 → 𝕜) (B : Matrix (Fin r) (Fin k) 𝕜) (U : Matrix (Fin k) (Fin l) 𝕜)
    (A : Matrix (Fin l) (Fin m) 𝕜) (b : Matrix (Fin r) (Fin m) 𝕜) :
    snoSpectralLayer σ B U A b = fun i j ↦ σ ((B * U * A + b) i j) := by rfl

/-- Entrywise evaluation of `snoSpectralLayer`. -/
@[simp, grind =] theorem snoSpectralLayer_apply {𝕜 : Type*} [Semiring 𝕜] {r k l m : ℕ}
    (σ : 𝕜 → 𝕜) (B : Matrix (Fin r) (Fin k) 𝕜) (U : Matrix (Fin k) (Fin l) 𝕜)
    (A : Matrix (Fin l) (Fin m) 𝕜) (b : Matrix (Fin r) (Fin m) 𝕜)
    (i : Fin r) (j : Fin m) :
    snoSpectralLayer σ B U A b i j = σ ((B * U * A + b) i j) := by rfl

/-- `snoChannelLayer` equals `snoSpectralLayer` with `B = 1` and zero-padded constant-mode bias
at row `i = 0`. -/
theorem snoChannelLayer_eq_snoSpectralLayer {𝕜 : Type*} [Semiring 𝕜] {k l m : ℕ}
    (σ : 𝕜 → 𝕜) (U : Matrix (Fin k) (Fin l) 𝕜) (A : Matrix (Fin l) (Fin m) 𝕜)
    (b : Fin m → 𝕜) :
    snoChannelLayer σ U A b =
      snoSpectralLayer σ 1 U A (Matrix.of fun i j ↦ if (i : ℕ) = 0 then b j else 0) := by
  ext i j
  rw [snoChannelLayer_apply, snoSpectralLayer_apply, Matrix.one_mul, Matrix.add_apply,
    Matrix.of_apply]

/-- `snoModeChannelLayer i₀` equals `snoSpectralLayer` with `B = 1` and bias supported on row
`i₀`. -/
theorem snoModeChannelLayer_eq_snoSpectralLayer {𝕜 : Type*} [Semiring 𝕜] {k l m : ℕ}
    (i₀ : Fin k) (σ : 𝕜 → 𝕜) (U : Matrix (Fin k) (Fin l) 𝕜) (A : Matrix (Fin l) (Fin m) 𝕜)
    (b : Fin m → 𝕜) :
    snoModeChannelLayer i₀ σ U A b =
      snoSpectralLayer σ 1 U A (Matrix.of fun i j ↦ if i = i₀ then b j else 0) := by
  ext i j
  rw [snoModeChannelLayer_apply, snoSpectralLayer_apply, Matrix.one_mul, Matrix.add_apply,
    Matrix.of_apply]

/-- `snoGridChannelLayer` equals `snoSpectralLayer` with `B = 1` and row-broadcast bias. -/
theorem snoGridChannelLayer_eq_snoSpectralLayer {𝕜 : Type*} [Semiring 𝕜] {k l m : ℕ}
    (σ : 𝕜 → 𝕜) (U : Matrix (Fin k) (Fin l) 𝕜) (A : Matrix (Fin l) (Fin m) 𝕜)
    (b : Fin m → 𝕜) :
    snoGridChannelLayer σ U A b = snoSpectralLayer σ 1 U A (Matrix.of fun _ j ↦ b j) := by
  ext i j
  rw [snoGridChannelLayer_apply, snoSpectralLayer_apply, Matrix.one_mul, Matrix.add_apply,
    Matrix.of_apply]

/-- Linear `snoChannelLayer` agrees entrywise with `zeroPadAdd` between each column of `U * A`
and the length-`1` constant-mode vector `fun _ : Fin 1 ↦ b j`. -/
theorem snoChannelLayer_id_eq_zeroPadAdd {k l m : ℕ}
    (U : Matrix (Fin k) (Fin l) ℝ) (A : Matrix (Fin l) (Fin m) ℝ)
    (b : Fin m → ℝ) (i : Fin k) (j : Fin m) :
    snoChannelLayer id U A b i j =
      zeroPadAdd (fun r ↦ (U * A) r j) (fun _ : Fin 1 ↦ b j)
        ⟨i.1, lt_of_lt_of_le i.isLt (Nat.le_max_left k 1)⟩ := by
  rw [snoChannelLayer_apply, id_eq, zeroPadAdd_apply, zeroPadSeq_of_lt _ i.isLt]
  congr 1
  by_cases hi : (i : ℕ) = 0
  · simp [hi]
  · simp [hi]

/-- Adding the non-conformable bias `b ∈ ℝ^{1 × m}` in `snoChannelLayer` (`0 < k`, `σ = id`)
synthesizes in Chebyshev space to adding the constant function `b j` to each column of `U * A`. -/
theorem chebSynthesis_snoChannelLayer_id {k l m : ℕ} (hk : 0 < k)
    (U : Matrix (Fin k) (Fin l) ℝ) (A : Matrix (Fin l) (Fin m) ℝ)
    (b : Fin m → ℝ) (j : Fin m) (x : ℝ) :
    chebSynthesis (fun i : Fin k ↦ snoChannelLayer id U A b i j) x =
      chebSynthesis (fun i : Fin k ↦ (U * A) i j) x + b j := by
  simp only [chebSynthesis_apply, snoChannelLayer_apply, id_eq, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single ⟨0, hk⟩]
  · simp
  · intro i _ hi
    have hval : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [hval]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Apply a linear map `E` independently to each function column of `U`. -/
@[nolint defsWithUnderscore]
def transformCols {𝕜 : Type*} [Semiring 𝕜] {k l : ℕ}
    (E : (Fin k → 𝕜) →ₗ[𝕜] (Fin k → 𝕜)) (U : Matrix (Fin k) (Fin l) 𝕜) :
    Matrix (Fin k) (Fin l) 𝕜 :=
  fun i j ↦ E (fun r ↦ U r j) i

/-- Definitional unfolding of `transformCols`. -/
theorem transformCols_def {𝕜 : Type*} [Semiring 𝕜] {k l : ℕ}
    (E : (Fin k → 𝕜) →ₗ[𝕜] (Fin k → 𝕜)) (U : Matrix (Fin k) (Fin l) 𝕜) :
    transformCols E U = fun i j ↦ E (fun r ↦ U r j) i := by rfl

/-- Entrywise evaluation of `transformCols`. -/
@[simp, grind =] theorem transformCols_apply {𝕜 : Type*} [Semiring 𝕜] {k l : ℕ}
    (E : (Fin k → 𝕜) →ₗ[𝕜] (Fin k → 𝕜)) (U : Matrix (Fin k) (Fin l) 𝕜)
    (i : Fin k) (j : Fin l) :
    transformCols E U i j = E (fun r ↦ U r j) i := by rfl

/-- `transformCols E` is additive in the matrix argument. -/
theorem transformCols_add {𝕜 : Type*} [Semiring 𝕜] {k l : ℕ}
    (E : (Fin k → 𝕜) →ₗ[𝕜] (Fin k → 𝕜)) (U V : Matrix (Fin k) (Fin l) 𝕜) :
    transformCols E (U + V) = transformCols E U + transformCols E V := by
  ext i j
  have hcol : (fun r ↦ (U + V) r j) = (fun r ↦ U r j) + (fun r ↦ V r j) := by rfl
  rw [transformCols_apply, Matrix.add_apply, transformCols_apply, transformCols_apply, hcol,
    map_add, Pi.add_apply]

/-- Column-wise transform `transformCols E` commutes with right feature mixing `A`. -/
theorem transformCols_mul_right {𝕜 : Type*} [CommSemiring 𝕜] {k l m : ℕ}
    (E : (Fin k → 𝕜) →ₗ[𝕜] (Fin k → 𝕜)) (U : Matrix (Fin k) (Fin l) 𝕜)
    (A : Matrix (Fin l) (Fin m) 𝕜) :
    transformCols E (U * A) = transformCols E U * A := by
  ext i j
  have hcol : (fun r ↦ (U * A) r j) = ∑ p : Fin l, A p j • (fun r ↦ U r p) := by
    ext r; simp [Matrix.mul_apply, mul_comm]
  rw [transformCols_apply, hcol, map_sum, Finset.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, transformCols_apply]

/-- Column-wise transform `transformCols E` conjugates left multiplication by `B`. -/
theorem transformCols_mul_left {𝕜 : Type*} [CommSemiring 𝕜] {k l : ℕ}
    (E : (Fin k → 𝕜) ≃ₗ[𝕜] (Fin k → 𝕜)) (B : Matrix (Fin k) (Fin k) 𝕜)
    (U : Matrix (Fin k) (Fin l) 𝕜) :
    transformCols E.toLinearMap (B * U) =
      LinearMap.toMatrix' (E.toLinearMap.comp ((Matrix.toLin' B).comp E.symm.toLinearMap)) *
        transformCols E.toLinearMap U := by
  ext i j; rw [transformCols_apply, Matrix.mul_apply]
  have hcol : (fun r ↦ (B * U) r j) = Matrix.toLin' B (fun p ↦ U p j) := by
    ext r; rw [Matrix.mul_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hrhs : (∑ p : Fin k,
      LinearMap.toMatrix' (E.toLinearMap.comp ((Matrix.toLin' B).comp E.symm.toLinearMap)) i p *
        transformCols E.toLinearMap U p j) =
      Matrix.toLin'
        (LinearMap.toMatrix' (E.toLinearMap.comp ((Matrix.toLin' B).comp E.symm.toLinearMap)))
        (E (fun r ↦ U r j)) i := by
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]; rfl
  rw [hcol, hrhs, Matrix.toLin'_toMatrix', LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

/-- Duality conjugation of `snoSpectralLayer` under `E` whenever `\sigma` commutes with `E`. -/
theorem transformCols_snoSpectralLayer {𝕜 : Type*} [CommSemiring 𝕜] {k l m : ℕ}
    (E : (Fin k → 𝕜) ≃ₗ[𝕜] (Fin k → 𝕜)) (σ : 𝕜 → 𝕜)
    (hσ : ∀ (v : Fin k → 𝕜) (i : Fin k), E (fun p ↦ σ (v p)) i = σ (E v i))
    (B : Matrix (Fin k) (Fin k) 𝕜) (U : Matrix (Fin k) (Fin l) 𝕜)
    (A : Matrix (Fin l) (Fin m) 𝕜) (b : Matrix (Fin k) (Fin m) 𝕜) :
    transformCols E.toLinearMap (snoSpectralLayer σ B U A b) =
      snoSpectralLayer σ
        (LinearMap.toMatrix' (E.toLinearMap.comp ((Matrix.toLin' B).comp E.symm.toLinearMap)))
        (transformCols E.toLinearMap U) A (transformCols E.toLinearMap b) := by
  ext i j
  have hlin : transformCols E.toLinearMap (B * U * A + b) =
      LinearMap.toMatrix' (E.toLinearMap.comp ((Matrix.toLin' B).comp E.symm.toLinearMap)) *
        transformCols E.toLinearMap U * A + transformCols E.toLinearMap b := by
    rw [transformCols_add, transformCols_mul_right, transformCols_mul_left]
  calc
    transformCols E.toLinearMap (snoSpectralLayer σ B U A b) i j
      = E (fun p ↦ σ ((B * U * A + b) p j)) i := by rfl
    _ = σ (E (fun p ↦ (B * U * A + b) p j) i) := hσ (fun p ↦ (B * U * A + b) p j) i
    _ = σ ((transformCols E.toLinearMap (B * U * A + b)) i j) := by rfl
    _ = snoSpectralLayer σ
          (LinearMap.toMatrix' (E.toLinearMap.comp ((Matrix.toLin' B).comp E.symm.toLinearMap)))
          (transformCols E.toLinearMap U) A (transformCols E.toLinearMap b) i j := by
        rw [hlin, snoSpectralLayer_apply]

/-- Unconditional duality conjugation of a linear (`\sigma = \mathrm{id}`) SNO spectral layer. -/
theorem transformCols_snoSpectralLayer_id {𝕜 : Type*} [CommSemiring 𝕜] {k l m : ℕ}
    (E : (Fin k → 𝕜) ≃ₗ[𝕜] (Fin k → 𝕜))
    (B : Matrix (Fin k) (Fin k) 𝕜) (U : Matrix (Fin k) (Fin l) 𝕜)
    (A : Matrix (Fin l) (Fin m) 𝕜) (b : Matrix (Fin k) (Fin m) 𝕜) :
    transformCols E.toLinearMap (snoSpectralLayer id B U A b) =
      snoSpectralLayer id
        (LinearMap.toMatrix' (E.toLinearMap.comp ((Matrix.toLin' B).comp E.symm.toLinearMap)))
        (transformCols E.toLinearMap U) A (transformCols E.toLinearMap b) :=
  transformCols_snoSpectralLayer E id (fun _ _ ↦ rfl) B U A b

/-- Residual grid-spectral-grid `xcSNO` block `E^{-1}(N_2(E(U)) + E(U))` on function columns. -/
@[nolint defsWithUnderscore]
noncomputable def xcsnoResidualBlock {𝕜 : Type*} [Ring 𝕜] {k l : ℕ}
    (E : (Fin k → 𝕜) ≃ₗ[𝕜] (Fin k → 𝕜))
    (N₂ : Matrix (Fin k) (Fin l) 𝕜 → Matrix (Fin k) (Fin l) 𝕜)
    (U : Matrix (Fin k) (Fin l) 𝕜) : Matrix (Fin k) (Fin l) 𝕜 :=
  transformCols E.symm.toLinearMap
    (N₂ (transformCols E.toLinearMap U) + transformCols E.toLinearMap U)

/-- Definitional unfolding of `xcsnoResidualBlock`. -/
theorem xcsnoResidualBlock_def {𝕜 : Type*} [Ring 𝕜] {k l : ℕ}
    (E : (Fin k → 𝕜) ≃ₗ[𝕜] (Fin k → 𝕜))
    (N₂ : Matrix (Fin k) (Fin l) 𝕜 → Matrix (Fin k) (Fin l) 𝕜)
    (U : Matrix (Fin k) (Fin l) 𝕜) :
    xcsnoResidualBlock E N₂ U =
      transformCols E.symm.toLinearMap
        (N₂ (transformCols E.toLinearMap U) + transformCols E.toLinearMap U) := by
  rfl

/-- Linear `xcSNO` residual block simplifies to the conjugated grid layer plus `U`. -/
theorem xcsnoResidualBlock_linear {𝕜 : Type*} [CommRing 𝕜] {k l : ℕ}
    (E : (Fin k → 𝕜) ≃ₗ[𝕜] (Fin k → 𝕜))
    (B : Matrix (Fin k) (Fin k) 𝕜) (U : Matrix (Fin k) (Fin l) 𝕜)
    (A : Matrix (Fin l) (Fin l) 𝕜) (b : Matrix (Fin k) (Fin l) 𝕜) :
    xcsnoResidualBlock E (fun V ↦ snoSpectralLayer id B V A b) U =
      snoSpectralLayer id
        (LinearMap.toMatrix' (E.symm.toLinearMap.comp ((Matrix.toLin' B).comp E.toLinearMap)))
        U A (transformCols E.symm.toLinearMap b) + U := by
  have hconj := transformCols_snoSpectralLayer_id E.symm B (transformCols E.toLinearMap U) A b
  have hinv : ∀ W : Matrix (Fin k) (Fin l) 𝕜,
      transformCols E.symm.toLinearMap (transformCols E.toLinearMap W) = W := fun W ↦ by
    ext i j; simp [transformCols_apply]
  dsimp [xcsnoResidualBlock]
  rw [transformCols_add, hconj, hinv]
  simp only [LinearEquiv.symm_symm]

/-- Duality conjugation between Chebyshev `SNO(Ch)` and Chebyshev-grid `xSNO(Ch)`. -/
theorem dct1Equiv_transformCols_snoSpectralLayer {n l m : ℕ} (hn : 1 ≤ n)
    (σ : ℝ → ℝ)
    (hσ : ∀ (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)),
      dct1Equiv hn (fun p ↦ σ (v p)) i = σ (dct1Equiv hn v i))
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (U : Matrix (Fin (n + 1)) (Fin l) ℝ)
    (A : Matrix (Fin l) (Fin m) ℝ)
    (b : Matrix (Fin (n + 1)) (Fin m) ℝ) :
    transformCols (dct1Equiv hn).toLinearMap (snoSpectralLayer σ B U A b) =
      snoSpectralLayer σ
        (LinearMap.toMatrix' ((dct1Equiv hn).toLinearMap.comp
          ((Matrix.toLin' B).comp (dct1Equiv hn).symm.toLinearMap)))
        (transformCols (dct1Equiv hn).toLinearMap U) A
        (transformCols (dct1Equiv hn).toLinearMap b) :=
  transformCols_snoSpectralLayer (dct1Equiv hn) σ hσ B U A b

/-- Unconditional DCT-I conjugation between linear (`\sigma = \mathrm{id}`) `SNO(Ch)` and
Chebyshev-grid `xSNO(Ch)`. -/
theorem dct1Equiv_transformCols_snoSpectralLayer_id {n l m : ℕ} (hn : 1 ≤ n)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (U : Matrix (Fin (n + 1)) (Fin l) ℝ)
    (A : Matrix (Fin l) (Fin m) ℝ)
    (b : Matrix (Fin (n + 1)) (Fin m) ℝ) :
    transformCols (dct1Equiv hn).toLinearMap (snoSpectralLayer id B U A b) =
      snoSpectralLayer id
        (LinearMap.toMatrix' ((dct1Equiv hn).toLinearMap.comp
          ((Matrix.toLin' B).comp (dct1Equiv hn).symm.toLinearMap)))
        (transformCols (dct1Equiv hn).toLinearMap U) A
        (transformCols (dct1Equiv hn).toLinearMap b) :=
  transformCols_snoSpectralLayer_id (dct1Equiv hn) B U A b

/-- Duality conjugation of `snoChannelLayer`: zero-padded constant-mode bias at `i = 0` in
Chebyshev coefficient space transforms under `dct1Equiv` to uniform row-broadcasting
`snoGridChannelLayer` in Chebyshev grid space (`xSNO(Ch)`). -/
theorem dct1Equiv_transformCols_snoChannelLayer {n l m : ℕ} (hn : 1 ≤ n)
    (σ : ℝ → ℝ)
    (hσ : ∀ (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)),
      dct1Equiv hn (fun p ↦ σ (v p)) i = σ (dct1Equiv hn v i))
    (U : Matrix (Fin (n + 1)) (Fin l) ℝ)
    (A : Matrix (Fin l) (Fin m) ℝ)
    (b : Fin m → ℝ) :
    transformCols (dct1Equiv hn).toLinearMap (snoChannelLayer σ U A b) =
      snoGridChannelLayer σ (transformCols (dct1Equiv hn).toLinearMap U) A b := by
  have hB : LinearMap.toMatrix' ((dct1Equiv hn).toLinearMap.comp
      ((Matrix.toLin' (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).comp
        (dct1Equiv hn).symm.toLinearMap)) = 1 := by
    ext i j
    rw [Matrix.toLin'_one]
    simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]
  have hb : transformCols (dct1Equiv hn).toLinearMap
      (Matrix.of fun (i : Fin (n + 1)) (j : Fin m) ↦ if (i : ℕ) = 0 then b j else 0) =
      Matrix.of fun _ j ↦ b j := by
    ext i j
    rw [transformCols_apply, LinearEquiv.coe_coe, dct1Equiv_apply]
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp
    · intro p _ hp
      simp [hp]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [snoChannelLayer_eq_snoSpectralLayer, dct1Equiv_transformCols_snoSpectralLayer hn σ hσ,
    hB, hb, snoGridChannelLayer_eq_snoSpectralLayer]

/-- Unconditional DCT-I conjugation of a linear (`\sigma = \mathrm{id}`) `snoChannelLayer` to
`snoGridChannelLayer`. -/
theorem dct1Equiv_transformCols_snoChannelLayer_id {n l m : ℕ} (hn : 1 ≤ n)
    (U : Matrix (Fin (n + 1)) (Fin l) ℝ)
    (A : Matrix (Fin l) (Fin m) ℝ)
    (b : Fin m → ℝ) :
    transformCols (dct1Equiv hn).toLinearMap (snoChannelLayer id U A b) =
      snoGridChannelLayer id (transformCols (dct1Equiv hn).toLinearMap U) A b :=
  dct1Equiv_transformCols_snoChannelLayer hn id (fun _ _ ↦ rfl) U A b

/-- Canonical bijection `j \mapsto j - N` from `Fin (2 * N + 1)` to `[-N, N] \subset \mathbb{Z}`. -/
@[nolint defsWithUnderscore]
def fourierModeEquiv (N : ℕ) :
    Fin (2 * N + 1) ≃ {k : ℤ // k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)} where
  toFun j := ⟨(j : ℤ) - (N : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun k := ⟨(k.1 + (N : ℤ)).toNat, by have hk := Finset.mem_Icc.mp k.2; omega⟩
  left_inv j := by ext; simp
  right_inv k := by ext; have hk := Finset.mem_Icc.mp k.2; simp only [Int.ofNat_toNat]; omega

/-- Forward evaluation of `fourierModeEquiv`. -/
@[simp] theorem fourierModeEquiv_apply (N : ℕ) (j : Fin (2 * N + 1)) :
    (fourierModeEquiv N j).1 = (j : ℤ) - (N : ℤ) := by
  rfl

/-- Inverse evaluation of `fourierModeEquiv`. -/
@[simp] theorem fourierModeEquiv_symm_apply (N : ℕ)
    (k : {k : ℤ // k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)}) :
    ((fourierModeEquiv N).symm k : ℕ) = (k.1 + (N : ℤ)).toNat := by
  rfl

/-- `(2 N + 1)`-dimensional DFT linear equivalence on `Fin (2 * N + 1) \to \mathbb{C}` induced by
`trigSamplingEquiv N`. -/
@[nolint defsWithUnderscore]
noncomputable def trigSamplingFinEquiv (N : ℕ) :
    (Fin (2 * N + 1) → ℂ) ≃ₗ[ℂ] (Fin (2 * N + 1) → ℂ) :=
  (LinearEquiv.funCongrLeft ℂ ℂ (fourierModeEquiv N).symm).trans (trigSamplingEquiv N)

/-- Explicit evaluation of `trigSamplingFinEquiv`. -/
theorem trigSamplingFinEquiv_apply (N : ℕ) (v : Fin (2 * N + 1) → ℂ) (j : Fin (2 * N + 1)) :
    trigSamplingFinEquiv N v j =
      ∑ p : Fin (2 * N + 1), v p *
        Complex.exp (Complex.I * Real.pi * (((p : ℤ) - (N : ℤ) : ℤ) : ℂ) *
          ((-1 + 2 * (j : ℝ) / ((2 * N + 1 : ℕ) : ℝ) : ℝ) : ℂ)) := by
  change trigSamplingEquiv N (fun k ↦ v ((fourierModeEquiv N).symm k)) j = _
  rw [trigSamplingEquiv_apply, ← Equiv.sum_comp (fourierModeEquiv N)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [trigHarmonic_apply, uniformGrid_apply]

/-- Duality conjugation between Fourier `SNO(F)` and uniform-grid `xSNO(F)`. -/
theorem trigSamplingEquiv_transformCols_snoSpectralLayer {N l m : ℕ}
    (σ : ℂ → ℂ)
    (hσ : ∀ (v : Fin (2 * N + 1) → ℂ) (i : Fin (2 * N + 1)),
      trigSamplingFinEquiv N (fun p ↦ σ (v p)) i = σ (trigSamplingFinEquiv N v i))
    (B : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℂ)
    (U : Matrix (Fin (2 * N + 1)) (Fin l) ℂ)
    (A : Matrix (Fin l) (Fin m) ℂ)
    (b : Matrix (Fin (2 * N + 1)) (Fin m) ℂ) :
    transformCols (trigSamplingFinEquiv N).toLinearMap (snoSpectralLayer σ B U A b) =
      snoSpectralLayer σ
        (LinearMap.toMatrix' ((trigSamplingFinEquiv N).toLinearMap.comp
          ((Matrix.toLin' B).comp (trigSamplingFinEquiv N).symm.toLinearMap)))
        (transformCols (trigSamplingFinEquiv N).toLinearMap U) A
        (transformCols (trigSamplingFinEquiv N).toLinearMap b) :=
  transformCols_snoSpectralLayer (trigSamplingFinEquiv N) σ hσ B U A b

/-- Unconditional DFT conjugation between linear (`\sigma = \mathrm{id}`) `SNO(F)` and
uniform-grid `xSNO(F)`. -/
theorem trigSamplingEquiv_transformCols_snoSpectralLayer_id {N l m : ℕ}
    (B : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℂ)
    (U : Matrix (Fin (2 * N + 1)) (Fin l) ℂ)
    (A : Matrix (Fin l) (Fin m) ℂ)
    (b : Matrix (Fin (2 * N + 1)) (Fin m) ℂ) :
    transformCols (trigSamplingFinEquiv N).toLinearMap (snoSpectralLayer id B U A b) =
      snoSpectralLayer id
        (LinearMap.toMatrix' ((trigSamplingFinEquiv N).toLinearMap.comp
          ((Matrix.toLin' B).comp (trigSamplingFinEquiv N).symm.toLinearMap)))
        (transformCols (trigSamplingFinEquiv N).toLinearMap U) A
        (transformCols (trigSamplingFinEquiv N).toLinearMap b) :=
  transformCols_snoSpectralLayer_id (trigSamplingFinEquiv N) B U A b

/-- Duality conjugation of `snoModeChannelLayer ⟨N, _⟩`: zero-padded constant-mode bias at the
zero-frequency mode `k = 0` (`i₀ = N`) in centered Fourier space `SNO(F)` transforms under
`trigSamplingFinEquiv N` to uniform row-broadcasting `snoGridChannelLayer` on the uniform grid
(`xSNO(F)`). -/
theorem trigSamplingEquiv_transformCols_snoModeChannelLayer {N l m : ℕ}
    (σ : ℂ → ℂ)
    (hσ : ∀ (v : Fin (2 * N + 1) → ℂ) (i : Fin (2 * N + 1)),
      trigSamplingFinEquiv N (fun p ↦ σ (v p)) i = σ (trigSamplingFinEquiv N v i))
    (U : Matrix (Fin (2 * N + 1)) (Fin l) ℂ)
    (A : Matrix (Fin l) (Fin m) ℂ)
    (b : Fin m → ℂ) :
    transformCols (trigSamplingFinEquiv N).toLinearMap
        (snoModeChannelLayer ⟨N, by omega⟩ σ U A b) =
      snoGridChannelLayer σ (transformCols (trigSamplingFinEquiv N).toLinearMap U) A b := by
  have hB : LinearMap.toMatrix' ((trigSamplingFinEquiv N).toLinearMap.comp
      ((Matrix.toLin' (1 : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℂ)).comp
        (trigSamplingFinEquiv N).symm.toLinearMap)) = 1 := by
    ext i j
    rw [Matrix.toLin'_one]
    simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]
  let z0 : {k : ℤ // k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)} :=
    ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hinv : (fourierModeEquiv N).symm z0 = ⟨N, by omega⟩ := by
    ext; simp [fourierModeEquiv, z0]
  have hb : transformCols (trigSamplingFinEquiv N).toLinearMap
      (Matrix.of fun (i : Fin (2 * N + 1)) (j : Fin m) ↦
        if i = ⟨N, by omega⟩ then b j else 0) =
      Matrix.of fun _ j ↦ b j := by
    ext i j
    rw [transformCols_apply, LinearEquiv.coe_coe]
    change trigSamplingEquiv N
      (fun k ↦ if (fourierModeEquiv N).symm k = ⟨N, by omega⟩ then b j else 0) i = b j
    rw [trigSamplingEquiv_apply, Finset.sum_eq_single z0]
    · simp [hinv, z0]
    · intro k _ hk
      have hne : (fourierModeEquiv N).symm k ≠ ⟨N, by omega⟩ :=
        fun heq ↦ hk ((fourierModeEquiv N).symm.injective (heq.trans hinv.symm))
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [snoModeChannelLayer_eq_snoSpectralLayer,
    trigSamplingEquiv_transformCols_snoSpectralLayer σ hσ, hB, hb,
    snoGridChannelLayer_eq_snoSpectralLayer]

/-- Unconditional DFT conjugation of a linear (`\sigma = \mathrm{id}`) centered-Fourier
`snoModeChannelLayer ⟨N, _⟩` to `snoGridChannelLayer`. -/
theorem trigSamplingEquiv_transformCols_snoModeChannelLayer_id {N l m : ℕ}
    (U : Matrix (Fin (2 * N + 1)) (Fin l) ℂ)
    (A : Matrix (Fin l) (Fin m) ℂ)
    (b : Fin m → ℂ) :
    transformCols (trigSamplingFinEquiv N).toLinearMap
        (snoModeChannelLayer ⟨N, by omega⟩ id U A b) =
      snoGridChannelLayer id (transformCols (trigSamplingFinEquiv N).toLinearMap U) A b :=
  trigSamplingEquiv_transformCols_snoModeChannelLayer id (fun _ _ ↦ rfl) U A b

/-- Non-vacuity witness on the Chebyshev quasimatrix dimensions (`m = 5`, `n \in \{4, 8, 6\}`,
`r = 6`, `d = 2`). -/
theorem chebyshev_quasimatrix_dimensions_witness
    (χ₄ : Fin 4 → ℝ) (ψ₈ : Fin 8 → ℝ)
    (χ₂ : Fin 2 → ℝ) (ψ₆ : Fin 6 → ℝ)
    (Φ₆₂ : Matrix (Fin 6) (Fin 2) ℝ) (Χ₂₄ : Matrix (Fin 2) (Fin 4) ℝ)
    (ψ₅ : Fin 5 → ℝ) (x : ℝ) :
    (chebSynthesis (zeroPadAdd χ₄ ψ₈) x = chebSynthesis χ₄ x + chebSynthesis ψ₈ x) ∧
    (∫ t, chebSynthesis χ₂ t * chebSynthesis ψ₆ t ∂measureT =
      Real.pi * χ₂ 0 * ψ₆ 0 + (Real.pi / 2) * χ₂ 1 * ψ₆ 1) ∧
    (chebSynthesis (chebLowRankIntegralOp Φ₆₂ Χ₂₄ ψ₅) x =
      ∫ y, (∑ l : Fin 2,
        chebSynthesis (fun k ↦ Φ₆₂ k l) x * chebSynthesis (fun j ↦ Χ₂₄ l j) y) *
        chebSynthesis ψ₅ y ∂measureT) := by
  refine ⟨chebSynthesis_zeroPadAdd χ₄ ψ₈ x, ?_, chebSynthesis_chebLowRankIntegralOp Φ₆₂ Χ₂₄ ψ₅ x⟩
  rw [integral_chebSynthesis_mul_measureT, chebWeightedInner_apply]
  have hmin : min 2 6 = 2 := by rfl
  rw [hmin, Finset.sum_range_succ, Finset.sum_range_one]
  simp

end Papers.arxiv_2205_10573
