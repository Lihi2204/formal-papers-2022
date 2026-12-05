module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eduarda T. C. Chagas, Alejandro C. Frery, Juliana Gambini, Magdalena M. Lucini, Heitor S. Ramos,
and Andrea A. Rey, "Statistical Properties of the Entropy from Ordinal Patterns",
arXiv:2209.07650 (v1), https://arxiv.org/abs/2209.07650v1. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.Function.TendstoInDistribution
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Data.Fintype.Perm
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Multinomial.Moments
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Bandt–Pompe Ordinal Patterns and the Multinomial Model (`arXiv:2209.07650`, Section 2)

This module formalizes Section 2 of Chagas, Frery, Gambini, Lucini, Ramos, and Rey
(*"Statistical Properties of the Entropy from Ordinal Patterns"*, `arXiv:2209.07650v1`):

1. **Bandt–Pompe symbolization and empirical histograms**: for a tie-free real-valued time series
   `x : Fin (n + D - 1) → ℝ` (`1 ≤ D`), each sliding window of length `D` is mapped to its unique
   sorting permutation in `Equiv.Perm (Fin D)` (of cardinality `Nat.factorial D`), inducing pattern
   counts `ordinalPatternCount`, empirical proportions `ordinalPatternHist`, and the empirical
   probability simplex `ordinalPatternSimplex`.
2. **Multinomial probability mass function and exact moments**: under `multinomialMeasure n p` on
   `ι → ℕ`, formalizes the joint factorial PMF, coordinate means `n pₗ`, variances
   `n pₗ (1 - pₗ)`, covariances `-n pₗ pⱼ` (`l ≠ j`), and Pearson correlations
   `-√((pₗ pⱼ) / ((1 - pₗ)(1 - pⱼ)))` (`l ≠ j`), as well as the mean and covariance of the
   centered scaled frequency vector `√n (p̂ₙ - p)`.
3. **Multinomial central limit theorem**: proves weak convergence of `√n (p̂ₙ - p)` to
   `multivariateGaussian 0 (multinomialCovMatrix p)` for i.i.d. categorical trials and general
   `Mult(n, p)` random vectors.

## Main declarations

- `Papers.arxiv_2209_07650.windowSubseq`,
  `Papers.arxiv_2209_07650.bandtPompeSymbol`,
  `Papers.arxiv_2209_07650.seriesOrdinalPattern`,
  `Papers.arxiv_2209_07650.ordinalPatternCount`,
  `Papers.arxiv_2209_07650.ordinalPatternHist`,
  `Papers.arxiv_2209_07650.ordinalPatternSimplex`: Bandt–Pompe symbolization and
  empirical histogram of ordinal patterns.
- `Papers.arxiv_2209_07650.multinomialPmf_eq`,
  `Papers.arxiv_2209_07650.multinomialCount_mean`,
  `Papers.arxiv_2209_07650.multinomialCount_var`,
  `Papers.arxiv_2209_07650.multinomialCount_cov_of_ne`,
  `Papers.arxiv_2209_07650.multinomialCount_corr_of_ne`: multinomial PMF and moments.
- `Papers.arxiv_2209_07650.multinomialFreq`,
  `Papers.arxiv_2209_07650.multinomialFreqEuclidean`,
  `Papers.arxiv_2209_07650.multinomialCovMatrix`,
  `Papers.arxiv_2209_07650.multinomialCenteredScaled`,
  `Papers.arxiv_2209_07650.hasLaw_empiricalCounts_multinomialMeasure`,
  `Papers.arxiv_2209_07650.tendstoInDistribution_multinomialFreq_clt`,
  `Papers.arxiv_2209_07650.tendstoInDistribution_multinomialFreq_clt_of_hasLaw`: relative
  frequency estimator and multinomial central limit theorem.
- `Papers.arxiv_2209_07650.exists_tieFreeSeries_ordinalPatternHist`: concrete
  non-vacuity witness for Bandt–Pompe symbolization at embedding dimension `D = 3`.

## Source correspondence

- `main.tex` (`\label{Sec:OP_and_Multinomial}`, lines 135–198):
  - Bandt–Pompe symbolization & histogram (lines 137–148): `windowSubseq`, `bandtPompeSymbol`,
    `seriesOrdinalPattern`, `ordinalPatternCount`, `ordinalPatternHist`, `ordinalPatternSimplex`.
  - Multinomial distribution `\label{eq:DistMultinomial}` (lines 158–161): `multinomialPmf_eq`.
  - Multinomial moments Eqs. (2)–(5) (lines 170–175): `multinomialCount_mean`,
    `multinomialCount_var`, `multinomialCount_cov_of_ne`, `multinomialCount_corr_of_ne`.
  - Relative frequencies & CLT Eqs. (6)–(7), `\label{eq:YnDist}` (lines 180–196):
    `multinomialFreq`, `hasLaw_empiricalCounts_multinomialMeasure`, `multinomialFreq_mean`,
    `multinomialFreq_var`, `multinomialFreq_cov_of_ne`, `multinomialCovMatrix`,
    `multinomialCenteredScaled_mean`, `multinomialCenteredScaled_covMatrix`,
    `tendstoInDistribution_multinomialFreq_clt`,
    `tendstoInDistribution_multinomialFreq_clt_of_hasLaw`.

## Formalization Notes

- In Eq. (5) (`main.tex:174`), the correlation `\varrho(N_\ell, N_j)` for `\ell \neq j` is written
  without its negative sign; `multinomialCount_corr_of_ne` establishes the signed identity
  `-√((pₗ pⱼ) / ((1 - pₗ)(1 - pⱼ)))`.
- In Eq. (18) (`main.tex:314`), the off-diagonal entry of `D_p - p pᵀ` is written as `p_\ell p_j`
  without its negative sign; `multinomialCovMatrix_offDiag` establishes `-p_\ell p_j`.
-/

@[expose] public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2209_07650

/-! ### 1. Bandt–Pompe Ordinal Pattern Symbolization and Empirical Histograms -/

section BandtPompe

/-- Sliding window subsequence `(x_j, x_{j+1}, ..., x_{j+D-1})` of embedding dimension `D` (`1 ≤ D`)
extracted at starting index `j : Fin n` from a time series `x : Fin (n + D - 1) → ℝ`. -/
def windowSubseq {n D : ℕ} (hD : 1 ≤ D) (x : Fin (n + D - 1) → ℝ) (j : Fin n)
    (i : Fin D) : ℝ :=
  x ⟨j.1 + i.1, by omega⟩

/-- Definitional unfolding of `windowSubseq`. -/
theorem windowSubseq_def {n D : ℕ} (hD : 1 ≤ D) (x : Fin (n + D - 1) → ℝ) (j : Fin n)
    (i : Fin D) :
    windowSubseq hD x j i = x ⟨j.1 + i.1, by omega⟩ := rfl

/-- Every sliding window of a tie-free (injective) real time series is injective. -/
theorem injective_windowSubseq {n D : ℕ} (hD : 1 ≤ D) {x : Fin (n + D - 1) → ℝ}
    (hx : Function.Injective x) (j : Fin n) :
    Function.Injective (windowSubseq hD x j) := by
  intro i₁ i₂ h
  have hinj := hx h
  ext
  exact Nat.add_left_cancel (Fin.mk.inj hinj)

/-- The Bandt–Pompe ordinal pattern symbol `π ∈ Equiv.Perm (Fin D)` associated to a window
`w : Fin D → ℝ`, defined as the sorting permutation ordering `w` increasingly. -/
def bandtPompeSymbol {D : ℕ} (w : Fin D → ℝ) : Equiv.Perm (Fin D) :=
  Tuple.sort w

/-- Definitional unfolding of `bandtPompeSymbol`. -/
theorem bandtPompeSymbol_def {D : ℕ} (w : Fin D → ℝ) :
    bandtPompeSymbol w = Tuple.sort w := rfl

/-- On a tie-free (injective) window `w : Fin D → ℝ`, `w ∘ bandtPompeSymbol w` is strictly
increasing. -/
theorem strictMono_comp_bandtPompeSymbol {D : ℕ} {w : Fin D → ℝ} (hw : Function.Injective w) :
    StrictMono (w ∘ bandtPompeSymbol w) := by
  intro i j hij
  exact (Tuple.monotone_sort w hij.le).lt_of_ne
    (fun h ↦ hij.ne ((Tuple.sort w).injective (hw h)))

/-- Uniqueness of the Bandt–Pompe sorting permutation on a tie-free window `w : Fin D → ℝ`:
`σ = bandtPompeSymbol w` if and only if `w ∘ σ` is strictly increasing. -/
theorem eq_bandtPompeSymbol_iff_strictMono {D : ℕ} {w : Fin D → ℝ} (hw : Function.Injective w)
    (σ : Equiv.Perm (Fin D)) :
    σ = bandtPompeSymbol w ↔ StrictMono (w ∘ σ) := by
  rw [bandtPompeSymbol_def]
  constructor
  · rintro rfl
    exact strictMono_comp_bandtPompeSymbol hw
  · intro hsm
    rw [Tuple.eq_sort_iff]
    refine ⟨hsm.monotone, fun i j _ hw_eq ↦ ?_⟩
    have h1 : σ i = σ j := hw hw_eq
    exact le_of_eq h1

/-- Rank-order characterization of the Bandt–Pompe sorting permutation on a tie-free
window `w : Fin D → ℝ`: `(bandtPompeSymbol w).symm i < (bandtPompeSymbol w).symm j ↔
w i < w j`. -/
theorem bandtPompeSymbol_symm_lt_iff {D : ℕ} {w : Fin D → ℝ} (hw : Function.Injective w)
    (i j : Fin D) :
    (bandtPompeSymbol w).symm i < (bandtPompeSymbol w).symm j ↔ w i < w j := by
  have hsm := strictMono_comp_bandtPompeSymbol hw
  simpa using (hsm.lt_iff_lt (a := (bandtPompeSymbol w).symm i)
    (b := (bandtPompeSymbol w).symm j)).symm

/-- The sequence of Bandt–Pompe ordinal pattern symbols `π₁, ..., πₙ` of a time series
`x : Fin (n + D - 1) → ℝ` with embedding dimension `D` (`1 ≤ D`). -/
def seriesOrdinalPattern {n D : ℕ} (hD : 1 ≤ D) (x : Fin (n + D - 1) → ℝ)
    (j : Fin n) : Equiv.Perm (Fin D) :=
  bandtPompeSymbol (windowSubseq hD x j)

/-- Definitional unfolding of `seriesOrdinalPattern`. -/
theorem seriesOrdinalPattern_def {n D : ℕ} (hD : 1 ≤ D) (x : Fin (n + D - 1) → ℝ) (j : Fin n) :
    seriesOrdinalPattern hD x j = bandtPompeSymbol (windowSubseq hD x j) := rfl

/-- Empirical count `N_π` of occurrences of ordinal pattern `π` across the `n` sliding windows of
`x : Fin (n + D - 1) → ℝ`. -/
def ordinalPatternCount {n D : ℕ} (hD : 1 ≤ D) (x : Fin (n + D - 1) → ℝ)
    (π : Equiv.Perm (Fin D)) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ seriesOrdinalPattern hD x j = π).card

/-- Definitional unfolding of `ordinalPatternCount`. -/
theorem ordinalPatternCount_def {n D : ℕ} (hD : 1 ≤ D) (x : Fin (n + D - 1) → ℝ)
    (π : Equiv.Perm (Fin D)) :
    ordinalPatternCount hD x π =
      (Finset.univ.filter fun j : Fin n ↦ seriesOrdinalPattern hD x j = π).card := rfl

/-- The empirical counts of all ordinal patterns in a time series of `n` windows sum to `n`. -/
@[simp]
theorem sum_ordinalPatternCount {n D : ℕ} (hD : 1 ≤ D) (x : Fin (n + D - 1) → ℝ) :
    ∑ π : Equiv.Perm (Fin D), ordinalPatternCount hD x π = n := by
  simp_rw [ordinalPatternCount_def]
  rw [← Finset.card_biUnion]
  · have hunion : (Finset.univ.biUnion fun π : Equiv.Perm (Fin D) ↦
        Finset.univ.filter fun j : Fin n ↦ seriesOrdinalPattern hD x j = π) = Finset.univ := by
      ext j
      simp
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  · intro π₁ _ π₂ _ hne
    exact Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
      hne ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)

/-- Empirical histogram of relative frequencies `h_π = N_π / n` of ordinal patterns in `x`. -/
def ordinalPatternHist {n D : ℕ} (hD : 1 ≤ D) (x : Fin (n + D - 1) → ℝ)
    (π : Equiv.Perm (Fin D)) : ℝ :=
  (ordinalPatternCount hD x π : ℝ) / (n : ℝ)

/-- Definitional unfolding of `ordinalPatternHist`. -/
theorem ordinalPatternHist_def {n D : ℕ} (hD : 1 ≤ D) (x : Fin (n + D - 1) → ℝ)
    (π : Equiv.Perm (Fin D)) :
    ordinalPatternHist hD x π = (ordinalPatternCount hD x π : ℝ) / (n : ℝ) := rfl

/-- Every empirical ordinal pattern proportion is nonnegative. -/
theorem ordinalPatternHist_nonneg {n D : ℕ} (hD : 1 ≤ D) (x : Fin (n + D - 1) → ℝ)
    (π : Equiv.Perm (Fin D)) : 0 ≤ ordinalPatternHist hD x π := by
  rw [ordinalPatternHist_def]
  positivity

/-- When `0 < n`, the empirical ordinal pattern proportions sum to `1`. -/
@[simp]
theorem sum_ordinalPatternHist {n D : ℕ} (hn : 0 < n) (hD : 1 ≤ D)
    (x : Fin (n + D - 1) → ℝ) :
    ∑ π : Equiv.Perm (Fin D), ordinalPatternHist hD x π = 1 := by
  simp_rw [ordinalPatternHist_def, ← Finset.sum_div, ← Nat.cast_sum,
    sum_ordinalPatternCount hD x]
  exact div_self (Nat.cast_ne_zero.mpr hn.ne')

/-- Package the empirical ordinal pattern proportions of a nonempty window series (`0 < n`) as an
element of `Convexity.StdSimplex ℝ≥0 (Equiv.Perm (Fin D))`. -/
def ordinalPatternSimplex {n D : ℕ} (hn : 0 < n) (hD : 1 ≤ D)
    (x : Fin (n + D - 1) → ℝ) : Convexity.StdSimplex ℝ≥0 (Equiv.Perm (Fin D)) where
  weights := Finsupp.equivFunOnFinite.symm fun π ↦
    ⟨ordinalPatternHist hD x π, ordinalPatternHist_nonneg hD x π⟩
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    apply NNReal.coe_injective
    push_cast
    exact sum_ordinalPatternHist hn hD x

/-- Coordinate evaluation of `ordinalPatternSimplex`. -/
@[simp]
theorem ordinalPatternSimplex_weights_apply {n D : ℕ} (hn : 0 < n) (hD : 1 ≤ D)
    (x : Fin (n + D - 1) → ℝ) (π : Equiv.Perm (Fin D)) :
    ((ordinalPatternSimplex hn hD x).weights π : ℝ) = ordinalPatternHist hD x π := rfl

end BandtPompe

/-! ### 2. Multinomial Distribution, Moments, and Pearson Correlation -/

section MultinomialMoments

variable {ι : Type*} [Fintype ι]

/-- **Multinomial joint probability mass function** (`eq:DistMultinomial`):
for `N ~ Mult(n, p)` and nonnegative counts `k : ι → ℕ` summing to `n`,
`Pr(N = k) = n! * ∏ l, p_l^(k l) / (k l)!`. -/
theorem multinomialPmf_eq (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) (k : ι → ℕ) :
    (multinomialMeasure n p).real {k} =
      if ∑ l, k l = n then
        ((Nat.factorial n : ℝ) / ∏ l, (Nat.factorial (k l) : ℝ)) *
          ∏ l, (p.weights l : ℝ) ^ k l
      else 0 :=
  multinomialMeasure_real_singleton n p k

/-- **Multinomial cell mean** (Eq. 2): `E(N_l) = n p_l`. -/
theorem multinomialCount_mean (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) (l : ι) :
    ∫ k : ι → ℕ, (k l : ℝ) ∂multinomialMeasure n p = (n : ℝ) * p.weights l :=
  integral_cast_apply_multinomialMeasure n p l

/-- **Multinomial cell variance** (Eq. 3): `Var(N_l) = n p_l (1 - p_l)`. -/
theorem multinomialCount_var (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) (l : ι) :
    Var[fun k : ι → ℕ ↦ (k l : ℝ); multinomialMeasure n p] =
      (n : ℝ) * p.weights l * (1 - p.weights l) := by
  have h := variance_eval_map_multinomialToEuclidean_multinomialMeasure n p l
  rw [variance_map (by fun_prop) measurable_multinomialToEuclidean.aemeasurable] at h
  simpa [Function.comp_def, multinomialToEuclidean_apply] using h

/-- **Multinomial off-diagonal covariance** (Eq. 4): for `l ≠ j`, `Cov(N_l, N_j) = -n p_l p_j`. -/
theorem multinomialCount_cov_of_ne (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι)
    {l j : ι} (hlj : l ≠ j) :
    cov[fun k : ι → ℕ ↦ (k l : ℝ), fun k : ι → ℕ ↦ (k j : ℝ); multinomialMeasure n p] =
      -(n : ℝ) * p.weights l * p.weights j := by
  rw [covariance_cast_apply_multinomialMeasure n p l j]
  simp [hlj]
  ring

/-- **Multinomial off-diagonal Pearson correlation** (repaired Eq. 5):
for distinct cells `l ≠ j` with `0 < n` and `0 < p_l, p_j < 1`,
`Cov(N_l, N_j) / √(Var(N_l) * Var(N_j)) = -√((p_l * p_j) / ((1 - p_l) * (1 - p_j)))`. -/
theorem multinomialCount_corr_of_ne {n : ℕ} (hn : 0 < n) (p : Convexity.StdSimplex ℝ≥0 ι)
    {l j : ι} (hlj : l ≠ j) (hl₀ : 0 < (p.weights l : ℝ)) (hl₁ : (p.weights l : ℝ) < 1)
    (hj₀ : 0 < (p.weights j : ℝ)) (hj₁ : (p.weights j : ℝ) < 1) :
    cov[fun k : ι → ℕ ↦ (k l : ℝ), fun k : ι → ℕ ↦ (k j : ℝ); multinomialMeasure n p] /
        √(Var[fun k : ι → ℕ ↦ (k l : ℝ); multinomialMeasure n p] *
          Var[fun k : ι → ℕ ↦ (k j : ℝ); multinomialMeasure n p]) =
      -√(((p.weights l : ℝ) * (p.weights j : ℝ)) /
        ((1 - (p.weights l : ℝ)) * (1 - (p.weights j : ℝ)))) := by
  rw [multinomialCount_cov_of_ne n p hlj, multinomialCount_var n p l, multinomialCount_var n p j]
  set pl : ℝ := (p.weights l : ℝ)
  set pj : ℝ := (p.weights j : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1l : 0 < 1 - pl := sub_pos.mpr hl₁
  have h1j : 0 < 1 - pj := sub_pos.mpr hj₁
  have hden : √((n : ℝ) * pl * (1 - pl) * ((n : ℝ) * pj * (1 - pj))) =
      (n : ℝ) * √(pl * pj) * √((1 - pl) * (1 - pj)) := by
    have hprod : (n : ℝ) * pl * (1 - pl) * ((n : ℝ) * pj * (1 - pj)) =
        (n : ℝ) ^ 2 * ((pl * pj) * ((1 - pl) * (1 - pj))) := by ring
    rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le,
      Real.sqrt_mul (mul_nonneg hl₀.le hj₀.le), mul_assoc]
  rw [hden, Real.sqrt_div (mul_nonneg hl₀.le hj₀.le)]
  have h1l_pos : √((1 - pl) * (1 - pj)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (mul_pos h1l h1j)
  have hplpj_ne : √(pl * pj) ≠ 0 := Real.sqrt_ne_zero'.mpr (mul_pos hl₀ hj₀)
  calc
    -(n : ℝ) * pl * pj / ((n : ℝ) * √(pl * pj) * √((1 - pl) * (1 - pj)))
        = -((n : ℝ) * (pl * pj)) / ((n : ℝ) * √(pl * pj) * √((1 - pl) * (1 - pj))) := by ring
    _ = -((n : ℝ) * (√(pl * pj) * √(pl * pj))) /
          ((n : ℝ) * √(pl * pj) * √((1 - pl) * (1 - pj))) := by
        rw [Real.mul_self_sqrt (mul_nonneg hl₀.le hj₀.le)]
    _ = -(√(pl * pj) / √((1 - pl) * (1 - pj))) := by
        field_simp [hn_pos.ne', hplpj_ne, h1l_pos]

end MultinomialMoments

/-! ### 3. Relative Frequency Estimator, Covariance Matrix, and Multinomial CLT -/

section MultinomialFreqBasic

variable {ι : Type*}

/-- Maximum-likelihood relative frequency vector `p̂_l = N_l / n` for multinomial counts `k`. -/
def multinomialFreq (n : ℕ) (k : ι → ℕ) (l : ι) : ℝ :=
  (k l : ℝ) / (n : ℝ)

/-- Definitional unfolding of `multinomialFreq`. -/
theorem multinomialFreq_def (n : ℕ) (k : ι → ℕ) (l : ι) :
    multinomialFreq n k l = (k l : ℝ) / (n : ℝ) := rfl

/-- Euclidean cast of the relative frequency vector `p̂ = (N₁/n, ..., N_k/n)`. -/
def multinomialFreqEuclidean (n : ℕ) (k : ι → ℕ) : EuclideanSpace ℝ ι :=
  (n : ℝ)⁻¹ • multinomialToEuclidean k

/-- Coordinate evaluation of `multinomialFreqEuclidean`. -/
@[simp]
theorem multinomialFreqEuclidean_apply (n : ℕ) (k : ι → ℕ) (l : ι) :
    multinomialFreqEuclidean n k l = multinomialFreq n k l := by
  simp [multinomialFreqEuclidean, multinomialFreq, div_eq_inv_mul]

/-- Euclidean embedding of a probability simplex `p : Convexity.StdSimplex ℝ≥0 ι`. -/
def simplexToEuclidean (p : Convexity.StdSimplex ℝ≥0 ι) : EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm fun l ↦ (p.weights l : ℝ)

/-- Coordinate evaluation of `simplexToEuclidean`. -/
@[simp]
theorem simplexToEuclidean_apply (p : Convexity.StdSimplex ℝ≥0 ι) (l : ι) :
    simplexToEuclidean p l = (p.weights l : ℝ) := rfl

/-- Asymptotic multinomial covariance matrix `D_p - p pᵀ` (`eq:CovMulti`). -/
def multinomialCovMatrix [DecidableEq ι] (p : Convexity.StdSimplex ℝ≥0 ι) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun l ↦ (p.weights l : ℝ)) -
    Matrix.vecMulVec (fun l ↦ (p.weights l : ℝ)) (fun l ↦ (p.weights l : ℝ))

/-- Definitional unfolding of `multinomialCovMatrix`. -/
theorem multinomialCovMatrix_def [DecidableEq ι] (p : Convexity.StdSimplex ℝ≥0 ι) :
    multinomialCovMatrix p =
      Matrix.diagonal (fun l ↦ (p.weights l : ℝ)) -
        Matrix.vecMulVec (fun l ↦ (p.weights l : ℝ)) (fun l ↦ (p.weights l : ℝ)) := rfl

/-- Diagonal entries of `multinomialCovMatrix p` equal `p_l (1 - p_l)`. -/
@[simp]
theorem multinomialCovMatrix_diag [DecidableEq ι] (p : Convexity.StdSimplex ℝ≥0 ι) (l : ι) :
    multinomialCovMatrix p l l = (p.weights l : ℝ) * (1 - p.weights l) := by
  simp [multinomialCovMatrix_def, Matrix.vecMulVec_apply]
  ring

/-- Off-diagonal entries of `multinomialCovMatrix p` equal `-p_l p_j` for `l ≠ j`. -/
@[simp]
theorem multinomialCovMatrix_offDiag [DecidableEq ι] (p : Convexity.StdSimplex ℝ≥0 ι)
    {l j : ι} (hlj : l ≠ j) :
    multinomialCovMatrix p l j = -(p.weights l : ℝ) * p.weights j := by
  simp [multinomialCovMatrix_def, Matrix.diagonal_apply_ne _ hlj, Matrix.vecMulVec_apply]

/-- Centered and `√n`-scaled multinomial frequency vector `Yₙ = √n (p̂ₙ - p)` in
`EuclideanSpace ℝ ι`. -/
def multinomialCenteredScaled (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι)
    (k : ι → ℕ) : EuclideanSpace ℝ ι :=
  √(n : ℝ) • (multinomialFreqEuclidean n k - simplexToEuclidean p)

/-- Definitional unfolding of `multinomialCenteredScaled`. -/
theorem multinomialCenteredScaled_def (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) (k : ι → ℕ) :
    multinomialCenteredScaled n p k =
      √(n : ℝ) • (multinomialFreqEuclidean n k - simplexToEuclidean p) := rfl

/-- For `0 < n`, `multinomialCenteredScaled n p` equals `(√n)⁻¹ • (N - n p)`. -/
theorem multinomialCenteredScaled_eq_inv_sqrt_smul {n : ℕ} (hn : 0 < n)
    (p : Convexity.StdSimplex ℝ≥0 ι) (k : ι → ℕ) :
    multinomialCenteredScaled n p k =
      (√(n : ℝ))⁻¹ • (multinomialToEuclidean k - (n : ℝ) • simplexToEuclidean p) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hn_sq : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt hn_pos.le).symm
  ext l
  simp only [multinomialCenteredScaled_def, multinomialFreqEuclidean, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul, multinomialToEuclidean_apply, simplexToEuclidean_apply]
  calc
    √(n : ℝ) * ((n : ℝ)⁻¹ * (k l : ℝ) - (p.weights l : ℝ))
        = √(n : ℝ) * ((√(n : ℝ) ^ 2)⁻¹ * (k l : ℝ) - (p.weights l : ℝ)) := by rw [← hn_sq]
    _ = (√(n : ℝ))⁻¹ * ((k l : ℝ) - √(n : ℝ) ^ 2 * (p.weights l : ℝ)) := by
        field_simp [hsqrt_ne]
    _ = (√(n : ℝ))⁻¹ * ((k l : ℝ) - (n : ℝ) * (p.weights l : ℝ)) := by rw [← hn_sq]

/-- For any probability vector `p`, `multinomialCovMatrix p` is symmetric positive semidefinite. -/
theorem posSemidef_multinomialCovMatrix [Finite ι] [DecidableEq ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    (multinomialCovMatrix p).PosSemidef := by
  let _ := Fintype.ofFinite ι
  let _ := isProbabilityMeasure_multinomialMeasure 1 p
  have hmat : multinomialCovMatrix p =
      TauCeti.covMatrix ((multinomialMeasure 1 p).map multinomialToEuclidean) := by
    have h := covMatrix_map_multinomialToEuclidean_multinomialMeasure 1 p
    simp only [Nat.cast_one, one_smul] at h
    rw [h]
    ext i j
    simp [multinomialCovMatrix_def, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
  rw [hmat]
  exact TauCeti.posSemidef_covMatrix _
    (memLp_id_map_multinomialToEuclidean_multinomialMeasure 1 p)

end MultinomialFreqBasic

section MultinomialCLT

variable {ι : Type*} [Fintype ι]

/-- Unbiasedness of the ML relative frequency estimator: `E(p̂_l) = p_l` for `0 < n`. -/
theorem multinomialFreq_mean {n : ℕ} (hn : 0 < n) (p : Convexity.StdSimplex ℝ≥0 ι) (l : ι) :
    ∫ k : ι → ℕ, multinomialFreq n k l ∂multinomialMeasure n p = p.weights l := by
  simp_rw [multinomialFreq_def, div_eq_inv_mul]
  rw [integral_const_mul, multinomialCount_mean]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

/-- Variance of the ML relative frequency estimator: `Var(p̂_l) = p_l (1 - p_l) / n` for `0 < n`. -/
theorem multinomialFreq_var {n : ℕ} (hn : 0 < n) (p : Convexity.StdSimplex ℝ≥0 ι) (l : ι) :
    Var[fun k : ι → ℕ ↦ multinomialFreq n k l; multinomialMeasure n p] =
      (p.weights l : ℝ) * (1 - p.weights l) / (n : ℝ) := by
  have hfun : (fun k : ι → ℕ ↦ multinomialFreq n k l) =
      fun k ↦ (n : ℝ)⁻¹ * (k l : ℝ) := by
    ext k; simp [multinomialFreq_def, div_eq_inv_mul]
  rw [hfun, variance_const_mul, multinomialCount_var]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

/-- Off-diagonal covariance of ML relative frequencies: `Cov(p̂_l, p̂_j) = -p_l p_j / n` for
`l ≠ j` and `0 < n`. -/
theorem multinomialFreq_cov_of_ne {n : ℕ} (hn : 0 < n) (p : Convexity.StdSimplex ℝ≥0 ι)
    {l j : ι} (hlj : l ≠ j) :
    cov[fun k : ι → ℕ ↦ multinomialFreq n k l,
        fun k : ι → ℕ ↦ multinomialFreq n k j; multinomialMeasure n p] =
      -(p.weights l : ℝ) * p.weights j / (n : ℝ) := by
  have hf₁ : (fun k : ι → ℕ ↦ multinomialFreq n k l) =
      fun k ↦ (n : ℝ)⁻¹ * (k l : ℝ) := by
    ext k; simp [multinomialFreq_def, div_eq_inv_mul]
  have hf₂ : (fun k : ι → ℕ ↦ multinomialFreq n k j) =
      fun k ↦ (n : ℝ)⁻¹ * (k j : ℝ) := by
    ext k; simp [multinomialFreq_def, div_eq_inv_mul]
  rw [hf₁, hf₂, covariance_const_mul_left, covariance_const_mul_right,
    multinomialCount_cov_of_ne n p hlj]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

/-- **Expectation of `Yₙ`** (Eq. 6): for `0 < n`, `E(Yₙ) = 0`. -/
theorem multinomialCenteredScaled_mean {n : ℕ} (hn : 0 < n)
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    ∫ k : ι → ℕ, multinomialCenteredScaled n p k ∂multinomialMeasure n p = 0 := by
  let _ := isProbabilityMeasure_multinomialMeasure n p
  simp_rw [multinomialCenteredScaled_eq_inv_sqrt_smul hn p]
  have h1 : Integrable (fun k : ι → ℕ ↦ multinomialToEuclidean k) (multinomialMeasure n p) :=
    integrable_multinomialMeasure _ n p
  have h2 : Integrable (fun _ : ι → ℕ ↦ (n : ℝ) • simplexToEuclidean p)
      (multinomialMeasure n p) := integrable_const _
  rw [integral_smul, integral_sub h1 h2, integral_const, probReal_univ, one_smul]
  have hmean : ∫ k : ι → ℕ, multinomialToEuclidean k ∂multinomialMeasure n p =
      (n : ℝ) • simplexToEuclidean p := by
    have hmap := integral_id_map_multinomialToEuclidean_multinomialMeasure n p
    have hmap' : ∫ z : EuclideanSpace ℝ ι, id z
        ∂((multinomialMeasure n p).map multinomialToEuclidean) =
        (EuclideanSpace.equiv ι ℝ).symm fun i ↦ (n : ℝ) * p.weights i := hmap
    rw [integral_map measurable_multinomialToEuclidean.aemeasurable
      aestronglyMeasurable_id] at hmap'
    ext l
    exact congrArg (fun v : EuclideanSpace ℝ ι ↦ v l) hmap'
  rw [hmean, sub_self, smul_zero]

/-- **Covariance matrix of `Yₙ`** (Eq. 7): for `0 < n`,
`Cov(Yₙ) = D_p - p pᵀ` (`multinomialCovMatrix p`). -/
theorem multinomialCenteredScaled_covMatrix [DecidableEq ι] {n : ℕ} (hn : 0 < n)
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    TauCeti.covMatrix ((multinomialMeasure n p).map (multinomialCenteredScaled n p)) =
      multinomialCovMatrix p := by
  let μ := multinomialMeasure n p
  let _ := isProbabilityMeasure_multinomialMeasure n p
  have hmeas : AEMeasurable (multinomialCenteredScaled n p) μ := by
    refine Measurable.aemeasurable ?_
    have h1 : multinomialCenteredScaled n p = fun k ↦
        √(n : ℝ) • ((n : ℝ)⁻¹ • multinomialToEuclidean k - simplexToEuclidean p) := rfl
    rw [h1]
    exact (((measurable_const_smul (n : ℝ)⁻¹).comp measurable_multinomialToEuclidean).sub_const
      (simplexToEuclidean p)).const_smul (√(n : ℝ))
  ext a b
  rw [TauCeti.covMatrix_apply, covariance_map_fun (by fun_prop) (by fun_prop) hmeas]
  have ha : (fun k : ι → ℕ ↦ multinomialCenteredScaled n p k a) =
      fun k ↦ √(n : ℝ) * (multinomialFreq n k a - p.weights a) := by
    ext k; simp [multinomialCenteredScaled_def]
  have hb : (fun k : ι → ℕ ↦ multinomialCenteredScaled n p k b) =
      fun k ↦ √(n : ℝ) * (multinomialFreq n k b - p.weights b) := by
    ext k; simp [multinomialCenteredScaled_def]
  have hfa : Integrable (fun k : ι → ℕ ↦ multinomialFreq n k a) μ :=
    integrable_multinomialMeasure _ n p
  have hfb : Integrable (fun k : ι → ℕ ↦ multinomialFreq n k b) μ :=
    integrable_multinomialMeasure _ n p
  rw [ha, hb, covariance_const_mul_left, covariance_const_mul_right,
    covariance_sub_const_left hfa, covariance_sub_const_right hfb]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn_pos.le
  by_cases hab : a = b
  · subst b
    rw [covariance_self hfa.aemeasurable, multinomialFreq_var hn p a, multinomialCovMatrix_diag]
    calc
      √(n : ℝ) * (√(n : ℝ) * ((p.weights a : ℝ) * (1 - p.weights a) / (n : ℝ)))
          = (√(n : ℝ) * √(n : ℝ)) * ((p.weights a : ℝ) * (1 - p.weights a) / (n : ℝ)) := by ring
      _ = (n : ℝ) * ((p.weights a : ℝ) * (1 - p.weights a) / (n : ℝ)) := by rw [hsq]
      _ = (p.weights a : ℝ) * (1 - p.weights a) := mul_div_cancel₀ _ hn_pos.ne'
  · rw [multinomialFreq_cov_of_ne hn p hab, multinomialCovMatrix_offDiag p hab]
    calc
      √(n : ℝ) * (√(n : ℝ) * (-(p.weights a : ℝ) * p.weights b / (n : ℝ)))
          = (√(n : ℝ) * √(n : ℝ)) * (-(p.weights a : ℝ) * p.weights b / (n : ℝ)) := by ring
      _ = (n : ℝ) * (-(p.weights a : ℝ) * p.weights b / (n : ℝ)) := by rw [hsq]
      _ = -(p.weights a : ℝ) * p.weights b := mul_div_cancel₀ _ hn_pos.ne'

/-- **Multivariate Central Limit Theorem for multinomial empirical proportions** (`eq:YnDist`):
for an i.i.d. sequence `X : ℕ → Ω → ι` with categorical law `categoricalMeasure p`, let
`p̂ₙ(ω)` be the vector of relative frequencies over the first `n` trials. Then
`√n (p̂ₙ - p)` converges in distribution as `n → ∞` to `multivariateGaussian 0 (D_p - p pᵀ)`. -/
theorem tendstoInDistribution_multinomialFreq_clt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (p : Convexity.StdSimplex ℝ≥0 ι) {X : ℕ → Ω → ι}
    (hindep : iIndepFun X P) (hX : ∀ m, HasLaw (X m) (categoricalMeasure p) P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ multinomialCenteredScaled n p
        (fun l ↦ ((Finset.range n).filter fun m ↦ X m ω = l).card))
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (fun _ ↦ P)
      (multivariateGaussian 0 (multinomialCovMatrix p)) := by
  let _ := isProbabilityMeasure_multinomialMeasure 1 p
  let e : ι → EuclideanSpace ℝ ι := fun l ↦ EuclideanSpace.single l (1 : ℝ)
  have he_meas : Measurable e := measurable_of_countable e
  let Z : ℕ → Ω → EuclideanSpace ℝ ι := fun m ω ↦ e (X m ω)
  have hZ_indep : iIndepFun Z P := hindep.comp (fun _ ↦ e) (fun _ ↦ he_meas)
  have hZ_ident : ∀ m, IdentDistrib (Z m) (Z 0) P P :=
    fun m ↦ (hX m).identDistrib (hX 0) |>.comp he_meas
  have hZ_law : HasLaw (Z 0) ((multinomialMeasure 1 p).map multinomialToEuclidean) P := by
    have h1 : (fun ω l ↦ (({0} : Finset ℕ).filter fun m ↦ X m ω = l).card) =
        fun ω ↦ Pi.single (X 0 ω) (1 : ℕ) := by
      ext ω l
      by_cases h : X 0 ω = l <;> simp [Finset.filter_singleton, h]
    have hm1 := hindep.hasLaw_card_filter_multinomialMeasure hX {0}
    simp only [Finset.card_singleton] at hm1
    rw [h1] at hm1
    have hcomp : Z 0 = multinomialToEuclidean ∘ fun ω ↦ Pi.single (X 0 ω) (1 : ℕ) := by
      ext ω l
      by_cases h : X 0 ω = l <;> simp [Z, e, h]
    rw [hcomp]
    refine ⟨measurable_multinomialToEuclidean.comp_aemeasurable hm1.aemeasurable, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_multinomialToEuclidean.aemeasurable
      hm1.aemeasurable, hm1.map_eq]
  have hZ_Lp : MemLp (Z 0) 2 P := by
    have hid : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2
        ((multinomialMeasure 1 p).map multinomialToEuclidean) :=
      memLp_id_map_multinomialToEuclidean_multinomialMeasure 1 p
    rw [← hZ_law.map_eq, memLp_map_measure_iff aestronglyMeasurable_id hZ_law.aemeasurable] at hid
    exact hid
  have hZ_mean : ∫ ω, Z 0 ω ∂P = simplexToEuclidean p := by
    rw [hZ_law.integral_eq, integral_id_map_multinomialToEuclidean_multinomialMeasure 1 p]
    ext l
    simp [simplexToEuclidean]
  have hZ_cov : TauCeti.covMatrix (P.map (Z 0)) = multinomialCovMatrix p := by
    rw [hZ_law.map_eq]
    have h := covMatrix_map_multinomialToEuclidean_multinomialMeasure 1 p
    simp only [Nat.cast_one, one_smul] at h
    rw [h]
    ext i j
    simp [multinomialCovMatrix_def, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (P' := multivariateGaussian 0 (multinomialCovMatrix p)) (Z := id)
    hZ_indep hZ_ident hZ_Lp (hZ_cov ▸ HasLaw.id)
  refine hclt.congr (fun n ↦ Eventually.of_forall fun ω ↦ ?_) .rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [multinomialCenteredScaled_def]
  · dsimp only
    rw [multinomialCenteredScaled_eq_inv_sqrt_smul hn p, hZ_mean]
    congr 1
    ext l
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      multinomialToEuclidean_apply, simplexToEuclidean_apply, Z, e]
    have hsum : (∑ m ∈ Finset.range n, EuclideanSpace.single (X m ω) (1 : ℝ)) l =
        (((Finset.range n).filter fun m ↦ X m ω = l).card : ℝ) := by
      have hmap : (∑ m ∈ Finset.range n, EuclideanSpace.single (X m ω) (1 : ℝ)) l =
          ∑ m ∈ Finset.range n, (EuclideanSpace.single (X m ω) (1 : ℝ)) l :=
        map_sum (EuclideanSpace.proj (𝕜 := ℝ) l) _ _
      rw [hmap, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases h : X m ω = l
      · rw [h]; simp
      · simp [EuclideanSpace.single, h]
    rw [hsum]

/-- **Multinomial law of empirical pattern counts** (`main.tex:180–181`): for i.i.d.
categorical trials `X : ℕ → Ω → ι` with law `categoricalMeasure p`, the count vector
`N_l = #{m < n : X_m = l}` over `n` trials has law `multinomialMeasure n p`. -/
theorem hasLaw_empiricalCounts_multinomialMeasure [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (p : Convexity.StdSimplex ℝ≥0 ι)
    {X : ℕ → Ω → ι} (hindep : iIndepFun X P)
    (hX : ∀ m, HasLaw (X m) (categoricalMeasure p) P) (n : ℕ) :
    HasLaw (fun ω l ↦ ((Finset.range n).filter fun m ↦ X m ω = l).card)
      (multinomialMeasure n p) P := by
  simpa using hindep.hasLaw_card_filter_multinomialMeasure hX (Finset.range n)

/-- **Multivariate Central Limit Theorem for any sequence of `Mult(n, p)` vectors**
(`eq:YnDist`, `main.tex:185–196`): if each `N n : Ω n → (ι → ℕ)` has law
`multinomialMeasure n p` under `P n`, then `√n (N n / n - p)` converges in distribution as
`n → ∞` to `multivariateGaussian 0 (D_p - p pᵀ)`. -/
theorem tendstoInDistribution_multinomialFreq_clt_of_hasLaw [DecidableEq ι]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (p : Convexity.StdSimplex ℝ≥0 ι) {N : (n : ℕ) → Ω n → (ι → ℕ)}
    (hN : ∀ n, HasLaw (N n) (multinomialMeasure n p) (P n)) :
    TendstoInDistribution (fun n ω ↦ multinomialCenteredScaled n p (N n ω))
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) P
      (multivariateGaussian 0 (multinomialCovMatrix p)) := by
  classical
  let _ : MeasurableSpace ι := ⊤
  let _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let Ω₀ := ℕ → ι
  let P₀ : Measure Ω₀ := Measure.infinitePi (fun _ : ℕ ↦ categoricalMeasure p)
  have hindep₀ : iIndepFun (fun (m : ℕ) (ω : Ω₀) ↦ ω m) P₀ :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ι) ↦ x) fun _ ↦ measurable_id
  have hX₀ : ∀ m : ℕ, HasLaw (fun ω : Ω₀ ↦ ω m) (categoricalMeasure p) P₀ := fun m ↦
    ⟨(measurable_pi_apply m).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ categoricalMeasure p) m⟩
  have hclt₀ := tendstoInDistribution_multinomialFreq_clt p hindep₀ hX₀
  have hmeas_cs : ∀ n, Measurable (multinomialCenteredScaled n p) := by
    intro n
    have h1 : multinomialCenteredScaled n p = fun k ↦
        √(n : ℝ) • ((n : ℝ)⁻¹ • multinomialToEuclidean k - simplexToEuclidean p) := rfl
    rw [h1]
    exact (((measurable_const_smul (n : ℝ)⁻¹).comp
      measurable_multinomialToEuclidean).sub_const
      (simplexToEuclidean p)).const_smul (√(n : ℝ))
  refine ⟨fun n ↦ (hmeas_cs n).comp_aemeasurable (hN n).aemeasurable,
    hclt₀.aemeasurable_limit, ?_⟩
  refine hclt₀.tendsto.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  have hN₀ := hasLaw_empiricalCounts_multinomialMeasure p hindep₀ hX₀ n
  exact ((hasLaw_map (hmeas_cs n).aemeasurable).comp hN₀).map_eq.trans
    ((hasLaw_map (hmeas_cs n).aemeasurable).comp (hN n)).map_eq.symm

end MultinomialCLT

/-! ### 4. Concrete Non-Vacuity Witness for Bandt–Pompe Symbolization -/

section NonVacuityWitness

private def witnessTimeSeries : Fin 8 → ℝ :=
  ![(1 : ℝ), 3, 2, 6, 5, 4, 7, 8]

private lemma injective_witnessTimeSeries : Function.Injective witnessTimeSeries := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [witnessTimeSeries] at hij <;> rfl

private lemma witness_pattern_ne {j₁ j₂ : Fin 6}
    (h10 : witnessTimeSeries ⟨j₁.1 + 1, by omega⟩ < witnessTimeSeries ⟨j₁.1, by omega⟩)
    (h20 : witnessTimeSeries ⟨j₂.1, by omega⟩ < witnessTimeSeries ⟨j₂.1 + 1, by omega⟩) :
    seriesOrdinalPattern (by decide : 1 ≤ 3) witnessTimeSeries j₁ ≠
      seriesOrdinalPattern (by decide : 1 ≤ 3) witnessTimeSeries j₂ := by
  intro heq
  have hD : 1 ≤ 3 := by decide
  have s₁ := strictMono_comp_bandtPompeSymbol
    (injective_windowSubseq hD injective_witnessTimeSeries j₁)
  have s₂ := strictMono_comp_bandtPompeSymbol
    (injective_windowSubseq hD injective_witnessTimeSeries j₂)
  change bandtPompeSymbol (windowSubseq hD witnessTimeSeries j₁) =
    bandtPompeSymbol (windowSubseq hD witnessTimeSeries j₂) at heq
  set π := bandtPompeSymbol (windowSubseq hD witnessTimeSeries j₁)
  have hs₁ : StrictMono (windowSubseq hD witnessTimeSeries j₁ ∘ π) := s₁
  have hs₂ : StrictMono (windowSubseq hD witnessTimeSeries j₂ ∘ π) := heq ▸ s₂
  have ha₁ := hs₁ (by decide : (0 : Fin 3) < 1)
  have hb₁ := hs₁ (by decide : (1 : Fin 3) < 2)
  have ha₂ := hs₂ (by decide : (0 : Fin 3) < 1)
  have hb₂ := hs₂ (by decide : (1 : Fin 3) < 2)
  have hp0 : π 0 = 0 ∨ π 0 = 1 ∨ π 0 = 2 := by omega
  have hp1 : π 1 = 0 ∨ π 1 = 1 ∨ π 1 = 2 := by omega
  have hp2 : π 2 = 0 ∨ π 2 = 1 ∨ π 2 = 2 := by omega
  rcases hp0 with h0 | h0 | h0 <;> rcases hp1 with h1 | h1 | h1 <;>
    rcases hp2 with h2 | h2 | h2 <;>
    simp_all [Function.comp_apply, windowSubseq_def] <;> linarith

/-- Concrete intended-domain witness for Bandt–Pompe symbolization at embedding dimension `D = 3`
(`k = 3! = 6`) on a tie-free time series of length `8` (`n = 6` windows): verifies injectivity,
distinct ordinal patterns across windows, count sum `6`, and valid simplex histogram summing to
`1`. -/
theorem exists_tieFreeSeries_ordinalPatternHist :
    ∃ (x : Fin (6 + 3 - 1) → ℝ),
      Function.Injective x ∧
      Fintype.card (Equiv.Perm (Fin 3)) = 6 ∧
      seriesOrdinalPattern (by decide : 1 ≤ 3) x ⟨0, by decide⟩ ≠
        seriesOrdinalPattern (by decide : 1 ≤ 3) x ⟨1, by decide⟩ ∧
      seriesOrdinalPattern (by decide : 1 ≤ 3) x ⟨1, by decide⟩ ≠
        seriesOrdinalPattern (by decide : 1 ≤ 3) x ⟨2, by decide⟩ ∧
      ∑ π : Equiv.Perm (Fin 3), ordinalPatternCount (by decide : 1 ≤ 3) x π = 6 ∧
      ∑ π : Equiv.Perm (Fin 3), ordinalPatternHist (by decide : 1 ≤ 3) x π = 1 := by
  have hD : 1 ≤ 3 := by decide
  refine ⟨witnessTimeSeries, injective_witnessTimeSeries, by decide, ?_, ?_,
    sum_ordinalPatternCount hD witnessTimeSeries,
    sum_ordinalPatternHist (by decide : 0 < 6) hD witnessTimeSeries⟩
  · exact (witness_pattern_ne (j₁ := ⟨1, by decide⟩) (j₂ := ⟨0, by decide⟩)
      (by simp [witnessTimeSeries]; norm_num) (by simp [witnessTimeSeries])).symm
  · exact witness_pattern_ne (j₁ := ⟨1, by decide⟩) (j₂ := ⟨2, by decide⟩)
      (by simp [witnessTimeSeries]; norm_num) (by simp [witnessTimeSeries]; norm_num)

end NonVacuityWitness

end Papers.arxiv_2209_07650

end
