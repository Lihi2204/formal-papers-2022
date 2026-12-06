module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Goswami, Kuldip Singh Patel,
   Pradeep Kumar Sahu, "A novel difference equation approach for the stability and robustness of
   compact schemes for variable coefficient PDEs", arXiv:2209.02873 (v1),
   https://arxiv.org/abs/2209.02873. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02873.Defs
public import Papers.arxiv_2209_02873.SpecialPDEs
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Probability.SpikedSampleCovariance.OperatorNormBounds
import Papers.arxiv_2209_02873.GramMatrix

/-!
# Benchmark Closed Forms and Exact `Y`-Norm Bounds (Table 3)

Exact rational closed forms for the Section 5 benchmark PDE `paperBenchmarkPDE`
(`a(z) = z + 1`, `b(z) = (z + 1)^2` on `[0, 1]`), exact maximum row and column `ℓ¹`-norms of
`Y` for `N ≥ 5`, Schur's-test `ℓ₂`-operator-norm bound, verified Table 3
bounds, and the `N = 25` `‖Y‖_∞` counterexample (`arXiv:2209.02873v1`).

## Main declarations (in `Papers.arxiv_2209_02873`)

* `paperBenchmarkPDE_dz_mul_gammaCoeff`, `paperBenchmarkPDE_zetaCoeff`,
  `paperBenchmarkPDE_alphaCoeff`, `paperBenchmarkPDE_lCoeff`, `paperBenchmarkPDE_mCoeff`,
  `paperBenchmarkPDE_nCoeff`, `paperBenchmarkPDE_lmn_signs`, `paperBenchmarkPDE_pCoeff`,
  `paperBenchmarkPDE_qCoeff`, `paperBenchmarkPDE_rCoeff`.
* `benchmarkRowL1Bound`, `benchmarkRowL1Bound_def`, `benchmarkColL1Bound`,
  `benchmarkColL1Bound_def`, `paperBenchmarkPDE_rowL1_bound_and_attained`,
  `paperBenchmarkPDE_colL1_bound`, `paperBenchmarkPDE_colL1_attained`,
  `l2_opNorm_paperBenchmarkPDE_compactMatY_le`, `paperBenchmarkPDE_table3_normY_N25_erratum`,
  `paperBenchmarkPDE_table3_bounds`.

## Source correspondence

* `revision_1.tex` (`arXiv:2209.02873v1`), Section 5:
  - Table 3 ->
    `paperBenchmarkPDE_rowL1_bound_and_attained`, `paperBenchmarkPDE_colL1_bound`,
    `paperBenchmarkPDE_colL1_attained`, `l2_opNorm_paperBenchmarkPDE_compactMatY_le`,
    `paperBenchmarkPDE_table3_bounds`.

## Formalization Notes

* Line 1076 (Table 3, `N = 25`) prints `‖Y‖_∞ = 9214.83`, whereas the exact maximum row `ℓ¹`-sum
  is `27643 / 3 = 9214.333...` (`paperBenchmarkPDE_table3_normY_N25_erratum`).
-/

public section

namespace Papers.arxiv_2209_02873

open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-! ### 1. Exact Closed Forms for `paperBenchmarkPDE` -/

section BenchmarkClosedForms

private lemma paperBenchmarkPDE_a_eq : paperBenchmarkPDE.a = fun z ↦ z + 1 := paperBenchmarkPDE_a
private lemma paperBenchmarkPDE_b_eq :
    paperBenchmarkPDE.b = fun z ↦ (z + 1) ^ 2 := paperBenchmarkPDE_b

/-- Exact `dz * γ_i = 5 / (i + N)` for `paperBenchmarkPDE` (`0 < N`, `1 ≤ i`). -/
theorem paperBenchmarkPDE_dz_mul_gammaCoeff {N i : ℕ} (hN : 0 < N) (hi : 1 ≤ i) :
    paperBenchmarkPDE.dz N * paperBenchmarkPDE.gammaCoeff N i = 5 / ((i : ℝ) + N) := by
  rw [paperBenchmarkPDE_dz, paperBenchmarkPDE_gammaCoeff hN hi]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hpos : (0 : ℝ) < (i : ℝ) + N := by positivity
  field_simp

/-- Exact `ζ_i = (12 (i + N)² - 5) / (12 N (i + N))` for `paperBenchmarkPDE`. -/
theorem paperBenchmarkPDE_zetaCoeff {N i : ℕ} (hN : 0 < N) (hi : 1 ≤ i) :
    let u : ℝ := (i : ℝ) + N
    paperBenchmarkPDE.zetaCoeff N i = (12 * u ^ 2 - 5) / (12 * N * u) := by
  intro u
  rw [CompactConvDiffPDE.zetaCoeff_def, paperBenchmarkPDE_a_eq, paperBenchmarkPDE_b_eq,
    centralDiff1_apply, centralDiff1_apply, centralDiff2_apply]
  simp only [paperBenchmarkPDE_gridPoint, paperBenchmarkPDE_dz]
  have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := Nat.cast_pred hi
  rw [hcast]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hu0 : u ≠ 0 := by dsimp [u]; positivity
  push_cast
  dsimp [u]
  field_simp; ring

/-- Exact `α_i = (12 (i + N)² - 5) / (12 N²)` for `paperBenchmarkPDE`. -/
theorem paperBenchmarkPDE_alphaCoeff {N i : ℕ} (hN : 0 < N) (hi : 1 ≤ i) :
    let u : ℝ := (i : ℝ) + N
    paperBenchmarkPDE.alphaCoeff N i = (12 * u ^ 2 - 5) / (12 * (N : ℝ) ^ 2) := by
  intro u
  rw [CompactConvDiffPDE.alphaCoeff_def, paperBenchmarkPDE_a_eq, paperBenchmarkPDE_b_eq,
    centralDiff1_apply, centralDiff1_apply, centralDiff2_apply]
  simp only [paperBenchmarkPDE_gridPoint, paperBenchmarkPDE_dz]
  have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := Nat.cast_pred hi
  rw [hcast]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hu0 : u ≠ 0 := by dsimp [u]; positivity
  push_cast
  dsimp [u]
  field_simp; ring

/-- Exact `l_i = -((12 (i + N)² - 5) (2 (i + N) + 1)) / (24 (i + N))` for `paperBenchmarkPDE`. -/
theorem paperBenchmarkPDE_lCoeff {N i : ℕ} (hN : 0 < N) (hi : 1 ≤ i) :
    let u : ℝ := (i : ℝ) + N
    paperBenchmarkPDE.lCoeff N i = -((12 * u ^ 2 - 5) * (2 * u + 1)) / (24 * u) := by
  intro u
  rw [CompactConvDiffPDE.lCoeff_def, paperBenchmarkPDE_zetaCoeff hN hi,
    paperBenchmarkPDE_alphaCoeff hN hi, paperBenchmarkPDE_dz]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hu0 : u ≠ 0 := by dsimp [u]; positivity
  dsimp [u]; field_simp; ring

/-- Exact `m_i = (12 (i + N)² - 5) / 6` for `paperBenchmarkPDE`. -/
theorem paperBenchmarkPDE_mCoeff {N i : ℕ} (hN : 0 < N) (hi : 1 ≤ i) :
    let u : ℝ := (i : ℝ) + N
    paperBenchmarkPDE.mCoeff N i = (12 * u ^ 2 - 5) / 6 := by
  intro u
  rw [CompactConvDiffPDE.mCoeff_def, paperBenchmarkPDE_alphaCoeff hN hi, paperBenchmarkPDE_dz]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp; ring

/-- Exact `n_i = -((12 (i + N)² - 5) (2 (i + N) - 1)) / (24 (i + N))` for `paperBenchmarkPDE`. -/
theorem paperBenchmarkPDE_nCoeff {N i : ℕ} (hN : 0 < N) (hi : 1 ≤ i) :
    let u : ℝ := (i : ℝ) + N
    paperBenchmarkPDE.nCoeff N i = -((12 * u ^ 2 - 5) * (2 * u - 1)) / (24 * u) := by
  intro u
  rw [CompactConvDiffPDE.nCoeff_def, paperBenchmarkPDE_zetaCoeff hN hi,
    paperBenchmarkPDE_alphaCoeff hN hi, paperBenchmarkPDE_dz]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hu0 : u ≠ 0 := by dsimp [u]; positivity
  dsimp [u]; field_simp; ring

/-- Exact `p_i = (2 (i + N) + 5) / (24 * dv * (i + N))` for `paperBenchmarkPDE`. -/
theorem paperBenchmarkPDE_pCoeff {N i : ℕ} (hN : 0 < N) (hi : 1 ≤ i) (dv : ℝ) :
    paperBenchmarkPDE.pCoeff N dv i = (2 * ((i : ℝ) + N) + 5) / (24 * dv * ((i : ℝ) + N)) := by
  rw [CompactConvDiffPDE.pCoeff_def, paperBenchmarkPDE_dz_mul_gammaCoeff hN hi]
  have hu : (0 : ℝ) < (i : ℝ) + N := by positivity
  field_simp

/-- Exact `q_i = 5 / (6 * dv)` for `paperBenchmarkPDE`. -/
theorem paperBenchmarkPDE_qCoeff (N i : ℕ) (dv : ℝ) :
    paperBenchmarkPDE.qCoeff N dv i = 5 / (6 * dv) :=
  CompactConvDiffPDE.qCoeff_def paperBenchmarkPDE N dv i

/-- Exact `r_i = (2 (i + N) - 5) / (24 * dv * (i + N))` for `paperBenchmarkPDE`. -/
theorem paperBenchmarkPDE_rCoeff {N i : ℕ} (hN : 0 < N) (hi : 1 ≤ i) (dv : ℝ) :
    paperBenchmarkPDE.rCoeff N dv i = (2 * ((i : ℝ) + N) - 5) / (24 * dv * ((i : ℝ) + N)) := by
  rw [CompactConvDiffPDE.rCoeff_def, paperBenchmarkPDE_dz_mul_gammaCoeff hN hi]
  have hu : (0 : ℝ) < (i : ℝ) + N := by positivity
  field_simp

/-- For `2 ≤ N` and `1 ≤ i`, `l_i < 0`, `0 < m_i`, and `n_i < 0` on `paperBenchmarkPDE`. -/
theorem paperBenchmarkPDE_lmn_signs {N i : ℕ} (hN : 2 ≤ N) (hi : 1 ≤ i) :
    paperBenchmarkPDE.lCoeff N i < 0 ∧ 0 < paperBenchmarkPDE.mCoeff N i ∧
      paperBenchmarkPDE.nCoeff N i < 0 := by
  have hNpos : 0 < N := by omega
  have hu : (3 : ℝ) ≤ (i : ℝ) + N := by
    have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hq : 0 < 12 * ((i : ℝ) + N) ^ 2 - 5 := by nlinarith
  rw [paperBenchmarkPDE_lCoeff hNpos hi, paperBenchmarkPDE_mCoeff hNpos hi,
    paperBenchmarkPDE_nCoeff hNpos hi]
  refine ⟨div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hq (by linarith))) (by linarith),
    div_pos hq (by norm_num),
    div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hq (by linarith))) (by linarith)⟩

end BenchmarkClosedForms

/-! ### 2. Exact `Y` Norms and Table 3 -/

section BenchmarkNormY

/-- Exact maximum row `ℓ¹`-norm `(12 (2N - 2)² - 5) / 3` of `paperBenchmarkPDE.compactMatY N dv`
for `N ≥ 5`. -/
noncomputable def benchmarkRowL1Bound (N : ℕ) : ℝ :=
  (12 * ((2 * N - 2 : ℕ) : ℝ) ^ 2 - 5) / 3

/-- Definitional expansion of `benchmarkRowL1Bound`. -/
theorem benchmarkRowL1Bound_def (N : ℕ) :
    benchmarkRowL1Bound N = (12 * ((2 * N - 2 : ℕ) : ℝ) ^ 2 - 5) / 3 := by rfl

/-- Exact maximum column `ℓ¹`-norm of `paperBenchmarkPDE.compactMatY N dv` for `N ≥ 5` (attained
at column `j = N - 3`, i.e. 1-based `N - 2`). -/
noncomputable def benchmarkColL1Bound (N : ℕ) : ℝ :=
  let u : ℝ := 2 * (N : ℝ) - 2
  ((12 * (u - 1) ^ 2 - 5) * (2 * (u - 1) - 1)) / (24 * (u - 1)) +
    (12 * u ^ 2 - 5) / 6 +
    ((12 * (u + 1) ^ 2 - 5) * (2 * (u + 1) + 1)) / (24 * (u + 1))

/-- Definitional expansion of `benchmarkColL1Bound`. -/
theorem benchmarkColL1Bound_def (N : ℕ) :
    benchmarkColL1Bound N =
      ((12 * ((2 * (N : ℝ) - 2) - 1) ^ 2 - 5) * (2 * ((2 * (N : ℝ) - 2) - 1) - 1)) /
          (24 * ((2 * (N : ℝ) - 2) - 1)) +
        (12 * (2 * (N : ℝ) - 2) ^ 2 - 5) / 6 +
        ((12 * ((2 * (N : ℝ) - 2) + 1) ^ 2 - 5) * (2 * ((2 * (N : ℝ) - 2) + 1) + 1)) /
          (24 * ((2 * (N : ℝ) - 2) + 1)) := by rfl

private lemma abs_lCoeff_bench {N i : ℕ} (hN : 2 ≤ N) (hi : 1 ≤ i) :
    |paperBenchmarkPDE.lCoeff N i| =
      ((12 * ((i : ℝ) + N) ^ 2 - 5) * (2 * ((i : ℝ) + N) + 1)) / (24 * ((i : ℝ) + N)) := by
  have hl := (paperBenchmarkPDE_lmn_signs hN hi).1
  rw [abs_of_neg hl, paperBenchmarkPDE_lCoeff (by omega) hi]
  ring

private lemma abs_mCoeff_bench {N i : ℕ} (hN : 2 ≤ N) (hi : 1 ≤ i) :
    |paperBenchmarkPDE.mCoeff N i| = (12 * ((i : ℝ) + N) ^ 2 - 5) / 6 := by
  have hm := (paperBenchmarkPDE_lmn_signs hN hi).2.1
  rw [abs_of_pos hm, paperBenchmarkPDE_mCoeff (by omega) hi]

private lemma abs_nCoeff_bench {N i : ℕ} (hN : 2 ≤ N) (hi : 1 ≤ i) :
    |paperBenchmarkPDE.nCoeff N i| =
      ((12 * ((i : ℝ) + N) ^ 2 - 5) * (2 * ((i : ℝ) + N) - 1)) / (24 * ((i : ℝ) + N)) := by
  have hn := (paperBenchmarkPDE_lmn_signs hN hi).2.2
  rw [abs_of_neg hn, paperBenchmarkPDE_nCoeff (by omega) hi]
  ring

/-- For `N ≥ 5`, every row `ℓ¹`-sum of `Y = paperBenchmarkPDE.compactMatY N dv` is at most
`benchmarkRowL1Bound N`, and row `⟨N - 3, by omega⟩` achieves `benchmarkRowL1Bound N`. -/
theorem paperBenchmarkPDE_rowL1_bound_and_attained {N : ℕ} (hN : 5 ≤ N) (dv : ℝ) :
    (∀ i : Fin (N - 1),
      (∑ j : Fin (N - 1), |paperBenchmarkPDE.compactMatY N dv i j|) ≤ benchmarkRowL1Bound N) ∧
      (∑ j : Fin (N - 1), |paperBenchmarkPDE.compactMatY N dv ⟨N - 3, by omega⟩ j|) =
        benchmarkRowL1Bound N := by
  have hN2 : 2 ≤ N := by omega
  have hrow_sum := fun i : Fin (N - 1) ↦ compactMatY_rowAbsSum paperBenchmarkPDE N dv i
  have hcast_N : ((2 * N - 2 : ℕ) : ℝ) = 2 * (N : ℝ) - 2 := by
    have h2le : 2 ≤ 2 * N := by omega
    rw [Nat.cast_sub h2le]; push_cast; ring
  constructor
  · intro i
    rw [hrow_sum i]
    by_cases hlast : i.1 + 1 < N - 1
    · have hi1 : 1 ≤ i.1 + 1 := Nat.succ_pos _
      have hl_le : (if 0 < i.1 then |paperBenchmarkPDE.lCoeff N (i.1 + 1)| else 0) ≤
          |paperBenchmarkPDE.lCoeff N (i.1 + 1)| := by
        split_ifs <;> [exact le_rfl; exact abs_nonneg _]
      have hl_add_hn : |paperBenchmarkPDE.lCoeff N (i.1 + 1)| +
          |paperBenchmarkPDE.nCoeff N (i.1 + 1)| =
          (12 * (((i.1 + 1 : ℕ) : ℝ) + N) ^ 2 - 5) / 6 := by
        rw [abs_lCoeff_bench hN2 hi1, abs_nCoeff_bench hN2 hi1]
        have hu0 : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) + N := by positivity
        field_simp; ring
      have htot : (if 0 < i.1 then |paperBenchmarkPDE.lCoeff N (i.1 + 1)| else 0) +
          |paperBenchmarkPDE.mCoeff N (i.1 + 1)| +
          (if i.1 + 1 < N - 1 then |paperBenchmarkPDE.nCoeff N (i.1 + 1)| else 0) ≤
          (12 * (((i.1 + 1 : ℕ) : ℝ) + N) ^ 2 - 5) / 3 := by
        simp only [hlast, ↓reduceIte]
        have hm := abs_mCoeff_bench hN2 hi1
        linarith
      have hu_le : ((i.1 + 1 : ℕ) : ℝ) + N ≤ 2 * (N : ℝ) - 2 := by
        have : i.1 + 1 + N ≤ 2 * N - 2 := by omega
        rw [← hcast_N]; exact_mod_cast this
      have hnn : 0 ≤ ((i.1 + 1 : ℕ) : ℝ) + N := by positivity
      rw [benchmarkRowL1Bound, hcast_N]
      nlinarith
    · have hilast : i.1 = N - 2 := by omega
      have hi1 : 1 ≤ i.1 + 1 := Nat.succ_pos _
      have hi_pos : 0 < i.1 := by omega
      simp only [hi_pos, hlast, ↓reduceIte, add_zero]
      rw [abs_lCoeff_bench hN2 hi1, abs_mCoeff_bench hN2 hi1, benchmarkRowL1Bound, hcast_N]
      have hu_eq : ((i.1 + 1 : ℕ) : ℝ) + N = 2 * (N : ℝ) - 1 := by
        have : i.1 + 1 + N = 2 * N - 1 := by omega
        have h1le : 1 ≤ 2 * N := by omega
        have hc : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
          rw [Nat.cast_sub h1le]; push_cast; ring
        rw [← hc]; exact_mod_cast this
      rw [hu_eq]
      have hNge : (5 : ℝ) ≤ N := by exact_mod_cast hN
      let t : ℝ := N
      have hden : 2 * t - 1 ≠ 0 := by dsimp [t]; linarith
      have hdiff : ((12 * (2 * t - 2) ^ 2 - 5) / 3) -
          (((12 * (2 * t - 1) ^ 2 - 5) * (2 * (2 * t - 1) + 1)) / (24 * (2 * t - 1)) +
            (12 * (2 * t - 1) ^ 2 - 5) / 6) =
          (192 * t ^ 3 - 1104 * t ^ 2 + 1132 * t - 309) / (24 * (2 * t - 1)) := by
        field_simp; ring
      have hpoly : 0 ≤ 192 * t ^ 3 - 1104 * t ^ 2 + 1132 * t - 309 := by
        have hid : 192 * t ^ 3 - 1104 * t ^ 2 + 1132 * t - 309 =
            192 * (t - 5) ^ 3 + 1776 * (t - 5) ^ 2 + 4492 * (t - 5) + 1751 := by ring
        rw [hid]; have hs : 0 ≤ t - 5 := by dsimp [t]; linarith
        positivity
      have hpos_div : 0 ≤ (192 * t ^ 3 - 1104 * t ^ 2 + 1132 * t - 309) /
          (24 * (2 * t - 1)) := div_nonneg hpoly (by dsimp [t]; linarith)
      change _ ≤ _
      linarith
  · rw [hrow_sum ⟨N - 3, by omega⟩]
    simp only [show 0 < N - 3 by omega, show N - 3 + 1 < N - 1 by omega, ↓reduceIte]
    have hi1 : 1 ≤ N - 3 + 1 := by omega
    rw [abs_lCoeff_bench hN2 hi1, abs_mCoeff_bench hN2 hi1, abs_nCoeff_bench hN2 hi1,
      benchmarkRowL1Bound, hcast_N]
    have hu_eq : (((N - 3 + 1 : ℕ) : ℝ) + N) = 2 * (N : ℝ) - 2 := by
      have : N - 3 + 1 + N = 2 * N - 2 := by omega
      rw [← hcast_N]; exact_mod_cast this
    rw [hu_eq]
    set u : ℝ := 2 * (N : ℝ) - 2
    have hden : u ≠ 0 := by
      have hNge : (5 : ℝ) ≤ N := by exact_mod_cast hN
      dsimp [u]; linarith
    field_simp; ring

/-- For `N ≥ 5`, every column `ℓ¹`-sum of `Y = paperBenchmarkPDE.compactMatY N dv` is at most
`benchmarkColL1Bound N`. -/
theorem paperBenchmarkPDE_colL1_bound {N : ℕ} (hN : 5 ≤ N) (dv : ℝ) (j : Fin (N - 1)) :
    (∑ i : Fin (N - 1), |paperBenchmarkPDE.compactMatY N dv i j|) ≤ benchmarkColL1Bound N := by
  have hN2 : 2 ≤ N := by omega
  rw [compactMatY_colAbsSum]
  have hNge : (5 : ℝ) ≤ N := by exact_mod_cast hN
  by_cases hlast : j.1 + 1 < N - 1
  · have hn_le : (if 0 < j.1 then |paperBenchmarkPDE.nCoeff N j.1| else 0) ≤
        ((12 * ((2 * (N : ℝ) - 2) - 1) ^ 2 - 5) * (2 * ((2 * (N : ℝ) - 2) - 1) - 1)) /
          (24 * ((2 * (N : ℝ) - 2) - 1)) := by
      split_ifs with h0
      · rw [abs_nCoeff_bench hN2 h0]
        let x : ℝ := (j.1 : ℝ) + N
        let y : ℝ := (2 * (N : ℝ) - 2) - 1
        have hx : 3 ≤ x := by
          have : (1 : ℝ) ≤ j.1 := by exact_mod_cast h0
          linarith
        have hxy : x ≤ y := by
          have hle : j.1 + N ≤ 2 * N - 3 := by omega
          have h3le : 3 ≤ 2 * N := by omega
          have hc : ((2 * N - 3 : ℕ) : ℝ) = 2 * (N : ℝ) - 3 := by
            rw [Nat.cast_sub h3le]; push_cast; ring
          have hleR : ((j.1 + N : ℕ) : ℝ) ≤ ((2 * N - 3 : ℕ) : ℝ) := by exact_mod_cast hle
          have hx_eq : x = ((j.1 + N : ℕ) : ℝ) := by dsimp [x]; push_cast; ring
          linarith
        have hx0 : 0 < x := by linarith
        have hy0 : 0 < y := by linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hdiff : ((12 * y ^ 2 - 5) * (2 * y - 1)) * (24 * x) -
            ((12 * x ^ 2 - 5) * (2 * x - 1)) * (24 * y) =
            24 * (y - x) * (24 * x ^ 2 * y + 24 * x * y ^ 2 - 12 * x * y - 5) := by ring
        have hpos1 : 0 ≤ y - x := by linarith
        have hpos2 : 0 ≤ 24 * x ^ 2 * y + 24 * x * y ^ 2 - 12 * x * y - 5 := by nlinarith
        nlinarith
      · have hnum : 0 ≤ (12 * ((2 * (N : ℝ) - 2) - 1) ^ 2 - 5) *
            (2 * ((2 * (N : ℝ) - 2) - 1) - 1) := by
          have h1 : 0 ≤ 12 * ((2 * (N : ℝ) - 2) - 1) ^ 2 - 5 := by nlinarith
          have h2 : 0 ≤ 2 * ((2 * (N : ℝ) - 2) - 1) - 1 := by linarith
          exact mul_nonneg h1 h2
        exact div_nonneg hnum (by linarith)
    have hm_le : |paperBenchmarkPDE.mCoeff N (j.1 + 1)| ≤
        (12 * (2 * (N : ℝ) - 2) ^ 2 - 5) / 6 := by
      rw [abs_mCoeff_bench hN2 (Nat.succ_pos _)]
      have hxy : ((j.1 + 1 : ℕ) : ℝ) + N ≤ 2 * (N : ℝ) - 2 := by
        have : j.1 + 1 + N ≤ 2 * N - 2 := by omega
        have h2le : 2 ≤ 2 * N := by omega
        have hc : ((2 * N - 2 : ℕ) : ℝ) = 2 * (N : ℝ) - 2 := by
          rw [Nat.cast_sub h2le]; push_cast; ring
        rw [← hc]; exact_mod_cast this
      have hnn : 0 ≤ ((j.1 + 1 : ℕ) : ℝ) + N := by positivity
      nlinarith
    have hl_le : (if j.1 + 1 < N - 1 then |paperBenchmarkPDE.lCoeff N (j.1 + 2)| else 0) ≤
        ((12 * ((2 * (N : ℝ) - 2) + 1) ^ 2 - 5) * (2 * ((2 * (N : ℝ) - 2) + 1) + 1)) /
          (24 * ((2 * (N : ℝ) - 2) + 1)) := by
      simp only [hlast, ↓reduceIte]
      rw [abs_lCoeff_bench hN2 (by omega)]
      let x : ℝ := ((j.1 + 2 : ℕ) : ℝ) + N
      let y : ℝ := (2 * (N : ℝ) - 2) + 1
      have hx : 3 ≤ x := by
        have : (2 : ℝ) ≤ (j.1 + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ j.1 + 2)
        linarith
      have hxy : x ≤ y := by
        have hle : j.1 + 2 + N ≤ 2 * N - 1 := by omega
        have h1le : 1 ≤ 2 * N := by omega
        have hc : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
          rw [Nat.cast_sub h1le]; push_cast; ring
        have hleR : ((j.1 + 2 + N : ℕ) : ℝ) ≤ ((2 * N - 1 : ℕ) : ℝ) := by exact_mod_cast hle
        have hx_eq : x = ((j.1 + 2 + N : ℕ) : ℝ) := by dsimp [x]; push_cast; ring
        linarith
      have hx0 : 0 < x := by linarith
      have hy0 : 0 < y := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : ((12 * y ^ 2 - 5) * (2 * y + 1)) * (24 * x) -
          ((12 * x ^ 2 - 5) * (2 * x + 1)) * (24 * y) =
          24 * (y - x) * (24 * x ^ 2 * y + 24 * x * y ^ 2 + 12 * x * y + 5) := by ring
      have hpos1 : 0 ≤ y - x := by linarith
      have hpos2 : 0 ≤ 24 * x ^ 2 * y + 24 * x * y ^ 2 + 12 * x * y + 5 := by nlinarith
      nlinarith
    rw [benchmarkColL1Bound]
    linarith
  · have hjlast : j.1 = N - 2 := by omega
    have hj_pos : 0 < j.1 := by omega
    simp only [hj_pos, hlast, ↓reduceIte, add_zero]
    rw [abs_nCoeff_bench hN2 (by omega), abs_mCoeff_bench hN2 (Nat.succ_pos _), benchmarkColL1Bound]
    have hx1 : (j.1 : ℝ) + N = 2 * (N : ℝ) - 2 := by
      have : j.1 + N = 2 * N - 2 := by omega
      have h2le : 2 ≤ 2 * N := by omega
      have hc : ((2 * N - 2 : ℕ) : ℝ) = 2 * (N : ℝ) - 2 := by
        rw [Nat.cast_sub h2le]; push_cast; ring
      rw [← hc]; exact_mod_cast this
    have hx2 : ((j.1 + 1 : ℕ) : ℝ) + N = 2 * (N : ℝ) - 1 := by
      have : j.1 + 1 + N = 2 * N - 1 := by omega
      have h1le : 1 ≤ 2 * N := by omega
      have hc : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
        rw [Nat.cast_sub h1le]; push_cast; ring
      rw [← hc]; exact_mod_cast this
    rw [hx1, hx2]
    let t : ℝ := N
    have ht5 : 5 ≤ t := hNge
    have hd1 : 2 * t - 3 ≠ 0 := by linarith
    have hd2 : 2 * t - 2 ≠ 0 := by linarith
    have hd3 : 2 * t - 1 ≠ 0 := by linarith
    have ht1 : t - 1 ≠ 0 := by linarith
    have hdiff : (((12 * ((2 * t - 2) - 1) ^ 2 - 5) * (2 * ((2 * t - 2) - 1) - 1)) /
          (24 * ((2 * t - 2) - 1)) +
        (12 * (2 * t - 2) ^ 2 - 5) / 6 +
        ((12 * ((2 * t - 2) + 1) ^ 2 - 5) * (2 * ((2 * t - 2) + 1) + 1)) /
          (24 * ((2 * t - 2) + 1))) -
        (((12 * (2 * t - 2) ^ 2 - 5) * (2 * (2 * t - 2) - 1)) / (24 * (2 * t - 2)) +
        (12 * (2 * t - 1) ^ 2 - 5) / 6) =
        (768 * t ^ 5 - 5184 * t ^ 4 + 12976 * t ^ 3 - 15188 * t ^ 2 + 8336 * t - 1703) /
          (24 * (2 * t - 3) * (2 * t - 2) * (2 * t - 1)) := by
      have h2t2 : 2 * t - 2 = 2 * (t - 1) := by ring
      have hd1' : 2 * (t - 1) - 1 ≠ 0 := by linarith
      have hd3' : 2 * (t - 1) + 1 ≠ 0 := by linarith
      rw [h2t2]
      field_simp
      ring
    have hpoly : 0 ≤ 768 * t ^ 5 - 5184 * t ^ 4 + 12976 * t ^ 3 - 15188 * t ^ 2 +
        8336 * t - 1703 := by
      have hid : 768 * t ^ 5 - 5184 * t ^ 4 + 12976 * t ^ 3 - 15188 * t ^ 2 + 8336 * t - 1703 =
          768 * (t - 5) ^ 5 + 14016 * (t - 5) ^ 4 + 101296 * (t - 5) ^ 3 + 361852 * (t - 5) ^ 2 +
            637656 * (t - 5) + 442277 := by ring
      rw [hid]
      have hs : 0 ≤ t - 5 := by linarith
      positivity
    have hden_pos : 0 < 24 * (2 * t - 3) * (2 * t - 2) * (2 * t - 1) := by
      have : 0 < 2 * t - 3 := by linarith
      have : 0 < 2 * t - 2 := by linarith
      have : 0 < 2 * t - 1 := by linarith
      positivity
    have hq_nn := div_nonneg hpoly hden_pos.le
    change _ ≤ _
    linarith


/-- For `N ≥ 5`, column `⟨N - 3, by omega⟩` (1-based `N - 2`) attains `benchmarkColL1Bound N`. -/
theorem paperBenchmarkPDE_colL1_attained {N : ℕ} (hN : 5 ≤ N) (dv : ℝ) :
    (∑ i : Fin (N - 1), |paperBenchmarkPDE.compactMatY N dv i ⟨N - 3, by omega⟩|) =
      benchmarkColL1Bound N := by
  have hN2 : 2 ≤ N := by omega
  rw [compactMatY_colAbsSum]
  simp only [show 0 < N - 3 by omega, show N - 3 + 1 < N - 1 by omega, ↓reduceIte]
  rw [abs_nCoeff_bench hN2 (by omega), abs_mCoeff_bench hN2 (by omega),
    abs_lCoeff_bench hN2 (by omega), benchmarkColL1Bound_def]
  have h2N2 : ((2 * N - 2 : ℕ) : ℝ) = 2 * (N : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * N)]; push_cast; ring
  have hx1 : ((N - 3 : ℕ) : ℝ) + N = (2 * (N : ℝ) - 2) - 1 := by
    rw [Nat.cast_sub (by omega : 3 ≤ N)]; push_cast; ring
  have hx2 : (((N - 3 + 1 : ℕ) : ℝ) + N) = 2 * (N : ℝ) - 2 := by
    have : N - 3 + 1 + N = 2 * N - 2 := by omega
    rw [← h2N2]; exact_mod_cast this
  have hx3 : (((N - 3 + 2 : ℕ) : ℝ) + N) = (2 * (N : ℝ) - 2) + 1 := by
    have : N - 3 + 2 + N = 2 * N - 1 := by omega
    have hc : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * N)]; push_cast; ring
    have heq : (((N - 3 + 2 : ℕ) : ℝ) + N) = ((2 * N - 1 : ℕ) : ℝ) := by exact_mod_cast this
    rw [heq, hc]; ring
  rw [hx1, hx2, hx3]

/-- Schur's-test bound on `‖paperBenchmarkPDE.compactMatY N dv‖` for all `N ≥ 5`. -/
theorem l2_opNorm_paperBenchmarkPDE_compactMatY_le {N : ℕ} (hN : 5 ≤ N) (dv : ℝ) :
    ‖paperBenchmarkPDE.compactMatY N dv‖ ≤
      Real.sqrt (benchmarkRowL1Bound N * benchmarkColL1Bound N) := by
  have hNge : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have hR : 0 ≤ benchmarkRowL1Bound N := by
    rw [benchmarkRowL1Bound]
    have hcast : ((2 * N - 2 : ℕ) : ℝ) = 2 * (N : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * N)]; push_cast; ring
    rw [hcast]; nlinarith
  have hC : 0 ≤ benchmarkColL1Bound N :=
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
      (paperBenchmarkPDE_colL1_bound hN dv ⟨0, by omega⟩)
  refine Matrix.l2_opNorm_le_sqrt_mul_of_row_col_sum _ hR hC
    (paperBenchmarkPDE_rowL1_bound_and_attained hN dv).1
    (paperBenchmarkPDE_colL1_bound hN dv)

/-- At `N = 25`, the exact maximum row `ℓ¹`-sum of `Y = paperBenchmarkPDE.compactMatY 25 dv`
(attained at row index `22`, i.e. 1-based row `23`) equals `27643 / 3 = 9214.333...`, which is
distinct from `9214.83`. -/
theorem paperBenchmarkPDE_table3_normY_N25_erratum (dv : ℝ) :
    (∑ j : Fin 24, |paperBenchmarkPDE.compactMatY 25 dv ⟨22, by decide⟩ j|) = 27643 / 3 ∧
      (∀ i : Fin 24, (∑ j : Fin 24, |paperBenchmarkPDE.compactMatY 25 dv i j|) ≤ 27643 / 3) ∧
      (27643 / 3 : ℝ) ≠ 9214.83 := by
  have h := paperBenchmarkPDE_rowL1_bound_and_attained (by decide : 5 ≤ 25) dv
  have hb : benchmarkRowL1Bound 25 = 27643 / 3 := by
    rw [benchmarkRowL1Bound]; norm_num
  rw [hb] at h
  exact ⟨h.2, h.1, by norm_num⟩

/-- Exact rational values of `benchmarkRowL1Bound N` and verified decimal enclosures for
`benchmarkColL1Bound N` and `Real.sqrt (benchmarkRowL1Bound N * benchmarkColL1Bound N)` across
`N ∈ {25, 50, 100, 200, 400, 800}`. -/
theorem paperBenchmarkPDE_table3_bounds :
    (benchmarkRowL1Bound 25 = 27643 / 3 ∧
      9217.33 < benchmarkColL1Bound 25 ∧ benchmarkColL1Bound 25 < 9217.34 ∧
      9215.83 < Real.sqrt (benchmarkRowL1Bound 25 * benchmarkColL1Bound 25) ∧
      Real.sqrt (benchmarkRowL1Bound 25 * benchmarkColL1Bound 25) < 9215.84) ∧
    (benchmarkRowL1Bound 50 = 115243 / 3 ∧
      38417.33 < benchmarkColL1Bound 50 ∧ benchmarkColL1Bound 50 < 38417.34 ∧
      38415.83 < Real.sqrt (benchmarkRowL1Bound 50 * benchmarkColL1Bound 50) ∧
      Real.sqrt (benchmarkRowL1Bound 50 * benchmarkColL1Bound 50) < 38415.84) ∧
    (benchmarkRowL1Bound 100 = 470443 / 3 ∧
      156817.33 < benchmarkColL1Bound 100 ∧ benchmarkColL1Bound 100 < 156817.34 ∧
      156815.83 < Real.sqrt (benchmarkRowL1Bound 100 * benchmarkColL1Bound 100) ∧
      Real.sqrt (benchmarkRowL1Bound 100 * benchmarkColL1Bound 100) < 156815.84) ∧
    (benchmarkRowL1Bound 200 = 1900843 / 3 ∧
      633617.33 < benchmarkColL1Bound 200 ∧ benchmarkColL1Bound 200 < 633617.34 ∧
      633615.83 < Real.sqrt (benchmarkRowL1Bound 200 * benchmarkColL1Bound 200) ∧
      Real.sqrt (benchmarkRowL1Bound 200 * benchmarkColL1Bound 200) < 633615.84) ∧
    (benchmarkRowL1Bound 400 = 7641643 / 3 ∧
      2547217.33 < benchmarkColL1Bound 400 ∧ benchmarkColL1Bound 400 < 2547217.34 ∧
      2547215.83 < Real.sqrt (benchmarkRowL1Bound 400 * benchmarkColL1Bound 400) ∧
      Real.sqrt (benchmarkRowL1Bound 400 * benchmarkColL1Bound 400) < 2547215.84) ∧
    (benchmarkRowL1Bound 800 = 30643243 / 3 ∧
      10214417.33 < benchmarkColL1Bound 800 ∧ benchmarkColL1Bound 800 < 10214417.34 ∧
      10214415.83 < Real.sqrt (benchmarkRowL1Bound 800 * benchmarkColL1Bound 800) ∧
      Real.sqrt (benchmarkRowL1Bound 800 * benchmarkColL1Bound 800) < 10214415.84) := by
  have hsqrt_btw : ∀ {a b R C : ℝ}, 0 ≤ a → 0 < b → a ^ 2 < R * C → R * C < b ^ 2 →
      a < Real.sqrt (R * C) ∧ Real.sqrt (R * C) < b := fun ha hb h1 h2 ↦
    ⟨(Real.lt_sqrt ha).mpr h1, (Real.sqrt_lt' hb).mpr h2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hr : benchmarkRowL1Bound 25 = 27643 / 3 := by rw [benchmarkRowL1Bound]; norm_num
    have hc : benchmarkColL1Bound 25 = 254730229 / 27636 := by
      rw [benchmarkColL1Bound]; norm_num
    refine ⟨hr, by rw [hc]; norm_num, by rw [hc]; norm_num, ?_⟩
    rw [hr, hc]; exact hsqrt_btw (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hr : benchmarkRowL1Bound 50 = 115243 / 3 := by rw [benchmarkRowL1Bound]; norm_num
    have hc : benchmarkColL1Bound 50 = 4427059829 / 115236 := by
      rw [benchmarkColL1Bound]; norm_num
    refine ⟨hr, by rw [hc]; norm_num, by rw [hc]; norm_num, ?_⟩
    rw [hr, hc]; exact hsqrt_btw (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hr : benchmarkRowL1Bound 100 = 470443 / 3 := by rw [benchmarkRowL1Bound]; norm_num
    have hc : benchmarkColL1Bound 100 = 73772519029 / 470436 := by
      rw [benchmarkColL1Bound]; norm_num
    refine ⟨hr, by rw [hc]; norm_num, by rw [hc]; norm_num, ?_⟩
    rw [hr, hc]; exact hsqrt_btw (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hr : benchmarkRowL1Bound 200 = 1900843 / 3 := by rw [benchmarkRowL1Bound]; norm_num
    have hc : benchmarkColL1Bound 200 = 1204402637429 / 1900836 := by
      rw [benchmarkColL1Bound]; norm_num
    refine ⟨hr, by rw [hc]; norm_num, by rw [hc]; norm_num, ?_⟩
    rw [hr, hc]; exact hsqrt_btw (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hr : benchmarkRowL1Bound 400 = 7641643 / 3 := by rw [benchmarkRowL1Bound]; norm_num
    have hc : benchmarkColL1Bound 400 = 19464907674229 / 7641636 := by
      rw [benchmarkColL1Bound]; norm_num
    refine ⟨hr, by rw [hc]; norm_num, by rw [hc]; norm_num, ?_⟩
    rw [hr, hc]; exact hsqrt_btw (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hr : benchmarkRowL1Bound 800 = 30643243 / 3 := by rw [benchmarkRowL1Bound]; norm_num
    have hc : benchmarkColL1Bound 800 = 313002800947829 / 30643236 := by
      rw [benchmarkColL1Bound]; norm_num
    refine ⟨hr, by rw [hc]; norm_num, by rw [hc]; norm_num, ?_⟩
    rw [hr, hc]; exact hsqrt_btw (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end BenchmarkNormY

end Papers.arxiv_2209_02873
