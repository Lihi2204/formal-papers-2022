module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengliang Yang, Rune Mittet,
   "Controlled-source electromagnetic modelling using high order finite-difference time-domain
   method on a nonuniform grid", arXiv:2212.00356, https://arxiv.org/abs/2212.00356, DOI:
   https://doi.org/10.1190/geo2022-0134.1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.GeometricGridIteration
public import Papers.arxiv_2212_00356.Stability

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statement and Proof-Step Counterexamples for `arXiv:2212.00356`

Counterexamples on genuine carriers and repaired results for three compiled-source discrepancies
in `HFD_CSEM_NUgrid.tex` (`arXiv:2212.00356`):
1. **Fixed-point derivative** (Sec. 2.3, lines 721–727): `|g'(r)| < 1` fails near `r = 1`, and
   `g'(r) = n⁻¹ ∑ r^{-j}` holds iff `r = r*`; verified on `(40, 3800, 40)` at `1.01` and
   `(2, 3, 1)` at `1.1`, while convergence holds globally from every `r₀ > 1`.
2. **Diagonalizability of `A`** (Sec. 2.2, lines 602–605): for `C = curlSymbolMatrix ![0, 0, I]`,
   `A` fails normality at `(1, 1, 1)`, symmetry and `^T`-normality at `(1, 1, 2)`, and general
   diagonalizability at `(2, 1, 1)`.
3. **Spurious `μ⁻¹` factor** (Sec. 2.2, line 622): `dt / (ε * μ)` conflicts with `dt / ε` whenever
   `dt, ε, μ ≠ 0`, `μ ≠ 1`, `C_bwd *ᵥ vH ≠ 0` (exhibited at `μ = 2`).

## Main declarations

* `Papers.arxiv_2212_00356.exists_Ioo_one_lt_geomStretchDeriv`,
  `Papers.arxiv_2212_00356.exists_gt_one_deriv_geomStretchMap_gt_one`,
  `Papers.arxiv_2212_00356.geomStretchDeriv_eq_recipSum_iff`,
  `Papers.arxiv_2212_00356.erratum_geomStretchDeriv_deepWater_witness`,
  `Papers.arxiv_2212_00356.erratum_geomStretchDeriv_two_cell_witness`,
  `Papers.arxiv_2212_00356.geomStretchMap_repaired_convergence`
* `Papers.arxiv_2212_00356.fdtdAmplificationMatrix_not_normal`,
  `Papers.arxiv_2212_00356.fdtdAmplificationMatrix_not_unitarily_diagonalizable`,
  `Papers.arxiv_2212_00356.fdtdAmplificationMatrix_not_orthogonally_diagonalizable`,
  `Papers.arxiv_2212_00356.fdtdAmplificationMatrix_cfl_boundary_not_diagonalizable`
* `Papers.arxiv_2212_00356.fdtdAmplificationMatrix_eigen_line622_ne`,
  `Papers.arxiv_2212_00356.erratum_line622_spurious_mu_inv_witness`

## Source correspondence & errata

Covers `HFD_CSEM_NUgrid.tex` (`arXiv:2212.00356`) Sec. 2.2 (lines 602–605, 622), Sec. 2.3
(lines 721–727), and Sec. 3.2 (lines 882–895), with counterexamples and repaired statements.
-/

@[expose] public section

namespace Papers.arxiv_2212_00356

open Matrix NumericalAnalysis
open scoped BigOperators

section GridStretchingErratum

private lemma recipSum_lt_one_of_one_lt {n : ℕ} {r : ℝ} (hn : 2 ≤ n) (hr : 1 < r) :
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (r⁻¹) ^ j < 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hinv_lt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hsum_lt : ∑ j ∈ Finset.range n, (r⁻¹) ^ j < (n : ℝ) := by
    rw [show (n : ℝ) = ∑ _j ∈ Finset.range n, (1 : ℝ) by simp]
    exact Finset.sum_lt_sum (fun j _ ↦ pow_le_one₀ (inv_pos.mpr (by linarith)).le hinv_lt.le)
      ⟨1, Finset.mem_range.mpr (by omega), by simpa using hinv_lt⟩
  have hmul := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hn_pos)
  rwa [inv_mul_cancel₀ (ne_of_gt hn_pos)] at hmul

private lemma geomStretchDeriv_strictMono_length {n : ℕ} {dx L₁ L₂ r : ℝ}
    (hn : 2 ≤ n) (hdx : 0 < dx) (hL₁ : 0 < L₁) (hL₁₂ : L₁ < L₂) (hr : 1 < r) :
    geomStretchDeriv L₁ dx n r < geomStretchDeriv L₂ dx n r := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc : 0 < r - 1 := sub_pos.mpr hr
  set c : ℝ := r - 1; set u₁ : ℝ := L₁ / dx; set u₂ : ℝ := L₂ / dx
  set y₁ : ℝ := u₁ * c + 1; set y₂ : ℝ := u₂ * c + 1
  have hy₁ : 0 < y₁ := by have : 0 < u₁ := div_pos hL₁ hdx; positivity
  have hy₁₂ : y₁ < y₂ := by have : u₁ < u₂ := div_lt_div_of_pos_right hL₁₂ hdx; nlinarith
  have hpow_lt := Real.rpow_lt_rpow hy₁.le hy₁₂ (inv_pos.mpr hn_pos)
  have hexp_neg : (n : ℝ)⁻¹ - 1 < 0 :=
    sub_neg.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n)))
  have hpow_anti := Real.rpow_lt_rpow_of_neg hy₁ hy₁₂ hexp_neg
  have hsplit : ∀ {u y : ℝ}, 0 < y → y = u * c + 1 →
      c * (u * y ^ ((n : ℝ)⁻¹ - 1)) = y ^ ((n : ℝ)⁻¹) - y ^ ((n : ℝ)⁻¹ - 1) := fun {u y} hy h ↦ by
    have hyp : y * y ^ ((n : ℝ)⁻¹ - 1) = y ^ ((n : ℝ)⁻¹) := by
      nth_rw 1 [← Real.rpow_one y]; rw [← Real.rpow_add hy]; congr 1; ring
    have hcu : c * u = y - 1 := by rw [h]; ring
    calc c * (u * y ^ ((n : ℝ)⁻¹ - 1)) = (y - 1) * y ^ ((n : ℝ)⁻¹ - 1) := by rw [← mul_assoc, hcu]
      _ = y ^ ((n : ℝ)⁻¹) - y ^ ((n : ℝ)⁻¹ - 1) := by linarith [hyp]
  have hmul : c * (u₁ * y₁ ^ ((n : ℝ)⁻¹ - 1)) < c * (u₂ * y₂ ^ ((n : ℝ)⁻¹ - 1)) := by
    rw [hsplit (u := u₁) hy₁ rfl, hsplit (u := u₂) (lt_trans hy₁ hy₁₂) rfl]; linarith
  have hpsi := lt_of_mul_lt_mul_left hmul hc.le
  rw [geomStretchDeriv_def, geomStretchDeriv_def]
  have heq : ∀ L : ℝ, L / ((n : ℝ) * dx) = (n : ℝ)⁻¹ * (L / dx) := fun L ↦ by ring
  rw [heq L₁, heq L₂, mul_assoc, mul_assoc]
  exact mul_lt_mul_of_pos_left hpsi (inv_pos.mpr hn_pos)

/-- For every stretched geometric grid (`2 ≤ n`, `0 < dx`, `n * dx < L`), there exists an open
interval `(1, rCrit)` on which `g'(r) = geomStretchDeriv L dx n r` strictly exceeds `1`. -/
theorem exists_Ioo_one_lt_geomStretchDeriv {n : ℕ} {dx L : ℝ}
    (hn : 2 ≤ n) (hdx : 0 < dx) (hL : (n : ℝ) * dx < L) :
    ∃ rCrit > 1, ∀ r ∈ Set.Ioo 1 rCrit,
      HasDerivAt (geomStretchMap L dx n) (geomStretchDeriv L dx n r) r ∧
      1 < geomStretchDeriv L dx n r ∧ 1 < |geomStretchDeriv L dx n r| := by
  have hL_pos : 0 < L := lt_trans (mul_pos (Nat.cast_pos.mpr (by omega)) hdx) hL
  have hderiv_one := one_lt_geomStretchDeriv_one (by omega) hdx hL
  have hbase : ContinuousAt (fun r : ℝ ↦ (L / dx) * (r - 1) + 1) 1 := by fun_prop
  have hcont : ContinuousAt (geomStretchDeriv L dx n) 1 := by
    have heq : geomStretchDeriv L dx n =
        fun r : ℝ ↦ (L / ((n : ℝ) * dx)) * ((L / dx) * (r - 1) + 1) ^ ((n : ℝ)⁻¹ - 1) := by
      ext r; exact geomStretchDeriv_def L dx n r
    rw [heq]; exact continuousAt_const.mul (ContinuousAt.rpow_const hbase (Or.inl (by norm_num)))
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.mp (hcont.tendsto.eventually (eventually_gt_nhds hderiv_one))
  refine ⟨1 + δ, by linarith, fun r hr ↦ ?_⟩
  have hdist : dist r 1 < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1)]; linarith [hr.2]
  have hgt := hδ hdist
  exact ⟨hasDerivAt_geomStretchMap n hdx hL_pos hr.1.le, hgt,
    by rwa [abs_of_pos (lt_trans zero_lt_one hgt)]⟩

/-- For every stretched geometric grid (`2 ≤ n`, `0 < dx`, `n * dx < L`), there exists `r > 1`
at which `geomStretchMap L dx n` has derivative `geomStretchDeriv L dx n r > 1`. -/
theorem exists_gt_one_deriv_geomStretchMap_gt_one {n : ℕ} {dx L : ℝ}
    (hn : 2 ≤ n) (hdx : 0 < dx) (hL : (n : ℝ) * dx < L) :
    ∃ r > 1, HasDerivAt (geomStretchMap L dx n) (geomStretchDeriv L dx n r) r ∧
      1 < geomStretchDeriv L dx n r ∧ 1 < |geomStretchDeriv L dx n r| := by
  obtain ⟨rCrit, hrCrit, hIoo⟩ := exists_Ioo_one_lt_geomStretchDeriv hn hdx hL
  exact ⟨(1 + rCrit) / 2, by linarith, hIoo ((1 + rCrit) / 2) ⟨by linarith, by linarith⟩⟩

/-- For `r > 1`, `g'(r) = n⁻¹ ∑_{j=0}^{n-1} r^{-j}` holds iff `geomGridLength dx r n = L`. -/
theorem geomStretchDeriv_eq_recipSum_iff {n : ℕ} {dx L r : ℝ}
    (hn : 2 ≤ n) (hdx : 0 < dx) (hL : 0 < L) (hr : 1 < r) :
    geomStretchDeriv L dx n r = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (r⁻¹) ^ j ↔
      geomGridLength dx r n = L := by
  refine ⟨fun heq ↦ ?_, fun hfix ↦ geomStretchDeriv_fixedPoint hn hdx hr hfix⟩
  have hL'_pos : 0 < geomGridLength dx r n := geomGridLength_pos hdx (by linarith) (by omega)
  have hderiv_eq := heq.trans
    (geomStretchDeriv_fixedPoint hn hdx hr (L := geomGridLength dx r n) rfl).symm
  rcases lt_trichotomy (geomGridLength dx r n) L with hlt | h_eq | hgt
  · exact False.elim ((geomStretchDeriv_strictMono_length hn hdx hL'_pos hlt hr).ne' hderiv_eq)
  · exact h_eq
  · exact False.elim ((geomStretchDeriv_strictMono_length hn hdx hL hgt hr).ne hderiv_eq)

/-- Deep-water stretched vertical grid counterexample (`n = 40`, `dx = 40` m, `L = 3800` m) at
`r = 101 / 100 > 1`: both `|g'(r)| < 1` and `g'(r) = n⁻¹ ∑ r^{-j}` fail at `r = 1.01`. -/
theorem erratum_geomStretchDeriv_deepWater_witness :
    (40 : ℝ) * 40 < 3800 ∧
    HasDerivAt (geomStretchMap 3800 40 40) (geomStretchDeriv 3800 40 40 (101 / 100)) (101 / 100) ∧
    1 < geomStretchDeriv 3800 40 40 (101 / 100) ∧ 1 < |geomStretchDeriv 3800 40 40 (101 / 100)| ∧
    geomStretchDeriv 3800 40 40 (101 / 100) ≠
      (40 : ℝ)⁻¹ * ∑ j ∈ Finset.range 40, ((101 / 100 : ℝ)⁻¹) ^ j := by
  have hgt : 1 < geomStretchDeriv 3800 40 40 (101 / 100) := by
    rw [geomStretchDeriv_def]
    have harg : (3800 / 40 : ℝ) * (101 / 100 - 1) + 1 = 39 / 20 := by norm_num
    have hexp : ((40 : ℕ) : ℝ)⁻¹ - 1 = -(39 / 40 : ℝ) := by norm_num
    have hcoeff : (3800 : ℝ) / (((40 : ℕ) : ℝ) * 40) = 19 / 8 := by norm_num
    rw [harg, hexp, hcoeff, Real.rpow_neg (by norm_num), ← div_eq_mul_inv]
    have hlt1 : (39 / 20 : ℝ) ^ (39 / 40 : ℝ) < (39 / 20 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    rw [Real.rpow_one] at hlt1
    exact (one_lt_div (Real.rpow_pos_of_pos (by norm_num) _)).mpr (by linarith)
  exact ⟨by norm_num, hasDerivAt_geomStretchMap (L := 3800) (dx := 40) (r := 101 / 100) 40
    (by norm_num) (by norm_num) (by norm_num), hgt, by rwa [abs_of_pos (lt_trans zero_lt_one hgt)],
    (lt_trans (recipSum_lt_one_of_one_lt (n := 40) (r := 101 / 100)
      (by norm_num) (by norm_num)) hgt).ne'⟩

/-- Two-cell rational counterexample `(n, L, dx, r*) = (2, 3, 1, 2)` at `r = 11 / 10 > 1`:
`|g'(11 / 10)| < 1` and the derivative formula fail, yet the iterates still converge to `2`. -/
theorem erratum_geomStretchDeriv_two_cell_witness :
    HasDerivAt (geomStretchMap 3 1 2) (geomStretchDeriv 3 1 2 (11 / 10)) (11 / 10) ∧
    1 < geomStretchDeriv 3 1 2 (11 / 10) ∧ 1 < |geomStretchDeriv 3 1 2 (11 / 10)| ∧
    geomStretchDeriv 3 1 2 (11 / 10) ≠ (2 : ℝ)⁻¹ * ∑ j ∈ Finset.range 2, ((11 / 10 : ℝ)⁻¹) ^ j ∧
    Filter.Tendsto (fun k ↦ (geomStretchMap 3 1 2)^[k] (11 / 10)) Filter.atTop (nhds 2) := by
  have hgt := one_lt_geomStretchDeriv_two_near_one
  exact ⟨hasDerivAt_geomStretchMap (L := 3) (dx := 1) (r := 11 / 10) 2 (by norm_num) (by norm_num)
      (by norm_num), hgt, by rwa [abs_of_pos (lt_trans zero_lt_one hgt)],
    (lt_trans (recipSum_lt_one_of_one_lt (n := 2) (r := 11 / 10) (by norm_num) (by norm_num))
      hgt).ne', tendsto_iterate_geomStretchMap_two_witness⟩

/-- Repaired convergence theorem for Section 2.3: for `2 ≤ n`, `0 < dx`, `n * dx < L`, there
exists a unique `r* > 1` with `0 < g'(r) < 1` on `[r*, ∞)` and convergence from every `r₀ > 1`. -/
theorem geomStretchMap_repaired_convergence {n : ℕ} {dx L : ℝ}
    (hn : 2 ≤ n) (hdx : 0 < dx) (hL : (n : ℝ) * dx < L) :
    ∃! rStar : ℝ, 1 < rStar ∧ geomGridLength dx rStar n = L ∧
      (∀ r ≥ rStar, 0 < geomStretchDeriv L dx n r ∧ geomStretchDeriv L dx n r < 1) ∧
      (∀ r₀ > 1, Filter.Tendsto (fun k ↦ (geomStretchMap L dx n)^[k] r₀)
        Filter.atTop (nhds rStar)) := by
  obtain ⟨rStar, ⟨hrStar, hlen⟩, huniq⟩ := existsUnique_geomStretchRatio hn hdx hL
  have hL_pos : 0 < L := lt_trans (mul_pos (Nat.cast_pos.mpr (by omega)) hdx) hL
  refine ⟨rStar, ⟨hrStar, hlen, fun r hr ↦ ⟨?_, ?_⟩,
    fun r₀ hr₀ ↦ tendsto_iterate_geomStretchMap hn hdx hrStar hlen hr₀⟩,
    fun r' hr' ↦ huniq r' ⟨hr'.1, hr'.2.1⟩⟩
  · rw [geomStretchDeriv_def]
    have hnn : 0 ≤ (L / dx) * (r - 1) := mul_nonneg (div_nonneg hL_pos.le hdx.le) (by linarith)
    exact mul_pos (div_pos hL_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hdx))
      (Real.rpow_pos_of_pos (by linarith) _)
  · have hfix := (geomStretchDeriv_fixedPoint_lt_one hn hdx hrStar hlen).2
    exact (eq_or_lt_of_le hr).elim (fun h ↦ h ▸ hfix) fun hgt ↦
      lt_trans (strictAntiOn_geomStretchDeriv hn hdx hL_pos
        (Set.mem_Ici.mpr hrStar.le) (Set.mem_Ici.mpr (by linarith)) hgt) hfix

end GridStretchingErratum

section DiagonalizabilityErratum

private lemma curlZ_props :
    let C := curlSymbolMatrix ![0, 0, Complex.I]
    Cᵀ = -C ∧ Cᴴ = C ∧ C * (C * C) = C ∧ (C * C) 0 0 = 1 ∧ C 0 1 = -Complex.I := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [curlSymbolMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [curlSymbolMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [curlSymbolMatrix_def]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · rw [curlSymbolMatrix_def]; simp [Matrix.mul_apply, Fin.sum_univ_three]
  · rw [curlSymbolMatrix_def]; simp

private lemma not_unitarily_diag_of_not_normal {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hnorm : A * Aᴴ ≠ Aᴴ * A) :
    ¬ ∃ (U : Matrix n n ℂ) (lam : n → ℂ), Uᴴ * U = 1 ∧ A = U * Matrix.diagonal lam * Uᴴ := by
  rintro ⟨U, lam, hU, rfl⟩
  set D : Matrix n n ℂ := Matrix.diagonal lam
  have hD_comm : D * Dᴴ = Dᴴ * D := by
    simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact mul_comm _ _
  have hLHS : (U * D * Uᴴ) * (U * D * Uᴴ)ᴴ = U * (D * Dᴴ) * Uᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  have hRHS : (U * D * Uᴴ)ᴴ * (U * D * Uᴴ) = U * (Dᴴ * D) * Uᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  exact hnorm (by rw [hLHS, hRHS, hD_comm])

/-- On `C = curlSymbolMatrix ![0, 0, Complex.I]` with `dt = 1`, `ε = 1`, `μ = 1`, `A` is not
normal: `(A * Aᴴ) (inl 0) (inr 1) = Complex.I ≠ -Complex.I = (Aᴴ * A) (inl 0) (inr 1)`. -/
theorem fdtdAmplificationMatrix_not_normal :
    let C := curlSymbolMatrix ![0, 0, Complex.I]
    let A := fdtdAmplificationMatrix 1 1 1 C C
    (A * Aᴴ) (Sum.inl 0) (Sum.inr 1) = Complex.I ∧
      (Aᴴ * A) (Sum.inl 0) (Sum.inr 1) = -Complex.I ∧ A * Aᴴ ≠ Aᴴ * A := by
  intro C A
  obtain ⟨_, hCh, hC3, _, hC01⟩ := curlZ_props
  change Cᴴ = C at hCh
  have hA_eq : A = Matrix.fromBlocks 1 C (-C) (1 - C * C) := by
    rw [show A = fdtdAmplificationMatrix 1 1 1 C C from rfl, fdtdAmplificationMatrix_def]; simp
  have hAH_eq : Aᴴ = Matrix.fromBlocks 1 (-C) C (1 - C * C) := by
    rw [hA_eq, Matrix.fromBlocks_conjTranspose]
    simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_neg, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, hCh]
  have hLHS : (A * Aᴴ) (Sum.inl 0) (Sum.inr 1) = Complex.I := by
    change (A * Aᴴ).toBlocks₁₂ 0 1 = Complex.I
    rw [hAH_eq, hA_eq, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₂]
    simp [mul_sub, hC3, C, hC01]
  have hRHS : (Aᴴ * A) (Sum.inl 0) (Sum.inr 1) = -Complex.I := by
    change (Aᴴ * A).toBlocks₁₂ 0 1 = -Complex.I
    rw [hAH_eq, hA_eq, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₂]
    simp [mul_sub, hC3, C, hC01]
  refine ⟨hLHS, hRHS, fun heq ↦ ?_⟩
  have hentry := congrFun (congrFun heq (Sum.inl 0)) (Sum.inr 1); rw [hLHS, hRHS] at hentry
  exact Complex.I_ne_zero ((mul_eq_zero.mp (by linear_combination hentry :
    (2 : ℂ) * Complex.I = 0)).resolve_left (by norm_num))

/-- Because `A` is not normal for `(1, 1, 1)` and `C = curlSymbolMatrix ![0, 0, Complex.I]`, `A`
admits no unitary eigendecomposition `A = U * Matrix.diagonal lam * Uᴴ` (`Uᴴ * U = 1`). -/
theorem fdtdAmplificationMatrix_not_unitarily_diagonalizable :
    let C := curlSymbolMatrix ![0, 0, Complex.I]
    let A := fdtdAmplificationMatrix 1 1 1 C C
    ¬ ∃ (U : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) (lam : Fin 3 ⊕ Fin 3 → ℂ),
      Uᴴ * U = 1 ∧ A = U * Matrix.diagonal lam * Uᴴ :=
  not_unitarily_diag_of_not_normal fdtdAmplificationMatrix_not_normal.2.2

/-- When `ε ≠ μ` (`dt = 1`, `ε = 1`, `μ = 2`, `C = curlSymbolMatrix ![0, 0, Complex.I]`), `A` is
not symmetric, not `^T`-normal, not normal, and admits neither `V Λ Vᵀ` nor `U D Uᴴ`. -/
theorem fdtdAmplificationMatrix_not_orthogonally_diagonalizable :
    let C := curlSymbolMatrix ![0, 0, Complex.I]
    let A := fdtdAmplificationMatrix 1 1 2 C C
    Aᵀ ≠ A ∧ A * Aᵀ ≠ Aᵀ * A ∧ A * Aᴴ ≠ Aᴴ * A ∧
      (¬ ∃ (V : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) (lam : Fin 3 ⊕ Fin 3 → ℂ),
        A = V * Matrix.diagonal lam * Vᵀ) ∧
      (¬ ∃ (U : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) (lam : Fin 3 ⊕ Fin 3 → ℂ),
        Uᴴ * U = 1 ∧ A = U * Matrix.diagonal lam * Uᴴ) := by
  intro C A
  obtain ⟨hCt, hCh, hC3, hC00, hC01⟩ := curlZ_props
  change Cᵀ = -C at hCt
  change Cᴴ = C at hCh
  have hA_eq : A = Matrix.fromBlocks 1 C (-(1 / 2 : ℂ) • C) (1 - (1 / 2 : ℂ) • (C * C)) := by
    rw [show A = fdtdAmplificationMatrix 1 1 2 C C from rfl, fdtdAmplificationMatrix_def]; norm_num
  have hAT_eq : Aᵀ = Matrix.fromBlocks 1 ((1 / 2 : ℂ) • C) (-C) (1 - (1 / 2 : ℂ) • (C * C)) := by
    have hB12 : (-(1 / 2 : ℂ) • C)ᵀ = (1 / 2 : ℂ) • C := by simp [Matrix.transpose_smul, hCt]
    have hB22 : (1 - (1 / 2 : ℂ) • (C * C))ᵀ = 1 - (1 / 2 : ℂ) • (C * C) := by
      simp [Matrix.transpose_sub, Matrix.transpose_mul, hCt]
    rw [hA_eq, Matrix.fromBlocks_transpose, Matrix.transpose_one, hCt, hB12, hB22]
  have hAH_eq : Aᴴ = Matrix.fromBlocks 1 (-(1 / 2 : ℂ) • C) C (1 - (1 / 2 : ℂ) • (C * C)) := by
    rw [hA_eq, Matrix.fromBlocks_conjTranspose]
    simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, hCh, star_neg, star_div₀, star_one, star_ofNat]
  have hT_ne : Aᵀ ≠ A := fun hsymm ↦ by
    have h12 := congrFun (congrFun (congrArg Matrix.toBlocks₁₂ hsymm) 0) 1
    rw [hAT_eq, hA_eq] at h12
    simp only [Matrix.toBlocks_fromBlocks₁₂, Matrix.smul_apply, smul_eq_mul, C, hC01] at h12
    exact Complex.I_ne_zero (by linear_combination (2 : ℂ) * h12)
  have hTT_ne : A * Aᵀ ≠ Aᵀ * A := fun heq ↦ by
    have h11 := congrFun (congrFun (congrArg Matrix.toBlocks₁₁ heq) 0) 0
    rw [hAT_eq, hA_eq, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h11
    simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, C, hC00] at h11
    norm_num at h11
  have hHH_ne : A * Aᴴ ≠ Aᴴ * A := fun heq ↦ by
    have h12 := congrFun (congrFun (congrArg Matrix.toBlocks₁₂ heq) 0) 1
    rw [hAH_eq, hA_eq, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h12
    simp only [Matrix.toBlocks_fromBlocks₁₂, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, hC3, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, C, hC01] at h12
    exact Complex.I_ne_zero (by linear_combination (4 / 3 : ℂ) * h12)
  have hno_orth :
      ¬ ∃ (V : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) (lam : Fin 3 ⊕ Fin 3 → ℂ),
        A = V * Matrix.diagonal lam * Vᵀ := fun ⟨V, lam, hA⟩ ↦ hT_ne <| by
    calc Aᵀ = (V * Matrix.diagonal lam * Vᵀ)ᵀ := by rw [hA]
      _ = V * Matrix.diagonal lam * Vᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
        rw [Matrix.mul_assoc]
      _ = A := hA.symm
  exact ⟨hT_ne, hTT_ne, hHH_ne, hno_orth, not_unitarily_diag_of_not_normal hHH_ne⟩

/-- Even with `ε = μ = 1`, at the CFL boundary `dt = 2` for `C = curlSymbolMatrix ![0, 0, I]`, `A`
has a Jordan block (`(A + 1)² w = 0`, `(A + 1) w ≠ 0`) and is not diagonalizable, while
`fdtd_nonuniform_cfl_stability_imag` still guarantees `‖lam‖ = 1` on any nonzero eigenpair. -/
theorem fdtdAmplificationMatrix_cfl_boundary_not_diagonalizable :
    let d : Fin 3 → ℂ := ![0, 0, Complex.I]
    let C := curlSymbolMatrix d
    let A := fdtdAmplificationMatrix 2 1 1 C C
    let w : Fin 3 ⊕ Fin 3 → ℂ := Sum.elim ![1, Complex.I, 0] ![0, 0, 0]
    (A + 1) *ᵥ w ≠ 0 ∧ ((A + 1) ^ 2) *ᵥ w = 0 ∧
      (¬ ∃ (P Q : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) (lam : Fin 3 ⊕ Fin 3 → ℂ),
        Q * P = 1 ∧ A = P * Matrix.diagonal lam * Q) ∧
      (∀ {vE vH : Fin 3 → ℂ} {lam : ℂ}, A *ᵥ Sum.elim vE vH = lam • Sum.elim vE vH →
        (∑ j : Fin 3, d j * vH j = 0) → vH ≠ 0 → ‖lam‖ = 1) := by
  intro d C A w
  set e : Fin 3 → ℂ := ![1, Complex.I, 0]
  have hCe : C *ᵥ e = e := by funext i; fin_cases i <;> simp [C, d, e]
  have hCCe : (C * C) *ᵥ e = e := by rw [← Matrix.mulVec_mulVec, hCe, hCe]
  have hA_act : ∀ c₁ c₂ : ℂ, A *ᵥ Sum.elim (c₁ • e) (c₂ • e) =
      Sum.elim ((c₁ + 2 * c₂) • e) ((-2 * c₁ - 3 * c₂) • e) := fun c₁ c₂ ↦ by
    have h1 : C *ᵥ (c₁ • e) = c₁ • e := by rw [Matrix.mulVec_smul, hCe]
    have h2 : C *ᵥ (c₂ • e) = c₂ • e := by rw [Matrix.mulVec_smul, hCe]
    have h3 : (C * C) *ᵥ (c₂ • e) = c₂ • e := by rw [Matrix.mulVec_smul, hCCe]
    rw [show A = fdtdAmplificationMatrix 2 1 1 C C from rfl, fdtdAmplificationMatrix_def,
      Matrix.fromBlocks_mulVec]
    push_cast
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, div_one, mul_one, one_mulVec, smul_mulVec,
      neg_smul, neg_mulVec, sub_mulVec, h1, h2, h3]
    ext x; rcases x with i | i <;> simp <;> ring
  have hw_eq : w = Sum.elim ((1 : ℂ) • e) ((0 : ℂ) • e) := by
    ext x; rcases x with i | i <;> fin_cases i <;> simp [w, e]
  have hw_step : (A + 1) *ᵥ w = Sum.elim ((2 : ℂ) • e) ((-2 : ℂ) • e) := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, hw_eq, hA_act 1 0]
    ext x; rcases x with i | i <;> simp; ring
  have hw_nonzero : (A + 1) *ᵥ w ≠ 0 := fun hz ↦ by
    have h0 := congr_fun hz (Sum.inl 0); rw [hw_step] at h0; simp [e] at h0
  have hw_nil : ((A + 1) ^ 2) *ᵥ w = 0 := by
    rw [sq, ← Matrix.mulVec_mulVec, hw_step, Matrix.add_mulVec, Matrix.one_mulVec, hA_act 2 (-2)]
    ext x; rcases x with i | i <;> simp <;> ring
  have hno_diag :
      ¬ ∃ (P Q : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) (lam : Fin 3 ⊕ Fin 3 → ℂ),
        Q * P = 1 ∧ A = P * Matrix.diagonal lam * Q := by
    rintro ⟨P, Q, lam, hQP, hA⟩
    have hPQ : P * Q = 1 := mul_eq_one_comm.mp hQP
    set D : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ := Matrix.diagonal lam
    have hstep : ∀ u, (A + 1) *ᵥ (P *ᵥ u) = P *ᵥ ((D + 1) *ᵥ u) := fun u ↦ by
      calc (A + 1) *ᵥ (P *ᵥ u) = ((P * D * Q) * P) *ᵥ u + P *ᵥ u := by
            rw [Matrix.add_mulVec, hA, Matrix.mulVec_mulVec, Matrix.one_mulVec]
        _ = P *ᵥ (D *ᵥ u + u) := by
            rw [Matrix.mul_assoc (P * D) Q P, hQP, Matrix.mul_one, ← Matrix.mulVec_mulVec,
              ← Matrix.mulVec_add]
        _ = P *ᵥ ((D + 1) *ᵥ u) := by rw [Matrix.add_mulVec, Matrix.one_mulVec]
    have hstep1 : (A + 1) *ᵥ w = P *ᵥ ((D + 1) *ᵥ (Q *ᵥ w)) := by
      conv_lhs => rw [← show P *ᵥ (Q *ᵥ w) = w by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]]
      exact hstep (Q *ᵥ w)
    have hkill_sq : (D + 1) *ᵥ ((D + 1) *ᵥ (Q *ᵥ w)) = 0 := by
      have h2 : ((A + 1) ^ 2) *ᵥ w = P *ᵥ ((D + 1) *ᵥ ((D + 1) *ᵥ (Q *ᵥ w))) := by
        rw [sq, ← Matrix.mulVec_mulVec, hstep1, hstep]
      have hq := congr_arg (fun v ↦ Q *ᵥ v) hw_nil
      rw [h2, Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec, Matrix.mulVec_zero] at hq; exact hq
    have hD1 : ∀ v i, ((D + 1) *ᵥ v) i = (lam i + 1) * v i := fun v i ↦ by
      simp [D, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal]; ring
    have hkill_lin : (D + 1) *ᵥ (Q *ᵥ w) = 0 := by
      funext i; have hi := congr_fun hkill_sq i; rw [hD1, hD1] at hi; rw [hD1]
      exact (mul_eq_zero.mp hi).elim (fun h ↦ by simp [h]) id
    exact hw_nonzero (by rw [hstep1, hkill_lin, Matrix.mulVec_zero])
  exact ⟨hw_nonzero, hw_nil, hno_diag, fun {_ _ _} ↦
    fdtd_nonuniform_cfl_stability_imag (by norm_num) (by norm_num) (by norm_num)
      (fun j ↦ by fin_cases j <;> simp [d]) (fun j ↦ by fin_cases j <;> simp [d])
      (by norm_num : (2 : ℝ) * (Real.sqrt (1 * 1))⁻¹ *
        Real.sqrt ((![0, 0, 1] : Fin 3 → ℝ) 0 ^ 2 + (![0, 0, 1] : Fin 3 → ℝ) 1 ^ 2 +
          (![0, 0, 1] : Fin 3 → ℝ) 2 ^ 2) ≤ 2)⟩

end DiagonalizabilityErratum

section SpuriousMuInvErratum

/-- Whenever `dt, ε, μ ≠ 0` and `μ ≠ 1`, any eigenpair `(lam, Sum.elim vE vH)` of
`fdtdAmplificationMatrix dt ε μ C_fwd C_bwd` with `C_bwd *ᵥ vH ≠ 0` satisfies the exact top-row
relation `(dt / ε) • (C_bwd *ᵥ vH) = (lam - 1) • vE` and refutes the line-622 equation
`((dt / (ε * μ)) • (C_bwd *ᵥ vH) = (lam - 1) • vE)`. -/
theorem fdtdAmplificationMatrix_eigen_line622_ne {n : Type*} [Fintype n] [DecidableEq n]
    {dt ε μ : ℝ} (hdt : dt ≠ 0) (hε : ε ≠ 0) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1)
    {C_fwd C_bwd : Matrix n n ℂ} {vE vH : n → ℂ} {lam : ℂ}
    (heig : fdtdAmplificationMatrix dt ε μ C_fwd C_bwd *ᵥ Sum.elim vE vH = lam • Sum.elim vE vH)
    (hcurl : C_bwd *ᵥ vH ≠ 0) :
    ((dt / ε : ℝ) : ℂ) • (C_bwd *ᵥ vH) = (lam - 1) • vE ∧
      ((dt / (ε * μ) : ℝ) : ℂ) • (C_bwd *ᵥ vH) ≠ (lam - 1) • vE := by
  have htrue := (fdtdAmplificationMatrix_eigen_components heig).1
  refine ⟨htrue, fun hspurious ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hcurl
  have hi_eq := congr_fun (htrue.trans hspurious.symm) i
  simp only [Pi.smul_apply, smul_eq_mul] at hi_eq
  have hscalar_c : (((dt / ε - dt / (ε * μ) : ℝ) : ℂ)) * (C_bwd *ᵥ vH) i = 0 := by
    push_cast at hi_eq ⊢; linear_combination hi_eq
  have hscalar := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hscalar_c).resolve_right hi)
  have hnum : dt * (μ - 1) = 0 := by
    rw [show dt / ε - dt / (ε * μ) = dt * (μ - 1) / (ε * μ) by field_simp [hε, hμ0]] at hscalar
    exact (div_eq_zero_iff.mp hscalar).resolve_right (mul_ne_zero hε hμ0)
  exact (mul_eq_zero.mp hnum).elim hdt (fun h ↦ hμ1 (sub_eq_zero.mp h))

/-- Concrete 3D plane-wave counterexample at `dt = 1`, `ε = 1`, `μ = 2`, `d = ![0, 0, Complex.I]`,
`C = curlSymbolMatrix d`, `vH = ![1, 0, 0]`, `lam = fdtdQuadraticRootPos (1 / 2)`: a CFL-stable
unit-modulus eigenpair satisfies `(dt / ε) • (C *ᵥ vH) = (lam - 1) • vE`, while the line-622
equation with `dt / (ε * μ)` fails and the repaired elimination equation holds. -/
theorem erratum_line622_spurious_mu_inv_witness :
    let d : Fin 3 → ℂ := ![0, 0, Complex.I]
    let C := curlSymbolMatrix d
    let lam : ℂ := fdtdQuadraticRootPos (1 / 2)
    let vH : Fin 3 → ℂ := ![1, 0, 0]
    let vE : Fin 3 → ℂ := (lam - 1)⁻¹ • (C *ᵥ vH)
    (1 : ℝ) * (Real.sqrt (2 * 1))⁻¹ * Real.sqrt ((![0, 0, 1] : Fin 3 → ℝ) 0 ^ 2 +
        (![0, 0, 1] : Fin 3 → ℝ) 1 ^ 2 + (![0, 0, 1] : Fin 3 → ℝ) 2 ^ 2) ≤ 2 ∧
      (∑ j : Fin 3, d j * vH j = 0) ∧ vH ≠ 0 ∧ C *ᵥ vH ≠ 0 ∧
      fdtdAmplificationMatrix 1 1 2 C C *ᵥ Sum.elim vE vH = lam • Sum.elim vE vH ∧
      ‖lam‖ = 1 ∧ ((1 / 1 : ℝ) : ℂ) • (C *ᵥ vH) = (lam - 1) • vE ∧
      ((1 / (1 * 2) : ℝ) : ℂ) • (C *ᵥ vH) ≠ (lam - 1) • vE ∧
      ((lam - 1) ^ 2) • vH = -(((1 ^ 2 / (1 * 2) : ℝ) : ℂ) * lam) • ((C * C) *ᵥ vH) := by
  intro d C lam vH vE
  have hroot : lam ^ 2 - (2 - ((1 / 2 : ℝ) : ℂ)) * lam + 1 = 0 :=
    fdtdQuadraticRootPos_isRoot (α := 1 / 2) (by norm_num) (by norm_num)
  have hlam_ne : lam - 1 ≠ 0 := fun h0 ↦ by
    have hlam1 : lam = 1 := sub_eq_zero.mp h0; rw [hlam1] at hroot; norm_num at hroot
  have hdiv : ∑ j : Fin 3, d j * vH j = 0 := by simp [d, vH, Fin.sum_univ_three]
  have hvH : vH ≠ 0 := fun hz ↦ by have h0 := congr_fun hz 0; simp [vH] at h0
  have hcurl : C *ᵥ vH ≠ 0 := fun hz ↦ by
    have h1 := congr_fun hz 1
    simp only [C, d, vH, curlSymbolMatrix_mulVec_apply_one, Pi.zero_apply] at h1; norm_num at h1
  have hdouble : (C * C) *ᵥ vH = vH := by
    rw [show C * C = curlSymbolMatrix d * curlSymbolMatrix d from rfl,
      curlSymbolMatrix_mul_mulVec_of_divFree hdiv,
      show -(∑ j : Fin 3, d j * d j) = 1 by simp [d, Fin.sum_univ_three], one_smul]
  have heig : fdtdAmplificationMatrix 1 1 2 C C *ᵥ Sum.elim vE vH = lam • Sum.elim vE vH := by
    rw [fdtdAmplificationMatrix_def, fromBlocks_mulVec]
    funext x; rcases x with i | i
    · simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec, smul_mulVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, vE]
      push_cast; field_simp [hlam_ne]; ring
    · have hCe : C *ᵥ vE = (lam - 1)⁻¹ • vH := by
        simp only [vE, mulVec_smul, mulVec_mulVec, hdouble]
      simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_smul, neg_mulVec,
        smul_mulVec, sub_mulVec, one_mulVec, Pi.add_apply, Pi.neg_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, hCe, hdouble]
      push_cast at hroot ⊢; field_simp [hlam_ne]; linear_combination -2 * (vH i) * hroot
  have hcfl : (1 : ℝ) * (Real.sqrt (2 * 1))⁻¹ * Real.sqrt ((![0, 0, 1] : Fin 3 → ℝ) 0 ^ 2 +
      (![0, 0, 1] : Fin 3 → ℝ) 1 ^ 2 + (![0, 0, 1] : Fin 3 → ℝ) 2 ^ 2) ≤ 2 := by
    have hinv : (Real.sqrt 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
    have hrad : (![0, 0, 1] : Fin 3 → ℝ) 0 ^ 2 + (![0, 0, 1] : Fin 3 → ℝ) 1 ^ 2 +
        (![0, 0, 1] : Fin 3 → ℝ) 2 ^ 2 = 1 := by norm_num
    rw [mul_one, hrad, Real.sqrt_one, mul_one, one_mul]; linarith
  obtain ⟨htrue, hfalse⟩ := fdtdAmplificationMatrix_eigen_line622_ne
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) heig hcurl
  exact ⟨hcfl, hdiv, hvH, hcurl, heig,
    fdtdQuadratic_roots_norm_eq_one (α := 1 / 2) (by norm_num) (by norm_num) hroot,
    htrue, hfalse, fdtdAmplificationMatrix_eigen_elim heig⟩

end SpuriousMuInvErratum

end Papers.arxiv_2212_00356
