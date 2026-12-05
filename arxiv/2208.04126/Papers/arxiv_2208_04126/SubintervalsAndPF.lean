module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Huo-Jun Ruan, "Box dimension of
   generalized affine fractal interpolation functions", arXiv:2208.04126,
   https://arxiv.org/abs/2208.04126, DOI: https://doi.org/10.4171/jfg/136. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2208_04126.Defs
public import PaperLib.LinearAlgebra.Matrix.PerronPrimitive

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Algebra.BigOperators.Fin

/-!
# $N$-Adic Subintervals, Vertical Scale Bounds, and Perron–Frobenius Helpers

Establishes the $N$-adic subinterval decomposition and diameter API (`subinterval`,
`unitSubinterval`, `dyadicSubinterval`), upper and lower vertical scale bounds
(`upperScaleBound`, `lowerScaleBound`) under `(A5)`, `(A6)`, and `(A6')`, and monotonicity,
strict monotonicity, and homogeneity wrappers on `Matrix.perronRoot`.

## Main declarations

- `Papers.arxiv_2208_04126.subinterval_nonempty`,
  `Papers.arxiv_2208_04126.isCompact_subinterval`, `Papers.arxiv_2208_04126.diam_subinterval`,
  `Papers.arxiv_2208_04126.unitSubinterval_nonempty`,
  `Papers.arxiv_2208_04126.diam_unitSubinterval`,
  `Papers.arxiv_2208_04126.dyadicSubinterval_nonempty`,
  `Papers.arxiv_2208_04126.diam_dyadicSubinterval`,
  `Papers.arxiv_2208_04126.unitSubinterval_subset_Icc`,
  `Papers.arxiv_2208_04126.dyadicSubinterval_subset_Icc`,
  `Papers.arxiv_2208_04126.unitSubinterval_eq_iUnion`,
  `Papers.arxiv_2208_04126.dyadicSubinterval_eq_iUnion`,
  `Papers.arxiv_2208_04126.lowerScaleBound_nonneg`,
  `Papers.arxiv_2208_04126.upperScaleBound_nonneg`,
  `Papers.arxiv_2208_04126.lowerScaleBound_le_upperScaleBound`,
  `Papers.arxiv_2208_04126.abs_le_upperScaleBound`,
  `Papers.arxiv_2208_04126.lowerScaleBound_le_abs`,
  `Papers.arxiv_2208_04126.upperScaleBound_pos`,
  `Papers.arxiv_2208_04126.lowerScaleBound_pos`,
  `Papers.arxiv_2208_04126.upperScaleBound_succ_le`,
  `Papers.arxiv_2208_04126.lowerScaleBound_le_succ`,
  `Papers.arxiv_2208_04126.upperScaleBound_sub_lowerScaleBound_le`.
- `Papers.arxiv_2208_04126.perronRoot_mono`,
  `Papers.arxiv_2208_04126.perronRoot_lt_of_isIrreducible_of_le_of_ne`,
  `Papers.arxiv_2208_04126.perronRoot_smul_nonneg`,
  `Papers.arxiv_2208_04126.perronFrobenius_irreducible`.

## Source correspondence

- `FIF-JR.tex` (Section 3, lines 380–480):
  Subintervals and scale bounds, and Lemma .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_04126

open Filter Set
open scoped Matrix Topology

section SubintervalAndScaleBounds

variable {N : ℕ} {S : ℝ → ℝ}

private lemma subinterval_endpoints_le (hN : 1 ≤ N) {a b : ℝ} (hab : a ≤ b) (k : ℕ)
    (j : Fin (N ^ k)) :
    a + (j : ℝ) / (N : ℝ) ^ k * (b - a) ≤ a + ((j : ℝ) + 1) / (N : ℝ) ^ k * (b - a) := by
  have hNk_pos : (0 : ℝ) < (N : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hN) k
  have hfrac : (j : ℝ) / (N : ℝ) ^ k ≤ ((j : ℝ) + 1) / (N : ℝ) ^ k :=
    div_le_div_of_nonneg_right (by linarith) hNk_pos.le
  linarith [mul_le_mul_of_nonneg_right hfrac (sub_nonneg.mpr hab)]

/-- Each $N$-adic subinterval $E_j^k$ of $[a, b]$ ($a \le b$, $N \ge 1$) is nonempty. -/
theorem subinterval_nonempty (hN : 1 ≤ N) {a b : ℝ} (hab : a ≤ b) (k : ℕ)
    (j : Fin (N ^ k)) : (subinterval N a b k j).Nonempty := by
  rw [subinterval_def]
  exact nonempty_Icc.mpr (subinterval_endpoints_le hN hab k j)

/-- Each $N$-adic subinterval $E_j^k$ is compact. -/
theorem isCompact_subinterval (N : ℕ) (a b : ℝ) (k : ℕ) (j : Fin (N ^ k)) :
    IsCompact (subinterval N a b k j) := by
  rw [subinterval_def]
  exact isCompact_Icc

/-- Diameter of $E_j^k$: $\mathrm{diam}(E_j^k) = (b - a) / N^k$ when $a \le b$ and $N \ge 1$. -/
theorem diam_subinterval (hN : 1 ≤ N) {a b : ℝ} (hab : a ≤ b) (k : ℕ) (j : Fin (N ^ k)) :
    Metric.diam (subinterval N a b k j) = (b - a) / (N : ℝ) ^ k := by
  rw [subinterval_def, Real.diam_Icc (subinterval_endpoints_le hN hab k j)]
  have hNk_ne : (N : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))
  field_simp [hNk_ne]
  ring

/-- Each $N$-adic subinterval $I_j^k$ of $[0, 1]$ ($N \ge 1$) is nonempty. -/
theorem unitSubinterval_nonempty (hN : 1 ≤ N) (k : ℕ) (j : Fin (N ^ k)) :
    (unitSubinterval N k j).Nonempty := by
  rw [unitSubinterval_def]
  exact subinterval_nonempty hN zero_le_one k j

/-- Diameter of $I_j^k$: $\mathrm{diam}(I_j^k) = N^{-k}$ when $N \ge 1$. -/
theorem diam_unitSubinterval (hN : 1 ≤ N) (k : ℕ) (j : Fin (N ^ k)) :
    Metric.diam (unitSubinterval N k j) = (N : ℝ) ^ (-(k : ℤ)) := by
  rw [unitSubinterval_def, diam_subinterval hN zero_le_one k j, sub_zero, one_div,
    ← zpow_natCast, ← zpow_neg]

private lemma dyadic_part_endpoints_le (i : Fin N) :
    (i : ℝ) / (N : ℝ) ≤ ((i : ℝ) + 1) / (N : ℝ) :=
  div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)

/-- Each subinterval $I_{i,j}^k$ ($N \ge 1$) is nonempty. -/
theorem dyadicSubinterval_nonempty (hN : 1 ≤ N) (k : ℕ) (i : Fin N) (j : Fin (N ^ k)) :
    (dyadicSubinterval N k i j).Nonempty := by
  rw [dyadicSubinterval_def]
  exact subinterval_nonempty hN (dyadic_part_endpoints_le i) k j

/-- Diameter of $I_{i,j}^k$: $\mathrm{diam}(I_{i,j}^k) = N^{-(k + 1)}$ when $N \ge 1$. -/
theorem diam_dyadicSubinterval (hN : 1 ≤ N) (k : ℕ) (i : Fin N) (j : Fin (N ^ k)) :
    Metric.diam (dyadicSubinterval N k i j) = (N : ℝ) ^ (-(k + 1 : ℤ)) := by
  rw [dyadicSubinterval_def, diam_subinterval hN (dyadic_part_endpoints_le i) k j]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff : ((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
    field_simp [hN_ne]
    ring
  rw [hdiff, div_div, mul_comm (N : ℝ) ((N : ℝ) ^ k), ← pow_succ, one_div]
  have hcast : ((k + 1 : ℤ)) = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, ← zpow_natCast, ← zpow_neg]

private lemma subinterval_subset_Icc (hN : 1 ≤ N) {a b : ℝ} (hab : a ≤ b) (k : ℕ)
    (j : Fin (N ^ k)) : subinterval N a b k j ⊆ Icc a b := by
  rw [subinterval_def]
  have hNk_pos : (0 : ℝ) < (N : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hN) k
  have hj_nonneg : 0 ≤ (j : ℝ) / (N : ℝ) ^ k := div_nonneg (Nat.cast_nonneg _) hNk_pos.le
  have hj_le_one : ((j : ℝ) + 1) / (N : ℝ) ^ k ≤ 1 := by
    rw [div_le_one hNk_pos]
    exact_mod_cast (j.isLt : j.val + 1 ≤ N ^ k)
  refine Icc_subset_Icc ?_ ?_
  · linarith [mul_nonneg hj_nonneg (sub_nonneg.mpr hab)]
  · linarith [mul_le_of_le_one_left (sub_nonneg.mpr hab) hj_le_one]

/-- Every $I_j^k$ ($N \ge 1$) is contained in $[0, 1]$. -/
theorem unitSubinterval_subset_Icc (hN : 1 ≤ N) (k : ℕ) (j : Fin (N ^ k)) :
    unitSubinterval N k j ⊆ Icc (0 : ℝ) 1 := by
  rw [unitSubinterval_def]
  exact subinterval_subset_Icc hN zero_le_one k j

/-- Every $I_{i,j}^k$ ($N \ge 1$) is contained in $[0, 1]$. -/
theorem dyadicSubinterval_subset_Icc (hN : 1 ≤ N) (k : ℕ) (i : Fin N) (j : Fin (N ^ k)) :
    dyadicSubinterval N k i j ⊆ Icc (0 : ℝ) 1 := by
  rw [dyadicSubinterval_def]
  refine (subinterval_subset_Icc hN (dyadic_part_endpoints_le i) k j).trans ?_
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) hN_pos.le) ?_
  rw [div_le_one hN_pos]
  exact_mod_cast (i.isLt : i.val + 1 ≤ N)

private lemma subinterval_idx_lt {k : ℕ} (ℓ : Fin (N ^ k)) (m : Fin N) :
    ℓ.val * N + m.val < N ^ (k + 1) := by
  calc ℓ.val * N + m.val < ℓ.val * N + N := Nat.add_lt_add_left m.isLt _
    _ = (ℓ.val + 1) * N := by ring
    _ ≤ N ^ k * N := Nat.mul_le_mul_right N ℓ.isLt
    _ = N ^ (k + 1) := (pow_succ N k).symm

private lemma subinterval_eq_iUnion (hN : 1 ≤ N) {a b : ℝ} (hab : a ≤ b) (k : ℕ)
    (ℓ : Fin (N ^ k)) :
    subinterval N a b k ℓ =
      ⋃ m : Fin N, subinterval N a b (k + 1) ⟨ℓ.val * N + m.val, subinterval_idx_lt ℓ m⟩ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hNk_pos : (0 : ℝ) < (N : ℝ) ^ k := pow_pos hN_pos k
  have hNk1_pos : (0 : ℝ) < (N : ℝ) ^ (k + 1) := pow_pos hN_pos (k + 1)
  refine Subset.antisymm ?_ ?_
  · intro x hx
    rw [subinterval_def, mem_Icc] at hx
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · refine mem_iUnion.mpr ⟨⟨0, hN⟩, ?_⟩
      rw [subinterval_def, mem_Icc]
      simp only [sub_self, mul_zero, add_zero] at hx ⊢
      exact hx
    · have hc : 0 < b - a := sub_pos.mpr hab_lt
      set y : ℝ := (x - a) / (b - a) * (N : ℝ) ^ (k + 1) - (ℓ : ℝ) * (N : ℝ)
      have hy0 : 0 ≤ y := by
        have h1 : (ℓ : ℝ) / (N : ℝ) ^ k ≤ (x - a) / (b - a) := by
          rw [le_div_iff₀ hc]; linarith [hx.1]
        have h2 := mul_le_mul_of_nonneg_right h1 hNk1_pos.le
        have h3 : (ℓ : ℝ) / (N : ℝ) ^ k * (N : ℝ) ^ (k + 1) = (ℓ : ℝ) * (N : ℝ) := by
          rw [pow_succ]; field_simp [hNk_pos.ne']
        linarith
      have hyN : y ≤ (N : ℝ) := by
        have h1 : (x - a) / (b - a) ≤ ((ℓ : ℝ) + 1) / (N : ℝ) ^ k := by
          rw [div_le_iff₀ hc]; linarith [hx.2]
        have h2 := mul_le_mul_of_nonneg_right h1 hNk1_pos.le
        have h3 : ((ℓ : ℝ) + 1) / (N : ℝ) ^ k * (N : ℝ) ^ (k + 1) =
            ((ℓ : ℝ) + 1) * (N : ℝ) := by
          rw [pow_succ]; field_simp [hNk_pos.ne']
        linarith
      have hmem : ∀ m : Fin N, (m : ℝ) ≤ y → y ≤ (m : ℝ) + 1 →
          x ∈ subinterval N a b (k + 1) ⟨ℓ.val * N + m.val, subinterval_idx_lt ℓ m⟩ := by
        intro m hm1 hm2
        rw [subinterval_def, mem_Icc]
        have hx_eq : x = a + ((ℓ : ℝ) * (N : ℝ) + y) / (N : ℝ) ^ (k + 1) * (b - a) := by
          have h1 : ((ℓ : ℝ) * (N : ℝ) + y) / (N : ℝ) ^ (k + 1) = (x - a) / (b - a) := by
            dsimp [y]; field_simp [hNk1_pos.ne']; ring
          rw [h1, div_mul_cancel₀ _ hc.ne']
          ring
        constructor
        · rw [hx_eq]
          simp only [Nat.cast_add, Nat.cast_mul]
          nlinarith [div_nonneg (sub_nonneg.mpr hm1) hNk1_pos.le,
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by linarith : (ℓ : ℝ) * N + m ≤ (ℓ : ℝ) * N + y)
                hNk1_pos.le) hc.le]
        · rw [hx_eq]
          simp only [Nat.cast_add, Nat.cast_mul]
          nlinarith [mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by linarith : (ℓ : ℝ) * N + y ≤ (ℓ : ℝ) * N + m + 1)
              hNk1_pos.le) hc.le]
      rcases eq_or_lt_of_le hyN with hy_eq | hy_lt
      · refine mem_iUnion.mpr ⟨⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩, hmem _ ?_ ?_⟩
        · have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            rw [Nat.cast_sub hN, Nat.cast_one]
          simp only [hN1]; linarith
        · have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            rw [Nat.cast_sub hN, Nat.cast_one]
          simp only [hN1]; linarith
      · have hm_lt : Nat.floor y < N := (Nat.floor_lt hy0).mpr hy_lt
        refine mem_iUnion.mpr ⟨⟨Nat.floor y, hm_lt⟩, hmem _ ?_ ?_⟩
        · exact Nat.floor_le hy0
        · exact (Nat.lt_floor_add_one y).le
  · refine iUnion_subset fun m x hx ↦ ?_
    rw [subinterval_def, mem_Icc] at hx ⊢
    have hm1 : (ℓ : ℝ) / (N : ℝ) ^ k ≤ ((ℓ.val * N + m.val : ℕ) : ℝ) / (N : ℝ) ^ (k + 1) := by
      rw [pow_succ, Nat.cast_add, Nat.cast_mul]
      have : (ℓ : ℝ) / (N : ℝ) ^ k = ((ℓ : ℝ) * (N : ℝ)) / ((N : ℝ) ^ k * (N : ℝ)) := by
        field_simp [hN_ne, hNk_pos.ne']
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) m.val])
        (mul_nonneg hNk_pos.le hN_pos.le)
    have hm2 : (((ℓ.val * N + m.val : ℕ) : ℝ) + 1) / (N : ℝ) ^ (k + 1) ≤
        ((ℓ : ℝ) + 1) / (N : ℝ) ^ k := by
      rw [pow_succ, Nat.cast_add, Nat.cast_mul]
      have hm_le : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast m.isLt
      have hnum : (ℓ : ℝ) * (N : ℝ) + (m : ℝ) + 1 ≤ ((ℓ : ℝ) + 1) * (N : ℝ) := by linarith
      have : ((ℓ : ℝ) + 1) / (N : ℝ) ^ k =
          (((ℓ : ℝ) + 1) * (N : ℝ)) / ((N : ℝ) ^ k * (N : ℝ)) := by
        field_simp [hN_ne, hNk_pos.ne']
      rw [this]
      exact div_le_div_of_nonneg_right hnum (mul_nonneg hNk_pos.le hN_pos.le)
    have hc : 0 ≤ b - a := sub_nonneg.mpr hab
    constructor
    · exact le_trans (by linarith [mul_le_mul_of_nonneg_right hm1 hc]) hx.1
    · exact le_trans hx.2 (by linarith [mul_le_mul_of_nonneg_right hm2 hc])

/-- Subdivision of $I_\ell^k$ into $N$ subintervals at level $k + 1$. -/
theorem unitSubinterval_eq_iUnion (hN : 1 ≤ N) (k : ℕ) (ℓ : Fin (N ^ k)) :
    unitSubinterval N k ℓ =
      ⋃ m : Fin N, unitSubinterval N (k + 1)
        ⟨ℓ.val * N + m.val,
          (Nat.add_lt_add_left m.isLt (ℓ.val * N)).trans_le
            (((Nat.add_one_mul ℓ.val N).symm.trans_le
              (Nat.mul_le_mul_right N ℓ.isLt)).trans_eq (pow_succ N k).symm)⟩ := by
  simp only [unitSubinterval_def]
  exact subinterval_eq_iUnion hN zero_le_one k ℓ

/-- Subdivision of $I_{i,\ell}^k$ into $N$ subintervals at level $k + 1$. -/
theorem dyadicSubinterval_eq_iUnion (hN : 1 ≤ N) (k : ℕ) (i : Fin N) (ℓ : Fin (N ^ k)) :
    dyadicSubinterval N k i ℓ =
      ⋃ m : Fin N, dyadicSubinterval N (k + 1) i
        ⟨ℓ.val * N + m.val,
          (Nat.add_lt_add_left m.isLt (ℓ.val * N)).trans_le
            (((Nat.add_one_mul ℓ.val N).symm.trans_le
              (Nat.mul_le_mul_right N ℓ.isLt)).trans_eq (pow_succ N k).symm)⟩ := by
  simp only [dyadicSubinterval_def]
  exact subinterval_eq_iUnion hN (dyadic_part_endpoints_le i) k ℓ

/-- Nonnegativity of $\underline{s}_{i,j}^k$. -/
theorem lowerScaleBound_nonneg (S : ℝ → ℝ) (N k : ℕ) (i : Fin N) (j : Fin (N ^ k)) :
    0 ≤ lowerScaleBound S N k i j := by
  rw [lowerScaleBound_def]
  refine Real.sInf_nonneg ?_
  rintro y ⟨x, _, rfl⟩
  exact abs_nonneg _

/-- Nonnegativity of $\overline{s}_{i,j}^k$. -/
theorem upperScaleBound_nonneg (S : ℝ → ℝ) (N k : ℕ) (i : Fin N) (j : Fin (N ^ k)) :
    0 ≤ upperScaleBound S N k i j := by
  rw [upperScaleBound_def]
  refine Real.sSup_nonneg ?_
  rintro y ⟨x, _, rfl⟩
  exact abs_nonneg _

theorem isCompact_abs_image_dyadic (hN : 1 ≤ N) (hS : ContinuousOn S (Icc 0 1))
    (k : ℕ) (i : Fin N) (j : Fin (N ^ k)) :
    IsCompact ((fun x : ℝ ↦ |S x|) '' dyadicSubinterval N k i j) := by
  have hcomp : IsCompact (dyadicSubinterval N k i j) := by
    rw [dyadicSubinterval_def]; exact isCompact_subinterval N _ _ k j
  have hcont : ContinuousOn (fun x : ℝ ↦ |S x|) (dyadicSubinterval N k i j) :=
    (hS.mono (dyadicSubinterval_subset_Icc hN k i j)).abs
  exact hcomp.image_of_continuousOn hcont

theorem abs_image_dyadic_nonempty (hN : 1 ≤ N) (k : ℕ) (i : Fin N) (j : Fin (N ^ k)) :
    ((fun x : ℝ ↦ |S x|) '' dyadicSubinterval N k i j).Nonempty :=
  (dyadicSubinterval_nonempty hN k i j).image _

/-- Upper bound property: $\lvert S(x) \rvert \le \overline{s}_{i,j}^k$ for all
$x \in I_{i,j}^k$ when $S$ is continuous on $[0, 1]$. -/
theorem abs_le_upperScaleBound (hN : 1 ≤ N) (hS : ContinuousOn S (Icc 0 1)) (k : ℕ) (i : Fin N)
    (j : Fin (N ^ k)) {x : ℝ} (hx : x ∈ dyadicSubinterval N k i j) :
    |S x| ≤ upperScaleBound S N k i j := by
  rw [upperScaleBound_def]
  exact le_csSup (isCompact_abs_image_dyadic hN hS k i j).bddAbove ⟨x, hx, rfl⟩

/-- Lower bound property: $\underline{s}_{i,j}^k \le \lvert S(x) \rvert$ for all
$x \in I_{i,j}^k$. -/
theorem lowerScaleBound_le_abs (S : ℝ → ℝ) (N k : ℕ) (i : Fin N) (j : Fin (N ^ k)) {x : ℝ}
    (hx : x ∈ dyadicSubinterval N k i j) : lowerScaleBound S N k i j ≤ |S x| := by
  rw [lowerScaleBound_def]
  refine csInf_le ⟨0, ?_⟩ ⟨x, hx, rfl⟩
  rintro y ⟨t, _, rfl⟩
  exact abs_nonneg _

/-- Ordering $\underline{s}_{i,j}^k \le \overline{s}_{i,j}^k$ when $S$ is continuous on $[0, 1]$.
-/
theorem lowerScaleBound_le_upperScaleBound (hN : 1 ≤ N) (hS : ContinuousOn S (Icc 0 1)) (k : ℕ)
    (i : Fin N) (j : Fin (N ^ k)) :
    lowerScaleBound S N k i j ≤ upperScaleBound S N k i j := by
  obtain ⟨x, hx⟩ := dyadicSubinterval_nonempty hN k i j
  exact (lowerScaleBound_le_abs S N k i j hx).trans (abs_le_upperScaleBound hN hS k i j hx)

/-- Strict positivity $\overline{s}_{i,j}^k > 0$ under condition `(A6')`. -/
theorem upperScaleBound_pos (hN : 1 ≤ N) (hS : ContinuousOn S (Icc 0 1))
    (hS_nz : NotIdenticallyZeroOnSubintervals S 0 1) (k : ℕ) (i : Fin N) (j : Fin (N ^ k)) :
    0 < upperScaleBound S N k i j := by
  have hdiam : 0 < Metric.diam (dyadicSubinterval N k i j) := by
    rw [diam_dyadicSubinterval hN k i j]
    exact zpow_pos (Nat.cast_pos.mpr hN) _
  set a' : ℝ := (i : ℝ) / (N : ℝ) +
      (j : ℝ) / (N : ℝ) ^ k * (((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ))
  set b' : ℝ := (i : ℝ) / (N : ℝ) +
      ((j : ℝ) + 1) / (N : ℝ) ^ k * (((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ))
  have hI : dyadicSubinterval N k i j = Icc a' b' := rfl
  have hab : a' ≤ b' := subinterval_endpoints_le hN (dyadic_part_endpoints_le i) k j
  have hlt : a' < b' := by
    refine lt_of_le_of_ne hab fun heq ↦ ?_
    rw [hI, heq, Real.diam_Icc le_rfl, sub_self] at hdiam
    exact lt_irrefl 0 hdiam
  have hsub := dyadicSubinterval_subset_Icc hN k i j
  have ha0 : 0 ≤ a' := (hsub (by rw [hI]; exact left_mem_Icc.mpr hab)).1
  have hb1 : b' ≤ 1 := (hsub (by rw [hI]; exact right_mem_Icc.mpr hab)).2
  obtain ⟨t, ht, hSt⟩ := hS_nz a' b' ha0 hlt hb1
  have ht_mem : t ∈ dyadicSubinterval N k i j := by rw [hI]; exact ht
  exact lt_of_lt_of_le (abs_pos.mpr hSt) (abs_le_upperScaleBound hN hS k i j ht_mem)

/-- Strict positivity $\underline{s}_{i,j}^k > 0$ under condition `(A6)`. -/
theorem lowerScaleBound_pos (hN : 1 ≤ N) (hS : ContinuousOn S (Icc 0 1))
    (hS_pos : IsPositiveOnIcc S 0 1) (k : ℕ) (i : Fin N) (j : Fin (N ^ k)) :
    0 < lowerScaleBound S N k i j := by
  rw [lowerScaleBound_def]
  obtain ⟨t, ht, hSt⟩ := (isCompact_abs_image_dyadic hN hS k i j).sInf_mem
    (abs_image_dyadic_nonempty hN k i j)
  rw [← hSt]
  exact abs_pos.mpr (hS_pos t (dyadicSubinterval_subset_Icc hN k i j ht)).ne'

private lemma dyadicSubinterval_succ_subset (hN : 1 ≤ N) (k : ℕ) (i : Fin N)
    (ℓ : Fin (N ^ k)) (j : Fin (N ^ (k + 1))) (hj : j.val / N = ℓ.val) :
    dyadicSubinterval N (k + 1) i j ⊆ dyadicSubinterval N k i ℓ := by
  rw [dyadicSubinterval_eq_iUnion hN k i ℓ]
  have hm_lt : j.val % N < N := Nat.mod_lt j.val hN
  have hj_eq : j = ⟨ℓ.val * N + j.val % N, subinterval_idx_lt ℓ ⟨j.val % N, hm_lt⟩⟩ := by
    ext
    dsimp
    have hdiv := Nat.div_add_mod j.val N
    rw [hj] at hdiv
    nlinarith
  rw [hj_eq]
  exact subset_iUnion (fun m : Fin N ↦ dyadicSubinterval N (k + 1) i ⟨ℓ.val * N + m.val, _⟩)
    ⟨j.val % N, hm_lt⟩

/-- Subdivision monotonicity of upper bounds:
$\overline{s}_{i,j}^{k+1} \le \overline{s}_{i,\ell}^k$ whenever $\lfloor j / N \rfloor = \ell$. -/
theorem upperScaleBound_succ_le (hN : 1 ≤ N) (hS : ContinuousOn S (Icc 0 1)) (k : ℕ) (i : Fin N)
    (ℓ : Fin (N ^ k)) (j : Fin (N ^ (k + 1))) (hj : j.val / N = ℓ.val) :
    upperScaleBound S N (k + 1) i j ≤ upperScaleBound S N k i ℓ := by
  rw [upperScaleBound_def, upperScaleBound_def]
  exact csSup_le_csSup (isCompact_abs_image_dyadic hN hS k i ℓ).bddAbove
    (abs_image_dyadic_nonempty hN (k + 1) i j)
    (image_mono (dyadicSubinterval_succ_subset hN k i ℓ j hj))

/-- Subdivision monotonicity of lower bounds:
$\underline{s}_{i,\ell}^k \le \underline{s}_{i,j}^{k+1}$ whenever $\lfloor j / N \rfloor = \ell$.
-/
theorem lowerScaleBound_le_succ (hN : 1 ≤ N) (k : ℕ) (i : Fin N) (ℓ : Fin (N ^ k))
    (j : Fin (N ^ (k + 1))) (hj : j.val / N = ℓ.val) :
    lowerScaleBound S N k i ℓ ≤ lowerScaleBound S N (k + 1) i j := by
  rw [lowerScaleBound_def, lowerScaleBound_def]
  refine csInf_le_csInf ⟨0, ?_⟩ (abs_image_dyadic_nonempty hN (k + 1) i j)
    (image_mono (dyadicSubinterval_succ_subset hN k i ℓ j hj))
  rintro y ⟨t, _, rfl⟩
  exact abs_nonneg _

/-- Continuity on $[a, b]$ implied by `IsLipschitzOnIcc S a b lam`. -/
theorem IsLipschitzOnIcc.continuousOn {a b lam : ℝ} (hS : IsLipschitzOnIcc S a b lam) :
    ContinuousOn S (Icc a b) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε / lam, div_pos hε hS.1, fun y hy hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  calc |S y - S x| ≤ lam * |y - x| := hS.2 y hy x hx
    _ < lam * (ε / lam) := mul_lt_mul_of_pos_left hxy hS.1
    _ = ε := mul_div_cancel₀ ε hS.1.ne'

/-- Condition `(A6)` implies condition `(A6')`. -/
theorem IsPositiveOnIcc.notIdenticallyZeroOnSubintervals {a b : ℝ}
    (hS : IsPositiveOnIcc S a b) : NotIdenticallyZeroOnSubintervals S a b :=
  fun u _ hau huv hvb ↦ ⟨u, ⟨le_rfl, huv.le⟩, (hS u ⟨hau, huv.le.trans hvb⟩).ne'⟩

/-- Lipschitz oscillation gap between $\overline{s}_{i,j}^k$ and $\underline{s}_{i,j}^k$:
$\overline{s}_{i,j}^k - \underline{s}_{i,j}^k \le \lambda_S N^{-(k+1)}$. -/
theorem upperScaleBound_sub_lowerScaleBound_le (hN : 1 ≤ N) {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam) (k : ℕ) (i : Fin N) (j : Fin (N ^ k)) :
    upperScaleBound S N k i j - lowerScaleBound S N k i j ≤ lam * (N : ℝ) ^ (-(k + 1 : ℤ)) := by
  have hcont := hS.continuousOn
  have hcomp := isCompact_abs_image_dyadic hN hcont k i j
  have hne := abs_image_dyadic_nonempty hN k i j (S := S)
  obtain ⟨x', hx', hSx'⟩ := hcomp.sSup_mem hne
  obtain ⟨x'', hx'', hSx''⟩ := hcomp.sInf_mem hne
  have hsub := dyadicSubinterval_subset_Icc hN k i j
  have hbdd : Bornology.IsBounded (dyadicSubinterval N k i j) := by
    rw [dyadicSubinterval_def]
    exact (isCompact_subinterval N _ _ k j).isBounded
  calc upperScaleBound S N k i j - lowerScaleBound S N k i j
      = |S x'| - |S x''| := by rw [upperScaleBound_def, lowerScaleBound_def, ← hSx', ← hSx'']
    _ ≤ |S x' - S x''| := abs_sub_abs_le_abs_sub _ _
    _ ≤ lam * |x' - x''| := hS.2 x' (hsub hx') x'' (hsub hx'')
    _ ≤ lam * Metric.diam (dyadicSubinterval N k i j) := by
        refine mul_le_mul_of_nonneg_left ?_ hS.1.le
        rw [← Real.dist_eq]
        exact Metric.dist_le_diam_of_mem hbdd hx' hx''
    _ = lam * (N : ℝ) ^ (-(k + 1 : ℤ)) := by rw [diam_dyadicSubinterval hN k i j]

end SubintervalAndScaleBounds

section PerronFrobeniusWrappers

private lemma map_ofReal_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (k : ℕ) : (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply]

private lemma pow_le_pow_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : Matrix ι ι ℝ}
    (hX : ∀ i j, 0 ≤ X i j) (hXY : ∀ i j, X i j ≤ Y i j) (k : ℕ) :
    ∀ i j, (X ^ k) i j ≤ (Y ^ k) i j := by
  induction k with
  | zero => intro i j; simp
  | succ k ih =>
    intro i j
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    exact mul_le_mul (ih i m) (hXY m j) (hX m j)
      (Matrix.pow_apply_nonneg (fun a b ↦ (hX a b).trans (hXY a b)) k i m)

/-- Monotonicity of `Matrix.perronRoot` for entrywise nonnegative matrices `0 ≤ X ≤ Y`. -/
theorem perronRoot_mono {ι : Type*} [Fintype ι] {X Y : Matrix ι ι ℝ} (hX : ∀ i j, 0 ≤ X i j)
    (hXY : ∀ i j, X i j ≤ Y i j) : Matrix.perronRoot X ≤ Matrix.perronRoot Y := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [Matrix.perronRoot_eq_gelfandRadius, Matrix.perronRoot_eq_gelfandRadius]
  refine gelfandRadius_le_of_norm_pow_le 1 fun k ↦ ?_
  rw [one_mul, map_ofReal_pow, map_ofReal_pow, Matrix.linfty_opNorm_def,
    Matrix.linfty_opNorm_def, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ ↦ ?_
  refine le_trans ?_ (Finset.le_sup (f := fun x : ι ↦
    ∑ j : ι, ‖((Y ^ k).map Complex.ofReal) x j‖₊) (Finset.mem_univ i))
  rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_sum]
  have hnnX (l : ι) : 0 ≤ (X ^ k) i l := Matrix.pow_apply_nonneg hX k i l
  have hnnY (l : ι) : 0 ≤ (Y ^ k) i l :=
    Matrix.pow_apply_nonneg (fun a b ↦ (hX a b).trans (hXY a b)) k i l
  calc ∑ j : ι, (‖((X ^ k).map Complex.ofReal) i j‖₊ : ℝ)
      = ∑ j : ι, (X ^ k) i j := Finset.sum_congr rfl fun j _ ↦ by
          rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (hnnX j)]
    _ ≤ ∑ j : ι, (Y ^ k) i j := Finset.sum_le_sum fun j _ ↦ pow_le_pow_of_nonneg hX hXY k i j
    _ = ∑ j : ι, (‖((Y ^ k).map Complex.ofReal) i j‖₊ : ℝ) := Finset.sum_congr rfl fun j _ ↦ by
          rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (hnnY j)]

private lemma isIrreducible_of_le {ι : Type*} [Finite ι] {X Y : Matrix ι ι ℝ}
    (hX : X.IsIrreducible) (hXY : ∀ i j, X i j ≤ Y i j) : Y.IsIrreducible := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hY_nn : ∀ i j, 0 ≤ Y i j := fun i j ↦ (hX.nonneg i j).trans (hXY i j)
  rw [Matrix.isIrreducible_iff_exists_pow_pos hY_nn]
  intro i j
  obtain ⟨k, hk, hpos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hX.nonneg).mp hX i j
  exact ⟨k, hk, lt_of_lt_of_le hpos (pow_le_pow_of_nonneg hX.nonneg hXY k i j)⟩

/-- Strict monotonicity of `Matrix.perronRoot` when `X` is irreducible and `X ≤ Y` with `X ≠ Y`.
-/
theorem perronRoot_lt_of_isIrreducible_of_le_of_ne {ι : Type*} [Fintype ι] [Nonempty ι]
    {X Y : Matrix ι ι ℝ} (hX : X.IsIrreducible) (hXY : ∀ i j, X i j ≤ Y i j)
    (hne : X ≠ Y) : Matrix.perronRoot X < Matrix.perronRoot Y := by
  have hY : Y.IsIrreducible := isIrreducible_of_le hX hXY
  obtain ⟨r₁, hr₁, u, hu, hXu⟩ := hX.exists_mulVec_eq_smul
  obtain ⟨r₂, _, v, hr₂, _, hv, _, hvY, _⟩ := Matrix.exists_left_right_perron_eigenvectors hY
  have hr₁_eq : Matrix.perronRoot X = r₁ :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hX hr₁.le hu hXu
  have hr₂_eq : Matrix.perronRoot Y = r₂ := by
    have hYT_mul : Yᵀ *ᵥ v = r₂ • v := by rw [Matrix.mulVec_transpose]; exact hvY
    rw [← Matrix.perronRoot_transpose]
    exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hY.transpose hr₂.le hv hYT_mul
  have hex : ∃ i₀ j₀ : ι, X i₀ j₀ < Y i₀ j₀ := by
    by_contra hno
    push Not at hno
    exact hne (Matrix.ext fun i j ↦ le_antisymm (hXY i j) (hno i j))
  obtain ⟨i₀, j₀, hij⟩ := hex
  have hmul_le : ∀ i, (X *ᵥ u) i ≤ (Y *ᵥ u) i := fun i ↦
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hXY i j) (hu j).le
  have hmul_lt : (X *ᵥ u) i₀ < (Y *ᵥ u) i₀ :=
    Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_right (hXY i₀ j) (hu j).le)
      ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_right hij (hu j₀)⟩
  have hvu_pos : 0 < v ⬝ᵥ u :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hv i) (hu i)) Finset.univ_nonempty
  have hdot_lt : r₁ * (v ⬝ᵥ u) < r₂ * (v ⬝ᵥ u) := by
    calc r₁ * (v ⬝ᵥ u) = v ⬝ᵥ (r₁ • u) := by rw [dotProduct_smul, smul_eq_mul]
      _ = v ⬝ᵥ (X *ᵥ u) := by rw [hXu]
      _ < v ⬝ᵥ (Y *ᵥ u) := Finset.sum_lt_sum
          (fun i _ ↦ mul_le_mul_of_nonneg_left (hmul_le i) (hv i).le)
          ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hmul_lt (hv i₀)⟩
      _ = (v ᵥ* Y) ⬝ᵥ u := Matrix.dotProduct_mulVec v Y u
      _ = r₂ * (v ⬝ᵥ u) := by rw [hvY, smul_dotProduct, smul_eq_mul]
  rw [hr₁_eq, hr₂_eq]
  exact lt_of_mul_lt_mul_right hdot_lt hvu_pos.le

/-- Positive homogeneity of `Matrix.perronRoot` for nonnegative scalars. -/
theorem perronRoot_smul_nonneg {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c)
    (X : Matrix ι ι ℝ) : Matrix.perronRoot (c • X) = c * Matrix.perronRoot X := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  rw [Matrix.perronRoot_eq_gelfandRadius, Matrix.perronRoot_eq_gelfandRadius]
  have hmap : (c • X).map Complex.ofReal = (c : ℂ) • X.map Complex.ofReal := by
    ext i j; simp
  rw [hmap, gelfandRadius_smul, Complex.norm_real, Real.norm_of_nonneg hc]

/-- Lemma  (Perron–Frobenius Theorem for irreducible matrices). -/
theorem perronFrobenius_irreducible {ι : Type*} [Fintype ι] [Nonempty ι]
    {X : Matrix ι ι ℝ} (hX : X.IsIrreducible) :
    0 < Matrix.perronRoot X ∧
      (∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ X *ᵥ v = Matrix.perronRoot X • v) ∧
      (∀ Y : Matrix ι ι ℝ, (∀ i j, X i j ≤ Y i j) → X ≠ Y →
        Matrix.perronRoot X < Matrix.perronRoot Y) := by
  refine ⟨Matrix.perronRoot_pos_of_isIrreducible hX, ?_,
    fun Y hXY hne ↦ perronRoot_lt_of_isIrreducible_of_le_of_ne hX hXY hne⟩
  obtain ⟨r, hr, v, hv, hXv⟩ := hX.exists_mulVec_eq_smul
  rw [Matrix.perronRoot_eq_of_isIrreducible_mulVec hX hr.le hv hXv]
  exact ⟨v, hv, hXv⟩

end PerronFrobeniusWrappers

end Papers.arxiv_2208_04126
