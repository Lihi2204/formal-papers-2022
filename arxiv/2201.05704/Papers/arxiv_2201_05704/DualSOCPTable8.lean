module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Patrick White, "Erd\H{o}s' minimum
   overlap problem", arXiv:2201.05704 (v1), https://arxiv.org/abs/2201.05704. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2201_05704.DualSOCP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix II.1 Dual SOCP Formulation and Weak Duality

Formalizes Appendix II.1 (`minimum_overlap_7.tex`, lines 934–1160, Tables 7–8 ,
) of `arXiv:2201.05704v1` under standard Lean axioms:

1. **Equality-eliminated Dual SOCP (`DualSOCPPoint`, `dualSOCPSubtotal`, `dualSOCPYe*`,
   `dualSOCPObj`, `IsDualSOCPFeasible`, `dualSOCPOpt`)**: Table 7 dual variables, all 12 Table 8
   `[0, E]` expressions (`dualSOCPSubtotal`), repaired eliminated multipliers (`dualSOCPYe*`), all
   10 objective terms, and definitional `_def` expansion lemmas.
2. **Weak duality (`dualSOCPObj_le_overlapSupNorm`, `dualSOCPOpt_le_overlapSupNorm`)**:
   weak-duality chain via `elim_socp_weak_duality` bridging to `fullConvexOpt` and `overlapSupNorm`.

## Main declarations

* `Papers.arxiv_2201_05704.DualSOCPPoint`, `Papers.arxiv_2201_05704.dualSOCPSubtotal`,
  `Papers.arxiv_2201_05704.dualSOCPYeObnd`, `Papers.arxiv_2201_05704.dualSOCPYeWbnd2`,
  `Papers.arxiv_2201_05704.dualSOCPYeVbnd2`, `Papers.arxiv_2201_05704.dualSOCPYeCkbnd2`,
  `Papers.arxiv_2201_05704.dualSOCPYeDkbnd2`, `Papers.arxiv_2201_05704.dualSOCPYeEp2`,
  `Papers.arxiv_2201_05704.dualSOCPYeDel2`, `Papers.arxiv_2201_05704.dualSOCPObj`:
  Table 7 dual variables and Table 8 dual expressions/objective.
* `Papers.arxiv_2201_05704.IsDualSOCPFeasible`, `Papers.arxiv_2201_05704.dualSOCPOpt`:
  repaired dual feasibility predicate and optimal value.
* `Papers.arxiv_2201_05704.dualSOCPObj_le_fullConvexOpt`,
  `Papers.arxiv_2201_05704.dualSOCPOpt_le_fullConvexOpt`,
  `Papers.arxiv_2201_05704.dualSOCPObj_le_overlapSupNorm`,
  `Papers.arxiv_2201_05704.dualSOCPOpt_le_overlapSupNorm`: weak-duality chain to `‖M‖_∞`.

## Source correspondence

* Appendix II.1 (`minimum_overlap_7.tex`, lines 934–1160, Tables 7–8 ,
  ): equality-eliminated dual SOCP formulation and weak duality.

## Formalization Notes

* Appendix II.1 (`minimum_overlap_7.tex`, Table 8 lines 1084–1123, `arXiv:2201.05704v1`): Table 8
  has typographical errors in `cy_vbnd_1` (printed as `cy_wbnd_1`), `cy_sum` (printed as
  `∑_{i=1}^2 cy_sum[i, j] = c_sum[i, j] y_sum[i]`), and `cy_cd` (summation index `m = 1` and
  `y_ckbnd_1` for `y_dkbnd_1`), and flips the signs of five eliminated multipliers (`ye_obnd`,
  `ye_ckbnd_2`, `ye_dkbnd_2`, `ye_ep_2`, `ye_del_2`) because `c_obnd[0] = -1` and
  `c_{ckbnd,dkbnd,ep,del}[2, j]` has `-1` on its diagonal.
-/

public section

namespace Papers.arxiv_2201_05704

/-! ### Table 7 Dual SOCP Variables and Table 8 Expression Vectors -/

/-- Dual SOCP variable assignment (`Table 7 `, `minimum_overlap_7.tex:1008-1058`)
using 1-based indexing (`1 ≤ m ≤ 2R`, `1 ≤ k ≤ 2T`, `1 ≤ j ≤ N`, `1 ≤ k ≤ T`, `1 ≤ m ≤ R`) on
`ℕ → ...` arrays and `Fin 2` / `Fin 3` for fixed-size vectors. -/
@[ext]
structure DualSOCPPoint (N T R : ℕ) where
  /-- Cosine cone vector variables `z_coscone[m, i]` (`1 ≤ m ≤ 2R`, `i : Fin 3`). -/
  zCoscone : ℕ → Fin 3 → ℝ
  /-- Cosine cone scalar variables `y_coscone[m]` (`1 ≤ m ≤ 2R`). -/
  yCoscone : ℕ → ℝ
  /-- Parseval cone vector variable `z_par[k]` (`1 ≤ k ≤ 2T`). -/
  zPar : ℕ → ℝ
  /-- Parseval cone scalar variable `y_par`. -/
  yPar : ℝ
  /-- Upper bound dual multipliers `y_wbnd_1[j]` (`1 ≤ j ≤ N`). -/
  yWbnd1 : ℕ → ℝ
  /-- Upper bound dual multipliers `y_vbnd_1[j]` (`1 ≤ j ≤ N`). -/
  yVbnd1 : ℕ → ℝ
  /-- Unit-mass split dual multipliers `y_sum[i]` (`i : Fin 2`). -/
  ySum : Fin 2 → ℝ
  /-- Mean lower-bound dual multiplier `y_mean`. -/
  yMean : ℝ
  /-- Second-moment upper-bound dual multiplier `y_mome`. -/
  yMome : ℝ
  /-- Sine Fourier lower-bound dual multipliers `y_sin-lower[m]` (`1 ≤ m ≤ 2R`). -/
  ySinLower : ℕ → ℝ
  /-- Sine Fourier upper-bound dual multipliers `y_sin-upper[m]` (`1 ≤ m ≤ 2R`). -/
  ySinUpper : ℕ → ℝ
  /-- Lower `c_k` bound dual multipliers `y_ckbnd_1[k]` (`1 ≤ k ≤ T`). -/
  yCkbnd1 : ℕ → ℝ
  /-- Lower `d_k` bound dual multipliers `y_dkbnd_1[k]` (`1 ≤ k ≤ T`). -/
  yDkbnd1 : ℕ → ℝ
  /-- First cosine coefficient box dual multipliers `y_c1bnd[i]` (`i : Fin 2`). -/
  yC1bnd : Fin 2 → ℝ
  /-- First sine coefficient box dual multipliers `y_d1bnd[i]` (`i : Fin 2`). -/
  yD1bnd : Fin 2 → ℝ
  /-- Lower cosine tail bound dual multipliers `y_ep_1[m]` (`1 ≤ m ≤ R`). -/
  yEp1 : ℕ → ℝ
  /-- Lower sine tail bound dual multipliers `y_del_1[m]` (`1 ≤ m ≤ R`). -/
  yDel1 : ℕ → ℝ
  /-- Second cosine mode upper bound dual multiplier `y_cosup`. -/
  yCosup : ℝ

/-- Table 8 `[0, E]` vector `ATz_coscone[j]`. -/
noncomputable def dualSOCPATzCoscone (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) : ℝ :=
  ∑ m : Fin (2 * R), ∑ i : Fin 3,
    paperA N T R (paperRemIdx N T R (.coscone m))
      (Fin.cast (paperBlockDim_paperRemIdx N T R (.coscone m)).symm i) j *
      P.zCoscone (m.1 + 1) i

/-- Definitional expansion of `dualSOCPATzCoscone`. -/
theorem dualSOCPATzCoscone_def (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) :
    dualSOCPATzCoscone N T R P j =
      ∑ m : Fin (2 * R), ∑ i : Fin 3,
        paperA N T R (paperRemIdx N T R (.coscone m))
          (Fin.cast (paperBlockDim_paperRemIdx N T R (.coscone m)).symm i) j *
          P.zCoscone (m.1 + 1) i := by rfl

/-- Table 8 `[0, E]` vector `cy_coscone[j]`. -/
noncomputable def dualSOCPCyCoscone (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) : ℝ :=
  ∑ m : Fin (2 * R), paperC N T R (paperRemIdx N T R (.coscone m)) j * P.yCoscone (m.1 + 1)

/-- Definitional expansion of `dualSOCPCyCoscone`. -/
theorem dualSOCPCyCoscone_def (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) :
    dualSOCPCyCoscone N T R P j =
      ∑ m : Fin (2 * R),
        paperC N T R (paperRemIdx N T R (.coscone m)) j * P.yCoscone (m.1 + 1) := by rfl

/-- Table 8 `[0, E]` vector `ATz_par[j]`. -/
noncomputable def dualSOCPATzPar (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) : ℝ :=
  ∑ k : Fin (2 * T),
    paperA N T R (paperRemIdx N T R .par)
      (Fin.cast (paperBlockDim_paperRemIdx N T R .par).symm k) j *
      P.zPar (k.1 + 1)

/-- Definitional expansion of `dualSOCPATzPar`. -/
theorem dualSOCPATzPar_def (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) :
    dualSOCPATzPar N T R P j =
      ∑ k : Fin (2 * T),
        paperA N T R (paperRemIdx N T R .par)
          (Fin.cast (paperBlockDim_paperRemIdx N T R .par).symm k) j *
          P.zPar (k.1 + 1) := by rfl

/-- Table 8 `[0, E]` vector `cy_wbnd_1[j]`. -/
noncomputable def dualSOCPCyWbnd1 (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) : ℝ :=
  ∑ i : Fin N, paperC N T R (paperRemIdx N T R (.wbnd1 i)) j * P.yWbnd1 (i.1 + 1)

/-- Definitional expansion of `dualSOCPCyWbnd1`. -/
theorem dualSOCPCyWbnd1_def (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) :
    dualSOCPCyWbnd1 N T R P j =
      ∑ i : Fin N, paperC N T R (paperRemIdx N T R (.wbnd1 i)) j * P.yWbnd1 (i.1 + 1) := by rfl

/-- Table 8 `[0, E]` vector `cy_vbnd_1[j]` (correcting the printed `cy_wbnd_1` typo in L1084). -/
noncomputable def dualSOCPCyVbnd1 (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) : ℝ :=
  ∑ i : Fin N, paperC N T R (paperRemIdx N T R (.vbnd1 i)) j * P.yVbnd1 (i.1 + 1)

/-- Definitional expansion of `dualSOCPCyVbnd1`. -/
theorem dualSOCPCyVbnd1_def (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) :
    dualSOCPCyVbnd1 N T R P j =
      ∑ i : Fin N, paperC N T R (paperRemIdx N T R (.vbnd1 i)) j * P.yVbnd1 (i.1 + 1) := by rfl

/-- Table 8 `[0, E]` vector `cy_sum[j]`. -/
noncomputable def dualSOCPCySum (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) : ℝ :=
  ∑ i : Fin 2, paperC N T R (paperRemIdx N T R (.sum i)) j * P.ySum i

/-- Definitional expansion of `dualSOCPCySum`. -/
theorem dualSOCPCySum_def (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) :
    dualSOCPCySum N T R P j =
      ∑ i : Fin 2, paperC N T R (paperRemIdx N T R (.sum i)) j * P.ySum i := by rfl

/-- Table 8 `[0, E]` vector `cy_mean[j]`. -/
noncomputable def dualSOCPCyMean (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) : ℝ :=
  paperC N T R (paperRemIdx N T R .mean) j * P.yMean

/-- Definitional expansion of `dualSOCPCyMean`. -/
theorem dualSOCPCyMean_def (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) :
    dualSOCPCyMean N T R P j = paperC N T R (paperRemIdx N T R .mean) j * P.yMean := by rfl

/-- Table 8 `[0, E]` vector `cy_mome[j]`. -/
noncomputable def dualSOCPCyMome (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) : ℝ :=
  paperC N T R (paperRemIdx N T R .mome) j * P.yMome

/-- Definitional expansion of `dualSOCPCyMome`. -/
theorem dualSOCPCyMome_def (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) :
    dualSOCPCyMome N T R P j = paperC N T R (paperRemIdx N T R .mome) j * P.yMome := by rfl

/-- Table 8 `[0, E]` vector `cy_sine[j]`. -/
noncomputable def dualSOCPCySine (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) : ℝ :=
  (∑ m : Fin (2 * R), paperC N T R (paperRemIdx N T R (.sinLower m)) j * P.ySinLower (m.1 + 1)) +
    (∑ m : Fin (2 * R), paperC N T R (paperRemIdx N T R (.sinUpper m)) j * P.ySinUpper (m.1 + 1))

/-- Definitional expansion of `dualSOCPCySine`. -/
theorem dualSOCPCySine_def (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) :
    dualSOCPCySine N T R P j =
      (∑ m : Fin (2 * R),
          paperC N T R (paperRemIdx N T R (.sinLower m)) j * P.ySinLower (m.1 + 1)) +
        (∑ m : Fin (2 * R),
          paperC N T R (paperRemIdx N T R (.sinUpper m)) j * P.ySinUpper (m.1 + 1)) := by rfl

/-- Table 8 `[0, E]` vector `cy_cd[j]` (using `y_dkbnd_1` on `dkbnd1` in L1094). -/
noncomputable def dualSOCPCyCd (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) : ℝ :=
  (∑ k : Fin T, paperC N T R (paperRemIdx N T R (.ckbnd1 k)) j * P.yCkbnd1 (k.1 + 1)) +
    (∑ k : Fin T, paperC N T R (paperRemIdx N T R (.dkbnd1 k)) j * P.yDkbnd1 (k.1 + 1)) +
    ∑ i : Fin 2, (paperC N T R (paperRemIdx N T R (.c1bnd i)) j * P.yC1bnd i +
      paperC N T R (paperRemIdx N T R (.d1bnd i)) j * P.yD1bnd i)

/-- Definitional expansion of `dualSOCPCyCd`. -/
theorem dualSOCPCyCd_def (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) :
    dualSOCPCyCd N T R P j =
      (∑ k : Fin T, paperC N T R (paperRemIdx N T R (.ckbnd1 k)) j * P.yCkbnd1 (k.1 + 1)) +
        (∑ k : Fin T, paperC N T R (paperRemIdx N T R (.dkbnd1 k)) j * P.yDkbnd1 (k.1 + 1)) +
        ∑ i : Fin 2, (paperC N T R (paperRemIdx N T R (.c1bnd i)) j * P.yC1bnd i +
          paperC N T R (paperRemIdx N T R (.d1bnd i)) j * P.yD1bnd i) := by rfl

/-- Table 8 `[0, E]` vector `cy_epdel[j]`. -/
noncomputable def dualSOCPCyEpdel (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) : ℝ :=
  (∑ m : Fin R, paperC N T R (paperRemIdx N T R (.ep1 m)) j * P.yEp1 (m.1 + 1)) +
    (∑ m : Fin R, paperC N T R (paperRemIdx N T R (.del1 m)) j * P.yDel1 (m.1 + 1))

/-- Definitional expansion of `dualSOCPCyEpdel`. -/
theorem dualSOCPCyEpdel_def (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) :
    dualSOCPCyEpdel N T R P j =
      (∑ m : Fin R, paperC N T R (paperRemIdx N T R (.ep1 m)) j * P.yEp1 (m.1 + 1)) +
        (∑ m : Fin R, paperC N T R (paperRemIdx N T R (.del1 m)) j * P.yDel1 (m.1 + 1)) := by rfl

/-- Table 8 `[0, E]` vector `cy_cosup[j]`. -/
noncomputable def dualSOCPCyCosup (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) : ℝ :=
  paperC N T R (paperRemIdx N T R .cosup) j * P.yCosup

/-- Definitional expansion of `dualSOCPCyCosup`. -/
theorem dualSOCPCyCosup_def (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) :
    dualSOCPCyCosup N T R P j = paperC N T R (paperRemIdx N T R .cosup) j * P.yCosup := by rfl

/-- Table 8 `[0, E]` subtotal vector equal to the sum of all 12 preceding `[0, E]` vectors. -/
noncomputable def dualSOCPSubtotal (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) : ℝ :=
  dualSOCPATzCoscone N T R P j + dualSOCPCyCoscone N T R P j +
    dualSOCPATzPar N T R P j + dualSOCPCyWbnd1 N T R P j +
    dualSOCPCyVbnd1 N T R P j + dualSOCPCySum N T R P j +
    dualSOCPCyMean N T R P j + dualSOCPCyMome N T R P j +
    dualSOCPCySine N T R P j + dualSOCPCyCd N T R P j +
    dualSOCPCyEpdel N T R P j + dualSOCPCyCosup N T R P j

/-- Definitional expansion of `dualSOCPSubtotal`. -/
theorem dualSOCPSubtotal_def (N T R : ℕ) (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) :
    dualSOCPSubtotal N T R P j =
      dualSOCPATzCoscone N T R P j + dualSOCPCyCoscone N T R P j +
        dualSOCPATzPar N T R P j + dualSOCPCyWbnd1 N T R P j +
        dualSOCPCyVbnd1 N T R P j + dualSOCPCySum N T R P j +
        dualSOCPCyMean N T R P j + dualSOCPCyMome N T R P j +
        dualSOCPCySine N T R P j + dualSOCPCyCd N T R P j +
        dualSOCPCyEpdel N T R P j + dualSOCPCyCosup N T R P j := by rfl

/-! ### Repaired Eliminated Dual Multipliers and Objective Expressions -/

/-- Repaired eliminated multiplier `ye_obnd = subtotal[0] - 1` (`c_obnd[0] = -1`). -/
noncomputable def dualSOCPYeObnd (N T R : ℕ) (P : DualSOCPPoint N T R) : ℝ :=
  dualSOCPSubtotal N T R P ⟨0, by rw [paperPrimalDim_def]; omega⟩ - 1

/-- Definitional expansion of `dualSOCPYeObnd`. -/
theorem dualSOCPYeObnd_def (N T R : ℕ) (P : DualSOCPPoint N T R) :
    dualSOCPYeObnd N T R P =
      dualSOCPSubtotal N T R P ⟨0, by rw [paperPrimalDim_def]; omega⟩ - 1 := by rfl

/-- Eliminated multiplier `ye_wbnd_2[j] = -subtotal[j + 1]`. -/
noncomputable def dualSOCPYeWbnd2 (N T R : ℕ) (P : DualSOCPPoint N T R) (j : Fin N) : ℝ :=
  -dualSOCPSubtotal N T R P ⟨j.1 + 1, by rw [paperPrimalDim_def]; omega⟩

/-- Definitional expansion of `dualSOCPYeWbnd2`. -/
theorem dualSOCPYeWbnd2_def (N T R : ℕ) (P : DualSOCPPoint N T R) (j : Fin N) :
    dualSOCPYeWbnd2 N T R P j =
      -dualSOCPSubtotal N T R P ⟨j.1 + 1, by rw [paperPrimalDim_def]; omega⟩ := by rfl

/-- Eliminated multiplier `ye_vbnd_2[j] = -subtotal[N + j + 1]`. -/
noncomputable def dualSOCPYeVbnd2 (N T R : ℕ) (P : DualSOCPPoint N T R) (j : Fin N) : ℝ :=
  -dualSOCPSubtotal N T R P ⟨N + (j.1 + 1), by rw [paperPrimalDim_def]; omega⟩

/-- Definitional expansion of `dualSOCPYeVbnd2`. -/
theorem dualSOCPYeVbnd2_def (N T R : ℕ) (P : DualSOCPPoint N T R) (j : Fin N) :
    dualSOCPYeVbnd2 N T R P j =
      -dualSOCPSubtotal N T R P ⟨N + (j.1 + 1), by rw [paperPrimalDim_def]; omega⟩ := by rfl

/-- Repaired eliminated multiplier `ye_ckbnd_2[k] = +subtotal[2N + k + 1]` (`c_ckbnd[2] = -e`). -/
noncomputable def dualSOCPYeCkbnd2 (N T R : ℕ) (P : DualSOCPPoint N T R) (k : Fin T) : ℝ :=
  dualSOCPSubtotal N T R P ⟨2 * N + (k.1 + 1), by rw [paperPrimalDim_def]; omega⟩

/-- Definitional expansion of `dualSOCPYeCkbnd2`. -/
theorem dualSOCPYeCkbnd2_def (N T R : ℕ) (P : DualSOCPPoint N T R) (k : Fin T) :
    dualSOCPYeCkbnd2 N T R P k =
      dualSOCPSubtotal N T R P ⟨2 * N + (k.1 + 1), by rw [paperPrimalDim_def]; omega⟩ := by rfl

/-- Repaired eliminated multiplier `ye_dkbnd_2[k] = +subtotal[2N + T + k + 1]`. -/
noncomputable def dualSOCPYeDkbnd2 (N T R : ℕ) (P : DualSOCPPoint N T R) (k : Fin T) : ℝ :=
  dualSOCPSubtotal N T R P ⟨2 * N + T + (k.1 + 1), by rw [paperPrimalDim_def]; omega⟩

/-- Definitional expansion of `dualSOCPYeDkbnd2`. -/
theorem dualSOCPYeDkbnd2_def (N T R : ℕ) (P : DualSOCPPoint N T R) (k : Fin T) :
    dualSOCPYeDkbnd2 N T R P k =
      dualSOCPSubtotal N T R P ⟨2 * N + T + (k.1 + 1), by rw [paperPrimalDim_def]; omega⟩ := by
  rfl

/-- Repaired eliminated multiplier `ye_ep_2[m] = +subtotal[2N + 2T + m + 1]`. -/
noncomputable def dualSOCPYeEp2 (N T R : ℕ) (P : DualSOCPPoint N T R) (m : Fin R) : ℝ :=
  dualSOCPSubtotal N T R P ⟨2 * N + 2 * T + (m.1 + 1), by rw [paperPrimalDim_def]; omega⟩

/-- Definitional expansion of `dualSOCPYeEp2`. -/
theorem dualSOCPYeEp2_def (N T R : ℕ) (P : DualSOCPPoint N T R) (m : Fin R) :
    dualSOCPYeEp2 N T R P m =
      dualSOCPSubtotal N T R P ⟨2 * N + 2 * T + (m.1 + 1), by rw [paperPrimalDim_def]; omega⟩ := by
  rfl

/-- Repaired eliminated multiplier `ye_del_2[m] = +subtotal[2N + 2T + R + m + 1]`. -/
noncomputable def dualSOCPYeDel2 (N T R : ℕ) (P : DualSOCPPoint N T R) (m : Fin R) : ℝ :=
  dualSOCPSubtotal N T R P ⟨2 * N + 2 * T + R + (m.1 + 1), by rw [paperPrimalDim_def]; omega⟩

/-- Definitional expansion of `dualSOCPYeDel2`. -/
theorem dualSOCPYeDel2_def (N T R : ℕ) (P : DualSOCPPoint N T R) (m : Fin R) :
    dualSOCPYeDel2 N T R P m =
      dualSOCPSubtotal N T R P
        ⟨2 * N + 2 * T + R + (m.1 + 1), by rw [paperPrimalDim_def]; omega⟩ := by rfl

/-- Table 8 objective term `bTz_coscone`. -/
noncomputable def dualSOCPBTzCoscone (N T R : ℕ) (P : DualSOCPPoint N T R) : ℝ :=
  ∑ m : Fin (2 * R), ∑ i : Fin 3,
    paperB N T R (paperRemIdx N T R (.coscone m))
      (Fin.cast (paperBlockDim_paperRemIdx N T R (.coscone m)).symm i) *
      P.zCoscone (m.1 + 1) i

/-- Definitional expansion of `dualSOCPBTzCoscone`. -/
theorem dualSOCPBTzCoscone_def (N T R : ℕ) (P : DualSOCPPoint N T R) :
    dualSOCPBTzCoscone N T R P =
      ∑ m : Fin (2 * R), ∑ i : Fin 3,
        paperB N T R (paperRemIdx N T R (.coscone m))
          (Fin.cast (paperBlockDim_paperRemIdx N T R (.coscone m)).symm i) *
          P.zCoscone (m.1 + 1) i := by rfl

/-- Table 8 objective term `dy_coscone`. -/
noncomputable def dualSOCPDyCoscone (N T R : ℕ) (P : DualSOCPPoint N T R) : ℝ :=
  ∑ m : Fin (2 * R), (1 / 2 + (cosS (m.1 + 1)) ^ 2) * P.yCoscone (m.1 + 1)

/-- Definitional expansion of `dualSOCPDyCoscone`. -/
theorem dualSOCPDyCoscone_def (N T R : ℕ) (P : DualSOCPPoint N T R) :
    dualSOCPDyCoscone N T R P =
      ∑ m : Fin (2 * R), (1 / 2 + (cosS (m.1 + 1)) ^ 2) * P.yCoscone (m.1 + 1) := by rfl

/-- Table 8 objective term `dy_par`. -/
noncomputable def dualSOCPDyPar (_N _T _R : ℕ) (P : DualSOCPPoint _N _T _R) : ℝ :=
  (1 / Real.sqrt 2) * P.yPar

/-- Definitional expansion of `dualSOCPDyPar`. -/
theorem dualSOCPDyPar_def (N T R : ℕ) (P : DualSOCPPoint N T R) :
    dualSOCPDyPar N T R P = (1 / Real.sqrt 2) * P.yPar := by rfl

/-- Table 8 objective term `dy_obnd`. -/
noncomputable def dualSOCPDyObnd (N T R : ℕ) (P : DualSOCPPoint N T R) : ℝ :=
  dualSOCPYeObnd N T R P

/-- Definitional expansion of `dualSOCPDyObnd`. -/
theorem dualSOCPDyObnd_def (N T R : ℕ) (P : DualSOCPPoint N T R) :
    dualSOCPDyObnd N T R P = dualSOCPYeObnd N T R P := by rfl

/-- Table 8 objective term `dy_sum`. -/
noncomputable def dualSOCPDySum (N _T _R : ℕ) (P : DualSOCPPoint N _T _R) : ℝ :=
  ∑ i : Fin 2, (if i.1 = 0 then -(N : ℝ) / 2 else (N : ℝ) / 2) * P.ySum i

/-- Definitional expansion of `dualSOCPDySum`. -/
theorem dualSOCPDySum_def (N T R : ℕ) (P : DualSOCPPoint N T R) :
    dualSOCPDySum N T R P =
      ∑ i : Fin 2, (if i.1 = 0 then -(N : ℝ) / 2 else (N : ℝ) / 2) * P.ySum i := by rfl

/-- Table 8 objective term `dy_mean`. -/
noncomputable def dualSOCPDyMean (N _T _R : ℕ) (h₁ : ℝ) (P : DualSOCPPoint N _T _R) : ℝ :=
  (-h₁ * (N : ℝ) / 2) * P.yMean

/-- Definitional expansion of `dualSOCPDyMean`. -/
theorem dualSOCPDyMean_def (N T R : ℕ) (h₁ : ℝ) (P : DualSOCPPoint N T R) :
    dualSOCPDyMean N T R h₁ P = (-h₁ * (N : ℝ) / 2) * P.yMean := by rfl

/-- Table 8 objective term `dy_mome`. -/
noncomputable def dualSOCPDyMome (N _T _R : ℕ) (h₂ : ℝ) (P : DualSOCPPoint N _T _R) : ℝ :=
  ((2 / 3 + h₂ ^ 2 / 2) * ((N : ℝ) / 2)) * P.yMome

/-- Definitional expansion of `dualSOCPDyMome`. -/
theorem dualSOCPDyMome_def (N T R : ℕ) (h₂ : ℝ) (P : DualSOCPPoint N T R) :
    dualSOCPDyMome N T R h₂ P = ((2 / 3 + h₂ ^ 2 / 2) * ((N : ℝ) / 2)) * P.yMome := by rfl

/-- Table 8 objective term `dy_cd`. -/
noncomputable def dualSOCPDyCd (N T R : ℕ) (p₁ p₂ q₁ q₂ : ℝ) (P : DualSOCPPoint N T R) : ℝ :=
  (∑ i : Fin 2, ((if i.1 = 0 then -p₁ else p₂) * P.yC1bnd i +
      (if i.1 = 0 then -q₁ else q₂) * P.yD1bnd i)) +
    ∑ k : Fin T, ((2 / Real.pi) * P.yCkbnd1 (k.1 + 1) + (2 / Real.pi) * P.yDkbnd1 (k.1 + 1) +
      (2 / Real.pi) * dualSOCPYeCkbnd2 N T R P k +
      (2 / Real.pi) * dualSOCPYeDkbnd2 N T R P k)

/-- Definitional expansion of `dualSOCPDyCd`. -/
theorem dualSOCPDyCd_def (N T R : ℕ) (p₁ p₂ q₁ q₂ : ℝ) (P : DualSOCPPoint N T R) :
    dualSOCPDyCd N T R p₁ p₂ q₁ q₂ P =
      (∑ i : Fin 2, ((if i.1 = 0 then -p₁ else p₂) * P.yC1bnd i +
          (if i.1 = 0 then -q₁ else q₂) * P.yD1bnd i)) +
        ∑ k : Fin T, ((2 / Real.pi) * P.yCkbnd1 (k.1 + 1) + (2 / Real.pi) * P.yDkbnd1 (k.1 + 1) +
          (2 / Real.pi) * dualSOCPYeCkbnd2 N T R P k +
          (2 / Real.pi) * dualSOCPYeDkbnd2 N T R P k) := by rfl

/-- Table 8 objective term `dy_epdel`. -/
noncomputable def dualSOCPDyEpdel (N T R : ℕ) (P : DualSOCPPoint N T R) : ℝ :=
  (∑ m : Fin R, (paperEpBound T (m.1 + 1) * P.yEp1 (m.1 + 1) +
      paperDelBound T (m.1 + 1) * P.yDel1 (m.1 + 1))) +
    ∑ m : Fin R, (paperEpBound T (m.1 + 1) * dualSOCPYeEp2 N T R P m +
      paperDelBound T (m.1 + 1) * dualSOCPYeDel2 N T R P m)

/-- Definitional expansion of `dualSOCPDyEpdel`. -/
theorem dualSOCPDyEpdel_def (N T R : ℕ) (P : DualSOCPPoint N T R) :
    dualSOCPDyEpdel N T R P =
      (∑ m : Fin R, (paperEpBound T (m.1 + 1) * P.yEp1 (m.1 + 1) +
          paperDelBound T (m.1 + 1) * P.yDel1 (m.1 + 1))) +
        ∑ m : Fin R, (paperEpBound T (m.1 + 1) * dualSOCPYeEp2 N T R P m +
          paperDelBound T (m.1 + 1) * dualSOCPYeDel2 N T R P m) := by rfl

/-- Repaired Table 8 objective term `dy_cosup = (1 / 2) * (p₂^2 + max q₁^2 q₂^2) * y_cosup`. -/
noncomputable def dualSOCPDyCosup (_N _T _R : ℕ) (p₂ q₁ q₂ : ℝ) (P : DualSOCPPoint _N _T _R) : ℝ :=
  ((1 / 2 : ℝ) * (p₂ ^ 2 + max (q₁ ^ 2) (q₂ ^ 2))) * P.yCosup

/-- Definitional expansion of `dualSOCPDyCosup`. -/
theorem dualSOCPDyCosup_def (N T R : ℕ) (p₂ q₁ q₂ : ℝ) (P : DualSOCPPoint N T R) :
    dualSOCPDyCosup N T R p₂ q₁ q₂ P =
      ((1 / 2 : ℝ) * (p₂ ^ 2 + max (q₁ ^ 2) (q₂ ^ 2))) * P.yCosup := by rfl

/-- Repaired Table 8 dual SOCP objective `obj` (`-` sum of the 10 expressions). -/
noncomputable def dualSOCPObj (N T R : ℕ) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ)
    (P : DualSOCPPoint N T R) : ℝ :=
  -(dualSOCPBTzCoscone N T R P + dualSOCPDyCoscone N T R P + dualSOCPDyPar N T R P +
    dualSOCPDyObnd N T R P + dualSOCPDySum N T R P + dualSOCPDyMean N T R h₁ P +
    dualSOCPDyMome N T R h₂ P + dualSOCPDyCd N T R p₁ p₂ q₁ q₂ P +
    dualSOCPDyEpdel N T R P + dualSOCPDyCosup N T R p₂ q₁ q₂ P)

/-- Definitional expansion of `dualSOCPObj`. -/
theorem dualSOCPObj_def (N T R : ℕ) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ) (P : DualSOCPPoint N T R) :
    dualSOCPObj N T R h₁ h₂ p₁ p₂ q₁ q₂ P =
      -(dualSOCPBTzCoscone N T R P + dualSOCPDyCoscone N T R P + dualSOCPDyPar N T R P +
        dualSOCPDyObnd N T R P + dualSOCPDySum N T R P + dualSOCPDyMean N T R h₁ P +
        dualSOCPDyMome N T R h₂ P + dualSOCPDyCd N T R p₁ p₂ q₁ q₂ P +
        dualSOCPDyEpdel N T R P + dualSOCPDyCosup N T R p₂ q₁ q₂ P) := by rfl

/-! ### Dual Feasibility, Optimal Value, and Weak Duality Bridge -/

/-- Repaired feasibility predicate (, `Table 7`) for the equality-eliminated
dual SOCP. -/
def IsDualSOCPFeasible (N T R : ℕ) (P : DualSOCPPoint N T R) : Prop :=
  0 ≤ dualSOCPYeObnd N T R P ∧
    (∀ j : Fin N, 0 ≤ dualSOCPYeWbnd2 N T R P j) ∧
    (∀ j : Fin N, 0 ≤ dualSOCPYeVbnd2 N T R P j) ∧
    (∀ k : Fin T, 0 ≤ dualSOCPYeCkbnd2 N T R P k) ∧
    (∀ k : Fin T, 0 ≤ dualSOCPYeDkbnd2 N T R P k) ∧
    (∀ m : Fin R, 0 ≤ dualSOCPYeEp2 N T R P m) ∧
    (∀ m : Fin R, 0 ≤ dualSOCPYeDel2 N T R P m) ∧
    (∀ m : Fin (2 * R), 0 ≤ P.yCoscone (m.1 + 1) ∧
      ∑ i : Fin 3, (P.zCoscone (m.1 + 1) i) ^ 2 ≤ (P.yCoscone (m.1 + 1)) ^ 2) ∧
    (0 ≤ P.yPar ∧ ∑ k : Fin (2 * T), (P.zPar (k.1 + 1)) ^ 2 ≤ P.yPar ^ 2) ∧
    (∀ j : Fin N, 0 ≤ P.yWbnd1 (j.1 + 1) ∧ 0 ≤ P.yVbnd1 (j.1 + 1)) ∧
    (∀ i : Fin 2, 0 ≤ P.ySum i) ∧ 0 ≤ P.yMean ∧ 0 ≤ P.yMome ∧
    (∀ m : Fin (2 * R), 0 ≤ P.ySinLower (m.1 + 1) ∧ 0 ≤ P.ySinUpper (m.1 + 1)) ∧
    (∀ k : Fin T, 0 ≤ P.yCkbnd1 (k.1 + 1) ∧ 0 ≤ P.yDkbnd1 (k.1 + 1)) ∧
    (∀ i : Fin 2, 0 ≤ P.yC1bnd i ∧ 0 ≤ P.yD1bnd i) ∧
    (∀ m : Fin R, 0 ≤ P.yEp1 (m.1 + 1) ∧ 0 ≤ P.yDel1 (m.1 + 1)) ∧
    0 ≤ P.yCosup

/-- Definitional expansion of `IsDualSOCPFeasible`. -/
theorem isDualSOCPFeasible_def (N T R : ℕ) (P : DualSOCPPoint N T R) :
    IsDualSOCPFeasible N T R P ↔
      0 ≤ dualSOCPYeObnd N T R P ∧
        (∀ j : Fin N, 0 ≤ dualSOCPYeWbnd2 N T R P j) ∧
        (∀ j : Fin N, 0 ≤ dualSOCPYeVbnd2 N T R P j) ∧
        (∀ k : Fin T, 0 ≤ dualSOCPYeCkbnd2 N T R P k) ∧
        (∀ k : Fin T, 0 ≤ dualSOCPYeDkbnd2 N T R P k) ∧
        (∀ m : Fin R, 0 ≤ dualSOCPYeEp2 N T R P m) ∧
        (∀ m : Fin R, 0 ≤ dualSOCPYeDel2 N T R P m) ∧
        (∀ m : Fin (2 * R), 0 ≤ P.yCoscone (m.1 + 1) ∧
          ∑ i : Fin 3, (P.zCoscone (m.1 + 1) i) ^ 2 ≤ (P.yCoscone (m.1 + 1)) ^ 2) ∧
        (0 ≤ P.yPar ∧ ∑ k : Fin (2 * T), (P.zPar (k.1 + 1)) ^ 2 ≤ P.yPar ^ 2) ∧
        (∀ j : Fin N, 0 ≤ P.yWbnd1 (j.1 + 1) ∧ 0 ≤ P.yVbnd1 (j.1 + 1)) ∧
        (∀ i : Fin 2, 0 ≤ P.ySum i) ∧ 0 ≤ P.yMean ∧ 0 ≤ P.yMome ∧
        (∀ m : Fin (2 * R), 0 ≤ P.ySinLower (m.1 + 1) ∧ 0 ≤ P.ySinUpper (m.1 + 1)) ∧
        (∀ k : Fin T, 0 ≤ P.yCkbnd1 (k.1 + 1) ∧ 0 ≤ P.yDkbnd1 (k.1 + 1)) ∧
        (∀ i : Fin 2, 0 ≤ P.yC1bnd i ∧ 0 ≤ P.yD1bnd i) ∧
        (∀ m : Fin R, 0 ≤ P.yEp1 (m.1 + 1) ∧ 0 ≤ P.yDel1 (m.1 + 1)) ∧
        0 ≤ P.yCosup := by rfl

/-- Optimal value `opt(h₁, h₂, p₁, p₂, q₁, q₂)` of the equality-eliminated dual SOCP. -/
noncomputable def dualSOCPOpt (N T R : ℕ) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ P : DualSOCPPoint N T R,
    IsDualSOCPFeasible N T R P ∧ dualSOCPObj N T R h₁ h₂ p₁ p₂ q₁ q₂ P = v}

/-- Definitional expansion of `dualSOCPOpt`. -/
theorem dualSOCPOpt_def (N T R : ℕ) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ) :
    dualSOCPOpt N T R h₁ h₂ p₁ p₂ q₁ q₂ =
      sSup {v : ℝ | ∃ P : DualSOCPPoint N T R,
        IsDualSOCPFeasible N T R P ∧ dualSOCPObj N T R h₁ h₂ p₁ p₂ q₁ q₂ P = v} := by rfl

private noncomputable def remY {N T R : ℕ} (P : DualSOCPPoint N T R) : PaperRemBlock N T R → ℝ
  | .coscone m => P.yCoscone (m.1 + 1) | .par => P.yPar
  | .wbnd1 j => P.yWbnd1 (j.1 + 1) | .vbnd1 j => P.yVbnd1 (j.1 + 1)
  | .sum i => P.ySum i | .mean => P.yMean | .mome => P.yMome
  | .sinLower m => P.ySinLower (m.1 + 1) | .sinUpper m => P.ySinUpper (m.1 + 1)
  | .ckbnd1 k => P.yCkbnd1 (k.1 + 1) | .dkbnd1 k => P.yDkbnd1 (k.1 + 1)
  | .c1bnd i => P.yC1bnd i | .d1bnd i => P.yD1bnd i
  | .ep1 m => P.yEp1 (m.1 + 1) | .del1 m => P.yDel1 (m.1 + 1)
  | .cosup => P.yCosup

private noncomputable def remZ {N T R : ℕ} (P : DualSOCPPoint N T R) :
    ∀ b : PaperRemBlock N T R, Fin (paperBlockDim N T R (paperRemIdx N T R b)) → ℝ
  | .coscone m, r =>
    P.zCoscone (m.1 + 1) (Fin.cast (paperBlockDim_paperRemIdx N T R (.coscone m)) r)
  | .par, r => P.zPar (r.1 + 1)
  | _, _ => 0

private noncomputable def dualToVecY {N T R : ℕ} (P : DualSOCPPoint N T R)
    (i : Fin (paperBlockCount N T R)) : ℝ :=
  if h : ∃ b : PaperRemBlock N T R, paperRemIdx N T R b = i then remY P h.choose else 0

private noncomputable def dualToVecZ {N T R : ℕ} (P : DualSOCPPoint N T R)
    (i : Fin (paperBlockCount N T R)) : Fin (paperBlockDim N T R i) → ℝ := fun r ↦
  if h : ∃ b : PaperRemBlock N T R, paperRemIdx N T R b = i then
    remZ P h.choose (Fin.cast (congrArg (paperBlockDim N T R) h.choose_spec.symm) r)
  else 0

private lemma remZ_eq_of_eq {N T R : ℕ} (P : DualSOCPPoint N T R)
    {b₁ b₂ : PaperRemBlock N T R} (h : b₁ = b₂)
    (r : Fin (paperBlockDim N T R (paperRemIdx N T R b₂))) :
    remZ P b₁ (Fin.cast (by subst h; rfl) r) = remZ P b₂ r := by
  subst h; rfl

private lemma dualToVecY_rem {N T R : ℕ} (P : DualSOCPPoint N T R) (b : PaperRemBlock N T R) :
    dualToVecY P (paperRemIdx N T R b) = remY P b := by
  rw [dualToVecY]
  split_ifs with h
  · rw [paperRemIdx_inj N T R h.choose_spec]
  · exact absurd ⟨b, rfl⟩ h

private lemma dualToVecZ_rem {N T R : ℕ} (P : DualSOCPPoint N T R) (b : PaperRemBlock N T R)
    (r : Fin (paperBlockDim N T R (paperRemIdx N T R b))) :
    dualToVecZ P (paperRemIdx N T R b) r = remZ P b r := by
  rw [dualToVecZ]
  split_ifs with h
  · exact remZ_eq_of_eq P (paperRemIdx_inj N T R h.choose_spec) r
  · exact absurd ⟨b, rfl⟩ h

private lemma sum_sdiff_dual_eq_subtotal {N T R : ℕ} (P : DualSOCPPoint N T R)
    (j : Fin (paperPrimalDim N T R)) :
    ∑ i ∈ Finset.univ \ Finset.univ.image (paperElimIdx N T R),
      ((∑ r : Fin (paperBlockDim N T R i), paperA N T R i r j * dualToVecZ P i r) +
        paperC N T R i j * dualToVecY P i) = dualSOCPSubtotal N T R P j := by
  rw [sum_sdiff_paperElimIdx, sum_paperRemBlock]
  have hzero (b : PaperRemBlock N T R) (hb : paperBlockDim N T R (paperRemIdx N T R b) = 0) :
      ∑ r : Fin (paperBlockDim N T R (paperRemIdx N T R b)),
        paperA N T R (paperRemIdx N T R b) r j *
          dualToVecZ P (paperRemIdx N T R b) r = 0 :=
    Finset.sum_eq_zero fun r _ ↦ absurd (lt_of_lt_of_eq r.isLt hb) (Nat.not_lt_zero _)
  have hcos (m : Fin (2 * R)) :
      (∑ r : Fin (paperBlockDim N T R (paperRemIdx N T R (.coscone m))),
          paperA N T R (paperRemIdx N T R (.coscone m)) r j *
            dualToVecZ P (paperRemIdx N T R (.coscone m)) r) =
        ∑ i : Fin 3, paperA N T R (paperRemIdx N T R (.coscone m))
          (Fin.cast (paperBlockDim_paperRemIdx N T R (.coscone m)).symm i) j *
          P.zCoscone (m.1 + 1) i := by
    symm; refine Fintype.sum_equiv (finCongr (paperBlockDim_paperRemIdx N T R (.coscone m)).symm)
      _ _ fun i ↦ ?_
    rw [dualToVecZ_rem]; rfl
  have hpar :
      (∑ r : Fin (paperBlockDim N T R (paperRemIdx N T R .par)),
          paperA N T R (paperRemIdx N T R .par) r j *
            dualToVecZ P (paperRemIdx N T R .par) r) = dualSOCPATzPar N T R P j := by
    symm; refine Fintype.sum_equiv (finCongr (paperBlockDim_paperRemIdx N T R .par).symm)
      _ _ fun k ↦ ?_
    rw [dualToVecZ_rem]; rfl
  simp only [dualToVecY_rem, remY]
  rw [Finset.sum_congr rfl fun m _ ↦ by rw [hcos m],
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hpar, paperC_paperRemIdx_par, zero_mul, add_zero]
  simp only [hzero (.wbnd1 _) (by simp), hzero (.vbnd1 _) (by simp), hzero (.sum _) (by simp),
    hzero .mean (by simp), hzero .mome (by simp), hzero (.sinLower _) (by simp),
    hzero (.sinUpper _) (by simp), hzero (.ckbnd1 _) (by simp), hzero (.dkbnd1 _) (by simp),
    hzero (.c1bnd _) (by simp), hzero (.d1bnd _) (by simp), hzero (.ep1 _) (by simp),
    hzero (.del1 _) (by simp), hzero .cosup (by simp), zero_add, Finset.sum_const_zero]
  rw [dualSOCPSubtotal_def, dualSOCPATzCoscone, dualSOCPCyCoscone, dualSOCPCyWbnd1,
    dualSOCPCyVbnd1, dualSOCPCySum, dualSOCPCyMean, dualSOCPCyMome, dualSOCPCySine,
    dualSOCPCyCd, dualSOCPCyEpdel, dualSOCPCyCosup]
  simp only [Finset.sum_add_distrib]; ring

private lemma sum_fin_paperPrimalDim {N T R : ℕ} (f : Fin (paperPrimalDim N T R) → ℝ) :
    ∑ e : Fin (paperPrimalDim N T R), f e =
      f ⟨0, by rw [paperPrimalDim_def]; omega⟩ +
      (∑ j : Fin N, f ⟨j.1 + 1, by rw [paperPrimalDim_def]; omega⟩) +
      (∑ j : Fin N, f ⟨N + (j.1 + 1), by rw [paperPrimalDim_def]; omega⟩) +
      (∑ k : Fin T, f ⟨2 * N + (k.1 + 1), by rw [paperPrimalDim_def]; omega⟩) +
      (∑ k : Fin T, f ⟨2 * N + T + (k.1 + 1), by rw [paperPrimalDim_def]; omega⟩) +
      (∑ m : Fin R, f ⟨2 * N + 2 * T + (m.1 + 1), by rw [paperPrimalDim_def]; omega⟩) +
      (∑ m : Fin R, f ⟨2 * N + 2 * T + R + (m.1 + 1), by rw [paperPrimalDim_def]; omega⟩) := by
  have hdim : ((((((1 + N) + N) + T) + T) + R) + R) = paperPrimalDim N T R := by
    rw [paperPrimalDim_def]; omega
  rw [← Fintype.sum_equiv (finCongr hdim) (fun i ↦ f (Fin.cast hdim i)) f (fun _ ↦ rfl)]
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add,
    Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_) ?_) ?_) ?_) ?_
  · exact Finset.sum_congr rfl fun j _ ↦ congrArg f (Fin.ext (by simp; omega))
  · exact Finset.sum_congr rfl fun j _ ↦ congrArg f (Fin.ext (by simp; omega))
  · exact Finset.sum_congr rfl fun k _ ↦ congrArg f (Fin.ext (by simp; omega))
  · exact Finset.sum_congr rfl fun k _ ↦ congrArg f (Fin.ext (by simp; omega))
  · exact Finset.sum_congr rfl fun m _ ↦ congrArg f (Fin.ext (by simp; omega))
  · exact Finset.sum_congr rfl fun m _ ↦ congrArg f (Fin.ext (by simp; omega))

private lemma forall_fin_paperPrimalDim_iff {N T R : ℕ}
    (Q : Fin (paperPrimalDim N T R) → Prop) :
    (∀ e : Fin (paperPrimalDim N T R), Q e) ↔
      Q ⟨0, by rw [paperPrimalDim_def]; omega⟩ ∧
      (∀ j : Fin N, Q ⟨j.1 + 1, by rw [paperPrimalDim_def]; omega⟩) ∧
      (∀ j : Fin N, Q ⟨N + (j.1 + 1), by rw [paperPrimalDim_def]; omega⟩) ∧
      (∀ k : Fin T, Q ⟨2 * N + (k.1 + 1), by rw [paperPrimalDim_def]; omega⟩) ∧
      (∀ k : Fin T, Q ⟨2 * N + T + (k.1 + 1), by rw [paperPrimalDim_def]; omega⟩) ∧
      (∀ m : Fin R, Q ⟨2 * N + 2 * T + (m.1 + 1), by rw [paperPrimalDim_def]; omega⟩) ∧
      (∀ m : Fin R, Q ⟨2 * N + 2 * T + R + (m.1 + 1), by rw [paperPrimalDim_def]; omega⟩) := by
  refine ⟨fun h ↦ ⟨h _, fun _ ↦ h _, fun _ ↦ h _, fun _ ↦ h _, fun _ ↦ h _,
      fun _ ↦ h _, fun _ ↦ h _⟩, ?_⟩
  rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩ e
  have he : e.1 < 2 * N + 2 * T + 2 * R + 1 := by rw [← paperPrimalDim_def N T R]; exact e.isLt
  by_cases c0 : e.1 = 0
  · convert h0 using 1; exact Fin.ext c0
  · by_cases c1 : e.1 ≤ N
    · convert h1 ⟨e.1 - 1, by omega⟩ using 1; exact Fin.ext (by dsimp; omega)
    · by_cases c2 : e.1 ≤ 2 * N
      · convert h2 ⟨e.1 - N - 1, by omega⟩ using 1; exact Fin.ext (by dsimp; omega)
      · by_cases c3 : e.1 ≤ 2 * N + T
        · convert h3 ⟨e.1 - 2 * N - 1, by omega⟩ using 1; exact Fin.ext (by dsimp; omega)
        · by_cases c4 : e.1 ≤ 2 * N + 2 * T
          · convert h4 ⟨e.1 - (2 * N + T) - 1, by omega⟩ using 1
            exact Fin.ext (by dsimp; omega)
          · by_cases c5 : e.1 ≤ 2 * N + 2 * T + R
            · convert h5 ⟨e.1 - (2 * N + 2 * T) - 1, by omega⟩ using 1
              exact Fin.ext (by dsimp; omega)
            · convert h6 ⟨e.1 - (2 * N + 2 * T + R) - 1, by omega⟩ using 1
              exact Fin.ext (by dsimp; omega)

private lemma elimDualMultiplier_zero {N T R : ℕ} (P : DualSOCPPoint N T R) :
    elimDualMultiplier (paperBlockDim N T R) (paperPhi N T R) (paperA N T R) (paperC N T R)
      (paperElimIdx N T R) (dualToVecZ P) (dualToVecY P) ⟨0, by rw [paperPrimalDim_def]; omega⟩ =
      dualSOCPYeObnd N T R P := by
  rw [elimDualMultiplier_def, sum_sdiff_dual_eq_subtotal, paperPhi_apply,
    paperC_paperElimIdx_self]
  simp only [↓reduceIte, dualSOCPYeObnd]; ring

private lemma elimDualMultiplier_wbnd2 {N T R : ℕ} (P : DualSOCPPoint N T R) (j : Fin N) :
    elimDualMultiplier (paperBlockDim N T R) (paperPhi N T R) (paperA N T R) (paperC N T R)
      (paperElimIdx N T R) (dualToVecZ P) (dualToVecY P)
      ⟨j.1 + 1, by rw [paperPrimalDim_def]; omega⟩ = dualSOCPYeWbnd2 N T R P j := by
  rw [elimDualMultiplier_def, sum_sdiff_dual_eq_subtotal, paperPhi_apply,
    paperC_paperElimIdx_self]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    show j.1 + 1 ≤ 2 * N by omega, dualSOCPYeWbnd2]; ring

private lemma elimDualMultiplier_vbnd2 {N T R : ℕ} (P : DualSOCPPoint N T R) (j : Fin N) :
    elimDualMultiplier (paperBlockDim N T R) (paperPhi N T R) (paperA N T R) (paperC N T R)
      (paperElimIdx N T R) (dualToVecZ P) (dualToVecY P)
      ⟨N + (j.1 + 1), by rw [paperPrimalDim_def]; omega⟩ = dualSOCPYeVbnd2 N T R P j := by
  rw [elimDualMultiplier_def, sum_sdiff_dual_eq_subtotal, paperPhi_apply,
    paperC_paperElimIdx_self]
  simp only [show N + (j.1 + 1) ≠ 0 by omega, ↓reduceIte,
    show N + (j.1 + 1) ≤ 2 * N by omega, dualSOCPYeVbnd2]; ring

private lemma elimDualMultiplier_ckbnd2 {N T R : ℕ} (P : DualSOCPPoint N T R) (k : Fin T) :
    elimDualMultiplier (paperBlockDim N T R) (paperPhi N T R) (paperA N T R) (paperC N T R)
      (paperElimIdx N T R) (dualToVecZ P) (dualToVecY P)
      ⟨2 * N + (k.1 + 1), by rw [paperPrimalDim_def]; omega⟩ = dualSOCPYeCkbnd2 N T R P k := by
  rw [elimDualMultiplier_def, sum_sdiff_dual_eq_subtotal, paperPhi_apply,
    paperC_paperElimIdx_self]
  simp only [show 2 * N + (k.1 + 1) ≠ 0 by omega, ↓reduceIte,
    show ¬(2 * N + (k.1 + 1) ≤ 2 * N) by omega, dualSOCPYeCkbnd2]; ring

private lemma elimDualMultiplier_dkbnd2 {N T R : ℕ} (P : DualSOCPPoint N T R) (k : Fin T) :
    elimDualMultiplier (paperBlockDim N T R) (paperPhi N T R) (paperA N T R) (paperC N T R)
      (paperElimIdx N T R) (dualToVecZ P) (dualToVecY P)
      ⟨2 * N + T + (k.1 + 1), by rw [paperPrimalDim_def]; omega⟩ = dualSOCPYeDkbnd2 N T R P k := by
  rw [elimDualMultiplier_def, sum_sdiff_dual_eq_subtotal, paperPhi_apply,
    paperC_paperElimIdx_self]
  simp only [show 2 * N + T + (k.1 + 1) ≠ 0 by omega, ↓reduceIte,
    show ¬(2 * N + T + (k.1 + 1) ≤ 2 * N) by omega, dualSOCPYeDkbnd2]; ring

private lemma elimDualMultiplier_ep2 {N T R : ℕ} (P : DualSOCPPoint N T R) (m : Fin R) :
    elimDualMultiplier (paperBlockDim N T R) (paperPhi N T R) (paperA N T R) (paperC N T R)
      (paperElimIdx N T R) (dualToVecZ P) (dualToVecY P)
      ⟨2 * N + 2 * T + (m.1 + 1), by rw [paperPrimalDim_def]; omega⟩ = dualSOCPYeEp2 N T R P m := by
  rw [elimDualMultiplier_def, sum_sdiff_dual_eq_subtotal, paperPhi_apply,
    paperC_paperElimIdx_self]
  simp only [show 2 * N + 2 * T + (m.1 + 1) ≠ 0 by omega, ↓reduceIte,
    show ¬(2 * N + 2 * T + (m.1 + 1) ≤ 2 * N) by omega, dualSOCPYeEp2]; ring

private lemma elimDualMultiplier_del2 {N T R : ℕ} (P : DualSOCPPoint N T R) (m : Fin R) :
    elimDualMultiplier (paperBlockDim N T R) (paperPhi N T R) (paperA N T R) (paperC N T R)
      (paperElimIdx N T R) (dualToVecZ P) (dualToVecY P)
      ⟨2 * N + 2 * T + R + (m.1 + 1), by rw [paperPrimalDim_def]; omega⟩ =
      dualSOCPYeDel2 N T R P m := by
  rw [elimDualMultiplier_def, sum_sdiff_dual_eq_subtotal, paperPhi_apply,
    paperC_paperElimIdx_self]
  simp only [show 2 * N + 2 * T + R + (m.1 + 1) ≠ 0 by omega, ↓reduceIte,
    show ¬(2 * N + 2 * T + R + (m.1 + 1) ≤ 2 * N) by omega, dualSOCPYeDel2]; ring

private lemma elim_dual_obj_eq_dualSOCPObj {N T R : ℕ} (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ)
    (P : DualSOCPPoint N T R) :
    -(∑ i ∈ Finset.univ \ Finset.univ.image (paperElimIdx N T R),
          ((paperB N T R i ⬝ᵥ dualToVecZ P i) +
            paperD N T R h₁ h₂ p₁ p₂ q₁ q₂ i * dualToVecY P i) +
        ∑ e : Fin (paperPrimalDim N T R),
          paperD N T R h₁ h₂ p₁ p₂ q₁ q₂ (paperElimIdx N T R e) *
            elimDualMultiplier (paperBlockDim N T R) (paperPhi N T R) (paperA N T R) (paperC N T R)
              (paperElimIdx N T R) (dualToVecZ P) (dualToVecY P) e) =
      dualSOCPObj N T R h₁ h₂ p₁ p₂ q₁ q₂ P := by
  have hzero (b : PaperRemBlock N T R) (hb : paperBlockDim N T R (paperRemIdx N T R b) = 0) :
      paperB N T R (paperRemIdx N T R b) ⬝ᵥ dualToVecZ P (paperRemIdx N T R b) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ absurd (lt_of_lt_of_eq r.isLt hb) (Nat.not_lt_zero _)
  have hcos (m : Fin (2 * R)) :
      paperB N T R (paperRemIdx N T R (.coscone m)) ⬝ᵥ
          dualToVecZ P (paperRemIdx N T R (.coscone m)) =
        ∑ i : Fin 3, paperB N T R (paperRemIdx N T R (.coscone m))
          (Fin.cast (paperBlockDim_paperRemIdx N T R (.coscone m)).symm i) *
          P.zCoscone (m.1 + 1) i := by
    symm; refine Fintype.sum_equiv (finCongr (paperBlockDim_paperRemIdx N T R (.coscone m)).symm)
      _ _ fun i ↦ ?_
    rw [dualToVecZ_rem]; rfl
  have hpar : paperB N T R (paperRemIdx N T R .par) ⬝ᵥ
      dualToVecZ P (paperRemIdx N T R .par) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by rw [paperB_paperRemIdx, zero_mul]
  have hzero_wbnd1 (j : Fin N) := hzero (.wbnd1 j) (by simp)
  have hzero_vbnd1 (j : Fin N) := hzero (.vbnd1 j) (by simp)
  have hzero_sum (i : Fin 2) := hzero (.sum i) (by simp)
  have hzero_mean := hzero .mean (by simp)
  have hzero_mome := hzero .mome (by simp)
  have hzero_sinL (m : Fin (2 * R)) := hzero (.sinLower m) (by simp)
  have hzero_sinU (m : Fin (2 * R)) := hzero (.sinUpper m) (by simp)
  have hzero_ck (k : Fin T) := hzero (.ckbnd1 k) (by simp)
  have hzero_dk (k : Fin T) := hzero (.dkbnd1 k) (by simp)
  have hzero_c1 (i : Fin 2) := hzero (.c1bnd i) (by simp)
  have hzero_d1 (i : Fin 2) := hzero (.d1bnd i) (by simp)
  have hzero_ep1 (m : Fin R) := hzero (.ep1 m) (by simp)
  have hzero_del1 (m : Fin R) := hzero (.del1 m) (by simp)
  have hzero_cosup := hzero .cosup (by simp)
  rw [sum_sdiff_paperElimIdx, sum_paperRemBlock, sum_fin_paperPrimalDim]
  simp only [dualToVecY_rem, remY, paperD_paperRemIdx, paperD_paperElimIdx,
    elimDualMultiplier_zero, elimDualMultiplier_wbnd2, elimDualMultiplier_vbnd2,
    elimDualMultiplier_ckbnd2, elimDualMultiplier_dkbnd2, elimDualMultiplier_ep2,
    elimDualMultiplier_del2, hcos, hpar, hzero_wbnd1, hzero_vbnd1, hzero_sum,
    hzero_mean, hzero_mome, hzero_sinL, hzero_sinU, hzero_ck, hzero_dk, hzero_c1, hzero_d1,
    hzero_ep1, hzero_del1, hzero_cosup]
  simp only [↓reduceIte, show ∀ j : Fin N, j.1 + 1 ≠ 0 by omega,
    show ∀ j : Fin N, j.1 + 1 ≤ 2 * N by omega,
    show ∀ j : Fin N, N + (j.1 + 1) ≠ 0 by omega,
    show ∀ j : Fin N, N + (j.1 + 1) ≤ 2 * N by omega,
    show ∀ k : Fin T, 2 * N + (k.1 + 1) ≠ 0 by omega,
    show ∀ k : Fin T, ¬(2 * N + (k.1 + 1) ≤ 2 * N) by omega,
    show ∀ k : Fin T, 2 * N + (k.1 + 1) ≤ 2 * N + 2 * T by omega,
    show ∀ k : Fin T, 2 * N + T + (k.1 + 1) ≠ 0 by omega,
    show ∀ k : Fin T, ¬(2 * N + T + (k.1 + 1) ≤ 2 * N) by omega,
    show ∀ k : Fin T, 2 * N + T + (k.1 + 1) ≤ 2 * N + 2 * T by omega,
    show ∀ m : Fin R, 2 * N + 2 * T + (m.1 + 1) ≠ 0 by omega,
    show ∀ m : Fin R, ¬(2 * N + 2 * T + (m.1 + 1) ≤ 2 * N) by omega,
    show ∀ m : Fin R, ¬(2 * N + 2 * T + (m.1 + 1) ≤ 2 * N + 2 * T) by omega,
    show ∀ m : Fin R, 2 * N + 2 * T + (m.1 + 1) ≤ 2 * N + 2 * T + R by omega,
    show ∀ m : Fin R, 2 * N + 2 * T + R + (m.1 + 1) ≠ 0 by omega,
    show ∀ m : Fin R, ¬(2 * N + 2 * T + R + (m.1 + 1) ≤ 2 * N) by omega,
    show ∀ m : Fin R, ¬(2 * N + 2 * T + R + (m.1 + 1) ≤ 2 * N + 2 * T) by omega,
    show ∀ m : Fin R, ¬(2 * N + 2 * T + R + (m.1 + 1) ≤ 2 * N + 2 * T + R) by omega]
  simp only [show ∀ m : Fin R, 2 * N + 2 * T + (m.1 + 1) - (2 * N + 2 * T) = m.1 + 1 by omega,
    show ∀ m : Fin R, 2 * N + 2 * T + R + (m.1 + 1) - (2 * N + 2 * T + R) = m.1 + 1 by omega]
  rw [dualSOCPObj_def, dualSOCPBTzCoscone, dualSOCPDyCoscone, dualSOCPDyPar, dualSOCPDyObnd,
    dualSOCPDySum, dualSOCPDyMean, dualSOCPDyMome, dualSOCPDyCd, dualSOCPDyEpdel, dualSOCPDyCosup]
  simp only [Finset.sum_add_distrib, zero_add, add_zero, zero_mul, one_mul, Finset.sum_const_zero]
  ring

/-- Weak duality for the equality-eliminated dual SOCP: any dual-feasible
`P` bounds every primal-feasible `p` of `IsFullConvexFeasible` from below. -/
theorem dualSOCPObj_le_omega_of_feasible {N T R : ℕ} (hN : 0 < N) (hR : 1 ≤ R) (hRT : R ≤ T)
    {h₁ h₂ p₁ p₂ q₁ q₂ : ℝ} {p : FullConvexPoint N T R}
    (hp : IsFullConvexFeasible N T R h₁ h₂ p₁ p₂ q₁ q₂ p)
    {P : DualSOCPPoint N T R} (hP : IsDualSOCPFeasible N T R P) :
    dualSOCPObj N T R h₁ h₂ p₁ p₂ q₁ q₂ P ≤ p.omega := by
  have hx := (isFullConvexFeasible_iff_paperSOCPPrimalFeasible hN hR hRT h₁ h₂ p₁ p₂ q₁ q₂ p).mp hp
  rw [isDualSOCPFeasible_def] at hP
  rcases hP with ⟨hy0, hyw, hyv, hyc, hyd, hye, hydel, hcos, hpar, hwv, hsum, hmean, hmome,
    hsin, hcd, hcd1, hep1, hcosup⟩
  have hcone : ∀ i ∉ Finset.univ.image (paperElimIdx N T R),
      ‖WithLp.toLp 2 (dualToVecZ P i)‖ ≤ dualToVecY P i := by
    rw [forall_not_mem_image_paperElimIdx_iff]
    intro b
    have hnorm (r : ℝ) (h0 : 0 ≤ r)
        (hsq : ∑ i : Fin (paperBlockDim N T R (paperRemIdx N T R b)),
          (dualToVecZ P (paperRemIdx N T R b) i) ^ 2 ≤ r ^ 2) :
        ‖WithLp.toLp 2 (dualToVecZ P (paperRemIdx N T R b))‖ ≤ r := by
      refine (sq_le_sq₀ (norm_nonneg _) h0).mp ?_
      rw [norm_sq_toLp_fin]; exact hsq
    rw [dualToVecY_rem]
    cases b with
    | coscone m =>
      refine hnorm _ (hcos m).1 ?_
      rw [← Fintype.sum_equiv (finCongr (paperBlockDim_paperRemIdx N T R (.coscone m)).symm)
        (fun i ↦ (P.zCoscone (m.1 + 1) i) ^ 2) _ (fun i ↦ by rw [dualToVecZ_rem]; rfl)]
      exact (hcos m).2
    | par =>
      refine hnorm _ hpar.1 ?_
      rw [← Fintype.sum_equiv (finCongr (paperBlockDim_paperRemIdx N T R .par).symm)
        (fun k ↦ (P.zPar (k.1 + 1)) ^ 2) _ (fun k ↦ by rw [dualToVecZ_rem]; rfl)]
      exact hpar.2
    | wbnd1 j => exact hnorm _ (hwv j).1 ((Finset.sum_eq_zero fun r _ ↦
        absurd (lt_of_lt_of_eq r.isLt (by simp)) (Nat.not_lt_zero _)).trans_le (sq_nonneg _))
    | vbnd1 j => exact (hnorm _ (hwv j).2 (by
        exact (Finset.sum_eq_zero fun r _ ↦ absurd (lt_of_lt_of_eq r.isLt (by simp))
          (Nat.not_lt_zero _)).trans_le (sq_nonneg _)))
    | sum i => exact hnorm _ (hsum i) ((Finset.sum_eq_zero fun r _ ↦
        absurd (lt_of_lt_of_eq r.isLt (by simp)) (Nat.not_lt_zero _)).trans_le (sq_nonneg _))
    | mean => exact hnorm _ hmean ((Finset.sum_eq_zero fun r _ ↦
        absurd (lt_of_lt_of_eq r.isLt (by simp)) (Nat.not_lt_zero _)).trans_le (sq_nonneg _))
    | mome => exact hnorm _ hmome ((Finset.sum_eq_zero fun r _ ↦
        absurd (lt_of_lt_of_eq r.isLt (by simp)) (Nat.not_lt_zero _)).trans_le (sq_nonneg _))
    | sinLower m => exact hnorm _ (hsin m).1 ((Finset.sum_eq_zero fun r _ ↦
        absurd (lt_of_lt_of_eq r.isLt (by simp)) (Nat.not_lt_zero _)).trans_le (sq_nonneg _))
    | sinUpper m => exact hnorm _ (hsin m).2 ((Finset.sum_eq_zero fun r _ ↦
        absurd (lt_of_lt_of_eq r.isLt (by simp)) (Nat.not_lt_zero _)).trans_le (sq_nonneg _))
    | ckbnd1 k => exact hnorm _ (hcd k).1 ((Finset.sum_eq_zero fun r _ ↦
        absurd (lt_of_lt_of_eq r.isLt (by simp)) (Nat.not_lt_zero _)).trans_le (sq_nonneg _))
    | dkbnd1 k => exact hnorm _ (hcd k).2 ((Finset.sum_eq_zero fun r _ ↦
        absurd (lt_of_lt_of_eq r.isLt (by simp)) (Nat.not_lt_zero _)).trans_le (sq_nonneg _))
    | c1bnd i => exact hnorm _ (hcd1 i).1 ((Finset.sum_eq_zero fun r _ ↦
        absurd (lt_of_lt_of_eq r.isLt (by simp)) (Nat.not_lt_zero _)).trans_le (sq_nonneg _))
    | d1bnd i => exact hnorm _ (hcd1 i).2 ((Finset.sum_eq_zero fun r _ ↦
        absurd (lt_of_lt_of_eq r.isLt (by simp)) (Nat.not_lt_zero _)).trans_le (sq_nonneg _))
    | ep1 m => exact hnorm _ (hep1 m).1 ((Finset.sum_eq_zero fun r _ ↦
        absurd (lt_of_lt_of_eq r.isLt (by simp)) (Nat.not_lt_zero _)).trans_le (sq_nonneg _))
    | del1 m => exact hnorm _ (hep1 m).2 ((Finset.sum_eq_zero fun r _ ↦
        absurd (lt_of_lt_of_eq r.isLt (by simp)) (Nat.not_lt_zero _)).trans_le (sq_nonneg _))
    | cosup => exact hnorm _ hcosup ((Finset.sum_eq_zero fun r _ ↦
        absurd (lt_of_lt_of_eq r.isLt (by simp)) (Nat.not_lt_zero _)).trans_le (sq_nonneg _))
  have hy_nonneg : ∀ e : Fin (paperPrimalDim N T R),
      0 ≤ elimDualMultiplier (paperBlockDim N T R) (paperPhi N T R) (paperA N T R) (paperC N T R)
        (paperElimIdx N T R) (dualToVecZ P) (dualToVecY P) e := by
    rw [forall_fin_paperPrimalDim_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [elimDualMultiplier_zero]; exact hy0
    · intro j; rw [elimDualMultiplier_wbnd2]; exact hyw j
    · intro j; rw [elimDualMultiplier_vbnd2]; exact hyv j
    · intro k; rw [elimDualMultiplier_ckbnd2]; exact hyc k
    · intro k; rw [elimDualMultiplier_dkbnd2]; exact hyd k
    · intro m; rw [elimDualMultiplier_ep2]; exact hye m
    · intro m; rw [elimDualMultiplier_del2]; exact hydel m
  have hwd := elim_socp_weak_duality (paperElimIdx_inj N T R) (paperBlockDim_paperElimIdx N T R)
    (paperC_paperElimIdx_self_ne_zero N T R) (fun j j' hj ↦ paperC_paperElimIdx_ne N T R hj)
    hx hcone hy_nonneg
  rwa [elim_dual_obj_eq_dualSOCPObj, paperPhi_dotProduct_fullConvexPointToVec] at hwd

/-- Weak duality against `fullConvexOpt` when a primal-feasible point exists. -/
theorem dualSOCPObj_le_fullConvexOpt {N T R : ℕ} (hN : 0 < N) (hR : 1 ≤ R) (hRT : R ≤ T)
    {h₁ h₂ p₁ p₂ q₁ q₂ : ℝ}
    (hne : ∃ p : FullConvexPoint N T R, IsFullConvexFeasible N T R h₁ h₂ p₁ p₂ q₁ q₂ p)
    {P : DualSOCPPoint N T R} (hP : IsDualSOCPFeasible N T R P) :
    dualSOCPObj N T R h₁ h₂ p₁ p₂ q₁ q₂ P ≤ fullConvexOpt N T R h₁ h₂ p₁ p₂ q₁ q₂ := by
  obtain ⟨p₀, hp₀⟩ := hne
  rw [fullConvexOpt_def]
  refine le_csInf ⟨p₀.omega, p₀, hp₀, rfl⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  exact dualSOCPObj_le_omega_of_feasible hN hR hRT hp hP

/-- Any primal-feasible point `p` bounds the set of feasible dual objectives from above. -/
theorem bddAbove_dualSOCPOpt_set_of_primalFeasible {N T R : ℕ} (hN : 0 < N) (hR : 1 ≤ R)
    (hRT : R ≤ T) {h₁ h₂ p₁ p₂ q₁ q₂ : ℝ} {p : FullConvexPoint N T R}
    (hp : IsFullConvexFeasible N T R h₁ h₂ p₁ p₂ q₁ q₂ p) :
    BddAbove {v : ℝ | ∃ P : DualSOCPPoint N T R,
      IsDualSOCPFeasible N T R P ∧ dualSOCPObj N T R h₁ h₂ p₁ p₂ q₁ q₂ P = v} :=
  ⟨p.omega, by rintro _ ⟨P, hP, rfl⟩; exact dualSOCPObj_le_omega_of_feasible hN hR hRT hp hP⟩

/-- For any dual-feasible `P`, `dualSOCPObj ≤ dualSOCPOpt` whenever a primal-feasible point
exists. -/
theorem dualSOCPObj_le_dualSOCPOpt_of_primalFeasible {N T R : ℕ} (hN : 0 < N) (hR : 1 ≤ R)
    (hRT : R ≤ T) {h₁ h₂ p₁ p₂ q₁ q₂ : ℝ}
    (hne : ∃ p : FullConvexPoint N T R, IsFullConvexFeasible N T R h₁ h₂ p₁ p₂ q₁ q₂ p)
    {P : DualSOCPPoint N T R} (hP : IsDualSOCPFeasible N T R P) :
    dualSOCPObj N T R h₁ h₂ p₁ p₂ q₁ q₂ P ≤ dualSOCPOpt N T R h₁ h₂ p₁ p₂ q₁ q₂ := by
  obtain ⟨p₀, hp₀⟩ := hne
  exact le_csSup (bddAbove_dualSOCPOpt_set_of_primalFeasible hN hR hRT hp₀) ⟨P, hP, rfl⟩

/-- Weak duality between optimal values: `dualSOCPOpt ≤ fullConvexOpt` whenever `0 < N`,
`1 ≤ R ≤ T`, and the primal convex program is feasible. -/
theorem dualSOCPOpt_le_fullConvexOpt {N T R : ℕ} (hN : 0 < N) (hR : 1 ≤ R) (hRT : R ≤ T)
    {h₁ h₂ p₁ p₂ q₁ q₂ : ℝ}
    (hne : ∃ p : FullConvexPoint N T R, IsFullConvexFeasible N T R h₁ h₂ p₁ p₂ q₁ q₂ p)
    (hneD : ∃ P : DualSOCPPoint N T R, IsDualSOCPFeasible N T R P) :
    dualSOCPOpt N T R h₁ h₂ p₁ p₂ q₁ q₂ ≤ fullConvexOpt N T R h₁ h₂ p₁ p₂ q₁ q₂ := by
  obtain ⟨P₀, hP₀⟩ := hneD
  rw [dualSOCPOpt_def]
  refine csSup_le ⟨_, P₀, hP₀, rfl⟩ ?_
  rintro _ ⟨P, hP, rfl⟩
  exact dualSOCPObj_le_fullConvexOpt hN hR hRT hne hP

/-- Any dual-feasible point `P` directly gives a lower bound on `overlapSupNorm f` for any
admissible density `f` whose `(E(M), c_1, d_1)` parameters lie in `[h₁, h₂] × [p₁, p₂] × [q₁, q₂]`
with `0 ≤ h₁` and `0 ≤ p₁`. -/
theorem dualSOCPObj_le_overlapSupNorm {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {N T R : ℕ} (hN : 0 < N) (hR : 1 ≤ R) (hRT : R ≤ T) {h₁ h₂ p₁ p₂ q₁ q₂ : ℝ}
    (hh₁0 : 0 ≤ h₁) (hh₁ : h₁ ≤ meanOverlap (overlapFunction f))
    (hh₂ : meanOverlap (overlapFunction f) ≤ h₂) (hp₁0 : 0 ≤ p₁)
    (hp₁ : p₁ ≤ cosCoeff1 f 1) (hp₂ : cosCoeff1 f 1 ≤ p₂) (hq₁ : q₁ ≤ sinCoeff1 f 1)
    (hq₂ : sinCoeff1 f 1 ≤ q₂) {P : DualSOCPPoint N T R} (hP : IsDualSOCPFeasible N T R P) :
    dualSOCPObj N T R h₁ h₂ p₁ p₂ q₁ q₂ P ≤ overlapSupNorm f := by
  have hp := isFullConvexFeasible_of_admissible hf hN hR hRT hh₁0 hh₁ hh₂ hp₁0 hp₁ hp₂ hq₁ hq₂
  exact (dualSOCPObj_le_omega_of_feasible hN hR hRT hp hP).trans_eq
    (admissibleToFullConvexPoint_omega f N T R)

/-- Optimal dual bound on `overlapSupNorm f` for any admissible density `f` in the box. -/
theorem dualSOCPOpt_le_overlapSupNorm {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {N T R : ℕ} (hN : 0 < N) (hR : 1 ≤ R) (hRT : R ≤ T) {h₁ h₂ p₁ p₂ q₁ q₂ : ℝ}
    (hh₁0 : 0 ≤ h₁) (hh₁ : h₁ ≤ meanOverlap (overlapFunction f))
    (hh₂ : meanOverlap (overlapFunction f) ≤ h₂) (hp₁0 : 0 ≤ p₁)
    (hp₁ : p₁ ≤ cosCoeff1 f 1) (hp₂ : cosCoeff1 f 1 ≤ p₂) (hq₁ : q₁ ≤ sinCoeff1 f 1)
    (hq₂ : sinCoeff1 f 1 ≤ q₂)
    (hneD : ∃ P : DualSOCPPoint N T R, IsDualSOCPFeasible N T R P) :
    dualSOCPOpt N T R h₁ h₂ p₁ p₂ q₁ q₂ ≤ overlapSupNorm f :=
  (dualSOCPOpt_le_fullConvexOpt hN hR hRT
      ⟨_, isFullConvexFeasible_of_admissible hf hN hR hRT hh₁0 hh₁ hh₂ hp₁0 hp₁ hp₂ hq₁ hq₂⟩
      hneD).trans
    (fullConvexOpt_le_overlapSupNorm hf hN hR hRT hh₁0 hh₁ hh₂ hp₁0 hp₁ hp₂ hq₁ hq₂)

end Papers.arxiv_2201_05704
