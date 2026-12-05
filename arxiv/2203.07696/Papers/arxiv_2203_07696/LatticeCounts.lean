/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Filonov, Michael Levitin, Iosif
   Polterovich, David A. Sher, "Pólya’s conjecture for Euclidean balls", arXiv:2203.07696 (v4),
   https://arxiv.org/abs/2203.07696, DOI: https://doi.org/10.1007/s00222-023-01198-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Papers.arxiv_2203_07696.PhaseBounds
public import Papers.arxiv_2203_07696.RationalCert

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2203_07696.ConvexDirichlet
import Papers.arxiv_2203_07696.ConvexNeumann

/-!
# Weighted Lattice-Point Bounds and Dimension Reduction (`arXiv:2203.07696v4`)

Analytical and certified weighted shifted-lattice counting inequalities from Sections 4, 6, 7, and 8
of N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher, *Pólya's conjecture for Euclidean balls*
(`arXiv:2203.07696v4`):

1. **Planar Dirichlet lattice-count bound (Section 4)**:
   `dirichletLatticeCount_two_eq_floor_add_two_mul_sum`,
   `dirichletLatticeCount_two_lt_sq_div_four`, and
   `dirichletLatticeCount_two_lt_unitBallWeylTerm` proving $P^{\mathrm{D}}_2(\lambda) < W_2(\lambda)
   = \lambda^2 / 4$ for all $\lambda > 0$.
2. **Dimension reduction and step-function antiderivative bounds (Section 7)**:
   `shiftedDirichletSubcount` ($\tilde{\mathcal{P}}^{\mathrm{D}}_r(\lambda)$), the dimension
   reduction formulas `dirichletLatticeCount_eq_sum_choose_shifted` and
   `dirichletLatticeCount_eq_int_floor_sum_choose_shifted`, the shifted Pochhammer polynomial
   `risingFactorialPoch` ($\Pi_n(x)$), the piecewise-constant binomial profile `stepFuncD`
   ($f_d(t)$) and its antiderivative `stepAntiderivD` ($F_d(z)$), the exact closed forms of
   $F_d(z)$, the AM–GM polynomial majorant `stepAntiderivD_le` ($F_d(z) \le z^{d - 1} / (d - 1)!$),
   and the product-integral comparison `integral_mul_le_integral_deriv_mul`.
3. **Higher-dimensional and general Dirichlet lattice-count bounds (Sections 4 and 7)**:
   `shiftedDirichletSubcount_lt_two_mul_integral`,
   `shiftedDirichletSubcount_le_two_mul_integral`,
   `dirichletLatticeCount_lt_unitBallWeylTerm_of_three_le`, and the unified bound
   `dirichletLatticeCount_lt_unitBallWeylTerm` for all $d \ge 2$ and $\lambda > 0$.
4. **Planar Neumann remainder bounds, certified gap closure, and low-frequency sharpness
   (Sections 4, 6, and 8)**:
   `neumannRemainderR2` ($R_2(\lambda)$), `neumannLatticeCount2D_gt_add_R2`,
   `neumannRemainderR2_nonneg_of_Lambda1_le`,
   `unitBallWeylTerm_two_lt_neumannLatticeCount2D_of_Lambda1_le`, the exact bridge
   `neumannLatticeCount2D_eq_rawNeumannLatticeSum`, the certified interval enclosures
   `unitBallWeylTerm_two_lt_neumannLatticeCount2D_of_mem_Icc` and
   `unitBallWeylTerm_two_lt_neumannLatticeCount2D_of_mem_Ioo`, the full high-frequency bound
   `unitBallWeylTerm_two_lt_neumannLatticeCount2D_of_gt_Lambda0` for all $\lambda > \Lambda_0$,
   and low-frequency vanishing `neumannLatticeCount2D_eq_zero_of_lt_pi_div_four`.

## Main declarations

* `Papers.arxiv_2203_07696.dirichletLatticeCount_two_eq_floor_add_two_mul_sum`,
  `Papers.arxiv_2203_07696.dirichletLatticeCount_two_lt_sq_div_four`,
  `Papers.arxiv_2203_07696.dirichletLatticeCount_two_lt_unitBallWeylTerm`.
* `Papers.arxiv_2203_07696.shiftedDirichletSubcount`,
  `Papers.arxiv_2203_07696.dirichletLatticeCount_eq_sum_choose_shifted`,
  `Papers.arxiv_2203_07696.dirichletLatticeCount_eq_int_floor_sum_choose_shifted`.
* `Papers.arxiv_2203_07696.risingFactorialPoch`, `Papers.arxiv_2203_07696.stepFuncD`,
  `Papers.arxiv_2203_07696.stepAntiderivD`, `Papers.arxiv_2203_07696.stepAntiderivD_eq_of_ge`,
  `Papers.arxiv_2203_07696.stepAntiderivD_eq_risingFactorialPoch`,
  `Papers.arxiv_2203_07696.stepAntiderivD_le`,
  `Papers.arxiv_2203_07696.integral_mul_le_integral_deriv_mul`.
* `Papers.arxiv_2203_07696.shiftedDirichletSubcount_lt_two_mul_integral`,
  `Papers.arxiv_2203_07696.shiftedDirichletSubcount_le_two_mul_integral`,
  `Papers.arxiv_2203_07696.dirichletLatticeCount_lt_unitBallWeylTerm_of_three_le`,
  `Papers.arxiv_2203_07696.dirichletLatticeCount_lt_unitBallWeylTerm`.
* `Papers.arxiv_2203_07696.neumannRemainderR2`,
  `Papers.arxiv_2203_07696.neumannLatticeCount2D_gt_add_R2`,
  `Papers.arxiv_2203_07696.neumannRemainderR2_nonneg_of_Lambda1_le`,
  `Papers.arxiv_2203_07696.unitBallWeylTerm_two_lt_neumannLatticeCount2D_of_Lambda1_le`,
  `Papers.arxiv_2203_07696.neumannLatticeCount2D_eq_rawNeumannLatticeSum`,
  `Papers.arxiv_2203_07696.unitBallWeylTerm_two_lt_neumannLatticeCount2D_of_mem_Icc`,
  `Papers.arxiv_2203_07696.unitBallWeylTerm_two_lt_neumannLatticeCount2D_of_mem_Ioo`,
  `Papers.arxiv_2203_07696.unitBallWeylTerm_two_lt_neumannLatticeCount2D_of_gt_Lambda0`,
  `Papers.arxiv_2203_07696.neumannLatticeCount2D_eq_zero_of_lt_pi_div_four`.

## Source correspondence

Corresponds to `polya_balls_journal_arXiv_v4.tex`:
* `\label{thm:count1}`, `\label{eq:ptD2}`:
  `dirichletLatticeCount_two_lt_unitBallWeylTerm`, `dirichletLatticeCount_two_lt_sq_div_four`.
* `\label{thm:dreduction}`, `\label{eq:dred}`, `\label{eq:PNDtilde}`:
  `shiftedDirichletSubcount`, `dirichletLatticeCount_eq_sum_choose_shifted`,
  `dirichletLatticeCount_eq_int_floor_sum_choose_shifted`.
* `\label{eq:fd0}`, `\label{eq:Fd1}`, `\label{eq:Fbounds}`:
  `risingFactorialPoch`, `stepFuncD`, `stepAntiderivD`, `stepAntiderivD_eq_of_ge`,
  `stepAntiderivD_eq_risingFactorialPoch`, `stepAntiderivD_le`.
* `\label{lem:prodint}`, `\label{eq:fgprod}`:
  `integral_mul_le_integral_deriv_mul`.
* `\label{thm:count2}`, `\label{eq:Pbounds}`, `\label{eq:PDdbound1}`, `\label{eq:PDdbound2}`:
  `dirichletLatticeCount_lt_unitBallWeylTerm_of_three_le`,
  `dirichletLatticeCount_lt_unitBallWeylTerm`.
* `\label{prop:NlambdaNbound}`, `\label{eq:PtNR2}`:
  `neumannRemainderR2`, `neumannLatticeCount2D_gt_add_R2`.
* `\label{prop:R2}`:
  `neumannRemainderR2_nonneg_of_Lambda1_le`.
* `\label{thm:count3}`:
  `unitBallWeylTerm_two_lt_neumannLatticeCount2D_of_Lambda1_le`.
* `\label{thm:count4}`, `\label{eq:PboundsN}`, `\label{eq:Nboundneeded}`, line 819:
  `neumannLatticeCount2D_eq_rawNeumannLatticeSum`,
  `unitBallWeylTerm_two_lt_neumannLatticeCount2D_of_mem_Icc`,
  `unitBallWeylTerm_two_lt_neumannLatticeCount2D_of_mem_Ioo`,
  `unitBallWeylTerm_two_lt_neumannLatticeCount2D_of_gt_Lambda0`,
  `neumannLatticeCount2D_eq_zero_of_lt_pi_div_four`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_07696

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff Topology

/-! ### 1. Planar Dirichlet Lattice-Count Bound -/

section PlanarDirichlet

/-- Expanded planar Dirichlet floor-sum representation separating $m = 0$ and $m \ge 1$ for
$\lambda \ge 0$:
$$P^{\mathrm{D}}_2(\lambda) = \lfloor G_\lambda(0) + 1 / 4 \rfloor +
  2 \sum_{m = 1}^{\lfloor \lambda \rfloor} \lfloor G_\lambda(m) + 1 / 4 \rfloor.$$ -/
theorem dirichletLatticeCount_two_eq_floor_add_two_mul_sum {lam : ℝ} (hlam : 0 ≤ lam) :
    dirichletLatticeCount 2 lam =
      ⌊latticePhase lam 0 + 1 / 4⌋₊ +
        2 * ∑ m ∈ Finset.Icc 1 ⌊lam⌋₊, ⌊latticePhase lam (m : ℝ) + 1 / 4⌋₊ := by
  rw [dirichletLatticeCount_eq_sum_floor le_rfl lam]
  have hnlt : ¬(lam < ((2 : ℕ) : ℝ) / 2 - 1) := by norm_num; linarith
  have htop : lam - ((2 : ℕ) : ℝ) / 2 + 1 = lam := by norm_num
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnlt, htop, dirichletShift_def]
  have hsplit : Finset.Icc 0 ⌊lam⌋₊ = insert 0 (Finset.Icc 1 ⌊lam⌋₊) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp), sphericalMultiplicity_zero, one_mul]
  have h0 : ((0 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) / 2 - 1 = 0 := by norm_num
  rw [h0]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [sphericalMultiplicity_two_pos (Finset.mem_Icc.mp hm).1]
  have hm_eq : (m : ℝ) + ((2 : ℕ) : ℝ) / 2 - 1 = (m : ℝ) := by norm_num
  rw [hm_eq]

/-- Strict planar Dirichlet lattice-count bound $P^{\mathrm{D}}_2(\lambda) < \lambda^2 / 4$ for
every $\lambda > 0$. -/
theorem dirichletLatticeCount_two_lt_sq_div_four {lam : ℝ} (hlam : 0 < lam) :
    (dirichletLatticeCount 2 lam : ℝ) < lam ^ 2 / 4 := by
  have hsum := dirichletLatticeCount_two_eq_floor_add_two_mul_sum hlam.le
  have hlt := dirichlet_convex_lattice_sum_lt (b := lam) (g := latticePhase lam) hlam
    (fun z _ ↦ latticePhase_nonneg lam z)
    ((antitoneOn_latticePhase lam).mono Set.Icc_subset_Ici_self)
    (convexOn_latticePhase lam)
    (latticePhase_pos le_rfl hlam)
    (latticePhase_self lam)
    (fun _ hz _ hw ↦ abs_latticePhase_sub_le hz.1 hw.1)
  rw [hsum]
  rw [integral_latticePhase hlam.le] at hlt
  linarith

/-- **Planar Dirichlet lattice-count bound**: for every $\lambda > 0$,
$$P^{\mathrm{D}}_2(\lambda) < W_2(\lambda).$$ -/
theorem dirichletLatticeCount_two_lt_unitBallWeylTerm {lam : ℝ} (hlam : 0 < lam) :
    (dirichletLatticeCount 2 lam : ℝ) < unitBallWeylTerm 2 lam := by
  rw [unitBallWeylTerm_two]
  exact dirichletLatticeCount_two_lt_sq_div_four hlam

end PlanarDirichlet

/-! ### 2. Dimension Reduction Formula -/

section DimensionReduction

/-- Shifted two-dimensional Dirichlet subcount
$\tilde{\mathcal{P}}^{\mathrm{D}}_r(\lambda) = \lfloor G_\lambda(r) + 1 / 4 \rfloor +
2 \sum_{j = 1}^{\lfloor \lambda - r \rfloor} \lfloor G_\lambda(j + r) + 1 / 4 \rfloor$ for
$r \in [0, \lambda]$ (extended by `0` outside $[0, \lambda]$). -/
def shiftedDirichletSubcount (r lam : ℝ) : ℕ :=
  if 0 ≤ r ∧ r ≤ lam then
    ⌊latticePhase lam r + 1 / 4⌋₊ +
      2 * ∑ j ∈ Finset.Icc 1 ⌊lam - r⌋₊, ⌊latticePhase lam ((j : ℝ) + r) + 1 / 4⌋₊
  else 0

/-- Unfolding formula for `shiftedDirichletSubcount`. -/
theorem shiftedDirichletSubcount_def (r lam : ℝ) :
    shiftedDirichletSubcount r lam =
      if 0 ≤ r ∧ r ≤ lam then
        ⌊latticePhase lam r + 1 / 4⌋₊ +
          2 * ∑ j ∈ Finset.Icc 1 ⌊lam - r⌋₊, ⌊latticePhase lam ((j : ℝ) + r) + 1 / 4⌋₊
      else 0 :=
  rfl

/-- Explicit floor-sum formula for `shiftedDirichletSubcount r lam` on $r \in [0, \lambda]$. -/
theorem shiftedDirichletSubcount_of_mem_Icc {r lam : ℝ} (hr : r ∈ Set.Icc 0 lam) :
    shiftedDirichletSubcount r lam =
      ⌊latticePhase lam r + 1 / 4⌋₊ +
        2 * ∑ j ∈ Finset.Icc 1 ⌊lam - r⌋₊, ⌊latticePhase lam ((j : ℝ) + r) + 1 / 4⌋₊ := by
  simp [shiftedDirichletSubcount_def, hr.1, hr.2]

@[simp, grind =]
theorem shiftedDirichletSubcount_of_lt_zero {r : ℝ} (hr : r < 0) (lam : ℝ) :
    shiftedDirichletSubcount r lam = 0 := by
  rw [shiftedDirichletSubcount_def, ite_eq_right_iff]
  exact fun h ↦ absurd h.1 hr.not_ge

@[simp, grind =]
theorem shiftedDirichletSubcount_of_le {r lam : ℝ} (h : lam ≤ r) :
    shiftedDirichletSubcount r lam = 0 := by
  rw [shiftedDirichletSubcount_def]
  split_ifs with hr
  · have heq : r = lam := le_antisymm hr.2 h
    subst heq
    rw [latticePhase_self, zero_add, sub_self, Nat.floor_zero,
      Nat.floor_eq_zero.mpr (by norm_num : (1 : ℝ) / 4 < 1)]
    simp
  · rfl

/-- For every $r \ge 0$ and all $\lambda \in \mathbb{R}$, `shiftedDirichletSubcount r lam` agrees
with the unguarded floor sum because both vanish when $\lambda \le r$. -/
theorem shiftedDirichletSubcount_of_nonneg {r : ℝ} (hr : 0 ≤ r) (lam : ℝ) :
    shiftedDirichletSubcount r lam =
      ⌊latticePhase lam r + 1 / 4⌋₊ +
        2 * ∑ j ∈ Finset.Icc 1 ⌊lam - r⌋₊, ⌊latticePhase lam ((j : ℝ) + r) + 1 / 4⌋₊ := by
  by_cases hrl : r ≤ lam
  · exact shiftedDirichletSubcount_of_mem_Icc ⟨hr, hrl⟩
  · have hlt : lam < r := not_le.mp hrl
    rw [shiftedDirichletSubcount_of_le hlt.le, latticePhase_of_gt hlt, zero_add,
      Nat.floor_of_nonpos (by linarith : lam - r ≤ 0),
      Nat.floor_eq_zero.mpr (by norm_num : (1 : ℝ) / 4 < 1)]
    simp

@[simp, grind =]
theorem shiftedDirichletSubcount_zero_left (lam : ℝ) :
    shiftedDirichletSubcount 0 lam = dirichletLatticeCount 2 lam := by
  by_cases hlam : 0 ≤ lam
  · rw [shiftedDirichletSubcount_of_mem_Icc ⟨le_rfl, hlam⟩,
      dirichletLatticeCount_two_eq_floor_add_two_mul_sum hlam, sub_zero]
    simp_rw [add_zero]
  · rw [shiftedDirichletSubcount_of_le (not_le.mp hlam).le,
      dirichletLatticeCount_eq_sum_floor le_rfl lam, ite_eq_left_iff.mpr]
    intro h
    linarith [not_le.mp hlam]

/-- Non-vacuity witness: `shiftedDirichletSubcount 0 3 > 0` while `shiftedDirichletSubcount 3 3 = 0`
on $\mathbb{R}$. -/
theorem shiftedDirichletSubcount_pos_and_eq_zero_witness :
    0 < shiftedDirichletSubcount 0 3 ∧ shiftedDirichletSubcount 3 3 = 0 := by
  refine ⟨?_, shiftedDirichletSubcount_of_le le_rfl⟩
  rw [shiftedDirichletSubcount_of_mem_Icc ⟨by norm_num, by norm_num⟩,
    latticePhase_zero (by norm_num)]
  have h1 : (1 : ℝ) ≤ 3 / Real.pi + 1 / 4 := by
    have hgt : (3 : ℝ) / 4 < 3 / Real.pi :=
      div_lt_div_of_pos_left (by norm_num) Real.pi_pos Real.pi_lt_four
    linarith
  exact lt_of_lt_of_le (Nat.floor_pos.mpr h1) (Nat.le_add_right _ _)

private lemma choose_add_two_mul_sum_eq_sphericalMultiplicity {d : ℕ} (hd : 3 ≤ d) (m : ℕ) :
    Nat.choose (m + d - 3) (d - 3) +
        2 * ∑ n ∈ Finset.range m, Nat.choose (n + d - 3) (d - 3) =
      sphericalMultiplicity d m := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  rcases m with _ | _ | e
  · simp
  · rw [sphericalMultiplicity_one (by omega)]
    simp only [Finset.range_one, Finset.sum_singleton, zero_add, Nat.add_sub_cancel,
      Nat.choose_self, show 1 + (k + 3) - 3 = k + 1 by omega, Nat.choose_succ_self_right]
  · simp only [Nat.add_sub_cancel, show ∀ n : ℕ, n + (k + 3) - 3 = n + k from fun _ ↦ by omega]
    have hsplit : (e + 1 + 1 + k).choose k +
          2 * ∑ n ∈ Finset.range (e + 1 + 1), (n + k).choose k =
        (∑ n ∈ Finset.range ((e + 2) + 1), (n + k).choose k) +
          ∑ n ∈ Finset.range ((e + 1) + 1), (n + k).choose k := by
      rw [show e + 1 + 1 = e + 2 from rfl,
        Finset.sum_range_succ (fun n ↦ (n + k).choose k) (e + 2)]
      ring
    rw [hsplit, Nat.sum_range_add_choose (e + 2) k, Nat.sum_range_add_choose (e + 1) k,
      sphericalMultiplicity_def]
    simp only [show 2 ≤ e + 1 + 1 by omega, ↓reduceIte,
      show e + 1 + 1 + (k + 3) - 1 = (e + k + 3) + 1 by omega,
      show e + 1 + 1 + (k + 3) - 3 = e + k + 2 by omega,
      show k + 3 - 1 = (k + 1) + 1 by omega,
      show e + 2 + k + 1 = e + k + 3 by omega,
      show e + 1 + k + 1 = e + k + 2 by omega]
    rw [Nat.choose_succ_succ (e + k + 3) (k + 1),
      show e + k + 3 = (e + k + 2) + 1 by omega,
      Nat.choose_succ_succ (e + k + 2) (k + 1)]
    dsimp only [Nat.succ_eq_add_one]
    omega

private lemma natFloor_sub_natCast_of_le {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≤ ⌊x⌋₊) :
    ⌊x - (n : ℝ)⌋₊ = ⌊x⌋₊ - n := by
  have hn_le_x : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn).trans (Nat.floor_le hx)
  have hsub_nn : 0 ≤ x - (n : ℝ) := sub_nonneg.mpr hn_le_x
  apply le_antisymm
  · rw [← Nat.lt_succ_iff, Nat.floor_lt hsub_nn]
    have hlt := Nat.lt_floor_add_one x
    have hcast : (((⌊x⌋₊ - n).succ : ℕ) : ℝ) = (⌊x⌋₊ : ℝ) - (n : ℝ) + 1 := by
      rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_sub hn, Nat.cast_one]
    linarith
  · refine Nat.le_floor ?_
    rw [Nat.cast_sub hn]
    linarith [Nat.floor_le hx]

/-- **Dimension reduction formula**: for every dimension $d \ge 3$ and spectral parameter
$\lambda \in \mathbb{R}$,
$$P^{\mathrm{D}}_d(\lambda) = \sum_{n = 0}^{\lfloor \lambda - d / 2 + 1 \rfloor_+}
  \binom{n + d - 3}{d - 3} \tilde{\mathcal{P}}^{\mathrm{D}}_{n + d / 2 - 1}(\lambda).$$ -/
theorem dirichletLatticeCount_eq_sum_choose_shifted {d : ℕ} (hd : 3 ≤ d) (lam : ℝ) :
    dirichletLatticeCount d lam =
      ∑ n ∈ Finset.Icc 0 ⌊lam - (d : ℝ) / 2 + 1⌋₊,
        Nat.choose (n + d - 3) (d - 3) *
          shiftedDirichletSubcount ((n : ℝ) + (d : ℝ) / 2 - 1) lam := by
  rw [dirichletLatticeCount_eq_sum_floor (by omega) lam]
  split_ifs with hlt
  · have htop0 : ⌊lam - (d : ℝ) / 2 + 1⌋₊ = 0 :=
      Nat.floor_of_nonpos (by linarith : lam - (d : ℝ) / 2 + 1 ≤ 0)
    rw [htop0]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_zero, zero_add]
    rw [shiftedDirichletSubcount_of_le (by linarith), mul_zero]
  · have htop_nn : 0 ≤ lam - (d : ℝ) / 2 + 1 := by linarith
    set M : ℕ := ⌊lam - (d : ℝ) / 2 + 1⌋₊
    set a : ℕ → ℕ := fun m ↦ ⌊latticePhase lam ((m : ℝ) + (d : ℝ) / 2 - 1) + 1 / 4⌋₊
    set c : ℕ → ℕ := fun n ↦ Nat.choose (n + d - 3) (d - 3)
    have hd_ge : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hsub_eq : ∀ n ∈ Finset.Icc 0 M,
        shiftedDirichletSubcount ((n : ℝ) + (d : ℝ) / 2 - 1) lam =
          a n + 2 * ∑ m ∈ Finset.Icc (n + 1) M, a m := by
      intro n hn
      have hn_le : n ≤ M := (Finset.mem_Icc.mp hn).2
      have hnR_le : (n : ℝ) ≤ lam - (d : ℝ) / 2 + 1 :=
        (Nat.cast_le.mpr hn_le).trans (Nat.floor_le htop_nn)
      have hr_mem : (n : ℝ) + (d : ℝ) / 2 - 1 ∈ Set.Icc 0 lam :=
        ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith⟩
      rw [shiftedDirichletSubcount_of_mem_Icc hr_mem]
      have hrem : lam - ((n : ℝ) + (d : ℝ) / 2 - 1) = (lam - (d : ℝ) / 2 + 1) - (n : ℝ) := by
        ring
      have hfl : ⌊lam - ((n : ℝ) + (d : ℝ) / 2 - 1)⌋₊ = M - n := by
        rw [hrem]
        exact natFloor_sub_natCast_of_le htop_nn hn_le
      rw [hfl]
      congr 2
      refine Finset.sum_nbij (fun j ↦ n + j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        omega
      · intro j₁ _ j₂ _ h
        dsimp only at h
        omega
      · intro m hm
        simp only [Set.mem_image, Finset.mem_coe, Finset.mem_Icc] at hm ⊢
        exact ⟨m - n, ⟨by omega, by omega⟩, by omega⟩
      · intro j _
        dsimp only [a]
        congr 3
        rw [Nat.cast_add]
        ring
    have hrhs : ∑ n ∈ Finset.Icc 0 M,
          c n * shiftedDirichletSubcount ((n : ℝ) + (d : ℝ) / 2 - 1) lam =
        ∑ m ∈ Finset.Icc 0 M,
          (c m + 2 * ∑ n ∈ Finset.range m, c n) * a m := by
      calc ∑ n ∈ Finset.Icc 0 M,
            c n * shiftedDirichletSubcount ((n : ℝ) + (d : ℝ) / 2 - 1) lam
          = ∑ n ∈ Finset.Icc 0 M, (c n * a n + ∑ m ∈ Finset.Icc (n + 1) M, 2 * c n * a m) := by
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [hsub_eq n hn, mul_add, ← mul_assoc, mul_comm (c n) 2, Finset.mul_sum]
        _ = (∑ m ∈ Finset.Icc 0 M, c m * a m) +
            ∑ n ∈ Finset.Icc 0 M, ∑ m ∈ Finset.Icc (n + 1) M, 2 * c n * a m :=
            Finset.sum_add_distrib
        _ = (∑ m ∈ Finset.Icc 0 M, c m * a m) +
            ∑ m ∈ Finset.Icc 0 M, ∑ n ∈ Finset.range m, 2 * c n * a m := by
            congr 1
            rw [Finset.sum_sigma' (Finset.Icc 0 M) (fun n ↦ Finset.Icc (n + 1) M),
              Finset.sum_sigma' (Finset.Icc 0 M) (fun m ↦ Finset.range m)]
            refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
            · rintro ⟨n, m⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp ⊢
              omega
            · intro p₁ _ p₂ _ h
              cases p₁; cases p₂
              injection h with h1 h2
              subst h1 h2; rfl
            · rintro ⟨m, n⟩ hq
              simp only [Set.mem_image, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc,
                Finset.mem_range] at hq ⊢
              refine ⟨⟨n, m⟩, ?_, rfl⟩
              dsimp only
              exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        _ = ∑ m ∈ Finset.Icc 0 M, (c m + 2 * ∑ n ∈ Finset.range m, c n) * a m := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have hmul : ∑ n ∈ Finset.range m, 2 * c n * a m =
                (2 * ∑ n ∈ Finset.range m, c n) * a m := by
              rw [Finset.mul_sum, Finset.sum_mul]
            rw [hmul, add_mul]
    rw [hrhs, dirichletShift_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [c, a]
    rw [choose_add_two_mul_sum_eq_sphericalMultiplicity hd m]

/-- `Int.floor` formulation of the dimension reduction formula valid across all
$\lambda \in \mathbb{R}$, where the index set is empty whenever $\lambda < d / 2 - 1$:
$$P^{\mathrm{D}}_d(\lambda) = \sum_{n = 0}^{\lfloor \lambda - d / 2 + 1 \rfloor}
  \binom{n + d - 3}{d - 3} \tilde{\mathcal{P}}^{\mathrm{D}}_{n + d / 2 - 1}(\lambda).$$ -/
theorem dirichletLatticeCount_eq_int_floor_sum_choose_shifted {d : ℕ} (hd : 3 ≤ d) (lam : ℝ) :
    dirichletLatticeCount d lam =
      ∑ n ∈ Finset.Icc (0 : ℤ) ⌊lam - (d : ℝ) / 2 + 1⌋,
        Nat.choose (n.toNat + d - 3) (d - 3) *
          shiftedDirichletSubcount ((n : ℝ) + (d : ℝ) / 2 - 1) lam := by
  by_cases hlt : lam < (d : ℝ) / 2 - 1
  · rw [dirichletLatticeCount_eq_sum_floor (by omega) lam,
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    have hfl_neg : ⌊lam - (d : ℝ) / 2 + 1⌋ < 0 :=
      Int.floor_lt.mpr (by push_cast; linarith)
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  · rw [dirichletLatticeCount_eq_sum_choose_shifted hd lam]
    have htop_nn : 0 ≤ lam - (d : ℝ) / 2 + 1 := by linarith
    have hfl_eq : (⌊lam - (d : ℝ) / 2 + 1⌋₊ : ℤ) = ⌊lam - (d : ℝ) / 2 + 1⌋ :=
      (Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le htop_nn,
        by exact_mod_cast Nat.lt_floor_add_one (lam - (d : ℝ) / 2 + 1)⟩).symm
    refine Finset.sum_nbij (fun n : ℕ ↦ (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Icc] at hn ⊢
      exact ⟨Nat.cast_nonneg n, hfl_eq ▸ Nat.cast_le.mpr hn.2⟩
    · exact fun _ _ _ _ h ↦ Nat.cast_injective h
    · intro n hn
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_Icc, ← hfl_eq] at hn ⊢
      exact ⟨n.toNat, ⟨by omega, by omega⟩, by omega⟩
    · intro n _
      simp

end DimensionReduction

/-! ### 3. Step-Function Antiderivative Bounds and Product-Integral Comparison -/

section StepAntiderivativeAndComparison

/-- Shifted rising-factorial polynomial $\Pi_n(x) = \prod_{j = 1}^n (x + j)$. -/
def risingFactorialPoch (n : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 n, (x + (j : ℝ))

/-- Unfolding formula for `risingFactorialPoch`. -/
theorem risingFactorialPoch_def (n : ℕ) (x : ℝ) :
    risingFactorialPoch n x = ∏ j ∈ Finset.Icc 1 n, (x + (j : ℝ)) :=
  rfl

@[simp, grind =]
theorem risingFactorialPoch_zero (x : ℝ) : risingFactorialPoch 0 x = 1 := by
  simp [risingFactorialPoch_def]

/-- Recurrence $\Pi_{n + 1}(x) = \Pi_n(x) (x + n + 1)$. -/
theorem risingFactorialPoch_succ (n : ℕ) (x : ℝ) :
    risingFactorialPoch (n + 1) x = risingFactorialPoch n x * (x + ((n + 1 : ℕ) : ℝ)) := by
  rw [risingFactorialPoch_def, risingFactorialPoch_def]
  have hins : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hins, Finset.prod_insert (by simp), mul_comm]

/-- Strict positivity $0 < \Pi_n(x)$ for $x \ge 0$ and all $n \in \mathbb{N}$. -/
theorem risingFactorialPoch_pos {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 < risingFactorialPoch n x := by
  rw [risingFactorialPoch_def]
  refine Finset.prod_pos fun j hj ↦ ?_
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  linarith

/-- Nonnegativity $0 \le \Pi_n(x)$ for $x \ge 0$ and all $n \in \mathbb{N}$. -/
theorem risingFactorialPoch_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ risingFactorialPoch n x :=
  (risingFactorialPoch_pos hx n).le

/-- Exact binomial-Pochhammer identity $\binom{m + k}{k} = \Pi_k(m) / k!$. -/
theorem choose_add_eq_risingFactorialPoch_div_factorial (m k : ℕ) :
    (Nat.choose (m + k) k : ℝ) = risingFactorialPoch k (m : ℝ) / (Nat.factorial k : ℝ) := by
  have hmul : (Nat.choose (m + k) k : ℝ) * (Nat.factorial k : ℝ) =
      risingFactorialPoch k (m : ℝ) := by
    induction k with
    | zero => simp
    | succ j ih =>
      have hnat : Nat.choose (m + (j + 1)) (j + 1) * Nat.factorial (j + 1) =
          Nat.choose (m + j) j * Nat.factorial j * (m + (j + 1)) := by
        calc Nat.choose (m + (j + 1)) (j + 1) * Nat.factorial (j + 1)
            = (Nat.choose ((m + j) + 1) (j + 1) * (j + 1)) * Nat.factorial j := by
              rw [show m + (j + 1) = (m + j) + 1 by omega, Nat.factorial_succ]
              ring
          _ = (((m + j) + 1) * Nat.choose (m + j) j) * Nat.factorial j := by
              rw [← Nat.add_one_mul_choose_eq (m + j) j]
          _ = Nat.choose (m + j) j * Nat.factorial j * (m + (j + 1)) := by ring
      have hcast : (Nat.choose (m + (j + 1)) (j + 1) : ℝ) * (Nat.factorial (j + 1) : ℝ) =
          ((Nat.choose (m + j) j : ℝ) * (Nat.factorial j : ℝ)) *
            ((m : ℝ) + ((j + 1 : ℕ) : ℝ)) := by
        exact_mod_cast hnat
      rw [hcast, ih, risingFactorialPoch_succ]
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  exact hmul

/-- Piecewise-constant binomial step profile $f_d(t) = 0$ for $t < d / 2 - 1$ and
$f_d(t) = \binom{\lfloor t - d / 2 + 1 \rfloor_+ + d - 2}{d - 2}$ for $t \ge d / 2 - 1$. -/
def stepFuncD (d : ℕ) (t : ℝ) : ℝ :=
  if t < (d : ℝ) / 2 - 1 then 0
  else (Nat.choose (⌊t - (d : ℝ) / 2 + 1⌋₊ + d - 2) (d - 2) : ℝ)

/-- Unfolding formula for `stepFuncD`. -/
theorem stepFuncD_def (d : ℕ) (t : ℝ) :
    stepFuncD d t =
      if t < (d : ℝ) / 2 - 1 then 0
      else (Nat.choose (⌊t - (d : ℝ) / 2 + 1⌋₊ + d - 2) (d - 2) : ℝ) :=
  rfl

@[simp, grind =]
theorem stepFuncD_of_lt {d : ℕ} {t : ℝ} (ht : t < (d : ℝ) / 2 - 1) :
    stepFuncD d t = 0 := by
  simp [stepFuncD_def, ht]

/-- Binomial formula for `stepFuncD d t` when $t \ge d / 2 - 1$. -/
theorem stepFuncD_of_ge {d : ℕ} {t : ℝ} (ht : (d : ℝ) / 2 - 1 ≤ t) :
    stepFuncD d t = (Nat.choose (⌊t - (d : ℝ) / 2 + 1⌋₊ + d - 2) (d - 2) : ℝ) := by
  rw [stepFuncD_def, ite_eq_right_iff]
  exact fun h ↦ absurd h ht.not_gt

/-- Rising-factorial representation
$f_d(t) = \Pi_{d - 2}(\lfloor t - d / 2 + 1 \rfloor_+) / (d - 2)!$ for $d \ge 2$ and
$t \ge d / 2 - 1$. -/
theorem stepFuncD_eq_risingFactorialPoch_div_factorial {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht : (d : ℝ) / 2 - 1 ≤ t) :
    stepFuncD d t =
      risingFactorialPoch (d - 2) (⌊t - (d : ℝ) / 2 + 1⌋₊ : ℝ) /
        (Nat.factorial (d - 2) : ℝ) := by
  rw [stepFuncD_of_ge ht,
    show ⌊t - (d : ℝ) / 2 + 1⌋₊ + d - 2 = ⌊t - (d : ℝ) / 2 + 1⌋₊ + (d - 2) by omega,
    choose_add_eq_risingFactorialPoch_div_factorial]

/-- Global nonnegativity $0 \le f_d(t)$. -/
theorem stepFuncD_nonneg (d : ℕ) (t : ℝ) : 0 ≤ stepFuncD d t := by
  rw [stepFuncD_def]
  split_ifs
  · exact le_rfl
  · exact Nat.cast_nonneg _

/-- Global monotonicity of $t \mapsto f_d(t)$ on $\mathbb{R}$. -/
theorem monotone_stepFuncD (d : ℕ) : Monotone (stepFuncD d) := by
  intro t₁ t₂ ht
  by_cases h₁ : t₁ < (d : ℝ) / 2 - 1
  · rw [stepFuncD_of_lt h₁]
    exact stepFuncD_nonneg d t₂
  · have hge₁ : (d : ℝ) / 2 - 1 ≤ t₁ := not_lt.mp h₁
    have hge₂ : (d : ℝ) / 2 - 1 ≤ t₂ := hge₁.trans ht
    rw [stepFuncD_of_ge hge₁, stepFuncD_of_ge hge₂]
    refine Nat.cast_le.mpr (Nat.choose_le_choose (d - 2) ?_)
    have hfl : ⌊t₁ - (d : ℝ) / 2 + 1⌋₊ ≤ ⌊t₂ - (d : ℝ) / 2 + 1⌋₊ :=
      Nat.floor_mono (by linarith)
    omega

/-- Local integrability of `stepFuncD d` on $[0, \infty)$. -/
theorem locallyIntegrableOn_stepFuncD (d : ℕ) :
    LocallyIntegrableOn (stepFuncD d) (Set.Ici 0) :=
  (monotone_stepFuncD d).locallyIntegrable.locallyIntegrableOn (Set.Ici 0)

/-- Antiderivative $F_d(z) = \int_0^z f_d(t)\,dt$ of `stepFuncD d`. -/
def stepAntiderivD (d : ℕ) (z : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..z, stepFuncD d t

/-- Unfolding formula for `stepAntiderivD`. -/
theorem stepAntiderivD_def (d : ℕ) (z : ℝ) :
    stepAntiderivD d z = ∫ t in (0 : ℝ)..z, stepFuncD d t :=
  rfl

@[simp, grind =]
theorem stepAntiderivD_zero (d : ℕ) : stepAntiderivD d 0 = 0 := by
  simp [stepAntiderivD_def]

/-- Vanishing $F_d(z) = 0$ on the initial shadow interval $0 \le z \le d / 2 - 1$. -/
theorem stepAntiderivD_of_le {d : ℕ} {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ (d : ℝ) / 2 - 1) :
    stepAntiderivD d z = 0 := by
  rw [stepAntiderivD_def, intervalIntegral.integral_of_le hz0, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
  exact stepFuncD_of_lt (ht.2.trans_le hz)

/-- Exact binomial piecewise-linear closed form of $F_d(z)$ for $d \ge 3$ and $z \ge d / 2 - 1$:
with $m = \lfloor z - d / 2 + 1 \rfloor_+$,
$$F_d(z) = \binom{m + d - 2}{d - 1} +
  \left(z - m - \frac{d}{2} + 1\right) \binom{m + d - 2}{d - 2}.$$ -/
theorem stepAntiderivD_eq_of_ge {d : ℕ} (hd : 3 ≤ d) {z : ℝ} (hz : (d : ℝ) / 2 - 1 ≤ z) :
    let m : ℕ := ⌊z - (d : ℝ) / 2 + 1⌋₊
    stepAntiderivD d z =
      (Nat.choose (m + d - 2) (d - 1) : ℝ) +
        (z - (m : ℝ) - (d : ℝ) / 2 + 1) * (Nat.choose (m + d - 2) (d - 2) : ℝ) := by
  intro m
  set r₀ : ℝ := (d : ℝ) / 2 - 1
  have hr₀_nn : 0 ≤ r₀ := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [r₀]; linarith
  have hsub_nn : 0 ≤ z - r₀ := sub_nonneg.mpr hz
  have hm_eq : m = ⌊z - r₀⌋₊ := by
    dsimp only [m, r₀]
    congr 1; ring
  have hm_le : r₀ + (m : ℝ) ≤ z := by
    rw [hm_eq]; linarith [Nat.floor_le hsub_nn]
  have hz_lt : z < r₀ + (m : ℝ) + 1 := by
    rw [hm_eq]; linarith [Nat.lt_floor_add_one (z - r₀)]
  have hint : ∀ a b : ℝ, IntervalIntegrable (stepFuncD d) volume a b :=
    fun _ _ ↦ (monotone_stepFuncD d).intervalIntegrable
  have hsplit1 : stepAntiderivD d z =
      (∫ t in (0 : ℝ)..r₀, stepFuncD d t) +
        ((∫ t in r₀..(r₀ + (m : ℝ)), stepFuncD d t) +
          ∫ t in (r₀ + (m : ℝ))..z, stepFuncD d t) := by
    rw [stepAntiderivD_def,
      ← intervalIntegral.integral_add_adjacent_intervals (hint 0 r₀) (hint r₀ z),
      ← intervalIntegral.integral_add_adjacent_intervals (hint r₀ (r₀ + (m : ℝ)))
        (hint (r₀ + (m : ℝ)) z)]
  have h0 : ∫ t in (0 : ℝ)..r₀, stepFuncD d t = 0 := stepAntiderivD_of_le hr₀_nn le_rfl
  have hstep_sum : ∀ k : ℕ,
      ∫ t in r₀..(r₀ + (k : ℝ)), stepFuncD d t =
        (Nat.choose (k + d - 2) (d - 1) : ℝ) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.cast_zero, add_zero, intervalIntegral.integral_same, zero_add,
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    | succ j ih =>
      have hunit : ∫ t in (r₀ + (j : ℝ))..(r₀ + ((j + 1 : ℕ) : ℝ)), stepFuncD d t =
          (Nat.choose (j + d - 2) (d - 2) : ℝ) := by
        have hle_j : r₀ + (j : ℝ) ≤ r₀ + ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
        rw [intervalIntegral.integral_of_le hle_j, integral_Ioc_eq_integral_Ioo]
        have heq_on : Set.EqOn (stepFuncD d)
            (fun _ ↦ (Nat.choose (j + d - 2) (d - 2) : ℝ))
            (Set.Ioo (r₀ + (j : ℝ)) (r₀ + ((j + 1 : ℕ) : ℝ))) := fun t ht ↦ by
          have ht_ge : (d : ℝ) / 2 - 1 ≤ t := by
            have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
            dsimp only [r₀] at ht; linarith [ht.1]
          rw [stepFuncD_of_ge ht_ge]
          have hfl_t : ⌊t - (d : ℝ) / 2 + 1⌋₊ = j := by
            have h1 : (j : ℝ) ≤ t - (d : ℝ) / 2 + 1 := by dsimp only [r₀] at ht; linarith [ht.1]
            have h2 : t - (d : ℝ) / 2 + 1 < (j : ℝ) + 1 := by
              push_cast at ht; dsimp only [r₀] at ht; linarith [ht.2]
            exact le_antisymm
              (Nat.lt_succ_iff.mp ((Nat.floor_lt (by linarith [Nat.cast_nonneg (α := ℝ) j])).mpr
                (by simpa [Nat.cast_add, Nat.cast_one] using h2)))
              (Nat.le_floor h1)
          rw [hfl_t]
        rw [setIntegral_congr_fun measurableSet_Ioo heq_on, setIntegral_const, smul_eq_mul,
          Real.volume_real_Ioo, max_eq_left (by push_cast; linarith)]
        push_cast; ring
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint r₀ (r₀ + (j : ℝ)))
        (hint (r₀ + (j : ℝ)) (r₀ + ((j + 1 : ℕ) : ℝ))), ih, hunit]
      have hpascal : Nat.choose (j + 1 + d - 2) (d - 1) =
          Nat.choose (j + d - 2) (d - 1) + Nat.choose (j + d - 2) (d - 2) := by
        rw [show j + 1 + d - 2 = (j + d - 2) + 1 by omega,
          show d - 1 = (d - 2) + 1 by omega, Nat.choose_succ_succ, add_comm]
      exact_mod_cast hpascal.symm
  have htail : ∫ t in (r₀ + (m : ℝ))..z, stepFuncD d t =
      (z - (m : ℝ) - (d : ℝ) / 2 + 1) * (Nat.choose (m + d - 2) (d - 2) : ℝ) := by
    have heq_on : Set.EqOn (stepFuncD d)
        (fun _ ↦ (Nat.choose (m + d - 2) (d - 2) : ℝ))
        (Set.uIcc (r₀ + (m : ℝ)) z) := by
      rw [Set.uIcc_of_le hm_le]
      intro t ht
      have ht_ge : (d : ℝ) / 2 - 1 ≤ t := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        dsimp only [r₀] at ht; linarith [ht.1]
      rw [stepFuncD_of_ge ht_ge]
      have hfl_t : ⌊t - (d : ℝ) / 2 + 1⌋₊ = m := by
        have h1 : (m : ℝ) ≤ t - (d : ℝ) / 2 + 1 := by dsimp only [r₀] at ht; linarith [ht.1]
        have h2 : t - (d : ℝ) / 2 + 1 < (m : ℝ) + 1 := by
          dsimp only [r₀] at hz_lt; linarith [ht.2, hz_lt]
        exact le_antisymm
          (Nat.lt_succ_iff.mp ((Nat.floor_lt (by linarith [Nat.cast_nonneg (α := ℝ) m])).mpr
            (by simpa [Nat.cast_add, Nat.cast_one] using h2)))
          (Nat.le_floor h1)
      rw [hfl_t]
    rw [intervalIntegral.integral_congr heq_on, intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [r₀]; ring
  rw [hsplit1, h0, zero_add, hstep_sum m, htail]

/-- Exact rising-factorial representation of $F_d(z)$ for $d \ge 3$ and $z \ge d / 2 - 1$:
with $m = \lfloor z - d / 2 + 1 \rfloor_+$,
$$F_d(z) = \frac{\Pi_{d - 2}(m)}{(d - 1)!}
  \left((d - 1) z - (d - 2) m - \frac{(d - 1)(d - 2)}{2}\right).$$ -/
theorem stepAntiderivD_eq_risingFactorialPoch {d : ℕ} (hd : 3 ≤ d) {z : ℝ}
    (hz : (d : ℝ) / 2 - 1 ≤ z) :
    let m : ℕ := ⌊z - (d : ℝ) / 2 + 1⌋₊
    stepAntiderivD d z =
      risingFactorialPoch (d - 2) (m : ℝ) / (Nat.factorial (d - 1) : ℝ) *
        (((d - 1 : ℕ) : ℝ) * z - ((d - 2 : ℕ) : ℝ) * (m : ℝ) -
          ((d - 1 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ) / 2) := by
  dsimp only
  rw [stepAntiderivD_eq_of_ge hd hz]
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  set m : ℕ := ⌊z - ((k + 2 : ℕ) : ℝ) / 2 + 1⌋₊
  simp only [show m + (k + 2) - 2 = m + k by omega,
    show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
  have hc_rel : (Nat.choose (m + k) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      (Nat.choose (m + k) k : ℝ) * (m : ℝ) := by
    have hnat := Nat.choose_succ_right_eq (m + k) k
    rw [Nat.add_sub_cancel] at hnat
    exact_mod_cast hnat
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hc1 : (Nat.choose (m + k) (k + 1) : ℝ) =
      risingFactorialPoch k (m : ℝ) * (m : ℝ) / (Nat.factorial (k + 1) : ℝ) := by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
      Nat.factorial_succ, Nat.cast_mul,
      show (Nat.choose (m + k) (k + 1) : ℝ) *
          (((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ)) =
        ((Nat.choose (m + k) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (Nat.factorial k : ℝ) by ring,
      hc_rel, choose_add_eq_risingFactorialPoch_div_factorial,
      show risingFactorialPoch k (m : ℝ) / (Nat.factorial k : ℝ) * (m : ℝ) *
          (Nat.factorial k : ℝ) = risingFactorialPoch k (m : ℝ) * (m : ℝ) by
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]]
  rw [hc1, choose_add_eq_risingFactorialPoch_div_factorial, Nat.factorial_succ, Nat.cast_mul]
  have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk1_ne, hfac_ne]
  push_cast
  ring

/-- **Polynomial majorant for `stepAntiderivD`**: for every dimension $d \ge 3$ and $z \ge 0$,
$$F_d(z) \le \frac{z^{d - 1}}{(d - 1)!}.$$ -/
theorem stepAntiderivD_le {d : ℕ} (hd : 3 ≤ d) {z : ℝ} (hz : 0 ≤ z) :
    stepAntiderivD d z ≤ z ^ (d - 1) / (Nat.factorial (d - 1) : ℝ) := by
  by_cases hlt : z < (d : ℝ) / 2 - 1
  · rw [stepAntiderivD_of_le hz hlt.le]
    positivity
  · have hge : (d : ℝ) / 2 - 1 ≤ z := not_lt.mp hlt
    rw [stepAntiderivD_eq_risingFactorialPoch hd hge]
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
    set m : ℕ := ⌊z - ((k + 2 : ℕ) : ℝ) / 2 + 1⌋₊
    simp only [show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega]
    set P : ℝ := risingFactorialPoch k (m : ℝ)
    have hP_pos : 0 < P := risingFactorialPoch_pos (Nat.cast_nonneg m) k
    let l : ℕ := k + 1
    have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
    let w : ℕ → ℝ := fun _ ↦ 1 / (l : ℝ)
    let β : ℕ → ℝ := fun i ↦ if i < k then ((m : ℝ) + ((i + 1 : ℕ) : ℝ)) * P else z ^ l
    have hw_nn : ∀ i ∈ Finset.range l, 0 ≤ w i := fun _ _ ↦ by dsimp [w]; positivity
    have hw_sum : ∑ i ∈ Finset.range l, w i = 1 := by
      simp only [w, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hl_pos.ne']
    have hβ_nn : ∀ i ∈ Finset.range l, 0 ≤ β i := fun i _ ↦ by
      dsimp only [β]
      split_ifs
      · positivity
      · exact pow_nonneg hz l
    have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.range l) w β hw_nn hw_sum hβ_nn
    have hprod_β : ∏ i ∈ Finset.range l, β i = (P * z) ^ l := by
      rw [show l = k + 1 from rfl, Finset.prod_range_succ]
      have hlast : β k = z ^ (k + 1) := by simp [β, l]
      have hinit : ∏ i ∈ Finset.range k, β i = P * P ^ k := by
        have hcongr : ∏ i ∈ Finset.range k, β i =
            ∏ i ∈ Finset.range k, (((m : ℝ) + ((i + 1 : ℕ) : ℝ)) * P) :=
          Finset.prod_congr rfl fun i hi ↦ by simp [β, Finset.mem_range.mp hi]
        rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        congr 1
        dsimp only [P]
        rw [risingFactorialPoch_def]
        refine Finset.prod_nbij (fun i ↦ i + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro i hi
          rw [Finset.mem_range] at hi
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro i₁ _ i₂ _ h
          dsimp only at h; omega
        · intro j hj
          simp only [Set.mem_image, Finset.mem_coe, Finset.mem_range, Finset.mem_Icc] at hj ⊢
          exact ⟨j - 1, by omega, by omega⟩
      rw [hinit, hlast]
      ring
    have hgm : ∏ i ∈ Finset.range l, β i ^ w i = P * z := by
      have hrpow_prod : ∏ i ∈ Finset.range l, β i ^ w i =
          (∏ i ∈ Finset.range l, β i) ^ (1 / (l : ℝ)) := by
        dsimp only [w]
        exact Real.finsetProd_rpow (Finset.range l) β hβ_nn (1 / (l : ℝ))
      rw [hrpow_prod, hprod_β, ← Real.rpow_natCast (P * z) l,
        ← Real.rpow_mul (mul_nonneg hP_pos.le hz),
        mul_one_div_cancel hl_pos.ne', Real.rpow_one]
    have hsum_arith_all : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((m : ℝ) + ((i + 1 : ℕ) : ℝ)) =
        (n : ℝ) * (m : ℝ) + ((n + 1 : ℕ) : ℝ) * (n : ℝ) / 2 := by
      intro n
      induction n with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast; ring
    have hsum_arith := hsum_arith_all k
    have ham : ∑ i ∈ Finset.range l, w i * β i =
        (P * ((k : ℝ) * (m : ℝ) + ((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2) + z ^ (k + 1)) /
          (l : ℝ) := by
      dsimp only [w]
      rw [← Finset.mul_sum, one_div_mul_eq_div]
      congr 1
      rw [show l = k + 1 from rfl, Finset.sum_range_succ]
      have hlast : β k = z ^ (k + 1) := by simp [β, l]
      have hinit : ∑ i ∈ Finset.range k, β i =
          (∑ i ∈ Finset.range k, ((m : ℝ) + ((i + 1 : ℕ) : ℝ))) * P := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [β, Finset.mem_range.mp hi]
      rw [hinit, hsum_arith, hlast]
      ring
    rw [hgm, ham, le_div_iff₀ hl_pos] at hamgm
    have hnum_le :
        P * (((k + 1 : ℕ) : ℝ) * z - (k : ℝ) * (m : ℝ) - ((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2) ≤
          z ^ (k + 1) := by
      dsimp only [l] at hamgm
      linarith
    have hfac_pos : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) := by positivity
    calc P / (Nat.factorial (k + 1) : ℝ) *
          (((k + 1 : ℕ) : ℝ) * z - (k : ℝ) * (m : ℝ) - ((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2)
        = (P * (((k + 1 : ℕ) : ℝ) * z - (k : ℝ) * (m : ℝ) -
            ((k + 1 : ℕ) : ℝ) * (k : ℝ) / 2)) / (Nat.factorial (k + 1) : ℝ) :=
          div_mul_eq_mul_div _ _ _
      _ ≤ z ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) :=
          div_le_div_of_nonneg_right hnum_le hfac_pos.le

/-- **Product-integral comparison lemma**: if $f$ is locally integrable on $[0, \infty)$,
$\tilde{F} \in C^1([0, \infty))$ satisfies $\tilde{F}(0) = 0$ and
$\int_0^z f(t)\,dt \le \tilde{F}(z)$ for all $z \ge 0$, $b > 0$, and $g \in C^1([0, b])$ is
antitone on $[0, b]$ with $g(b) = 0$, then
$$\int_0^b f(z) g(z)\,dz \le \int_0^b \tilde{F}'(z) g(z)\,dz.$$ -/
theorem integral_mul_le_integral_deriv_mul {f Ftilde g : ℝ → ℝ} {b : ℝ}
    (hf : LocallyIntegrableOn f (Set.Ici 0))
    (hFtilde : ContDiffOn ℝ 1 Ftilde (Set.Ici 0))
    (hFtilde0 : Ftilde 0 = 0)
    (hF_le : ∀ z : ℝ, 0 ≤ z → (∫ t in (0 : ℝ)..z, f t) ≤ Ftilde z)
    (hb : 0 < b)
    (hg : ContDiffOn ℝ 1 g (Set.Icc 0 b))
    (hg_anti : AntitoneOn g (Set.Icc 0 b))
    (hgb : g b = 0) :
    (∫ z in (0 : ℝ)..b, f z * g z) ≤ ∫ z in (0 : ℝ)..b, deriv Ftilde z * g z := by
  -- Extract continuous within-domain derivatives of `Ftilde` on `[0, ∞)` and `g` on `[0, b]`.
  have hFt_split := (contDiffOn_succ_iff_derivWithin (n := 0) (uniqueDiffOn_Ici 0)).mp hFtilde
  have hFt_diff : DifferentiableOn ℝ Ftilde (Set.Ici 0) := hFt_split.1
  have hFt'_cont : ContinuousOn (derivWithin Ftilde (Set.Ici 0)) (Set.Ici 0) :=
    contDiffOn_zero.mp hFt_split.2.2
  have hg_split := (contDiffOn_succ_iff_derivWithin (n := 0) (uniqueDiffOn_Icc hb)).mp hg
  have hg_diff : DifferentiableOn ℝ g (Set.Icc 0 b) := hg_split.1
  have hg'_cont : ContinuousOn (derivWithin g (Set.Icc 0 b)) (Set.Icc 0 b) :=
    contDiffOn_zero.mp hg_split.2.2
  let Ftilde' : ℝ → ℝ := derivWithin Ftilde (Set.Ici 0)
  let g' : ℝ → ℝ := derivWithin g (Set.Icc 0 b)
  let φ : ℝ → ℝ := fun t ↦ Ftilde' t - f t
  -- On `(0, ∞)`, `Ftilde' t = deriv Ftilde t` and `HasDerivAt Ftilde (Ftilde' t) t`.
  have hFt_hasDeriv : ∀ t > (0 : ℝ), HasDerivAt Ftilde (Ftilde' t) t := fun t ht ↦
    ((hFt_diff t ht.le).hasDerivWithinAt).hasDerivAt (Ici_mem_nhds ht)
  -- On `(0, b)`, `HasDerivAt g (g' w) w` and `g' w ≤ 0` by antitonicity of `g`.
  have hg_hasDeriv : ∀ w ∈ Set.Ioo (0 : ℝ) b, HasDerivAt g (g' w) w := fun w hw ↦
    ((hg_diff w ⟨hw.1.le, hw.2.le⟩).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hw.1 hw.2)
  have hg'_nonpos : ∀ w ∈ Set.Ioo (0 : ℝ) b, g' w ≤ 0 := fun w hw ↦ by
    have hd : HasDerivWithinAt g (g' w) (Set.Ioi w) w := (hg_hasDeriv w hw).hasDerivWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.mpr le_rfl)] at hd
    refine le_of_tendsto hd ?_
    filter_upwards [Ioo_mem_nhdsGT hw.2] with y hy
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hg_anti ⟨hw.1.le, hw.2.le⟩ ⟨(hw.1.trans hy.1).le, hy.2.le⟩ hy.1.le))
      (sub_nonneg.mpr hy.1.le)
  -- Integrability on `[0, b]` and `(0, b]`.
  have hf_int_Icc : IntegrableOn f (Set.Icc 0 b) :=
    hf.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc
  have hFt'_int_Icc : IntegrableOn Ftilde' (Set.Icc 0 b) :=
    (hFt'_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc
  have hφ_int_Icc : IntegrableOn φ (Set.Icc 0 b) := hFt'_int_Icc.sub hf_int_Icc
  have hg_cont : ContinuousOn g (Set.Icc 0 b) := hg.continuousOn
  -- Apply Fubini's theorem on `(0, b] × (0, b]` to `1_{t ≤ w} * φ(t) * (-g'(w))`.
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 b)
  have hφ_μ : Integrable φ μ := hφ_int_Icc.mono_set Set.Ioc_subset_Icc_self
  have hg'_μ : Integrable (fun w ↦ -g' w) μ :=
    (hg'_cont.neg.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  let T : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  have hT_meas : MeasurableSet T := (isClosed_le continuous_fst continuous_snd).measurableSet
  let K : ℝ × ℝ → ℝ := T.indicator fun p ↦ φ p.1 * (-g' p.2)
  have hK_int : Integrable K (μ.prod μ) := (hφ_μ.mul_prod hg'_μ).indicator hT_meas
  -- Evaluate the iterated integral in `(t, w)` order: `∫_0^b φ(t) g(t) dt`.
  have hiter_tw : (∫ p, K p ∂(μ.prod μ)) = ∫ z in (0 : ℝ)..b, φ z * g z := by
    rw [integral_prod K hK_int, intervalIntegral.integral_of_le hb.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hK_slice : (fun w ↦ K (t, w)) = (Set.Ici t).indicator (fun w ↦ φ t * (-g' w)) := by
      ext w
      simp [K, T, Set.indicator_apply]
    have hinter : Set.Ioc 0 b ∩ Set.Ici t = Set.Icc t b := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun ⟨⟨_, hwb⟩, htw⟩ ↦ ⟨htw, hwb⟩, fun ⟨htw, hwb⟩ ↦ ⟨⟨ht.1.trans_le htw, hwb⟩, htw⟩⟩
    rw [hK_slice, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      Set.inter_comm, hinter, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_const_mul]
    have hftc_g : ∫ w in t..b, (-g' w) = g t := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2
        (hg_cont.mono (Set.Icc_subset_Icc_left ht.1.le))
        (fun w hw ↦ hg_hasDeriv w ⟨ht.1.trans hw.1, hw.2⟩)
        ((hg'_cont.mono (Set.Icc_subset_Icc_left ht.1.le)).intervalIntegrable_of_Icc ht.2)
      rw [intervalIntegral.integral_neg, h1, hgb]
      ring
    rw [hftc_g]
  -- Evaluate the iterated integral in `(w, t)` order and verify nonnegativity.
  have hiter_nonneg : 0 ≤ ∫ p, K p ∂(μ.prod μ) := by
    rw [integral_prod_symm K hK_int]
    refine integral_nonneg_of_ae ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    have hae_ne_b : ∀ᵐ w ∂volume, w ≠ b := by
      rw [ae_iff]
      simp
    filter_upwards [hae_ne_b] with w hwb hw_mem
    have hw_Ioo : w ∈ Set.Ioo 0 b := ⟨hw_mem.1, lt_of_le_of_ne hw_mem.2 hwb⟩
    have hK_slice : (fun t ↦ K (t, w)) = (Set.Iic w).indicator (fun t ↦ φ t * (-g' w)) := by
      ext t
      simp [K, T, Set.indicator_apply]
    have hinter : Set.Ioc 0 b ∩ Set.Iic w = Set.Ioc 0 w := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun ⟨⟨ht0, _⟩, htw⟩ ↦ ⟨ht0, htw⟩, fun ⟨ht0, htw⟩ ↦ ⟨⟨ht0, htw.trans hw_mem.2⟩, htw⟩⟩
    rw [hK_slice, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Set.inter_comm, hinter, ← intervalIntegral.integral_of_le hw_mem.1.le,
      intervalIntegral.integral_mul_const]
    have hftc_F : ∫ t in (0 : ℝ)..w, Ftilde' t = Ftilde w := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hw_mem.1.le
        (hFtilde.continuousOn.mono (Set.Icc_subset_Ici_self))
        (fun t ht ↦ hFt_hasDeriv t ht.1)
        ((hFt'_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hw_mem.1.le)
      rw [h1, hFtilde0, sub_zero]
    have hf_iw : IntervalIntegrable f volume 0 w :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hw_mem.1.le).mpr
        (hf_int_Icc.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hw_mem.2)))
    have hFt'_iw : IntervalIntegrable Ftilde' volume 0 w :=
      (hFt'_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hw_mem.1.le
    have hφ_int_val : ∫ t in (0 : ℝ)..w, φ t = Ftilde w - ∫ t in (0 : ℝ)..w, f t := by
      dsimp only [φ]
      rw [intervalIntegral.integral_sub hFt'_iw hf_iw, hftc_F]
    rw [hφ_int_val]
    exact mul_nonneg (sub_nonneg.mpr (hF_le w hw_mem.1.le)) (neg_nonneg.mpr (hg'_nonpos w hw_Ioo))
  -- Combine with linearity and `Ftilde' z = deriv Ftilde z` on `(0, b]`.
  rw [hiter_tw] at hiter_nonneg
  have hfg_int : IntervalIntegrable (fun z ↦ f z * g z) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mpr (hf_int_Icc.mul_continuousOn hg_cont
      isCompact_Icc)
  have hFt'g_int : IntervalIntegrable (fun z ↦ Ftilde' z * g z) volume 0 b :=
    ((hFt'_cont.mono Set.Icc_subset_Ici_self).mul hg_cont).intervalIntegrable_of_Icc hb.le
  have hsub_eq : (∫ z in (0 : ℝ)..b, φ z * g z) =
      (∫ z in (0 : ℝ)..b, Ftilde' z * g z) - ∫ z in (0 : ℝ)..b, f z * g z := by
    have hmul_sub : (fun z ↦ φ z * g z) = fun z ↦ Ftilde' z * g z - f z * g z := by
      ext z; dsimp [φ]; ring
    rw [hmul_sub, intervalIntegral.integral_sub hFt'g_int hfg_int]
  have hderiv_eq : (∫ z in (0 : ℝ)..b, Ftilde' z * g z) =
      ∫ z in (0 : ℝ)..b, deriv Ftilde z * g z := by
    rw [intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le hb.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
    rw [(hFt_hasDeriv z hz.1).deriv]
  linarith

end StepAntiderivativeAndComparison

/-! ### 4. Higher-Dimensional and General Dirichlet Lattice-Count Bounds -/

section HigherDimDirichlet

/-- Strict subcount integral bound
$\tilde{\mathcal{P}}^{\mathrm{D}}_r(\lambda) < 2 \int_r^\lambda G_\lambda(z)\,dz$ for $0 \le r <
\lambda$. -/
theorem shiftedDirichletSubcount_lt_two_mul_integral {r lam : ℝ} (hr : 0 ≤ r)
    (hrlam : r < lam) :
    (shiftedDirichletSubcount r lam : ℝ) < 2 * ∫ z in r..lam, latticePhase lam z := by
  let b : ℝ := lam - r
  let g : ℝ → ℝ := fun t ↦ latticePhase lam (t + r)
  have hb : 0 < b := sub_pos.mpr hrlam
  have hg_conv : ConvexOn ℝ (Set.Icc 0 b) g := by
    refine ⟨convex_Icc 0 b, fun x hx y hy a₁ a₂ ha₁ ha₂ ha₁₂ ↦ ?_⟩
    simp only [g, smul_eq_mul]
    have hcomb : a₁ * x + a₂ * y + r = a₁ • (x + r) + a₂ • (y + r) := by
      simp only [smul_eq_mul]
      linear_combination r * ha₁₂.symm
    rw [hcomb]
    have h := (convexOn_Ici_latticePhase lam).2 (show 0 ≤ x + r by linarith [hx.1])
      (show 0 ≤ y + r by linarith [hy.1]) ha₁ ha₂ ha₁₂
    simpa only [smul_eq_mul] using h
  have hlt := dirichlet_convex_lattice_sum_lt (b := b) (g := g) hb
    (fun t _ ↦ latticePhase_nonneg lam (t + r))
    (fun x hx y hy hxy ↦ antitoneOn_latticePhase lam
      (Set.mem_Ici.mpr (by linarith [hx.1])) (Set.mem_Ici.mpr (by linarith [hy.1]))
      (by linarith))
    hg_conv
    (by dsimp [g]; rw [zero_add]; exact latticePhase_pos hr hrlam)
    (by dsimp [g, b]; rw [sub_add_cancel]; exact latticePhase_self lam)
    (fun z hz w hw ↦ by
      dsimp [g]
      have h := abs_latticePhase_sub_le (lam := lam) (by linarith [hz.1] : 0 ≤ z + r)
        (by linarith [hw.1] : 0 ≤ w + r)
      rwa [show (z + r) - (w + r) = z - w by ring] at h)
  have hint_shift : (∫ t in (0 : ℝ)..b, g t) = ∫ z in r..lam, latticePhase lam z := by
    have h := intervalIntegral.integral_comp_add_right (latticePhase lam) r (a := 0) (b := b)
    simp [g, b, zero_add, sub_add_cancel] at h ⊢
  rw [shiftedDirichletSubcount_of_mem_Icc ⟨hr, hrlam.le⟩]
  simpa [g, b, zero_add, hint_shift] using hlt

/-- Weak subcount integral bound
$\tilde{\mathcal{P}}^{\mathrm{D}}_r(\lambda) \le 2 \int_r^\lambda G_\lambda(z)\,dz$ for
$0 \le r \le \lambda$. -/
theorem shiftedDirichletSubcount_le_two_mul_integral {r lam : ℝ} (hr : 0 ≤ r)
    (hrlam : r ≤ lam) :
    (shiftedDirichletSubcount r lam : ℝ) ≤ 2 * ∫ z in r..lam, latticePhase lam z := by
  rcases hrlam.eq_or_lt with rfl | hlt
  · rw [shiftedDirichletSubcount_of_le le_rfl, intervalIntegral.integral_same]
    norm_num
  · exact (shiftedDirichletSubcount_lt_two_mul_integral hr hlt).le

private lemma indicator_Ici_integral_latticePhase {a lam : ℝ} (ha0 : 0 ≤ a) (hal : a ≤ lam) :
    ∫ z in (0 : ℝ)..lam, (if a ≤ z then latticePhase lam z else 0) =
      ∫ z in a..lam, latticePhase lam z := by
  let h : ℝ → ℝ := (Set.Ici a).indicator (latticePhase lam)
  have hh_eq : (fun z ↦ if a ≤ z then latticePhase lam z else 0) = h := by
    ext z; simp [h, Set.indicator_apply]
  rw [hh_eq]
  have hh_int_Icc : IntegrableOn h (Set.Icc 0 lam) := by
    have hg_int : IntegrableOn (latticePhase lam) (Set.Icc 0 lam) :=
      (continuousOn_latticePhase lam).integrableOn_Icc
    exact hg_int.indicator measurableSet_Ici
  have hi1 : IntervalIntegrable h volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha0).mpr
      (hh_int_Icc.mono_set (Set.Icc_subset_Icc_right hal))
  have hi2 : IntervalIntegrable h volume a lam :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hal).mpr
      (hh_int_Icc.mono_set (Set.Icc_subset_Icc_left ha0))
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have h1_zero : ∫ z in (0 : ℝ)..a, h z = 0 := by
    rw [intervalIntegral.integral_of_le ha0, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      simp [h, Set.indicator_of_notMem, not_le.mpr hz.2]
  have h2_eq : ∫ z in a..lam, h z = ∫ z in a..lam, latticePhase lam z := by
    rw [intervalIntegral.integral_of_le hal, intervalIntegral.integral_of_le hal]
    exact setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ by
      simp [h, hz.1.le]
  rw [h1_zero, zero_add, h2_eq]

private lemma sum_choose_mul_integral_latticePhase_eq {d : ℕ} (hd : 3 ≤ d) {lam : ℝ}
    (hlam : (d : ℝ) / 2 - 1 ≤ lam) :
    ∑ n ∈ Finset.Icc 0 ⌊lam - (d : ℝ) / 2 + 1⌋₊,
        (Nat.choose (n + d - 3) (d - 3) : ℝ) *
          (∫ z in ((n : ℝ) + (d : ℝ) / 2 - 1)..lam, latticePhase lam z) =
      ∫ z in (0 : ℝ)..lam, stepFuncD d z * latticePhase lam z := by
  set r₀ : ℝ := (d : ℝ) / 2 - 1
  have hr₀_nn : 0 ≤ r₀ := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [r₀]; linarith
  have hlam_nn : 0 ≤ lam := hr₀_nn.trans hlam
  have htop_nn : 0 ≤ lam - (d : ℝ) / 2 + 1 := by dsimp only [r₀] at hlam; linarith
  set M : ℕ := ⌊lam - (d : ℝ) / 2 + 1⌋₊
  let fn : ℕ → ℝ → ℝ := fun n z ↦
    (Nat.choose (n + d - 3) (d - 3) : ℝ) *
      (if (n : ℝ) + r₀ ≤ z then latticePhase lam z else 0)
  have hfn_int : ∀ n ∈ Finset.Icc 0 M, IntervalIntegrable (fn n) volume 0 lam := fun n _ ↦ by
    have hg_int : IntegrableOn (latticePhase lam) (Set.Icc 0 lam) :=
      (continuousOn_latticePhase lam).integrableOn_Icc
    have hind : IntegrableOn ((Set.Ici ((n : ℝ) + r₀)).indicator (latticePhase lam))
        (Set.Icc 0 lam) := hg_int.indicator measurableSet_Ici
    have heq : fn n = fun z ↦ (Nat.choose (n + d - 3) (d - 3) : ℝ) *
        (Set.Ici ((n : ℝ) + r₀)).indicator (latticePhase lam) z := by
      ext z; simp [fn, Set.indicator_apply]
    rw [heq]
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hlam_nn).mpr hind).const_mul _
  have hterm_eq : ∀ n ∈ Finset.Icc 0 M,
      (Nat.choose (n + d - 3) (d - 3) : ℝ) *
          (∫ z in ((n : ℝ) + (d : ℝ) / 2 - 1)..lam, latticePhase lam z) =
        ∫ z in (0 : ℝ)..lam, fn n z := by
    intro n hn
    have hn_le : (n : ℝ) ≤ lam - (d : ℝ) / 2 + 1 :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le htop_nn)
    have ha0 : 0 ≤ (n : ℝ) + r₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hal : (n : ℝ) + r₀ ≤ lam := by dsimp only [r₀]; linarith
    have heq_r : (n : ℝ) + (d : ℝ) / 2 - 1 = (n : ℝ) + r₀ := by dsimp only [r₀]; ring
    rw [heq_r, ← indicator_Ici_integral_latticePhase ha0 hal,
      ← intervalIntegral.integral_const_mul]
  rw [Finset.sum_congr rfl hterm_eq, ← intervalIntegral.integral_finsetSum hfn_int]
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  rw [Set.uIcc_of_le hlam_nn] at hz
  by_cases hzr : z < (d : ℝ) / 2 - 1
  · rw [stepFuncD_of_lt hzr, zero_mul, Finset.sum_eq_zero]
    intro n _
    have hn_gt : z < (n : ℝ) + r₀ := by
      dsimp only [r₀]; linarith [Nat.cast_nonneg (α := ℝ) n]
    simp [fn, not_le.mpr hn_gt]
  · have hzr_ge : (d : ℝ) / 2 - 1 ≤ z := not_lt.mp hzr
    rw [stepFuncD_of_ge hzr_ge]
    set K : ℕ := ⌊z - (d : ℝ) / 2 + 1⌋₊
    have hK_le_M : K ≤ M := Nat.floor_mono (by linarith [hz.2])
    have hsum_fn : ∑ n ∈ Finset.Icc 0 M, fn n z =
        (∑ n ∈ Finset.range (K + 1), (Nat.choose (n + d - 3) (d - 3) : ℝ)) *
          latticePhase lam z := by
      have hiff : ∀ n ∈ Finset.Icc 0 M, ((n : ℝ) + r₀ ≤ z ↔ n ≤ K) := fun n _ ↦ by
        have hz_sub_nn : 0 ≤ z - (d : ℝ) / 2 + 1 := by linarith
        rw [show ((n : ℝ) + r₀ ≤ z) ↔ ((n : ℝ) ≤ z - (d : ℝ) / 2 + 1) by
          dsimp only [r₀]; constructor <;> intro h <;> linarith,
          ← Nat.le_floor_iff hz_sub_nn]
      have hcongr1 : ∑ n ∈ Finset.Icc 0 M, fn n z =
          ∑ n ∈ Finset.Icc 0 M,
            if n ≤ K then (Nat.choose (n + d - 3) (d - 3) : ℝ) * latticePhase lam z else 0 := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        dsimp only [fn]
        rw [if_congr (hiff n hn) rfl rfl]
        split_ifs <;> ring
      have hfilt : (Finset.Icc 0 M).filter (fun n ↦ n ≤ K) = Finset.range (K + 1) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
        omega
      rw [hcongr1, ← Finset.sum_filter, hfilt, ← Finset.sum_mul]
    rw [hsum_fn]
    congr 1
    have hchoose_sum : ∑ n ∈ Finset.range (K + 1), Nat.choose (n + d - 3) (d - 3) =
        Nat.choose (K + d - 2) (d - 2) := by
      have h1 : ∀ n : ℕ, n + d - 3 = n + (d - 3) := fun _ ↦ by omega
      simp_rw [h1]
      rw [Nat.sum_range_add_choose K (d - 3),
        show K + (d - 3) + 1 = K + d - 2 by omega,
        show d - 3 + 1 = d - 2 by omega]
    exact_mod_cast hchoose_sum

/-- **Higher-dimensional Dirichlet lattice-count bound**: for every dimension $d \ge 3$ and
spectral parameter $\lambda > 0$,
$$P^{\mathrm{D}}_d(\lambda) < W_d(\lambda).$$ -/
theorem dirichletLatticeCount_lt_unitBallWeylTerm_of_three_le {d : ℕ} (hd : 3 ≤ d) {lam : ℝ}
    (hlam : 0 < lam) :
    (dirichletLatticeCount d lam : ℝ) < unitBallWeylTerm d lam := by
  by_cases hle : lam ≤ (d : ℝ) / 2 - 1
  · have hzero : dirichletLatticeCount d lam = 0 := by
      rcases hle.lt_or_eq with hlt | heq
      · rw [dirichletLatticeCount_eq_sum_floor (by omega) lam,
          ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      · rw [dirichletLatticeCount_eq_sum_choose_shifted hd lam, heq,
          show (d : ℝ) / 2 - 1 - (d : ℝ) / 2 + 1 = 0 by ring, Nat.floor_zero]
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_zero, zero_add]
        rw [shiftedDirichletSubcount_of_le le_rfl, mul_zero]
    rw [hzero, Nat.cast_zero, unitBallWeylTerm_def]
    exact mul_pos (unitBallWeylCoeff_pos d) (pow_pos hlam d)
  · have hgt : (d : ℝ) / 2 - 1 < lam := not_le.mp hle
    have htop_nn : 0 ≤ lam - (d : ℝ) / 2 + 1 := by linarith
    set M : ℕ := ⌊lam - (d : ℝ) / 2 + 1⌋₊
    -- Step 1: strict upper bound by `2 * ∫_0^λ f_d(z) G_λ(z) dz`.
    have hsum_lt :
        (dirichletLatticeCount d lam : ℝ) <
          2 * ∫ z in (0 : ℝ)..lam, stepFuncD d z * latticePhase lam z := by
      rw [dirichletLatticeCount_eq_sum_choose_shifted hd lam, Nat.cast_sum,
        ← sum_choose_mul_integral_latticePhase_eq hd hgt.le, Finset.mul_sum]
      refine Finset.sum_lt_sum ?_ ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le M⟩, ?_⟩
      · intro n hn
        rw [Nat.cast_mul, mul_left_comm (2 : ℝ)]
        have hn_le : (n : ℝ) ≤ lam - (d : ℝ) / 2 + 1 :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le htop_nn)
        have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        exact mul_le_mul_of_nonneg_left
          (shiftedDirichletSubcount_le_two_mul_integral
            (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith))
          (Nat.cast_nonneg _)
      · rw [Nat.cast_mul, zero_add, Nat.choose_self, Nat.cast_one, one_mul, one_mul,
          Nat.cast_zero, zero_add]
        have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        exact shiftedDirichletSubcount_lt_two_mul_integral (by linarith) hgt
    -- Step 2: apply product-integral comparison with `Ftilde(z) = z^(d - 1) / (d - 1)!`.
    let Ftilde : ℝ → ℝ := fun z ↦ z ^ (d - 1) / (Nat.factorial (d - 1) : ℝ)
    have hFt_deriv : ∀ z : ℝ,
        HasDerivAt Ftilde (z ^ (d - 2) / (Nat.factorial (d - 2) : ℝ)) z := fun z ↦ by
      have hd1 : d - 1 = (d - 2) + 1 := by omega
      dsimp only [Ftilde]
      rw [hd1]
      have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ ((d - 2) + 1) /
          (Nat.factorial ((d - 2) + 1) : ℝ))
          ((((d - 2) + 1 : ℕ) : ℝ) * z ^ (d - 2) / (Nat.factorial ((d - 2) + 1) : ℝ)) z :=
        (hasDerivAt_pow ((d - 2) + 1) z).div_const _
      refine hd_pow.congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hne : (((d - 2) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    have hcomp_le := integral_mul_le_integral_deriv_mul
      (locallyIntegrableOn_stepFuncD d)
      (by fun_prop)
      (by simp [zero_pow (by omega : d - 1 ≠ 0)])
      (fun z hz ↦ stepAntiderivD_le hd hz)
      hlam
      (contDiffOn_latticePhase lam)
      ((antitoneOn_latticePhase lam).mono Set.Icc_subset_Ici_self)
      (latticePhase_self lam)
    have hderiv_int_eq :
        2 * ∫ z in (0 : ℝ)..lam, deriv Ftilde z * latticePhase lam z =
          unitBallWeylTerm d lam := by
      have hcongr : (∫ z in (0 : ℝ)..lam, deriv Ftilde z * latticePhase lam z) =
          (1 / (Nat.factorial (d - 2) : ℝ)) *
            ∫ z in (0 : ℝ)..lam, z ^ (d - 2) * latticePhase lam z := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun z _ ↦ ?_
        rw [(hFt_deriv z).deriv]
        ring
      rw [hcongr, ← mul_assoc, mul_one_div,
        two_div_factorial_mul_integral_pow_mul_latticePhase (by omega) hlam.le]
    linarith

/-- **Dirichlet lattice-count Weyl bound across all dimensions $d \ge 2$**: for every $d \ge 2$
and $\lambda > 0$,
$$P^{\mathrm{D}}_d(\lambda) < W_d(\lambda).$$ -/
theorem dirichletLatticeCount_lt_unitBallWeylTerm {d : ℕ} (hd : 2 ≤ d) {lam : ℝ}
    (hlam : 0 < lam) :
    (dirichletLatticeCount d lam : ℝ) < unitBallWeylTerm d lam := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · exact dirichletLatticeCount_two_lt_unitBallWeylTerm hlam
  · exact dirichletLatticeCount_lt_unitBallWeylTerm_of_three_le hd3 hlam

end HigherDimDirichlet

/-! ### 5. Planar Neumann Remainder Bounds and Gap Closure -/

section PlanarNeumann

/-- Planar Neumann remainder profile
$R_2(\lambda) = 3 G_\lambda^{-1}(1 / 4) - \lambda (1 + 4 / \pi) - 3$. -/
def neumannRemainderR2 (lam : ℝ) : ℝ :=
  3 * latticePhaseInv lam (1 / 4) - lam * (1 + 4 / Real.pi) - 3

/-- Unfolding formula for `neumannRemainderR2`. -/
theorem neumannRemainderR2_def (lam : ℝ) :
    neumannRemainderR2 lam =
      3 * latticePhaseInv lam (1 / 4) - lam * (1 + 4 / Real.pi) - 3 :=
  rfl

@[simp, grind =]
theorem neumannRemainderR2_zero : neumannRemainderR2 0 = -3 := by
  rw [neumannRemainderR2_def, latticePhaseInv_def]
  norm_num

/-- **Planar Neumann remainder lower bound**: for every $\lambda \ge 2$,
$$\frac{\lambda^2}{4} + \frac{1}{4} R_2(\lambda) < P^{\mathrm{N}}_2(\lambda).$$ -/
theorem neumannLatticeCount2D_gt_add_R2 {lam : ℝ} (hlam : 2 ≤ lam) :
    lam ^ 2 / 4 + neumannRemainderR2 lam / 4 < (neumannLatticeCount2D lam : ℝ) := by
  have hlam_pos : 0 < lam := by linarith
  have hq_le_g0 : (1 / 4 : ℝ) ≤ lam / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
    linarith [Real.pi_lt_four]
  have hg0 : (1 / 4 : ℝ) ≤ latticePhase lam 0 := by
    rwa [latticePhase_zero hlam_pos.le]
  have hM0_eq : neumannTailIndex lam (latticePhase lam) = ⌊latticePhaseInv lam (1 / 4)⌋₊ + 1 :=
    neumannTailIndex_eq_floor_inv_add_one hlam_pos (strictAntiOn_latticePhase hlam_pos) hg0
      fun y hy ↦ by
        have hy' : y ∈ Set.Icc 0 (lam / Real.pi) := by
          rwa [latticePhase_zero hlam_pos.le] at hy
        exact ⟨latticePhaseInv_mem_Icc hlam_pos hy', latticePhase_latticePhaseInv hlam_pos hy'⟩
  have hinv_nn : 0 ≤ latticePhaseInv lam (1 / 4) :=
    (latticePhaseInv_mem_Icc hlam_pos ⟨by norm_num, hq_le_g0⟩).1
  have hinv_lt : latticePhaseInv lam (1 / 4) < lam - 1 :=
    latticePhaseInv_quarter_lt_sub_one hlam
  have hM0_le_lam : (neumannTailIndex lam (latticePhase lam) : ℝ) ≤ lam := by
    rw [hM0_eq, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hinv_nn]
  have hsum_ge := neumann_convex_lattice_sum_ge hlam_pos
    (fun z _ ↦ latticePhase_nonneg lam z)
    ((antitoneOn_latticePhase lam).mono Set.Icc_subset_Ici_self)
    (convexOn_latticePhase lam)
    hg0
    (latticePhase_self lam)
    (fun _ hz _ hw ↦ abs_latticePhase_sub_le hz.1 hw.1)
    hM0_le_lam
  rw [integral_latticePhase hlam_pos.le, hM0_eq, Nat.cast_add, Nat.cast_one] at hsum_ge
  -- Relate `neumannLatticeCount2D lam` to `∑_{m = 0}^{⌊lam⌋₊} ⌊G_λ(m) + 3 / 4⌋₊`.
  have hPN_eq : (neumannLatticeCount2D lam : ℝ) =
      -(⌊lam / Real.pi + 3 / 4⌋₊ : ℝ) +
        2 * ((∑ m ∈ Finset.Icc 0 ⌊lam⌋₊, ⌊latticePhase lam (m : ℝ) + 3 / 4⌋₊ : ℕ) : ℝ) := by
    rw [neumannLatticeCount2D_eq_floor_add_two_mul_sum hlam_pos.le]
    have hsplit : Finset.Icc 0 ⌊lam⌋₊ = insert 0 (Finset.Icc 1 ⌊lam⌋₊) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, latticePhase_zero hlam_pos.le]
    push_cast
    ring
  have hfl_inv_gt : latticePhaseInv lam (1 / 4) - 1 < (⌊latticePhaseInv lam (1 / 4)⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (latticePhaseInv lam (1 / 4))]
  have hfl_0_le : (⌊lam / Real.pi + 3 / 4⌋₊ : ℝ) ≤ lam / Real.pi + 3 / 4 :=
    Nat.floor_le (by positivity)
  have hexp : lam * (1 + 4 / Real.pi) = lam + 4 * (lam / Real.pi) := by ring
  rw [hPN_eq, neumannRemainderR2_def, hexp]
  linarith

/-- **Nonnegativity of $R_2(\lambda)$ above $\Lambda_1$**: for every $\lambda \ge \Lambda_1$,
$$0 \le R_2(\lambda).$$ -/
theorem neumannRemainderR2_nonneg_of_Lambda1_le {lam : ℝ} (hlam : Lambda1 ≤ lam) :
    0 ≤ neumannRemainderR2 lam := by
  set sigma : ℝ := Real.arccos (5 / 6)
  have hsigma_pos : 0 < sigma := Real.arccos_pos.mpr (by norm_num)
  have hsigma_le : sigma ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (by norm_num)
  have hcos : Real.cos sigma = 5 / 6 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsin : Real.sin sigma = Real.sqrt 11 / 6 := by
    dsimp only [sigma]
    rw [Real.sin_arccos, show (1 : ℝ) - (5 / 6) ^ 2 = 11 / (6 : ℝ) ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  obtain ⟨hden_pos, hr1_lt⟩ := r1_arccos_five_sixths_lt_Lambda1
  have hr1_eq : r1Threshold sigma =
      (3 * Real.pi / 2) / (Real.sqrt 11 - 5 * Real.arccos (5 / 6)) := by
    rw [r1Threshold_def, hsin, hcos]
    have hne : Real.sqrt 11 - 5 * Real.arccos (5 / 6) ≠ 0 := hden_pos.ne'
    dsimp only [sigma]
    field_simp [hne]
    ring
  have hr1_le_lam : r1Threshold sigma ≤ lam := by
    rw [hr1_eq]
    rw [Lambda1_def] at hlam
    exact hr1_lt.le.trans hlam
  have hinv_ge : lam * (5 / 6) ≤ latticePhaseInv lam (1 / 4) := by
    rw [← hcos]
    exact mul_cos_le_latticePhaseInv_quarter ⟨hsigma_pos, hsigma_le⟩ hr1_le_lam
  have hden_lam1 : 0 < 3 * Real.pi - 8 := three_mul_pi_sub_eight_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rw [Lambda1_def, div_le_iff₀ hden_lam1] at hlam
  rw [neumannRemainderR2_def]
  have hlin : 0 ≤ 3 * (lam * (5 / 6)) - lam * (1 + 4 / Real.pi) - 3 := by
    have hrew : 3 * (lam * (5 / 6)) - lam * (1 + 4 / Real.pi) - 3 =
        (lam * (3 * Real.pi - 8) - 6 * Real.pi) / (2 * Real.pi) := by
      field_simp [hpi_pos.ne']
      ring
    rw [hrew]
    exact div_nonneg (by linarith) (by positivity)
  linarith

/-- Contrast witness showing `neumannRemainderR2` takes both negative and nonnegative values on
$[2, \infty)$: `neumannRemainderR2 2 < 0` whereas `0 ≤ neumannRemainderR2 14`. -/
theorem neumannRemainderR2_two_neg_and_fourteen_nonneg :
    neumannRemainderR2 2 < 0 ∧ 0 ≤ neumannRemainderR2 14 := by
  refine ⟨?_, neumannRemainderR2_nonneg_of_Lambda1_le
    Lambda0_lt_Lambda1_and_Lambda1_lt_fourteen.2.le⟩
  rw [neumannRemainderR2_def]
  have hlt := latticePhaseInv_quarter_lt_sub_one (le_rfl : (2 : ℝ) ≤ 2)
  have hpi : 0 < 4 / Real.pi := by positivity
  linarith

/-- **High-frequency planar Neumann lattice-count bound**: for every $\lambda \ge \Lambda_1$,
$$W_2(\lambda) < P^{\mathrm{N}}_2(\lambda).$$ -/
theorem unitBallWeylTerm_two_lt_neumannLatticeCount2D_of_Lambda1_le {lam : ℝ}
    (hlam : Lambda1 ≤ lam) :
    unitBallWeylTerm 2 lam < (neumannLatticeCount2D lam : ℝ) := by
  have h2 : 2 ≤ lam := by
    linarith [three_lt_Lambda0_and_Lambda0_lt_four.1,
      Lambda0_lt_Lambda1_and_Lambda1_lt_fourteen.1, hlam]
  rw [unitBallWeylTerm_two]
  linarith [neumannLatticeCount2D_gt_add_R2 h2, neumannRemainderR2_nonneg_of_Lambda1_le hlam]

/-- Exact bridge between the geometric weighted count `neumannLatticeCount2D` and the computable
floor sum `rawNeumannLatticeSum` for $\lambda \ge 0$. -/
theorem neumannLatticeCount2D_eq_rawNeumannLatticeSum {lam : ℝ} (hlam : 0 ≤ lam) :
    neumannLatticeCount2D lam = rawNeumannLatticeSum lam := by
  rw [neumannLatticeCount2D_eq_floor_add_two_mul_sum hlam,
    rawNeumannLatticeSum_eq_sum_realBesselPhase hlam, Real.realBesselPhase_zero_of_nonneg hlam]
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [latticePhase_eq_realBesselPhase_div_pi]

/-- **Certified planar Neumann lattice-count bound on $[3, 14]$**: for every
$\lambda \in [3, 14]$,
$$W_2(\lambda) < P^{\mathrm{N}}_2(\lambda).$$ -/
theorem unitBallWeylTerm_two_lt_neumannLatticeCount2D_of_mem_Icc {lam : ℝ}
    (hlam : lam ∈ Set.Icc 3 14) :
    unitBallWeylTerm 2 lam < (neumannLatticeCount2D lam : ℝ) := by
  rw [unitBallWeylTerm_two,
    neumannLatticeCount2D_eq_rawNeumannLatticeSum (by linarith [hlam.1])]
  exact sq_div_four_lt_rawNeumannLatticeSum_of_mem_Icc hlam

/-- **Intermediate-frequency planar Neumann lattice-count bound**: for every
$\lambda \in (\Lambda_0, \Lambda_1)$,
$$W_2(\lambda) < P^{\mathrm{N}}_2(\lambda).$$ -/
theorem unitBallWeylTerm_two_lt_neumannLatticeCount2D_of_mem_Ioo {lam : ℝ}
    (hlam : lam ∈ Set.Ioo Lambda0 Lambda1) :
    unitBallWeylTerm 2 lam < (neumannLatticeCount2D lam : ℝ) :=
  unitBallWeylTerm_two_lt_neumannLatticeCount2D_of_mem_Icc
    ⟨by linarith [three_lt_Lambda0_and_Lambda0_lt_four.1, hlam.1],
      by linarith [Lambda0_lt_Lambda1_and_Lambda1_lt_fourteen.2, hlam.2]⟩

/-- **Full planar Neumann lattice-count bound above $\Lambda_0$**: for every $\lambda > \Lambda_0$,
$$W_2(\lambda) < P^{\mathrm{N}}_2(\lambda).$$ -/
theorem unitBallWeylTerm_two_lt_neumannLatticeCount2D_of_gt_Lambda0 {lam : ℝ}
    (hlam : Lambda0 < lam) :
    unitBallWeylTerm 2 lam < (neumannLatticeCount2D lam : ℝ) := by
  rcases lt_or_ge lam Lambda1 with hlt | hge
  · exact unitBallWeylTerm_two_lt_neumannLatticeCount2D_of_mem_Ioo ⟨hlam, hlt⟩
  · exact unitBallWeylTerm_two_lt_neumannLatticeCount2D_of_Lambda1_le hge

/-- Low-frequency vanishing of `neumannLatticeCount2D` on $[0, \pi / 4)$, witnessing that the
planar Neumann lattice bound $W_2(\lambda) < P^{\mathrm{N}}_2(\lambda)$ fails on $(0, \pi / 4)$. -/
theorem neumannLatticeCount2D_eq_zero_of_lt_pi_div_four {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam < Real.pi / 4) :
    neumannLatticeCount2D lam = 0 := by
  rw [neumannLatticeCount2D_eq_floor_add_two_mul_sum hlam0]
  have hdiv : lam / Real.pi < 1 / 4 := by
    rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)]
    linarith
  have hf0 : ⌊lam / Real.pi + 3 / 4⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
  have hfl_lam : ⌊lam⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith [Real.pi_lt_four])
  simp [hf0, hfl_lam]

end PlanarNeumann

end Papers.arxiv_2203_07696

end
