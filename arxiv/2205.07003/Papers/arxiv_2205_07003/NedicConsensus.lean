/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongyu Wang, Peng Yi, Jie Chen, "An Optimal
   Distributed Algorithm with Operator Extrapolation for Stochastic Aggregative Games",
   arXiv:2205.07003, https://arxiv.org/abs/2205.07003. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07003.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nedić–Ozdaglar (2009) State Transition Matrices and Geometric Consensus Rate

State transition matrices $\Phi(k, s) = W_k W_{k-1} \cdots W_s$, parameter positivity and range
bounds, the Nedić–Ozdaglar (2009) Proposition 1 geometric convergence bound,
and the periodic swap counterexample showing the necessity of the self-loop lower bound
$w_{ii,k} \ge \eta$ in `arXiv:2205.07003`.

## Main declarations

- State transition matrices: `transitionMatrix`, `transitionMatrix_of_gt`,
  `transitionMatrix_self`, `transitionMatrix_succ_of_le`, `transitionMatrix_eq_mul_of_le`,
  `transitionMatrix_mem_doublyStochastic`, `nonneg_transitionMatrix`,
  `sum_row_transitionMatrix`, `sum_col_transitionMatrix`.
- Parameter bounds: `one_sub_eta_div_pos`, `one_sub_eta_div_lt_one`, `nedicTheta_pos`,
  `one_lt_nedicTheta`, `nedicBeta_pos`, `nedicBeta_lt_one`, `consensusConstant_nonneg`.
- Nedić–Ozdaglar Proposition 1: `abs_transitionMatrix_sub_inv_le`,
  `abs_transitionMatrix_sub_inv_le_of_one_le`.
- Self-loop counterexample: `periodicSwapMatrix`, `periodicSwapMatrix_def`,
  `periodicSwapMatrix_apply`, `periodicSwapMatrix_counterexample`.

## Source correspondence

- `Automatica_OE_AggregativeGame_0301.tex` (`arXiv:2205.07003v1`):
  - Section 2.2 (`Automatica_OE_AggregativeGame_0301.tex:319-336`, Assumption 1, Lemma 1,
    Eq. (2)): `transitionMatrix`, `abs_transitionMatrix_sub_inv_le`,
    `abs_transitionMatrix_sub_inv_le_of_one_le`, `periodicSwapMatrix`,
    `periodicSwapMatrix_counterexample`.
-/

public section

open Filter Set Finset Matrix
open scoped Topology

namespace Papers.arxiv_2205_07003

/-! ### 1. State Transition Matrices -/

section TransitionMatrices

/-- State transition matrix $\Phi(k, s) = W_k W_{k-1} \cdots W_s$ for $k \ge s \ge 0$, with
$\Phi(k, s) = \mathbf{I}_N$ for $k < s$. -/
def transitionMatrix {N : ℕ} (W : ℕ → Matrix (Fin N) (Fin N) ℝ) :
    ℕ → ℕ → Matrix (Fin N) (Fin N) ℝ
  | 0, s => if s = 0 then W 0 else 1
  | k + 1, s => if s ≤ k + 1 then W (k + 1) * transitionMatrix W k s else 1

/-- When $k < s$, $\Phi(k, s) = \mathbf{I}_N$. -/
theorem transitionMatrix_of_gt {N : ℕ} (W : ℕ → Matrix (Fin N) (Fin N) ℝ) {k s : ℕ} (h : k < s) :
    transitionMatrix W k s = 1 := by
  cases k with
  | zero => simp [transitionMatrix, Nat.ne_of_gt h]
  | succ k => simp [transitionMatrix, Nat.not_le_of_gt h]

/-- Base identity $\Phi(k, k) = W_k$. -/
theorem transitionMatrix_self {N : ℕ} (W : ℕ → Matrix (Fin N) (Fin N) ℝ) (k : ℕ) :
    transitionMatrix W k k = W k := by
  cases k with
  | zero => simp [transitionMatrix]
  | succ k =>
    simp [transitionMatrix, transitionMatrix_of_gt W (Nat.lt_succ_self k)]

/-- One-step left multiplication $\Phi(k + 1, s) = W_{k+1} \Phi(k, s)$ for $s \le k + 1$. -/
theorem transitionMatrix_succ_of_le {N : ℕ} (W : ℕ → Matrix (Fin N) (Fin N) ℝ) {k s : ℕ}
    (h : s ≤ k + 1) :
    transitionMatrix W (k + 1) s = W (k + 1) * transitionMatrix W k s := by
  simp [transitionMatrix, h]

/-- Multiplicative cocycle property $\Phi(k, s) = \Phi(k, r + 1) \Phi(r, s)$ for $s \le r \le k$. -/
theorem transitionMatrix_eq_mul_of_le {N : ℕ} (W : ℕ → Matrix (Fin N) (Fin N) ℝ) {k r s : ℕ}
    (hsr : s ≤ r) (hrk : r ≤ k) :
    transitionMatrix W k s = transitionMatrix W k (r + 1) * transitionMatrix W r s := by
  induction k, hrk using Nat.le_induction with
  | base =>
    rw [transitionMatrix_of_gt W (Nat.lt_succ_self r), one_mul]
  | succ k hrk ih =>
    have hsk1 : s ≤ k + 1 := hsr.trans (hrk.trans (Nat.le_succ k))
    have hr1k1 : r + 1 ≤ k + 1 := Nat.succ_le_succ hrk
    rw [transitionMatrix_succ_of_le W hsk1, transitionMatrix_succ_of_le W hr1k1, ih,
      Matrix.mul_assoc]

/-- Products of doubly stochastic matrices remain doubly stochastic. -/
theorem transitionMatrix_mem_doublyStochastic {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ}
    (hds : ∀ m, W m ∈ doublyStochastic ℝ (Fin N)) (k s : ℕ) :
    transitionMatrix W k s ∈ doublyStochastic ℝ (Fin N) := by
  induction k generalizing s with
  | zero =>
    dsimp [transitionMatrix]
    split_ifs
    · exact hds 0
    · exact Submonoid.one_mem _
  | succ k ih =>
    dsimp [transitionMatrix]
    split_ifs
    · exact mul_mem (hds (k + 1)) (ih s)
    · exact Submonoid.one_mem _

/-- Nonnegativity of entries of $\Phi(k, s)$ for doubly stochastic sequences. -/
theorem nonneg_transitionMatrix {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ}
    (hds : ∀ m, W m ∈ doublyStochastic ℝ (Fin N)) (k s : ℕ) {i j : Fin N} :
    0 ≤ transitionMatrix W k s i j :=
  nonneg_of_mem_doublyStochastic (transitionMatrix_mem_doublyStochastic hds k s)

/-- Row-sum-one property of $\Phi(k, s)$ for doubly stochastic sequences. -/
theorem sum_row_transitionMatrix {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ}
    (hds : ∀ m, W m ∈ doublyStochastic ℝ (Fin N)) (k s : ℕ) (i : Fin N) :
    ∑ j : Fin N, transitionMatrix W k s i j = 1 :=
  sum_row_of_mem_doublyStochastic (transitionMatrix_mem_doublyStochastic hds k s) i

/-- Column-sum-one property of $\Phi(k, s)$ for doubly stochastic sequences. -/
theorem sum_col_transitionMatrix {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ}
    (hds : ∀ m, W m ∈ doublyStochastic ℝ (Fin N)) (k s : ℕ) (j : Fin N) :
    ∑ i : Fin N, transitionMatrix W k s i j = 1 :=
  sum_col_of_mem_doublyStochastic (transitionMatrix_mem_doublyStochastic hds k s) j

end TransitionMatrices

/-! ### 2. Nedić–Ozdaglar (2009) Parameter Bounds -/

section NedicParameters

/-- Positivity of $1 - \eta / (4 N^2)$ under Assumption 1. -/
theorem one_sub_eta_div_pos {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {η : ℝ} {B : ℕ}
    (hgraph : IsValidGraphSequence W η B) :
    0 < 1 - η / (4 * (N : ℝ) ^ 2) := by
  have hN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hgraph.one_le_N
  have hNsq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN
  have hden : (0 : ℝ) < 4 * (N : ℝ) ^ 2 := by positivity
  have hdiv : η / (4 * (N : ℝ) ^ 2) < 1 := by
    rw [div_lt_one hden]
    linarith [hgraph.eta_lt_one]
  linarith

/-- Strict upper bound $1 - \eta / (4 N^2) < 1$ under Assumption 1. -/
theorem one_sub_eta_div_lt_one {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {η : ℝ} {B : ℕ}
    (hgraph : IsValidGraphSequence W η B) :
    1 - η / (4 * (N : ℝ) ^ 2) < 1 := by
  have hN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hgraph.one_le_N
  have hden : (0 : ℝ) < 4 * (N : ℝ) ^ 2 := by positivity
  have hdiv : 0 < η / (4 * (N : ℝ) ^ 2) := div_pos hgraph.eta_pos hden
  linarith

/-- Positivity of $\theta = (1 - \eta / (4 N^2))^{-2}$. -/
theorem nedicTheta_pos {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {η : ℝ} {B : ℕ}
    (hgraph : IsValidGraphSequence W η B) :
    0 < nedicTheta N η := by
  rw [nedicTheta_def]
  exact zpow_pos (one_sub_eta_div_pos hgraph) (-2)

/-- Strict lower bound $1 < \theta = (1 - \eta / (4 N^2))^{-2}$. -/
theorem one_lt_nedicTheta {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {η : ℝ} {B : ℕ}
    (hgraph : IsValidGraphSequence W η B) :
    1 < nedicTheta N η := by
  have hpos := one_sub_eta_div_pos hgraph
  have hlt := one_sub_eta_div_lt_one hgraph
  have hsq_pos : 0 < (1 - η / (4 * (N : ℝ) ^ 2)) ^ (2 : ℕ) := pow_pos hpos 2
  have hsq_lt : (1 - η / (4 * (N : ℝ) ^ 2)) ^ (2 : ℕ) < 1 := pow_lt_one₀ hpos.le hlt (by norm_num)
  rw [nedicTheta_def, _root_.zpow_neg]
  exact one_lt_inv₀ hsq_pos |>.mpr hsq_lt

/-- Positivity of $\beta = (1 - \eta / (4 N^2))^{1/B}$. -/
theorem nedicBeta_pos {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {η : ℝ} {B : ℕ}
    (hgraph : IsValidGraphSequence W η B) :
    0 < nedicBeta N η B := by
  rw [nedicBeta_def]
  exact Real.rpow_pos_of_pos (one_sub_eta_div_pos hgraph) _

/-- Strict upper bound $\beta = (1 - \eta / (4 N^2))^{1/B} < 1$. -/
theorem nedicBeta_lt_one {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {η : ℝ} {B : ℕ}
    (hgraph : IsValidGraphSequence W η B) :
    nedicBeta N η B < 1 := by
  have hB : (0 : ℝ) < (B : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hgraph.one_le_B
  rw [nedicBeta_def]
  exact Real.rpow_lt_one (one_sub_eta_div_pos hgraph).le (one_sub_eta_div_lt_one hgraph)
    (div_pos zero_lt_one hB)

/-- Nonnegativity of the consensus error constant $\tilde{C}$. -/
theorem consensusConstant_nonneg {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {η : ℝ} {B : ℕ}
    (hgraph : IsValidGraphSequence W η B) {MH : ℝ} (hMH : 0 ≤ MH) :
    0 ≤ consensusConstant N η B MH := by
  have hθ := (nedicTheta_pos hgraph).le
  have hβ : 0 < 1 - nedicBeta N η B := sub_pos.mpr (nedicBeta_lt_one hgraph)
  rw [consensusConstant_def]
  positivity

end NedicParameters

/-! ### 3. Proof of Nedić–Ozdaglar (2009) Proposition 1 -/

section NedicProposition1

private noncomputable def vecMax {N : ℕ} (hN : 1 ≤ N) (v : Fin N → ℝ) : ℝ :=
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  Finset.univ.sup' Finset.univ_nonempty v

private noncomputable def vecMin {N : ℕ} (hN : 1 ≤ N) (v : Fin N → ℝ) : ℝ :=
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  Finset.univ.inf' Finset.univ_nonempty v

private noncomputable def vecSpread {N : ℕ} (hN : 1 ≤ N) (v : Fin N → ℝ) : ℝ :=
  vecMax hN v - vecMin hN v

private lemma le_vecMax {N : ℕ} (hN : 1 ≤ N) (v : Fin N → ℝ) (i : Fin N) :
    v i ≤ vecMax hN v :=
  Finset.le_sup' v (Finset.mem_univ i)

private lemma vecMin_le {N : ℕ} (hN : 1 ≤ N) (v : Fin N → ℝ) (i : Fin N) :
    vecMin hN v ≤ v i :=
  Finset.inf'_le v (Finset.mem_univ i)

private lemma exists_eq_vecMax {N : ℕ} (hN : 1 ≤ N) (v : Fin N → ℝ) :
    ∃ i : Fin N, v i = vecMax hN v := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  exact ⟨i, hi.symm⟩

private lemma exists_eq_vecMin {N : ℕ} (hN : 1 ≤ N) (v : Fin N → ℝ) :
    ∃ i : Fin N, v i = vecMin hN v := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
  exact ⟨i, hi.symm⟩

private lemma vecSpread_nonneg {N : ℕ} (hN : 1 ≤ N) (v : Fin N → ℝ) :
    0 ≤ vecSpread hN v := by
  obtain ⟨i, _⟩ := exists_eq_vecMax hN v
  exact sub_nonneg.mpr ((vecMin_le hN v i).trans (le_vecMax hN v i))

private lemma abs_sub_le_vecSpread {N : ℕ} (hN : 1 ≤ N) (v : Fin N → ℝ) (i j : Fin N) :
    |v i - v j| ≤ vecSpread hN v := by
  rw [abs_le]
  unfold vecSpread
  constructor
  · linarith [vecMin_le hN v i, le_vecMax hN v j]
  · linarith [le_vecMax hN v i, vecMin_le hN v j]

private lemma vecMin_le_mean_le_vecMax {N : ℕ} (hN : 1 ≤ N) (v : Fin N → ℝ) :
    vecMin hN v ≤ (∑ i : Fin N, v i) / (N : ℝ) ∧
      (∑ i : Fin N, v i) / (N : ℝ) ≤ vecMax hN v := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  constructor
  · rw [le_div_iff₀ hNpos]
    calc vecMin hN v * (N : ℝ)
        = ∑ _ : Fin N, vecMin hN v := by simp [mul_comm]
      _ ≤ ∑ i : Fin N, v i := Finset.sum_le_sum fun i _ ↦ vecMin_le hN v i
  · rw [div_le_iff₀ hNpos]
    calc ∑ i : Fin N, v i
        ≤ ∑ _ : Fin N, vecMax hN v := Finset.sum_le_sum fun i _ ↦ le_vecMax hN v i
      _ = vecMax hN v * (N : ℝ) := by simp [mul_comm]

private lemma vecMax_comp_perm {N : ℕ} (hN : 1 ≤ N) (v : Fin N → ℝ) (π : Equiv.Perm (Fin N)) :
    vecMax hN (v ∘ π) = vecMax hN v := by
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha⟩ := exists_eq_vecMax hN (v ∘ π)
    rw [← ha]
    exact le_vecMax hN v (π a)
  · obtain ⟨i, hi⟩ := exists_eq_vecMax hN v
    rw [← hi]
    have h1 : (v ∘ π) (π.symm i) ≤ vecMax hN (v ∘ π) := le_vecMax hN (v ∘ π) (π.symm i)
    simpa using h1

private lemma vecMin_comp_perm {N : ℕ} (hN : 1 ≤ N) (v : Fin N → ℝ) (π : Equiv.Perm (Fin N)) :
    vecMin hN (v ∘ π) = vecMin hN v := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi⟩ := exists_eq_vecMin hN v
    rw [← hi]
    have h1 : vecMin hN (v ∘ π) ≤ (v ∘ π) (π.symm i) := vecMin_le hN (v ∘ π) (π.symm i)
    simpa using h1
  · obtain ⟨a, ha⟩ := exists_eq_vecMin hN (v ∘ π)
    rw [← ha]
    exact vecMin_le hN v (π a)

private lemma vecSpread_comp_perm {N : ℕ} (hN : 1 ≤ N) (v : Fin N → ℝ) (π : Equiv.Perm (Fin N)) :
    vecSpread hN (v ∘ π) = vecSpread hN v := by
  unfold vecSpread
  rw [vecMax_comp_perm, vecMin_comp_perm]

private noncomputable def levelEnergy {N : ℕ} (c : ℝ) (v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, |v i - c|

private noncomputable def pairEnergy {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, |v i - v j|

private lemma levelEnergy_comp_perm {N : ℕ} (c : ℝ) (v : Fin N → ℝ) (π : Equiv.Perm (Fin N)) :
    levelEnergy c (v ∘ π) = levelEnergy c v := by
  unfold levelEnergy
  exact Equiv.sum_comp π (fun i ↦ |v i - c|)

private lemma pairEnergy_comp_perm {N : ℕ} (v : Fin N → ℝ) (π : Equiv.Perm (Fin N)) :
    pairEnergy (v ∘ π) = pairEnergy v := by
  unfold pairEnergy
  congr 1
  calc ∑ a : Fin N, ∑ b : Fin N, |v (π a) - v (π b)|
      = ∑ a : Fin N, ∑ j : Fin N, |v (π a) - v j| :=
        Finset.sum_congr rfl fun a _ ↦ Equiv.sum_comp π (fun j ↦ |v (π a) - v j|)
    _ = ∑ i : Fin N, ∑ j : Fin N, |v i - v j| :=
        Equiv.sum_comp π (fun i ↦ ∑ j : Fin N, |v i - v j|)

private lemma pairEnergy_nonneg {N : ℕ} (v : Fin N → ℝ) : 0 ≤ pairEnergy v := by
  unfold pairEnergy
  positivity

private lemma pairEnergy_le_half_sq_mul_vecSpread {N : ℕ} (hN : 1 ≤ N) (v : Fin N → ℝ) :
    pairEnergy v ≤ ((N : ℝ) ^ 2 / 2) * vecSpread hN v := by
  unfold pairEnergy
  have hsum : ∑ i : Fin N, ∑ j : Fin N, |v i - v j| ≤ (N : ℝ) ^ 2 * vecSpread hN v := by
    calc ∑ i : Fin N, ∑ j : Fin N, |v i - v j|
        ≤ ∑ _ : Fin N, ∑ _ : Fin N, vecSpread hN v :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ abs_sub_le_vecSpread hN v i j
      _ = (N : ℝ) ^ 2 * vecSpread hN v := by simp [sq, mul_assoc]
  linarith

private lemma mul_vecSpread_le_pairEnergy {N : ℕ} (hN2 : 2 ≤ N) (v : Fin N → ℝ) :
    ((N : ℝ) - 1) * vecSpread (le_trans (by norm_num) hN2) v ≤ pairEnergy v := by
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN2
  by_cases hzero : vecSpread hN1 v = 0
  · rw [hzero, mul_zero]
    exact pairEnergy_nonneg v
  · obtain ⟨imax, himax⟩ := exists_eq_vecMax hN1 v
    obtain ⟨imin, himin⟩ := exists_eq_vecMin hN1 v
    have hne : imax ≠ imin := by
      intro heq
      apply hzero
      unfold vecSpread
      rw [← himax, ← himin, heq, sub_self]
    let S : Finset (Fin N) := Finset.univ.erase imax |>.erase imin
    have hScard : (S.card : ℝ) = (N : ℝ) - 2 := by
      have hc : S.card = N - 2 := by
        have himin_mem : imin ∈ Finset.univ.erase imax :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ imin⟩
        rw [Finset.card_erase_of_mem himin_mem, Finset.card_erase_of_mem (Finset.mem_univ imax),
          Finset.card_univ, Fintype.card_fin]
        omega
      have hsub : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := Nat.cast_sub hN2
      rw [hc, hsub]
    have hlow : ∑ i : Fin N, ∑ j : Fin N, |v i - v j| ≥
        |v imax - v imin| + |v imin - v imax| +
          ∑ k ∈ S, (|v imax - v k| + |v k - v imax| + |v k - v imin| + |v imin - v k|) := by
      let f : Fin N × Fin N → ℝ := fun p ↦ |v p.1 - v p.2|
      have hpair : ∑ i : Fin N, ∑ j : Fin N, |v i - v j| = ∑ p : Fin N × Fin N, f p := by
        rw [Fintype.sum_prod_type]
      rw [hpair]
      let P0 : Finset (Fin N × Fin N) := {(imax, imin), (imin, imax)}
      let Pk : Fin N → Finset (Fin N × Fin N) := fun k ↦
        {(imax, k), (k, imax), (k, imin), (imin, k)}
      have hdisj : Disjoint P0 (S.biUnion Pk) := by
        rw [Finset.disjoint_biUnion_right]
        intro k hk
        have hk1 : k ≠ imin := (Finset.mem_erase.mp hk).1
        have hk2 : k ≠ imax := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [P0, Pk, hne, hk1, hk2]
      have hdisjPk : (S : Set (Fin N)).PairwiseDisjoint Pk := by
        intro k₁ hk₁ k₂ hk₂ h12
        have hk₁_min : k₁ ≠ imin := (Finset.mem_erase.mp hk₁).1
        have hk₁_max : k₁ ≠ imax := (Finset.mem_erase.mp (Finset.mem_erase.mp hk₁).2).1
        have hk₂_min : k₂ ≠ imin := (Finset.mem_erase.mp hk₂).1
        have hk₂_max : k₂ ≠ imax := (Finset.mem_erase.mp (Finset.mem_erase.mp hk₂).2).1
        simp [Pk, h12.symm, hk₂_min, hk₂_max, hk₁_min.symm, hk₁_max.symm]
      calc ∑ p : Fin N × Fin N, f p
          ≥ ∑ p ∈ P0 ∪ S.biUnion Pk, f p :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
        _ = ∑ p ∈ P0, f p + ∑ k ∈ S, ∑ p ∈ Pk k, f p := by
            rw [Finset.sum_union hdisj, Finset.sum_biUnion hdisjPk]
        _ = |v imax - v imin| + |v imin - v imax| +
              ∑ k ∈ S, (|v imax - v k| + |v k - v imax| + |v k - v imin| + |v imin - v k|) := by
            congr 1
            · rw [Finset.sum_pair (by simp [hne])]
            · refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hk1 : k ≠ imin := (Finset.mem_erase.mp hk).1
              have hk2 : k ≠ imax := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              simp [Pk, f, hne, hk1, hk2, hk1.symm, hk2.symm, add_assoc]
    have hmain : |v imax - v imin| + |v imin - v imax| = 2 * vecSpread hN1 v := by
      have hsp := vecSpread_nonneg hN1 v
      rw [himax, himin, abs_sub_comm (vecMin hN1 v) (vecMax hN1 v)]
      unfold vecSpread at hsp ⊢
      rw [abs_of_nonneg hsp]
      ring
    have hk_term : ∀ k ∈ S,
        |v imax - v k| + |v k - v imax| + |v k - v imin| + |v imin - v k| =
          2 * vecSpread hN1 v := by
      intro k _
      rw [himax, himin, abs_sub_comm (v k) (vecMax hN1 v), abs_sub_comm (vecMin hN1 v) (v k),
        abs_of_nonneg (sub_nonneg.mpr (le_vecMax hN1 v k)),
        abs_of_nonneg (sub_nonneg.mpr (vecMin_le hN1 v k))]
      unfold vecSpread
      ring
    have htot : (2 * ((N : ℝ) - 1)) * vecSpread hN1 v ≤
        ∑ i : Fin N, ∑ j : Fin N, |v i - v j| := by
      calc (2 * ((N : ℝ) - 1)) * vecSpread hN1 v
          = 2 * vecSpread hN1 v + ((N : ℝ) - 2) * (2 * vecSpread hN1 v) := by ring
        _ = |v imax - v imin| + |v imin - v imax| +
              ∑ k ∈ S, (|v imax - v k| + |v k - v imax| + |v k - v imin| + |v imin - v k|) := by
            rw [hmain, Finset.sum_congr rfl hk_term, Finset.sum_const, nsmul_eq_mul, hScard]
        _ ≤ ∑ i : Fin N, ∑ j : Fin N, |v i - v j| := hlow
    unfold pairEnergy
    linarith

private lemma pairEnergy_single {N : ℕ} (j : Fin N) :
    pairEnergy (Pi.single j (1 : ℝ)) = (N : ℝ) - 1 := by
  unfold pairEnergy
  have h1 : ∀ a : Fin N, ∑ b : Fin N, |(Pi.single j (1 : ℝ) : Fin N → ℝ) a -
      (Pi.single j (1 : ℝ) : Fin N → ℝ) b| =
      if a = j then (N : ℝ) - 1 else 1 := by
    intro a
    by_cases haj : a = j
    · subst haj
      simp only [↓reduceIte]
      have hterm : ∀ b : Fin N,
          |(Pi.single a (1 : ℝ) : Fin N → ℝ) a - (Pi.single a (1 : ℝ) : Fin N → ℝ) b| =
            1 - (if b = a then 1 else 0) := by
        intro b
        by_cases hba : b = a
        · subst hba; simp
        · simp [hba]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Finset.mem_univ, ↓reduceIte]
    · simp only [haj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp [Pi.single_eq_of_ne haj]
      · intro b _ hbj
        simp [Pi.single_eq_of_ne haj, Pi.single_eq_of_ne hbj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
  have h1' : ∀ a : Fin N,
      (if a = j then (N : ℝ) - 1 else 1) = 1 + (if a = j then (N : ℝ) - 2 else 0) := by
    intro a
    split_ifs <;> ring
  simp_rw [h1, h1', Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.mem_univ, ↓reduceIte]
  ring

private lemma levelEnergy_sub_mulVec_eq {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hds : M ∈ doublyStochastic ℝ (Fin N)) (c : ℝ) (v : Fin N → ℝ) :
    levelEnergy c v - levelEnergy c (M *ᵥ v) =
      ∑ i : Fin N, (∑ j : Fin N, M i j * |v j - c| - |∑ j : Fin N, M i j * (v j - c)|) := by
  have h1 : levelEnergy c v = ∑ i : Fin N, ∑ j : Fin N, M i j * |v j - c| := by
    unfold levelEnergy
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hds j, one_mul]
  have h2 : levelEnergy c (M *ᵥ v) = ∑ i : Fin N, |∑ j : Fin N, M i j * (v j - c)| := by
    unfold levelEnergy
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : (M *ᵥ v) i - c = ∑ j : Fin N, M i j * (v j - c) := by
      simp only [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_row_of_mem_doublyStochastic hds i, one_mul]
    rw [hrow]
  rw [h1, h2, ← Finset.sum_sub_distrib]

private lemma row_abs_gap_nonneg {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hds : M ∈ doublyStochastic ℝ (Fin N)) (z : Fin N → ℝ) (i : Fin N) :
    0 ≤ ∑ j : Fin N, M i j * |z j| - |∑ j : Fin N, M i j * z j| := by
  have habs : |∑ j : Fin N, M i j * z j| ≤ ∑ j : Fin N, M i j * |z j| := by
    calc |∑ j : Fin N, M i j * z j|
        ≤ ∑ j : Fin N, |M i j * z j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin N, M i j * |z j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (nonneg_of_mem_doublyStochastic hds)]
  linarith

private lemma levelEnergy_mulVec_le {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hds : M ∈ doublyStochastic ℝ (Fin N)) (c : ℝ) (v : Fin N → ℝ) :
    levelEnergy c (M *ᵥ v) ≤ levelEnergy c v := by
  have hdiff := levelEnergy_sub_mulVec_eq hds c v
  have hnonneg : 0 ≤ levelEnergy c v - levelEnergy c (M *ᵥ v) := by
    rw [hdiff]
    exact Finset.sum_nonneg fun i _ ↦ row_abs_gap_nonneg hds (fun j ↦ v j - c) i
  linarith

private lemma pairEnergy_mulVec_le {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hds : M ∈ doublyStochastic ℝ (Fin N)) (v : Fin N → ℝ) :
    pairEnergy (M *ᵥ v) ≤ pairEnergy v := by
  unfold pairEnergy
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hrow : ∀ i j : Fin N, |(M *ᵥ v) i - (M *ᵥ v) j| ≤
      ∑ b : Fin N, M j b * |(M *ᵥ v) i - v b| := by
    intro i j
    have heq : (M *ᵥ v) i - (M *ᵥ v) j = ∑ b : Fin N, M j b * ((M *ᵥ v) i - v b) := by
      simp only [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_row_of_mem_doublyStochastic hds j, one_mul]
    rw [heq]
    calc |∑ b : Fin N, M j b * ((M *ᵥ v) i - v b)|
        ≤ ∑ b : Fin N, |M j b * ((M *ᵥ v) i - v b)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ b : Fin N, M j b * |(M *ᵥ v) i - v b| := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (nonneg_of_mem_doublyStochastic hds)]
  calc ∑ i : Fin N, ∑ j : Fin N, |(M *ᵥ v) i - (M *ᵥ v) j|
      ≤ ∑ i : Fin N, ∑ j : Fin N, ∑ b : Fin N, M j b * |(M *ᵥ v) i - v b| :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hrow i j
    _ = ∑ i : Fin N, ∑ b : Fin N, |(M *ᵥ v) i - v b| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hds b, one_mul]
    _ = ∑ b : Fin N, levelEnergy (v b) (M *ᵥ v) := by
        rw [Finset.sum_comm]
        rfl
    _ ≤ ∑ b : Fin N, levelEnergy (v b) v :=
        Finset.sum_le_sum fun b _ ↦ levelEnergy_mulVec_le hds (v b) v
    _ = ∑ i : Fin N, ∑ j : Fin N, |v i - v j| := by
        rw [Finset.sum_comm]
        rfl

private lemma sum_mulVec_of_mem_doublyStochastic {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hds : M ∈ doublyStochastic ℝ (Fin N)) (v : Fin N → ℝ) :
    ∑ i : Fin N, (M *ᵥ v) i = ∑ i : Fin N, v i := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hds j, one_mul]

private lemma row_abs_gap_ge_of_opp_sign {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hds : M ∈ doublyStochastic ℝ (Fin N)) {η : ℝ} (hη : 0 ≤ η) (z : Fin N → ℝ)
    (i j₁ j₂ : Fin N) (hM1 : η ≤ M i j₁) (hM2 : η ≤ M i j₂)
    (hz1 : 0 ≤ z j₁) (hz2 : z j₂ ≤ 0) :
    2 * η * min (z j₁) (-z j₂) ≤
      ∑ j : Fin N, M i j * |z j| - |∑ j : Fin N, M i j * z j| := by
  by_cases hj : j₁ = j₂
  · subst hj
    have hz0 : z j₁ = 0 := le_antisymm hz2 hz1
    have h0 := row_abs_gap_nonneg hds z i
    simp only [hz0, neg_zero, min_self, mul_zero]
    exact h0
  · let S : Finset (Fin N) := (Finset.univ.erase j₁).erase j₂
    have hj2_mem : j₂ ∈ Finset.univ.erase j₁ :=
      Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ j₂⟩
    have hsplit_abs : ∑ j : Fin N, M i j * |z j| =
        M i j₁ * |z j₁| + M i j₂ * |z j₂| + ∑ j ∈ S, M i j * |z j| := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ M i j * |z j|) (Finset.mem_univ j₁),
        ← Finset.add_sum_erase (Finset.univ.erase j₁) (fun j ↦ M i j * |z j|) hj2_mem]
      ring
    have hsplit_raw : ∑ j : Fin N, M i j * z j =
        M i j₁ * z j₁ + M i j₂ * z j₂ + ∑ j ∈ S, M i j * z j := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ M i j * z j) (Finset.mem_univ j₁),
        ← Finset.add_sum_erase (Finset.univ.erase j₁) (fun j ↦ M i j * z j) hj2_mem]
      ring
    have hrem : |∑ j ∈ S, M i j * z j| ≤ ∑ j ∈ S, M i j * |z j| := by
      calc |∑ j ∈ S, M i j * z j|
          ≤ ∑ j ∈ S, |M i j * z j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ S, M i j * |z j| := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (nonneg_of_mem_doublyStochastic hds)]
    have htri : |∑ j : Fin N, M i j * z j| ≤
        |M i j₁ * z j₁ + M i j₂ * z j₂| + |∑ j ∈ S, M i j * z j| := by
      rw [hsplit_raw]
      exact abs_add_le _ _
    let u : ℝ := M i j₁ * z j₁
    let w : ℝ := M i j₂ * (-z j₂)
    have hu : 0 ≤ u := mul_nonneg (nonneg_of_mem_doublyStochastic hds) hz1
    have hw : 0 ≤ w := mul_nonneg (nonneg_of_mem_doublyStochastic hds) (neg_nonneg.mpr hz2)
    have htwo : 2 * min u w ≤
        M i j₁ * |z j₁| + M i j₂ * |z j₂| - |M i j₁ * z j₁ + M i j₂ * z j₂| := by
      rw [abs_of_nonneg hz1, abs_of_nonpos hz2]
      have heq2 : M i j₁ * z j₁ + M i j₂ * z j₂ = u - w := by simp [u, w]
      change 2 * min u w ≤ u + w - |M i j₁ * z j₁ + M i j₂ * z j₂|
      rw [heq2]
      rcases le_total u w with hle | hle
      · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith
      · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith
    have hmin_bound : η * min (z j₁) (-z j₂) ≤ min u w := by
      rw [le_min_iff]
      constructor
      · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hη).trans
          (mul_le_mul_of_nonneg_right hM1 hz1)
      · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hη).trans
          (mul_le_mul_of_nonneg_right hM2 (neg_nonneg.mpr hz2))
    linarith

private lemma levelEnergy_sub_mulVec_ge_of_edge {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ}
    {η : ℝ} {B : ℕ} (hgraph : IsValidGraphSequence W η B) (hself : ∀ k i, η ≤ W k i i)
    (t : ℕ) (c : ℝ) (v : Fin N → ℝ) (i j : Fin N) (hw : 0 < W t i j)
    {δ : ℝ} (hδ : 0 ≤ δ) (hopp : (c + δ ≤ v i ∧ v j ≤ c - δ) ∨ (v i ≤ c - δ ∧ c + δ ≤ v j)) :
    2 * η * δ ≤ levelEnergy c v - levelEnergy c (W t *ᵥ v) := by
  rw [levelEnergy_sub_mulVec_eq (hgraph.doublyStochastic t) c v]
  have hsingle : 2 * η * δ ≤
      ∑ k : Fin N, W t i k * |v k - c| - |∑ k : Fin N, W t i k * (v k - c)| := by
    have hself_ti : η ≤ W t i i := hself t i
    have hedge : η ≤ W t i j := hgraph.pos_weight_ge t i j hw
    rcases hopp with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have h1 := row_abs_gap_ge_of_opp_sign (hgraph.doublyStochastic t) hgraph.eta_pos.le
        (fun k ↦ v k - c) i i j hself_ti hedge (by linarith) (by linarith)
      have hmin : δ ≤ min (v i - c) (-(v j - c)) := le_min (by linarith) (by linarith)
      exact (mul_le_mul_of_nonneg_left hmin (by linarith [hgraph.eta_pos])).trans h1
    · have h1 := row_abs_gap_ge_of_opp_sign (hgraph.doublyStochastic t) hgraph.eta_pos.le
        (fun k ↦ v k - c) i j i hedge hself_ti (by linarith) (by linarith)
      have hmin : δ ≤ min (v j - c) (-(v i - c)) := le_min (by linarith) (by linarith)
      exact (mul_le_mul_of_nonneg_left hmin (by linarith [hgraph.eta_pos])).trans h1
  exact hsingle.trans (Finset.single_le_sum
    (fun k _ ↦ row_abs_gap_nonneg (hgraph.doublyStochastic t) (fun a ↦ v a - c) k)
    (Finset.mem_univ i))

private noncomputable def blockIter {N : ℕ} (W : ℕ → Matrix (Fin N) (Fin N) ℝ) (t₀ : ℕ)
    (v₀ : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => v₀
  | r + 1 => W (t₀ + r) *ᵥ blockIter W t₀ v₀ r

private lemma blockIter_eq_transitionMatrix_mulVec {N : ℕ}
    (W : ℕ → Matrix (Fin N) (Fin N) ℝ) (t₀ : ℕ) (v₀ : Fin N → ℝ) (r : ℕ) :
    blockIter W t₀ v₀ (r + 1) = transitionMatrix W (t₀ + r) t₀ *ᵥ v₀ := by
  induction r with
  | zero =>
    simp [blockIter, transitionMatrix_self]
  | succ r ih =>
    have hle : t₀ ≤ t₀ + r + 1 := by omega
    have heq : t₀ + (r + 1) = t₀ + r + 1 := by omega
    rw [blockIter, ih, heq, transitionMatrix_succ_of_le W hle, Matrix.mulVec_mulVec]

private lemma blockIter_add {N : ℕ} (W : ℕ → Matrix (Fin N) (Fin N) ℝ) (t₀ : ℕ)
    (v₀ : Fin N → ℝ) (a b : ℕ) :
    blockIter W t₀ v₀ (a + b) = blockIter W (t₀ + a) (blockIter W t₀ v₀ a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have heq : t₀ + (a + b) = t₀ + a + b := by omega
    change W (t₀ + (a + b)) *ᵥ blockIter W t₀ v₀ (a + b) =
      W (t₀ + a + b) *ᵥ blockIter W (t₀ + a) (blockIter W t₀ v₀ a) b
    rw [ih, heq]

private lemma sum_blockIter_eq {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ}
    (hds : ∀ m, W m ∈ doublyStochastic ℝ (Fin N)) (t₀ : ℕ) (v₀ : Fin N → ℝ) (r : ℕ) :
    ∑ i : Fin N, blockIter W t₀ v₀ r i = ∑ i : Fin N, v₀ i := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [blockIter, sum_mulVec_of_mem_doublyStochastic (hds (t₀ + r)), ih]

private lemma levelEnergy_blockIter_antitone {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ}
    (hds : ∀ m, W m ∈ doublyStochastic ℝ (Fin N)) (t₀ : ℕ) (c : ℝ) (v₀ : Fin N → ℝ) :
    Antitone (fun r ↦ levelEnergy c (blockIter W t₀ v₀ r)) := by
  refine antitone_nat_of_succ_le fun r ↦ ?_
  exact levelEnergy_mulVec_le (hds (t₀ + r)) c (blockIter W t₀ v₀ r)

private lemma pairEnergy_blockIter_antitone {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ}
    (hds : ∀ m, W m ∈ doublyStochastic ℝ (Fin N)) (t₀ : ℕ) (v₀ : Fin N → ℝ) :
    Antitone (fun r ↦ pairEnergy (blockIter W t₀ v₀ r)) := by
  refine antitone_nat_of_succ_le fun r ↦ ?_
  exact pairEnergy_mulVec_le (hds (t₀ + r)) (blockIter W t₀ v₀ r)

private lemma levelEnergy_block_drop {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ}
    {η : ℝ} {B : ℕ} (hgraph : IsValidGraphSequence W η B) (hself : ∀ k i, η ≤ W k i i)
    (t₀ : ℕ) (ht₀ : 1 ≤ t₀) (v₀ : Fin N → ℝ) (c δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ i : Fin N, δ ≤ |v₀ i - c|)
    (hlow_ex : ∃ i₀ : Fin N, v₀ i₀ ≤ c - δ)
    (hhigh_ex : ∃ j₀ : Fin N, c + δ ≤ v₀ j₀) :
    2 * η * δ ≤ levelEnergy c v₀ - levelEnergy c (blockIter W t₀ v₀ B) := by
  have hant := levelEnergy_blockIter_antitone hgraph.doublyStochastic t₀ c v₀
  by_cases hall : ∀ r < B, ∀ i : Fin N, δ ≤ |blockIter W t₀ v₀ r i - c|
  · by_cases hcross : ∃ r < B, ∃ i j : Fin N, 0 < W (t₀ + r) i j ∧
        ((c + δ ≤ blockIter W t₀ v₀ r i ∧ blockIter W t₀ v₀ r j ≤ c - δ) ∨
         (blockIter W t₀ v₀ r i ≤ c - δ ∧ c + δ ≤ blockIter W t₀ v₀ r j))
    · obtain ⟨r, hrB, i, j, hw, hopp⟩ := hcross
      have hstep := levelEnergy_sub_mulVec_ge_of_edge hgraph hself (t₀ + r) c
        (blockIter W t₀ v₀ r) i j hw hδ.le hopp
      have h0r : levelEnergy c (blockIter W t₀ v₀ r) ≤ levelEnergy c v₀ := hant (Nat.zero_le r)
      have hrB' : levelEnergy c (blockIter W t₀ v₀ B) ≤
          levelEnergy c (blockIter W t₀ v₀ (r + 1)) := hant (Nat.succ_le_of_lt hrB)
      change 2 * η * δ ≤ levelEnergy c (blockIter W t₀ v₀ r) -
        levelEnergy c (blockIter W t₀ v₀ (r + 1)) at hstep
      linarith
    · exfalso
      push Not at hcross
      have hstay : ∀ r ≤ B, ∀ i : Fin N, v₀ i ≤ c - δ → blockIter W t₀ v₀ r i ≤ c - δ := by
        intro r
        induction r with
        | zero => intro _ i hi; exact hi
        | succ r ih =>
          intro hrB i hi
          have hrlt : r < B := Nat.lt_of_succ_le hrB
          have hir : blockIter W t₀ v₀ r i ≤ c - δ := ih (Nat.le_of_lt hrlt) i hi
          have hrow : blockIter W t₀ v₀ (r + 1) i =
              ∑ j : Fin N, W (t₀ + r) i j * blockIter W t₀ v₀ r j := rfl
          rw [hrow]
          calc ∑ j : Fin N, W (t₀ + r) i j * blockIter W t₀ v₀ r j
              ≤ ∑ j : Fin N, W (t₀ + r) i j * (c - δ) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rcases eq_or_lt_of_le (nonneg_of_mem_doublyStochastic
                  (hgraph.doublyStochastic (t₀ + r)) (i := i) (j := j)) with hw0 | hwpos
                · rw [← hw0, zero_mul, zero_mul]
                · have hjgap := hall r hrlt j
                  rcases le_abs.mp hjgap with hjge | hjle
                  · exfalso
                    linarith [(hcross r hrlt i j hwpos).2 hir]
                  · exact mul_le_mul_of_nonneg_left (by linarith) hwpos.le
            _ = c - δ := by
                rw [← Finset.sum_mul,
                  sum_row_of_mem_doublyStochastic (hgraph.doublyStochastic (t₀ + r)) i, one_mul]
      have hstay_high : ∀ r ≤ B, ∀ i : Fin N, c + δ ≤ v₀ i → c + δ ≤ blockIter W t₀ v₀ r i := by
        intro r
        induction r with
        | zero => intro _ i hi; exact hi
        | succ r ihr =>
          intro hrB i hi
          have hrlt' : r < B := Nat.lt_of_succ_le hrB
          have hir : c + δ ≤ blockIter W t₀ v₀ r i := ihr (Nat.le_of_lt hrlt') i hi
          have hrow' : blockIter W t₀ v₀ (r + 1) i =
              ∑ j : Fin N, W (t₀ + r) i j * blockIter W t₀ v₀ r j := rfl
          rw [hrow']
          calc c + δ
              = ∑ j : Fin N, W (t₀ + r) i j * (c + δ) := by
                rw [← Finset.sum_mul,
                  sum_row_of_mem_doublyStochastic (hgraph.doublyStochastic (t₀ + r)) i, one_mul]
            _ ≤ ∑ j : Fin N, W (t₀ + r) i j * blockIter W t₀ v₀ r j := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rcases eq_or_lt_of_le (nonneg_of_mem_doublyStochastic
                  (hgraph.doublyStochastic (t₀ + r)) (i := i) (j := j)) with hw0 | hwpos
                · rw [← hw0, zero_mul, zero_mul]
                · rcases le_abs.mp (hall r hrlt' j) with hjge | hjle
                  · exact mul_le_mul_of_nonneg_left (by linarith) hwpos.le
                  · exfalso
                    linarith [(hcross r hrlt' i j hwpos).1 hir]
      have hprop : ∀ l ∈ Finset.range B, ∀ a b : Fin N, 0 < W (t₀ + l) b a →
          v₀ a ≤ c - δ → v₀ b ≤ c - δ := by
        intro l hl a b hw ha
        have hllt : l < B := Finset.mem_range.mp hl
        have hal : blockIter W t₀ v₀ l a ≤ c - δ := hstay l (Nat.le_of_lt hllt) a ha
        have hbgap := hall l hllt b
        rcases le_abs.mp hbgap with hbge | hble
        · exfalso
          linarith [(hcross l hllt b a hw).1 (by linarith)]
        · have hbl : blockIter W t₀ v₀ l b ≤ c - δ := by linarith
          rcases le_abs.mp (hgap b) with hb0ge | hb0le
          · exfalso
            have hbl_high : c + δ ≤ blockIter W t₀ v₀ l b :=
              hstay_high l (Nat.le_of_lt hllt) b (by linarith)
            linarith
          · linarith
      obtain ⟨i₀, hi₀⟩ := hlow_ex
      obtain ⟨j₀, hj₀⟩ := hhigh_ex
      have hconn := (isStronglyConnectedUnion_iff W B (t₀ - 1)).mp
        (hgraph.union_stronglyConnected (t₀ - 1))
      obtain ⟨p, u, hu0, hup, hpath⟩ := hconn i₀ j₀
      have hreach : ∀ q : Fin (p + 1), v₀ (u q) ≤ c - δ := by
        intro q
        obtain ⟨qv, hqv⟩ := q
        induction qv with
        | zero =>
          have h0 : (⟨0, hqv⟩ : Fin (p + 1)) = 0 := rfl
          rw [h0, hu0]
          exact hi₀
        | succ qv ih =>
          have hqlt : qv < p := Nat.lt_of_succ_lt_succ hqv
          obtain ⟨l, hl, hw⟩ := hpath ⟨qv, hqlt⟩
          have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
          have hlB : l ≤ B := (Finset.mem_Icc.mp hl).2
          have hl_mem : l - 1 ∈ Finset.range B := Finset.mem_range.mpr (by omega)
          have hidx : (t₀ - 1) + l = t₀ + (l - 1) := by omega
          rw [hidx] at hw
          exact hprop (l - 1) hl_mem (u ⟨qv, Nat.lt_trans hqlt (Nat.lt_succ_self p)⟩)
            (u ⟨qv + 1, hqv⟩) hw (ih (Nat.lt_trans hqlt (Nat.lt_succ_self p)))
      have hj₀_low := hreach (Fin.last p)
      rw [hup] at hj₀_low
      linarith
  · push Not at hall
    let P : ℕ → Prop := fun r ↦ ∃ i : Fin N, |blockIter W t₀ v₀ r i - c| < δ
    have hexP : ∃ r, P r := by
      obtain ⟨r, _, i, hi⟩ := hall
      exact ⟨r, i, hi⟩
    classical
    let r₀ := Nat.find hexP
    have hr₀_spec : P r₀ := Nat.find_spec hexP
    have hr₀_lt : r₀ < B := by
      obtain ⟨r, hrB, i, hi⟩ := hall
      exact lt_of_le_of_lt (Nat.find_min' hexP ⟨i, hi⟩) hrB
    have hr₀_ne : r₀ ≠ 0 := by
      intro h0
      obtain ⟨i, hi⟩ := hr₀_spec
      rw [h0] at hi
      exact not_lt_of_ge (hgap i) hi
    obtain ⟨s, hs_eq⟩ := Nat.exists_eq_succ_of_ne_zero hr₀_ne
    rw [hs_eq] at hr₀_spec hr₀_lt
    have hs_all : ∀ k : Fin N, δ ≤ |blockIter W t₀ v₀ s k - c| := by
      intro k
      by_contra hnot
      push Not at hnot
      exact Nat.find_min hexP (by omega : s < r₀) ⟨k, hnot⟩
    obtain ⟨i, hi_lt⟩ := hr₀_spec
    have hex_high : ∃ j₁ : Fin N, 0 < W (t₀ + s) i j₁ ∧ c + δ ≤ blockIter W t₀ v₀ s j₁ := by
      by_contra hno
      push Not at hno
      have hle : blockIter W t₀ v₀ (s + 1) i ≤ c - δ := by
        have hrow : blockIter W t₀ v₀ (s + 1) i =
            ∑ j : Fin N, W (t₀ + s) i j * blockIter W t₀ v₀ s j := rfl
        rw [hrow]
        calc ∑ j : Fin N, W (t₀ + s) i j * blockIter W t₀ v₀ s j
            ≤ ∑ j : Fin N, W (t₀ + s) i j * (c - δ) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rcases eq_or_lt_of_le (nonneg_of_mem_doublyStochastic
                (hgraph.doublyStochastic (t₀ + s)) (i := i) (j := j)) with hw0 | hwpos
              · rw [← hw0, zero_mul, zero_mul]
              · rcases le_abs.mp (hs_all j) with hjge | hjle
                · linarith [hno j hwpos]
                · exact mul_le_mul_of_nonneg_left (by linarith) hwpos.le
          _ = c - δ := by
              rw [← Finset.sum_mul,
                sum_row_of_mem_doublyStochastic (hgraph.doublyStochastic (t₀ + s)) i, one_mul]
      have hge := (abs_lt.mp hi_lt).1
      linarith
    have hex_low : ∃ j₂ : Fin N, 0 < W (t₀ + s) i j₂ ∧ blockIter W t₀ v₀ s j₂ ≤ c - δ := by
      by_contra hno
      push Not at hno
      have hge : c + δ ≤ blockIter W t₀ v₀ (s + 1) i := by
        have hrow : blockIter W t₀ v₀ (s + 1) i =
            ∑ j : Fin N, W (t₀ + s) i j * blockIter W t₀ v₀ s j := rfl
        rw [hrow]
        calc c + δ
            = ∑ j : Fin N, W (t₀ + s) i j * (c + δ) := by
              rw [← Finset.sum_mul,
                sum_row_of_mem_doublyStochastic (hgraph.doublyStochastic (t₀ + s)) i, one_mul]
          _ ≤ ∑ j : Fin N, W (t₀ + s) i j * blockIter W t₀ v₀ s j := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rcases eq_or_lt_of_le (nonneg_of_mem_doublyStochastic
                (hgraph.doublyStochastic (t₀ + s)) (i := i) (j := j)) with hw0 | hwpos
              · rw [← hw0, zero_mul, zero_mul]
              · rcases le_abs.mp (hs_all j) with hjge | hjle
                · exact mul_le_mul_of_nonneg_left (by linarith) hwpos.le
                · linarith [hno j hwpos]
      have hlt := (abs_lt.mp hi_lt).2
      linarith
    obtain ⟨j₁, hw1, hj1⟩ := hex_high
    obtain ⟨j₂, hw2, hj2⟩ := hex_low
    have hstep : 2 * η * δ ≤
        levelEnergy c (blockIter W t₀ v₀ s) - levelEnergy c (blockIter W t₀ v₀ (s + 1)) := by
      rcases le_abs.mp (hs_all i) with hige | hile
      · exact levelEnergy_sub_mulVec_ge_of_edge hgraph hself (t₀ + s) c (blockIter W t₀ v₀ s)
          i j₂ hw2 hδ.le (Or.inl ⟨by linarith, hj2⟩)
      · exact levelEnergy_sub_mulVec_ge_of_edge hgraph hself (t₀ + s) c (blockIter W t₀ v₀ s)
          i j₁ hw1 hδ.le (Or.inr ⟨by linarith, hj1⟩)
    have h0s : levelEnergy c (blockIter W t₀ v₀ s) ≤ levelEnergy c v₀ := hant (Nat.zero_le s)
    have hsB : levelEnergy c (blockIter W t₀ v₀ B) ≤
        levelEnergy c (blockIter W t₀ v₀ (s + 1)) := hant hr₀_lt.le
    linarith

private lemma pairEnergy_eq_sum_lt {N : ℕ} (s : Fin N → ℝ) (hs : Antitone s) :
    pairEnergy s = ∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ a < b), (s a - s b) := by
  unfold pairEnergy
  have hdiag : ∀ a b : Fin N, |s a - s b| =
      (if a < b then s a - s b else 0) + (if b < a then s b - s a else 0) := by
    intro a b
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp [hab, not_lt_of_gt hab, abs_of_nonneg (sub_nonneg.mpr (hs hab.le))]
    · simp
    · simp only [hba, not_lt_of_gt hba, ↓reduceIte, zero_add]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hs hba.le))]
  simp_rw [hdiag, Finset.sum_add_distrib]
  have hswap : ∑ a : Fin N, ∑ b : Fin N, (if b < a then s b - s a else 0) =
      ∑ a : Fin N, ∑ b : Fin N, (if a < b then s a - s b else 0) := by
    rw [Finset.sum_comm]
  rw [hswap, ← two_mul, ← mul_assoc, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_filter]

private lemma pairEnergy_eq_sum_prefix {N : ℕ} (hN2 : 2 ≤ N) (s : Fin N → ℝ) (hs : Antitone s) :
    pairEnergy s =
      2 * ∑ k ∈ Finset.range (N - 1), ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ a.val ≤ k), s a -
        ((N : ℝ) - 1) * ∑ a : Fin N, s a := by
  rw [pairEnergy_eq_sum_lt s hs]
  have h1 : ∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ a < b), (s a - s b) =
      ∑ a : Fin N, (((N - 1 - a.val : ℕ) : ℝ) - (a.val : ℝ)) * s a := by
    have hsplit : ∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ a < b), (s a - s b) =
        (∑ a : Fin N, ∑ _ ∈ Finset.univ.filter (fun b : Fin N ↦ a < b), s a) -
        (∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ a < b), s b) := by
      simp_rw [Finset.sum_sub_distrib]
    rw [hsplit]
    have hpos : ∑ a : Fin N, ∑ _ ∈ Finset.univ.filter (fun b : Fin N ↦ a < b), s a =
        ∑ a : Fin N, ((N - 1 - a.val : ℕ) : ℝ) * s a := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : (Finset.univ.filter (fun b : Fin N ↦ a < b)).card = N - 1 - a.val := by
        have heq : Finset.univ.filter (fun b : Fin N ↦ a < b) =
            (Finset.Ioo a.val N).attach.map
              ⟨fun x ↦ ⟨x.1, (Finset.mem_Ioo.mp x.2).2⟩, fun x y h ↦ by
                exact Subtype.ext (congrArg Fin.val h)⟩ := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Finset.mem_Ioo, Subtype.exists, Fin.ext_iff]
          constructor
          · intro h
            exact ⟨b.val, ⟨h, b.isLt⟩, rfl⟩
          · rintro ⟨x, ⟨hlt, _⟩, rfl⟩
            exact hlt
        rw [heq, Finset.card_map, Finset.card_attach, Nat.card_Ioo]
        omega
      exact congrArg Nat.cast hcard
    have hneg : ∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ a < b), s b =
        ∑ b : Fin N, (b.val : ℝ) * s b := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : (Finset.univ.filter (fun a : Fin N ↦ a < b)).card = b.val := by
        have heq : Finset.univ.filter (fun a : Fin N ↦ a < b) =
            (Finset.range b.val).attach.map
              ⟨fun x ↦ ⟨x.1, Nat.lt_trans (Finset.mem_range.mp x.2) b.isLt⟩, fun x y h ↦ by
                exact Subtype.ext (congrArg Fin.val h)⟩ := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Finset.mem_range, Subtype.exists, Fin.ext_iff]
          constructor
          · intro h
            exact ⟨a.val, h, rfl⟩
          · rintro ⟨x, hlt, rfl⟩
            exact hlt
        rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
      exact congrArg Nat.cast hcard
    rw [hpos, hneg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  have h2 : ∑ k ∈ Finset.range (N - 1), ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ a.val ≤ k), s a =
      ∑ a : Fin N, ((N - 1 - a.val : ℕ) : ℝ) * s a := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : ((Finset.range (N - 1)).filter (fun k ↦ a.val ≤ k)).card = N - 1 - a.val := by
      have heq : (Finset.range (N - 1)).filter (fun k ↦ a.val ≤ k) = Finset.Ico a.val (N - 1) := by
        ext k
        simp
        omega
      rw [heq, Nat.card_Ico]
    exact congrArg Nat.cast hcard
  rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have ha1 : a.val ≤ N - 1 := Nat.le_pred_of_lt a.isLt
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN2
  have hcast1 : ((N - 1 - a.val : ℕ) : ℝ) = (N : ℝ) - 1 - (a.val : ℝ) := by
    rw [Nat.cast_sub ha1, Nat.cast_sub hN1]
    simp
  rw [hcast1]
  ring

private lemma levelEnergy_eq_prefix_of_antitone {N : ℕ} (s : Fin N → ℝ)
    (hs : Antitone s) (k : ℕ) (hk : k < N - 1) (c : ℝ)
    (hc1 : c ≤ s ⟨k, by omega⟩) (hc2 : s ⟨k + 1, by omega⟩ ≤ c) :
    levelEnergy c s =
      2 * ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ a.val ≤ k), s a -
        ∑ a : Fin N, s a + ((N : ℝ) - 2 * ((k : ℝ) + 1)) * c := by
  unfold levelEnergy
  have hsplit : ∑ a : Fin N, |s a - c| =
      (∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ a.val ≤ k), |s a - c|) +
      (∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ ¬ a.val ≤ k), |s a - c|) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hle_sum : ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ a.val ≤ k), |s a - c| =
      ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ a.val ≤ k), (s a - c) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hak : a.val ≤ k := (Finset.mem_filter.mp ha).2
    have hsa : s ⟨k, by omega⟩ ≤ s a := hs (Fin.mk_le_mk.mpr hak)
    exact abs_of_nonneg (by linarith)
  have hgt_sum : ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ ¬ a.val ≤ k), |s a - c| =
      ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ ¬ a.val ≤ k), (c - s a) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hak : k + 1 ≤ a.val := Nat.succ_le_of_lt (Nat.not_le.mp (Finset.mem_filter.mp ha).2)
    have hsa : s a ≤ s ⟨k + 1, by omega⟩ := hs (Fin.mk_le_mk.mpr hak)
    rw [abs_sub_comm]
    exact abs_of_nonneg (by linarith)
  rw [hle_sum, hgt_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hcard1 : ((Finset.univ.filter (fun a : Fin N ↦ a.val ≤ k)).card : ℝ) = (k : ℝ) + 1 := by
    have heq : Finset.univ.filter (fun a : Fin N ↦ a.val ≤ k) =
        (Finset.range (k + 1)).attach.map
          ⟨fun x ↦ ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩, fun x y h ↦
            Subtype.ext (Fin.ext_iff.mp h)⟩ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Finset.mem_range, Subtype.exists, Fin.ext_iff]
      constructor
      · intro h
        exact ⟨a.val, Nat.lt_succ_of_le h, rfl⟩
      · rintro ⟨x, hlt, rfl⟩
        exact Nat.lt_succ_iff.mp hlt
    rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
    push_cast
    ring
  have hcard2 : ((Finset.univ.filter (fun a : Fin N ↦ ¬ a.val ≤ k)).card : ℝ) =
      (N : ℝ) - ((k : ℝ) + 1) := by
    have htot := Finset.card_filter_add_card_filter_not (fun a : Fin N ↦ a.val ≤ k)
      (s := (Finset.univ : Finset (Fin N)))
    simp only [Finset.card_univ, Fintype.card_fin] at htot
    have htotR : ((Finset.univ.filter (fun a : Fin N ↦ a.val ≤ k)).card : ℝ) +
        ((Finset.univ.filter (fun a : Fin N ↦ ¬ a.val ≤ k)).card : ℝ) = (N : ℝ) := by
      exact_mod_cast htot
    linarith
  have hsum_tot : (∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ a.val ≤ k), s a) +
      (∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ ¬ a.val ≤ k), s a) = ∑ a : Fin N, s a :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  simp only [Finset.sum_const, nsmul_eq_mul, hcard1, hcard2]
  linarith

private lemma prefix_sum_le_of_levelEnergy {N : ℕ} (s' : Fin N → ℝ) (k : ℕ) (hk : k < N)
    (c : ℝ) :
    2 * ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ a.val ≤ k), s' a -
      ∑ a : Fin N, s' a + ((N : ℝ) - 2 * ((k : ℝ) + 1)) * c ≤ levelEnergy c s' := by
  unfold levelEnergy
  have hsplit : ∑ a : Fin N, |s' a - c| =
      (∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ a.val ≤ k), |s' a - c|) +
      (∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ ¬ a.val ≤ k), |s' a - c|) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hle_sum : ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ a.val ≤ k), (s' a - c) ≤
      ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ a.val ≤ k), |s' a - c| :=
    Finset.sum_le_sum fun a _ ↦ le_abs_self _
  have hgt_sum : ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ ¬ a.val ≤ k), (c - s' a) ≤
      ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ ¬ a.val ≤ k), |s' a - c| :=
    Finset.sum_le_sum fun a _ ↦ neg_sub (s' a) c ▸ neg_le_abs (s' a - c)
  rw [Finset.sum_sub_distrib] at hle_sum
  rw [Finset.sum_sub_distrib] at hgt_sum
  have htot := Finset.card_filter_add_card_filter_not (fun a : Fin N ↦ a.val ≤ k)
    (s := (Finset.univ : Finset (Fin N)))
  simp only [Finset.card_univ, Fintype.card_fin] at htot
  have htotR : ((Finset.univ.filter (fun a : Fin N ↦ a.val ≤ k)).card : ℝ) +
      ((Finset.univ.filter (fun a : Fin N ↦ ¬ a.val ≤ k)).card : ℝ) = (N : ℝ) := by
    exact_mod_cast htot
  have hsum_tot : (∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ a.val ≤ k), s' a) +
      (∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ ¬ a.val ≤ k), s' a) = ∑ a : Fin N, s' a :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hc1 : ((Finset.univ.filter (fun a : Fin N ↦ a.val ≤ k)).card : ℝ) = (k : ℝ) + 1 := by
    have heq : Finset.univ.filter (fun a : Fin N ↦ a.val ≤ k) =
        (Finset.range (k + 1)).attach.map
          ⟨fun x ↦ ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩, fun x y h ↦
            Subtype.ext (Fin.ext_iff.mp h)⟩ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Finset.mem_range, Subtype.exists, Fin.ext_iff]
      constructor
      · intro h
        exact ⟨a.val, Nat.lt_succ_of_le h, rfl⟩
      · rintro ⟨x, hlt, rfl⟩
        exact Nat.lt_succ_iff.mp hlt
    rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
    push_cast
    ring
  have hc2 : ((Finset.univ.filter (fun a : Fin N ↦ ¬ a.val ≤ k)).card : ℝ) =
      (N : ℝ) - ((k : ℝ) + 1) := by linarith
  simp only [Finset.sum_const, nsmul_eq_mul] at hle_sum hgt_sum
  rw [hc1] at hle_sum
  rw [hc2] at hgt_sum
  linarith

private lemma pairEnergy_block_drop {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ}
    {η : ℝ} {B : ℕ} (hgraph : IsValidGraphSequence W η B) (hself : ∀ k i, η ≤ W k i i)
    (hN2 : 2 ≤ N) (t₀ : ℕ) (ht₀ : 1 ≤ t₀) (v₀ : Fin N → ℝ) :
    pairEnergy (blockIter W t₀ v₀ B) ≤
      (1 - η / (4 * (N : ℝ) ^ 2)) * pairEnergy v₀ := by
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN2
  let vB : Fin N → ℝ := blockIter W t₀ v₀ B
  let σ : Equiv.Perm (Fin N) := Tuple.sortDesc v₀
  let τ : Equiv.Perm (Fin N) := Tuple.sortDesc vB
  let s : Fin N → ℝ := v₀ ∘ σ
  let s' : Fin N → ℝ := vB ∘ τ
  have hs : Antitone s := Tuple.antitone_sortDesc v₀
  have hs' : Antitone s' := Tuple.antitone_sortDesc vB
  let g : ℕ → ℝ := fun k ↦ if hk : k < N then s ⟨k, hk⟩ else 0
  have hstep_k : ∀ k ∈ Finset.range (N - 1),
      2 * ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ a.val ≤ k), s' a - ∑ a : Fin N, s' a ≤
        2 * ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ a.val ≤ k), s a - ∑ a : Fin N, s a -
          η * (g k - g (k + 1)) := by
    intro k hkMem
    have hk : k < N - 1 := Finset.mem_range.mp hkMem
    let ik : Fin N := ⟨k, by omega⟩
    let ik1 : Fin N := ⟨k + 1, by omega⟩
    have hgk : g k = s ik := by simp [g, ik, (by omega : k < N)]
    have hgk1 : g (k + 1) = s ik1 := by simp [g, ik1, (by omega : k + 1 < N)]
    rw [hgk, hgk1]
    by_cases hlt : s ik1 < s ik
    · let c : ℝ := (s ik + s ik1) / 2
      let δ : ℝ := (s ik - s ik1) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      have hc_plus : c + δ = s ik := by dsimp only [c, δ]; ring
      have hc_minus : c - δ = s ik1 := by dsimp only [c, δ]; ring
      have hgap : ∀ i : Fin N, δ ≤ |v₀ i - c| := by
        intro i
        set a : Fin N := σ.symm i
        have hva : s a = v₀ i := by simp [s, a]
        rw [← hva]
        by_cases hak : a.val ≤ k
        · have hsa : s ik ≤ s a := hs (Fin.mk_le_mk.mpr hak)
          exact (by linarith : δ ≤ s a - c).trans (le_abs_self _)
        · have hak1 : k + 1 ≤ a.val := Nat.succ_le_of_lt (Nat.not_le.mp hak)
          have hsa : s a ≤ s ik1 := hs (Fin.mk_le_mk.mpr hak1)
          exact (by linarith : δ ≤ c - s a).trans (neg_sub (s a) c ▸ neg_le_abs _)
      have hlow_ex : ∃ i₀ : Fin N, v₀ i₀ ≤ c - δ := ⟨σ ik1, by change s ik1 ≤ c - δ; linarith⟩
      have hhigh_ex : ∃ j₀ : Fin N, c + δ ≤ v₀ j₀ := ⟨σ ik, by change c + δ ≤ s ik; linarith⟩
      have hdrop := levelEnergy_block_drop hgraph hself t₀ ht₀ v₀ c δ hδ hgap hlow_ex hhigh_ex
      have h2ηδ : 2 * η * δ = η * (s ik - s ik1) := by dsimp only [δ]; ring
      have he_s : levelEnergy c s = levelEnergy c v₀ := levelEnergy_comp_perm c v₀ σ
      have he_s' : levelEnergy c s' = levelEnergy c vB := levelEnergy_comp_perm c vB τ
      have hpre_s' := prefix_sum_le_of_levelEnergy s' k (by omega) c
      have heq_s := levelEnergy_eq_prefix_of_antitone s hs k hk c (by linarith) (by linarith)
      linarith
    · push Not at hlt
      have heq_ik : s ik = s ik1 := le_antisymm hlt (hs (Fin.mk_le_mk.mpr (Nat.le_succ k)))
      have hant := levelEnergy_blockIter_antitone hgraph.doublyStochastic t₀ (s ik) v₀
        (Nat.zero_le B)
      change levelEnergy (s ik) vB ≤ levelEnergy (s ik) v₀ at hant
      have he_s : levelEnergy (s ik) s = levelEnergy (s ik) v₀ :=
        levelEnergy_comp_perm (s ik) v₀ σ
      have he_s' : levelEnergy (s ik) s' = levelEnergy (s ik) vB :=
        levelEnergy_comp_perm (s ik) vB τ
      have hpre_s' := prefix_sum_le_of_levelEnergy s' k (by omega) (s ik)
      have heq_s := levelEnergy_eq_prefix_of_antitone s hs k hk (s ik) le_rfl (by linarith)
      have hzero_term : η * (s ik - s ik1) = 0 := by rw [heq_ik, sub_self, mul_zero]
      linarith
  have hsum_all := Finset.sum_le_sum hstep_k
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum_all
  have hcastN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN1, Nat.cast_one]
  have hpair_s' :
      (∑ k ∈ Finset.range (N - 1),
        2 * ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ a.val ≤ k), s' a) -
      (∑ _ ∈ Finset.range (N - 1), ∑ a : Fin N, s' a) = pairEnergy vB := by
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hcastN1,
      ← pairEnergy_eq_sum_prefix hN2 s' hs', pairEnergy_comp_perm]
  have hpair_s :
      (∑ k ∈ Finset.range (N - 1),
        2 * ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ a.val ≤ k), s a) -
      (∑ _ ∈ Finset.range (N - 1), ∑ a : Fin N, s a) = pairEnergy v₀ := by
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hcastN1,
      ← pairEnergy_eq_sum_prefix hN2 s hs, pairEnergy_comp_perm]
  have htele :
      (∑ k ∈ Finset.range (N - 1), η * (g k - g (k + 1))) = η * vecSpread hN1 v₀ := by
    rw [← Finset.mul_sum, Finset.sum_range_sub' g (N - 1)]
    congr 1
    have hg0 : g 0 = s ⟨0, by omega⟩ := by simp [g, (by omega : 0 < N)]
    have hgN1 : g (N - 1) = s ⟨N - 1, by omega⟩ := by simp [g, (by omega : N - 1 < N)]
    rw [hg0, hgN1, ← vecSpread_comp_perm hN1 v₀ σ]
    unfold vecSpread
    have hmax : s ⟨0, by omega⟩ = vecMax hN1 s := by
      have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
      refine le_antisymm (le_vecMax hN1 s _) ?_
      exact Finset.sup'_le Finset.univ_nonempty s fun (a : Fin N) _ ↦
        hs (Fin.mk_le_mk.mpr (Nat.zero_le a.val))
    have hmin : s ⟨N - 1, by omega⟩ = vecMin hN1 s := by
      have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
      refine le_antisymm ?_ (vecMin_le hN1 s _)
      refine Finset.le_inf' Finset.univ_nonempty s fun (a : Fin N) _ ↦
        hs (Fin.mk_le_mk.mpr ?_)
      exact Nat.le_pred_of_lt a.isLt
    rw [hmax, hmin]
  rw [hpair_s', hpair_s, htele] at hsum_all
  have hspread := pairEnergy_le_half_sq_mul_vecSpread hN1 v₀
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hNsq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hdrop2 : (2 * η / (N : ℝ) ^ 2) * pairEnergy v₀ ≤ η * vecSpread hN1 v₀ := by
    have hcoef_nonneg : 0 ≤ 2 * η / (N : ℝ) ^ 2 :=
      div_nonneg (mul_nonneg zero_le_two hgraph.eta_pos.le) hNsq_pos.le
    have h1 := mul_le_mul_of_nonneg_left hspread hcoef_nonneg
    have heq : (2 * η / (N : ℝ) ^ 2) * (((N : ℝ) ^ 2 / 2) * vecSpread hN1 v₀) =
        η * vecSpread hN1 v₀ := by
      field_simp
    linarith
  have hquarter : (η / (4 * (N : ℝ) ^ 2)) * pairEnergy v₀ ≤
      (2 * η / (N : ℝ) ^ 2) * pairEnergy v₀ := by
    have hpe : 0 ≤ pairEnergy v₀ := pairEnergy_nonneg v₀
    have hcoef : η / (4 * (N : ℝ) ^ 2) ≤ 2 * η / (N : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) hNsq_pos]
      nlinarith [hgraph.eta_pos]
    exact mul_le_mul_of_nonneg_right hcoef hpe
  linarith

private lemma pairEnergy_blockIter_mul_B_le {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ}
    {η : ℝ} {B : ℕ} (hgraph : IsValidGraphSequence W η B) (hself : ∀ k i, η ≤ W k i i)
    (hN2 : 2 ≤ N) (s : ℕ) (hs : 1 ≤ s) (v₀ : Fin N → ℝ) (q : ℕ) :
    pairEnergy (blockIter W s v₀ (q * B)) ≤
      (1 - η / (4 * (N : ℝ) ^ 2)) ^ q * pairEnergy v₀ := by
  induction q with
  | zero => simp [blockIter]
  | succ q ih =>
    have hmul : (q + 1) * B = q * B + B := Nat.succ_mul q B
    rw [hmul, blockIter_add, pow_succ', mul_assoc]
    calc pairEnergy (blockIter W (s + q * B) (blockIter W s v₀ (q * B)) B)
        ≤ (1 - η / (4 * (N : ℝ) ^ 2)) * pairEnergy (blockIter W s v₀ (q * B)) :=
          pairEnergy_block_drop hgraph hself hN2 (s + q * B) (by omega) _
      _ ≤ (1 - η / (4 * (N : ℝ) ^ 2)) * ((1 - η / (4 * (N : ℝ) ^ 2)) ^ q * pairEnergy v₀) :=
          mul_le_mul_of_nonneg_left ih (one_sub_eta_div_pos hgraph).le

private lemma pairEnergy_transitionMatrix_mulVec_le_of_one_le {N : ℕ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {η : ℝ} {B : ℕ}
    (hgraph : IsValidGraphSequence W η B) (hself : ∀ k i, η ≤ W k i i) (hN2 : 2 ≤ N)
    {k s : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) (v₀ : Fin N → ℝ) :
    pairEnergy (transitionMatrix W k s *ᵥ v₀) ≤
      nedicTheta N η * nedicBeta N η B ^ (k - s + 1) * pairEnergy v₀ := by
  let γ : ℝ := 1 - η / (4 * (N : ℝ) ^ 2)
  have hγ_pos : 0 < γ := one_sub_eta_div_pos hgraph
  have hγ_lt : γ < 1 := one_sub_eta_div_lt_one hgraph
  let m : ℕ := k - s + 1
  have hm_eq : transitionMatrix W k s *ᵥ v₀ = blockIter W s v₀ m := by
    have hk_eq : s + (k - s) = k := Nat.add_sub_of_le hsk
    have hbi := blockIter_eq_transitionMatrix_mulVec W s v₀ (k - s)
    rw [hk_eq] at hbi
    exact hbi.symm
  let q : ℕ := m / B
  have hqB : q * B ≤ m := Nat.div_mul_le_self m B
  have hanti : pairEnergy (blockIter W s v₀ m) ≤ pairEnergy (blockIter W s v₀ (q * B)) :=
    pairEnergy_blockIter_antitone hgraph.doublyStochastic s v₀ hqB
  have hblock := pairEnergy_blockIter_mul_B_le hgraph hself hN2 s hs v₀ q
  have hB_pos : (0 : ℝ) < (B : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hgraph.one_le_B
  have hpow_le : γ ^ q ≤ nedicTheta N η * nedicBeta N η B ^ m := by
    have hneg2 : (-2 : ℝ) = ((-2 : ℤ) : ℝ) := by norm_num
    have hθ_eq : nedicTheta N η = γ ^ (-2 : ℝ) := by
      rw [nedicTheta_def]
      dsimp only [γ]
      rw [hneg2, Real.rpow_intCast]
    have hβ_eq : nedicBeta N η B ^ m = γ ^ ((m : ℝ) / (B : ℝ)) := by
      rw [nedicBeta_def]
      dsimp only [γ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hγ_pos.le, one_div_mul_eq_div]
    rw [hθ_eq, hβ_eq, ← Real.rpow_add hγ_pos, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_lt.le ?_
    have hm_lt : m < B * (q + 1) := Nat.lt_mul_div_succ m hgraph.one_le_B
    have hm_le : (m : ℝ) ≤ ((q : ℝ) + 1) * (B : ℝ) := by
      have h1 : m ≤ (q + 1) * B := by
        rw [Nat.mul_comm]
        exact le_of_lt hm_lt
      exact_mod_cast h1
    have hdiv_le : (m : ℝ) / (B : ℝ) ≤ (q : ℝ) + 1 := (div_le_iff₀ hB_pos).mpr hm_le
    linarith
  rw [hm_eq]
  exact hanti.trans (hblock.trans (mul_le_mul_of_nonneg_right hpow_le (pairEnergy_nonneg v₀)))

private lemma pairEnergy_transitionMatrix_mulVec_le {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ}
    {η : ℝ} {B : ℕ} (hgraph : IsValidGraphSequence W η B) (hself : ∀ k i, η ≤ W k i i)
    (hN2 : 2 ≤ N) {k s : ℕ} (hsk : s ≤ k) (v₀ : Fin N → ℝ) :
    pairEnergy (transitionMatrix W k s *ᵥ v₀) ≤
      nedicTheta N η * nedicBeta N η B ^ (k - s) * pairEnergy v₀ := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [Nat.sub_self, pow_zero, mul_one, transitionMatrix_self]
      calc pairEnergy (W 0 *ᵥ v₀)
          ≤ pairEnergy v₀ := pairEnergy_mulVec_le (hgraph.doublyStochastic 0) v₀
        _ = 1 * pairEnergy v₀ := (one_mul _).symm
        _ ≤ nedicTheta N η * pairEnergy v₀ :=
            mul_le_mul_of_nonneg_right (one_lt_nedicTheta hgraph).le (pairEnergy_nonneg v₀)
    · have hsplit := transitionMatrix_eq_mul_of_le W le_rfl (Nat.zero_le k)
      rw [transitionMatrix_self] at hsplit
      rw [hsplit, ← Matrix.mulVec_mulVec, Nat.sub_zero]
      have h1 := pairEnergy_transitionMatrix_mulVec_le_of_one_le hgraph hself hN2 le_rfl hk
        (W 0 *ᵥ v₀)
      have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
      rw [hk_eq] at h1
      have h2 := pairEnergy_mulVec_le (hgraph.doublyStochastic 0) v₀
      have hθβ : 0 ≤ nedicTheta N η * nedicBeta N η B ^ k :=
        mul_nonneg (nedicTheta_pos hgraph).le (pow_nonneg (nedicBeta_pos hgraph).le k)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hθβ)
  · have h1 := pairEnergy_transitionMatrix_mulVec_le_of_one_le hgraph hself hN2 hs hsk v₀
    have hβ_pow : nedicBeta N η B ^ (k - s + 1) ≤ nedicBeta N η B ^ (k - s) := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (nedicBeta_pos hgraph).le _)
        (nedicBeta_lt_one hgraph).le
    have hle : nedicTheta N η * nedicBeta N η B ^ (k - s + 1) * pairEnergy v₀ ≤
        nedicTheta N η * nedicBeta N η B ^ (k - s) * pairEnergy v₀ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hβ_pow (nedicTheta_pos hgraph).le)
        (pairEnergy_nonneg v₀)
    exact h1.trans hle

private lemma abs_transitionMatrix_sub_inv_le_of_bound {N : ℕ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {η : ℝ} {B : ℕ}
    (hgraph : IsValidGraphSequence W η B) {k s : ℕ} (i j : Fin N) {r : ℝ} (hr : 0 ≤ r)
    (hpe : 2 ≤ N →
      pairEnergy (transitionMatrix W k s *ᵥ Pi.single j (1 : ℝ)) ≤
        r * pairEnergy (Pi.single j (1 : ℝ))) :
    |transitionMatrix W k s i j - 1 / (N : ℝ)| ≤ r := by
  have hN1 : 1 ≤ N := hgraph.one_le_N
  rcases eq_or_lt_of_le hN1 with hNeq1 | hNgt1
  · subst hNeq1
    have hi0 : i = 0 := Subsingleton.elim i 0
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hi0 hj0
    have hrow := sum_row_transitionMatrix hgraph.doublyStochastic k s 0
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hrow
    rw [hrow]
    simpa only [Nat.cast_one, div_one, sub_self, abs_zero] using hr
  · have hN2 : 2 ≤ N := hNgt1
    let ej : Fin N → ℝ := Pi.single j 1
    let u : Fin N → ℝ := transitionMatrix W k s *ᵥ ej
    have hui : u i = transitionMatrix W k s i j := by
      simp [u, ej]
    have hsum_u : ∑ a : Fin N, u a = 1 := by
      rw [sum_mulVec_of_mem_doublyStochastic (transitionMatrix_mem_doublyStochastic
        hgraph.doublyStochastic k s) ej]
      simp [ej]
    have hmean : (∑ a : Fin N, u a) / (N : ℝ) = 1 / (N : ℝ) := by rw [hsum_u]
    have hbounds := vecMin_le_mean_le_vecMax hN1 u
    rw [hmean] at hbounds
    have habs_spread : |transitionMatrix W k s i j - 1 / (N : ℝ)| ≤ vecSpread hN1 u := by
      rw [← hui, abs_le]
      unfold vecSpread
      constructor
      · linarith [vecMin_le hN1 u i, hbounds.2]
      · linarith [le_vecMax hN1 u i, hbounds.1]
    have hspread_pe := mul_vecSpread_le_pairEnergy hN2 u
    have hpe_decay := hpe hN2
    rw [pairEnergy_single j] at hpe_decay
    have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    have hspread_le : vecSpread hN1 u ≤ r := by
      nlinarith
    exact habs_spread.trans hspread_le

/-- Sharp Nedić–Ozdaglar (2009) Proposition 1 bound for positive start times $k \ge s \ge 1$:
since the product $\Phi(k, s) = W_k \cdots W_s$ contains $k - s + 1$ matrices drawn from
$\bigcup_{l=1}^B \mathcal{E}_{t+l}$, $\left|[\Phi(k, s)]_{ij} - \frac{1}{N}\right| \le
\theta \beta^{k - s + 1}$. In particular, at $s = 1$,
$\left|[\Phi(k, 1)]_{ij} - \frac{1}{N}\right| \le \theta \beta^k$
(`Automatica_OE_AggregativeGame_0301.tex:912`). -/
theorem abs_transitionMatrix_sub_inv_le_of_one_le {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ}
    {η : ℝ} {B : ℕ} (hgraph : IsValidGraphSequence W η B) (hself : ∀ k i, η ≤ W k i i)
    {k s : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) (i j : Fin N) :
    |transitionMatrix W k s i j - 1 / (N : ℝ)| ≤
      nedicTheta N η * nedicBeta N η B ^ (k - s + 1) :=
  abs_transitionMatrix_sub_inv_le_of_bound hgraph i j
    (mul_nonneg (nedicTheta_pos hgraph).le (pow_nonneg (nedicBeta_pos hgraph).le _))
    fun hN2 ↦ pairEnergy_transitionMatrix_mulVec_le_of_one_le hgraph hself hN2 hs hsk _

/-- Nedić–Ozdaglar (2009) Proposition 1 (Lemma 1, Eq. (2),
`Automatica_OE_AggregativeGame_0301.tex:331-336`): under Assumption 1 together with the self-loop
lower bound $w_{ii,k} \ge \eta$, for all $k \ge s \ge 0$ and all players $i, j$,
$$\left|[\Phi(k, s)]_{ij} - \frac{1}{N}\right| \le \theta \beta^{k - s}.$$ -/
theorem abs_transitionMatrix_sub_inv_le {N : ℕ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ}
    {η : ℝ} {B : ℕ} (hgraph : IsValidGraphSequence W η B) (hself : ∀ k i, η ≤ W k i i)
    {k s : ℕ} (hsk : s ≤ k) (i j : Fin N) :
    |transitionMatrix W k s i j - 1 / (N : ℝ)| ≤ nedicTheta N η * nedicBeta N η B ^ (k - s) :=
  abs_transitionMatrix_sub_inv_le_of_bound hgraph i j
    (mul_nonneg (nedicTheta_pos hgraph).le (pow_nonneg (nedicBeta_pos hgraph).le _))
    fun hN2 ↦ pairEnergy_transitionMatrix_mulVec_le hgraph hself hN2 hsk _

end NedicProposition1

/-! ### 4. Counterexample Without Self-Loop Lower Bound -/

section SelfLoopCounterexample

/-- Two-node periodic swap matrix $W = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, which is
doubly stochastic with positive entries $\ge 1/2$ and strongly connected in $B = 1$ step, yet
violates the self-loop lower bound $w_{ii,k} \ge \eta$ omitted in Assumption 1. -/
@[expose] def periodicSwapMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

theorem periodicSwapMatrix_def :
    periodicSwapMatrix = Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 1 :=
  rfl

@[simp, grind =]
theorem periodicSwapMatrix_apply (i j : Fin 2) :
    periodicSwapMatrix i j = if i = j then 0 else 1 :=
  rfl

private lemma periodicSwapMatrix_mul_self :
    periodicSwapMatrix * periodicSwapMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma transitionMatrix_periodicSwapMatrix (k : ℕ) :
    transitionMatrix (fun _ ↦ periodicSwapMatrix) k 0 =
      if Even k then periodicSwapMatrix else 1 := by
  induction k with
  | zero => simp [transitionMatrix]
  | succ k ih =>
    rw [transitionMatrix_succ_of_le _ (Nat.zero_le _), ih]
    by_cases hk : Even k
    · have hnot : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp [hk, hnot, periodicSwapMatrix_mul_self]
    · have hev : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp [hk, hev]

/-- Counterexample showing Lemma 1 (`Automatica_OE_AggregativeGame_0301.tex:331-336`, citing
Nedić and Ozdaglar (2009, Proposition 1)) fails without the self-loop lower bound
$w_{ii,k} \ge \eta$: for $N = 2$ and constant weight sequence
$W_k = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, `IsValidGraphSequence W (1 / 2) 1` holds
literally, yet $|[\Phi(k, 0)]_{0,0} - 1/2| = 1/2$ for all $k \ge 0$, violating the geometric
bound $\theta \beta^k$ for all sufficiently large $k$. -/
theorem periodicSwapMatrix_counterexample :
    let W : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ periodicSwapMatrix
    IsValidGraphSequence W (1 / 2) 1 ∧
      (∀ k : ℕ, |transitionMatrix W k 0 0 0 - 1 / 2| = 1 / 2) ∧
      (∃ k : ℕ, nedicTheta 2 (1 / 2) * nedicBeta 2 (1 / 2) 1 ^ k <
        |transitionMatrix W k 0 0 0 - 1 / 2|) := by
  intro W
  refine ⟨?_, ?_, ?_⟩
  · refine
      { one_le_N := by decide
        eta_pos := by norm_num
        eta_lt_one := by norm_num
        one_le_B := le_rfl
        doublyStochastic := fun _ ↦ ?_
        pos_weight_ge := fun _ i j hij ↦ ?_
        union_stronglyConnected := fun k ↦ (isStronglyConnectedUnion_iff W 1 k).mpr fun i j ↦ ?_ }
    · rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [W]
      · fin_cases i <;> simp [W, Fin.sum_univ_two]
      · fin_cases j <;> simp [W, Fin.sum_univ_two]
    · fin_cases i <;> fin_cases j <;> simp [W] at hij ⊢ <;> norm_num
    · fin_cases i <;> fin_cases j
      · refine ⟨2, ![0, 1, 0], rfl, rfl, fun r ↦ ?_⟩
        fin_cases r <;> exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simp [W]⟩
      · refine ⟨1, ![0, 1], rfl, rfl, fun r ↦ ?_⟩
        fin_cases r
        exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simp [W]⟩
      · refine ⟨1, ![1, 0], rfl, rfl, fun r ↦ ?_⟩
        fin_cases r
        exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simp [W]⟩
      · refine ⟨2, ![1, 0, 1], rfl, rfl, fun r ↦ ?_⟩
        fin_cases r <;> exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simp [W]⟩
  · intro k
    have htm := transitionMatrix_periodicSwapMatrix k
    by_cases hk : Even k
    · simp [W, htm, hk, abs_neg]
    · simp [W, htm, hk]
      norm_num
  · have hβ_nonneg : 0 ≤ nedicBeta 2 (1 / 2) 1 := by
      rw [nedicBeta_def]
      exact Real.rpow_nonneg (by norm_num) _
    have hβ_lt_one : nedicBeta 2 (1 / 2) 1 < 1 := by
      rw [nedicBeta_def]
      exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
    have hlim : Tendsto (fun k : ℕ ↦ nedicTheta 2 (1 / 2) * nedicBeta 2 (1 / 2) 1 ^ k)
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ_nonneg hβ_lt_one).const_mul
        (nedicTheta 2 (1 / 2))
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    refine ⟨k, ?_⟩
    have htm := transitionMatrix_periodicSwapMatrix k
    by_cases hev : Even k
    · simp only [W, htm, hev, ↓reduceIte, periodicSwapMatrix_apply, zero_sub, abs_neg]
      norm_num
      exact hk
    · simp only [W, htm, hev, ↓reduceIte, Matrix.one_apply_eq]
      norm_num
      exact hk

end SelfLoopCounterexample

end Papers.arxiv_2205_07003
