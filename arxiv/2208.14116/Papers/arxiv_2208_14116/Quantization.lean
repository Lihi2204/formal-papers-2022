/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Usman A.
   Khan, Alireza Aghasi, Themistoklis Charalambous, "Distributed Constraint-Coupled Optimization
   over Lossy Networks", arXiv:2208.14116, https://arxiv.org/abs/2208.14116. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Mohammadreza Doostmohammadian, Usman A. Khan, Alireza Aghasi,
  and Themistoklis Charalambous
Title: Distributed Constraint-Coupled Optimization over Lossy Networks
Source: arXiv:2208.14116 (v1), https://arxiv.org/abs/2208.14116
Copyright: Copyright (c) 2022 The Author(s).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode).
The source work is provided without warranties (see Section 5 of the CC BY 4.0 license).
Modifications: Adapted (AI-generated Lean 4 formalization) from arXiv:2208.14116 (v1).
Notice of non-endorsement: Neither the authors nor the licensor endorse this formalization.
-/

public import «Papers».arxiv_2208_14116.Convergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Quantized Neighborhood Convergence and Literal-Assumption Counterexamples

This module formalizes the quantized / perturbed link-communication neighborhood convergence
claim and the sharpness counterexamples for the literal wording of Assumptions 1 and 3 in
`arXiv:2208.14116v1` (Section 3):

1. **Quantized / perturbed neighborhood convergence (`quantized_neighborhood_convergence`)**:
   when link messages suffer bounded additive perturbation $|\tilde{g}_l(z) - g_l(z)| \le \Delta$
   (e.g. uniform quantization or single-bit sign exchange where `eq_boundkK` is violated near the
   origin, `drop_comm.tex` lines 184 and 224), trajectories on strongly convex objectives remain
   primal-feasible and their residual cost $F(\tilde{\mathbf{x}}(k)) - F(\mathbf{x}^*)$ contracts
   linearly into an explicit $O(\Delta^2)$ neighborhood.
2. **Literal Assumption 1 counterexample (`literal_assumption_1_counterexample`)**:
   exhibits smooth strictly convex objectives on `Fin 2` satisfying `LiteralLocalObjectiveAss`
   whose constrained infimum on $x_0 + x_1 = 0$ is unattained.
3. **Literal Assumption 3 counterexample (`literal_assumption_3_counterexample`)**:
   exhibits strongly convex quadratic objectives on `Fin 2`, a connected symmetric weight matrix,
   and an origin-sector-bounded link nonlinearity $g_l$ satisfying `LiteralNonlinearityAss` that
   admits non-optimal fixed points for every step size $\eta > 0$.
-/

@[expose] public section

namespace Papers.arxiv_2208_14116

/-! ### 1. Quantized / Perturbed Neighborhood Convergence -/

section QuantizedNeighborhood

private lemma sum_fin_sub (g : ℕ → ℝ) :
    ∀ N : ℕ, ∑ s : Fin N, (g (s.val + 1) - g s.val) = g N - g 0
  | 0 => by simp
  | N + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_fin_sub g N]
    ring

private lemma sum_mul_skew_eq {V : Type*} [Fintype V] {W : Matrix V V ℝ} (hsymm : W.IsSymm)
    {H : V → V → ℝ} (hskew : ∀ i j : V, H j i = -H i j) (z : V → ℝ) :
    ∑ i : V, z i * ∑ j : V, W i j * H i j =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, W i j * (z i - z j) * H i j := by
  have hswap :
      ∑ i : V, z i * ∑ j : V, W i j * H i j = - ∑ i : V, z i * ∑ j : V, W i j * H j i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hskew j i]; ring
  have hcomm :
      ∑ i : V, z i * ∑ j : V, W i j * H j i = ∑ i : V, ∑ j : V, W i j * z j * H i j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm.apply i j]; ring
  have hsplit :
      ∑ i : V, ∑ j : V, W i j * (z i - z j) * H i j =
        (∑ i : V, ∑ j : V, W i j * z i * H i j) - (∑ i : V, ∑ j : V, W i j * z j * H i j) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  have hleft :
      ∑ i : V, ∑ j : V, W i j * z i * H i j = ∑ i : V, z i * ∑ j : V, W i j * H i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

private lemma offdiag_weight_le_lamn {V : Type*} [Fintype V]
    {W_seq : ℕ → Matrix V V ℝ} {B : ℕ} {lam2 lamn : ℝ}
    (hspec : UniformSpectralBounds W_seq B lam2 lamn) (t : ℕ) {i j : V} (hij : i ≠ j) :
    W_seq t i j ≤ lamn := by
  classical
  rcases hspec with ⟨_, _, hnonneg, hsymm, hWB⟩
  let W_B : Matrix V V ℝ := ∑ s : Fin (B + 1), W_seq (t + s.val)
  have hWB_nn : ∀ a b : V, 0 ≤ W_B a b := fun a b ↦ by
    dsimp [W_B]; rw [Matrix.sum_apply]
    exact Finset.sum_nonneg fun s _ ↦ hnonneg (t + s.val) a b
  have hWB_bal : W_B.IsWeightBalanced := unionMatrix_isWeightBalanced W_seq hsymm t (B + 1)
  let v : V → ℝ := fun a ↦ if a = i then 1 else if a = j then -1 else 0
  have hray := Matrix.dotProduct_outLaplacian_mulVec_le_maxLapEigenvalue hWB_nn hWB_bal v
  rw [Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet hWB_bal] at hray
  have hdot : v ⬝ᵥ v = 2 := by
    have hsq : ∀ a : V, v a * v a = if a = i then 1 else if a = j then 1 else 0 := fun a ↦ by
      dsimp [v]; split_ifs <;> norm_num
    change ∑ a : V, v a * v a = 2
    simp_rw [hsq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∑ a ∈ (Finset.univ.erase i).erase j,
        (if a = i then (1 : ℝ) else if a = j then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        have haj : a ≠ j := (Finset.mem_erase.mp ha).1
        have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        simp [hai, haj]
    simp [hij.symm, hrest]
    norm_num
  have hterm_le : 2 * W_B i j ≤ 2⁻¹ * ∑ a : V, ∑ b : V, W_B a b * (v a - v b) ^ 2 := by
    have hsingle : W_B i j * (v i - v j) ^ 2 ≤ ∑ a : V, ∑ b : V, W_B a b * (v a - v b) ^ 2 :=
      le_trans (Finset.single_le_sum (f := fun b ↦ W_B i b * (v i - v b) ^ 2)
        (fun b _ ↦ mul_nonneg (hWB_nn i b) (sq_nonneg _)) (Finset.mem_univ j))
        (Finset.single_le_sum (f := fun a ↦ ∑ b : V, W_B a b * (v a - v b) ^ 2)
          (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_nonneg (hWB_nn a b) (sq_nonneg _))
          (Finset.mem_univ i))
    have hvij : W_B i j * (v i - v j) ^ 2 = 4 * W_B i j := by
      simp [v, hij.symm]; ring
    linarith
  have hle_WB : W_seq t i j ≤ W_B i j := by
    dsimp [W_B]; rw [Matrix.sum_apply]
    let s₀ : Fin (B + 1) := ⟨0, Nat.succ_pos B⟩
    simpa [s₀] using Finset.single_le_sum (fun s _ ↦ hnonneg (t + s.val) i j)
      (Finset.mem_univ s₀)
  have hmax_le : W_B.maxLapEigenvalue * (v ⬝ᵥ v) ≤ 2 * lamn := by
    rw [hdot, mul_comm]; exact mul_le_mul_of_nonneg_left (hWB t).2 zero_le_two
  linarith

private lemma linear_recurrence_le {a : ℕ → ℝ} {r E : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hE : 0 ≤ E) (hrec : ∀ m : ℕ, a (m + 1) ≤ (1 - r) * a m + E) :
    ∀ m : ℕ, a m ≤ (1 - r) ^ m * a 0 + (∑ j : Fin m, (1 - r) ^ j.val) * E
  | 0 => by simp
  | m + 1 => by
    have ih := linear_recurrence_le hr0 hr1 hE hrec m
    have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
    calc a (m + 1) ≤ (1 - r) * a m + E := hrec m
      _ ≤ (1 - r) * ((1 - r) ^ m * a 0 + (∑ j : Fin m, (1 - r) ^ j.val) * E) + E :=
            add_le_add (mul_le_mul_of_nonneg_left ih h1r) le_rfl
      _ = (1 - r) ^ (m + 1) * a 0 + (∑ j : Fin (m + 1), (1 - r) ^ j.val) * E := by
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
            rw [← Finset.mul_sum]
            ring

private lemma geom_fin_sum_le_inv {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (m : ℕ) :
    ∑ j : Fin m, (1 - r) ^ j.val ≤ 1 / r := by
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have hmul : ∀ n : ℕ, r * ∑ j : Fin n, (1 - r) ^ j.val = 1 - (1 - r) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, pow_succ]
      ring
  have hle1 : r * ∑ j : Fin m, (1 - r) ^ j.val ≤ 1 := by
    rw [hmul m]; linarith [pow_nonneg h1r m]
  exact (le_div_iff₀ hr0).mpr (by linarith)

private lemma step_drift_bound {a : ℕ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hstep : ∀ t : ℕ, a (t + 1) ≤ a t + d) (m : ℕ) :
    ∀ q : ℕ, a (m + q) ≤ a m + (q : ℝ) * d
  | 0 => by simp
  | q + 1 => by
    have ih := step_drift_bound hd hstep m q
    have h1 : a (m + (q + 1)) ≤ a (m + q) + d := by
      rw [← add_assoc]
      exact hstep (m + q)
    push_cast
    linarith

private lemma window_recurrence_neighborhood {a : ℕ → ℝ} {B : ℕ} {r E_blk C_step Δ ε : ℝ}
    (ha_nn : ∀ k : ℕ, 0 ≤ a k) (hr_pos : 0 < r) (hr_le : r ≤ 1 / 2)
    (hE_blk_nn : 0 ≤ E_blk) (hC_step_nn : 0 ≤ C_step) (hε : 0 < ε)
    (hstep_a : ∀ t : ℕ, a (t + 1) ≤ a t + C_step * Δ ^ 2)
    (hwin_pert : ∀ k : ℕ, a (k + (B + 1)) ≤ (1 - r) * a k + E_blk * Δ ^ 2) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      a k ≤ (E_blk / r + (B : ℝ) * C_step) * Δ ^ 2 + ε := by
  let b_seq : ℕ → ℝ := fun m ↦ a ((B + 1) * m)
  have hb_rec : ∀ m : ℕ, b_seq (m + 1) ≤ (1 - r) * b_seq m + E_blk * Δ ^ 2 := fun m ↦ by
    have heq : (B + 1) * (m + 1) = (B + 1) * m + (B + 1) := by ring
    dsimp [b_seq]
    rw [heq]
    exact hwin_pert ((B + 1) * m)
  have hb_bound : ∀ m : ℕ, b_seq m ≤ (1 - r) ^ m * a 0 + (E_blk / r) * Δ ^ 2 := by
    intro m
    have hlin := linear_recurrence_le hr_pos.le (hr_le.trans (by norm_num))
      (mul_nonneg hE_blk_nn (sq_nonneg Δ)) hb_rec m
    dsimp [b_seq] at hlin
    have hgeom := geom_fin_sum_le_inv hr_pos (hr_le.trans (by norm_num)) m
    have hmul_E :
        (∑ j : Fin m, (1 - r) ^ j.val) * (E_blk * Δ ^ 2) ≤ (1 / r) * (E_blk * Δ ^ 2) :=
      mul_le_mul_of_nonneg_right hgeom (mul_nonneg hE_blk_nn (sq_nonneg Δ))
    have heq : (1 / r) * (E_blk * Δ ^ 2) = (E_blk / r) * Δ ^ 2 := by ring
    exact hlin.trans (by rw [← heq]; exact add_le_add le_rfl hmul_E)
  have ha_all : ∀ k : ℕ,
      a k ≤ (1 - r) ^ (k / (B + 1)) * a 0 + (E_blk / r + (B : ℝ) * C_step) * Δ ^ 2 := by
    intro k
    have hdiv_eq : k = (B + 1) * (k / (B + 1)) + k % (B + 1) := (Nat.div_add_mod k (B + 1)).symm
    have hmod_le : ((k % (B + 1) : ℕ) : ℝ) ≤ (B : ℝ) := by
      have hlt : k % (B + 1) < B + 1 := Nat.mod_lt k (Nat.succ_pos B)
      exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp hlt)
    have hdrift := step_drift_bound (mul_nonneg hC_step_nn (sq_nonneg Δ))
      hstep_a ((B + 1) * (k / (B + 1))) (k % (B + 1))
    rw [← hdiv_eq] at hdrift
    have hq_le : ((k % (B + 1) : ℕ) : ℝ) * (C_step * Δ ^ 2) ≤ (B : ℝ) * C_step * Δ ^ 2 := by
      calc ((k % (B + 1) : ℕ) : ℝ) * (C_step * Δ ^ 2)
            ≤ (B : ℝ) * (C_step * Δ ^ 2) :=
              mul_le_mul_of_nonneg_right hmod_le (mul_nonneg hC_step_nn (sq_nonneg Δ))
        _ = (B : ℝ) * C_step * Δ ^ 2 := by ring
    have hb_k := hb_bound (k / (B + 1))
    dsimp [b_seq] at hb_k
    linarith
  have h1r_nn : 0 ≤ 1 - r := by linarith
  have h1r_lt : 1 - r < 1 := by linarith
  rcases eq_or_lt_of_le (ha_nn 0) with ha0_zero | ha0_pos
  · refine ⟨0, fun k _ ↦ ?_⟩
    have hk := ha_all k
    rw [← ha0_zero, mul_zero, zero_add] at hk
    exact hk.trans (le_add_of_nonneg_right hε.le)
  · obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hε ha0_pos) h1r_lt
    have hMa0 : (1 - r) ^ M * a 0 ≤ ε := by
      rw [lt_div_iff₀ ha0_pos] at hM
      exact hM.le
    refine ⟨(B + 1) * M, fun k hk ↦ ?_⟩
    have hMk : M ≤ k / (B + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos B)).mpr (by linarith)
    have hpow_le : (1 - r) ^ (k / (B + 1)) ≤ (1 - r) ^ M :=
      pow_le_pow_of_le_one h1r_nn h1r_lt.le hMk
    have hterm_le : (1 - r) ^ (k / (B + 1)) * a 0 ≤ ε :=
      (mul_le_mul_of_nonneg_right hpow_le ha0_pos.le).trans hMa0
    linarith [ha_all k]

/-- **Quantized / perturbed neighborhood convergence** (`drop_comm.tex` lines 184 & 224):
on strongly convex objectives (`StronglyConvexObjectiveAss`), there exist a unique optimal
allocation $\mathbf{x}^*$ and a uniform error constant $C_{\mathrm{err}} \ge 0$ (independent of
the perturbation level $\Delta$, perturbed link map $\tilde{g}_l$, and feasible initialization
$\mathbf{x}_0$) such that whenever link communications suffer bounded additive perturbation /
quantization error $|\tilde{g}_l(z) - g_l(z)| \le \Delta$ (for instance under uniform quantization
or single-bit sign exchange where `eq_boundkK` fails near the origin), every trajectory
$\tilde{\mathbf{x}}(k)$ remains primal-feasible and its residual cost
$F(\tilde{\mathbf{x}}(k)) - F(\mathbf{x}^*)$ contracts linearly into the $C_{\mathrm{err}}
\Delta^2 + \varepsilon$ neighborhood in finite time for every $\varepsilon > 0$. -/
theorem quantized_neighborhood_convergence {V : Type*} [Fintype V] {f f' : V → ℝ → ℝ}
    {b v u : ℝ} (hsc : StronglyConvexObjectiveAss f f' v u)
    {W_seq : ℕ → Matrix V V ℝ} {B : ℕ} {lam2 lamn : ℝ}
    (hspec : UniformSpectralBounds W_seq B lam2 lamn)
    {g_n g_l : ℝ → ℝ} {κ_n K_n κ_l K_l : ℝ}
    (hnonlin : RepairedNonlinearityAss g_n g_l κ_n K_n κ_l K_l)
    (hgn_lip : ∀ a b : ℝ, |g_n a - g_n b| ≤ K_n * |a - b|)
    (η : ℝ) (hη_pos : 0 < η)
    (hη_lt : η * ((B : ℝ) + 1) < stepSizeThreshold κ_n K_n κ_l K_l u lam2 lamn) :
    ∃ (x_star : V → ℝ) (C_err : ℝ), IsOptimalAllocation f b x_star ∧ 0 ≤ C_err ∧
      ∀ (g_l_tilde : ℝ → ℝ) (Δ : ℝ), 0 ≤ Δ → (∀ z : ℝ, |g_l_tilde z - g_l z| ≤ Δ) →
        ∀ (x₀ : V → ℝ), IsFeasibleAllocation b x₀ →
          (∀ k : ℕ, IsFeasibleAllocation b (allocSeq f' W_seq g_n g_l_tilde η x₀ k)) ∧
          (∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
            totalObjective f (allocSeq f' W_seq g_n g_l_tilde η x₀ k) -
              totalObjective f x_star ≤ C_err * Δ ^ 2 + ε) := by
  classical
  have : Nontrivial V := nontrivial_of_uniformSpectralBounds hspec
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hex_feas : ∃ x : V → ℝ, IsFeasibleAllocation b x :=
    ⟨fun _ ↦ b / (Fintype.card V : ℝ), by
      simp [isFeasibleAllocation_iff, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_ne]⟩
  have hloc : RepairedLocalObjectiveAss f f' b u :=
    stronglyConvexObjectiveAss_to_repaired hsc hex_feas
  obtain ⟨x_star, hx_star⟩ := hloc.2.2.2.2
  rcases hsc with ⟨hv, hvu, hderiv, hmono, hlip⟩
  rcases hspec with ⟨h2, hn, hnonneg, hsymm, hWB⟩
  rcases hnonlin with ⟨hnode, hlink⟩
  rcases hnode with ⟨hκn, hKn, hodd_n, hg_n0, hsec_n⟩
  rcases hlink with ⟨hκl, hKl, hodd_l, hg_l0, hsec_l⟩
  have hloc' : RepairedLocalObjectiveAss f f' b u :=
    ⟨hloc.1, hloc.2.1, hderiv, hlip, ⟨x_star, hx_star⟩⟩
  have hspec' : UniformSpectralBounds W_seq B lam2 lamn := ⟨h2, hn, hnonneg, hsymm, hWB⟩
  have hnonlin' : RepairedNonlinearityAss g_n g_l κ_n K_n κ_l K_l :=
    ⟨⟨hκn, hKn, hodd_n, hg_n0, hsec_n⟩, ⟨hκl, hKl, hodd_l, hg_l0, hsec_l⟩⟩
  have hKn_pos : 0 < K_n := hκn.trans_le hKn
  have hKl_pos : 0 < K_l := hκl.trans_le hKl
  have hn_pos : 0 < lamn := h2.trans_le hn
  have hu : 0 < u := hv.trans_le hvu
  have hpl : ∀ x : V → ℝ, IsFeasibleAllocation b x →
      totalObjective f x - totalObjective f x_star ≤
        (1 / (2 * v)) * ∑ i : V, dispersion f' x i ^ 2 := by
    intro x hx
    let m_z : ℝ := (∑ j : V, f' j (x j)) / (Fintype.card V : ℝ)
    have hsum_diff : ∑ i : V, m_z * (x_star i - x i) = 0 := by
      have h1 : ∑ i : V, x_star i = b := hx_star.1
      have h2' : ∑ i : V, x i = b := hx
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, h1, h2', sub_self, mul_zero]
    have hterm : ∀ i : V,
        f i (x i) - f i (x_star i) + m_z * (x_star i - x i) ≤
          (1 / (2 * v)) * dispersion f' x i ^ 2 := by
      intro i
      have hlow := strong_convex_lower_of_deriv (hderiv i) (hmono i) (x i) (x_star i)
      have hdisp_eq : f' i (x i) = m_z + dispersion f' x i := by simp [m_z, dispersion_def]
      rw [hdisp_eq, add_mul] at hlow
      have hlow' : f i (x i) - f i (x_star i) + m_z * (x_star i - x i) ≤
          -dispersion f' x i * (x_star i - x i) - v * (x_star i - x i) ^ 2 := by
        linarith
      have hquad : -dispersion f' x i * (x_star i - x i) - v * (x_star i - x i) ^ 2 ≤
          (1 / (2 * v)) * dispersion f' x i ^ 2 := by
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * v)]
        nlinarith [sq_nonneg (v * (x_star i - x i) + dispersion f' x i),
          sq_nonneg (v * (x_star i - x i))]
      exact hlow'.trans hquad
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_diff, add_zero,
      ← Finset.mul_sum] at hsum
    exact hsum
  have hden_pos : 0 < u * lamn ^ 2 * K_n ^ 2 * K_l ^ 2 := by positivity
  have hη_scaled : η * ((B : ℝ) + 1) * (u * lamn ^ 2 * K_n ^ 2 * K_l ^ 2) < κ_n * κ_l * lam2 :=
    (lt_div_iff₀ hden_pos).mp hη_lt
  have hprod_lt : (κ_n * κ_l * lam2) * (u * η * K_n * K_l * lamn) < κ_n * κ_l * lam2 := by
    have hB1 : (1 : ℝ) ≤ (B : ℝ) + 1 := by norm_num
    have h1 : κ_n * K_n ≤ K_n ^ 2 := by nlinarith
    have h2' : κ_l * K_l ≤ K_l ^ 2 := by nlinarith
    have h3 : lam2 * lamn ≤ lamn ^ 2 := by nlinarith
    calc (κ_n * κ_l * lam2) * (u * η * K_n * K_l * lamn)
          = η * 1 * u * (lam2 * lamn) * (κ_n * K_n) * (κ_l * K_l) := by ring
      _ ≤ η * ((B : ℝ) + 1) * u * lamn ^ 2 * K_n ^ 2 * K_l ^ 2 := by gcongr
      _ = η * ((B : ℝ) + 1) * (u * lamn ^ 2 * K_n ^ 2 * K_l ^ 2) := by ring
      _ < κ_n * κ_l * lam2 := hη_scaled
  set β : ℝ := u * η * K_n * K_l * lamn
  have hβ_pos : 0 < β := by positivity
  have hβ_lt : β < 1 := by
    have hmul : (κ_n * κ_l * lam2) * β < (κ_n * κ_l * lam2) * 1 := by simpa using hprod_lt
    exact lt_of_mul_lt_mul_left hmul (by positivity)
  set δ₀ : ℝ := (1 - β) / 4
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; linarith
  set α : ℝ := (1 - β) / (2 * β)
  have hα_pos : 0 < α := div_pos (sub_pos.mpr hβ_lt) (by positivity)
  set C_step : ℝ := η * ((Fintype.card V : ℝ) ^ 2 * lamn * K_n ^ 2 / (δ₀ * (κ_n * κ_l))) +
    u * η ^ 2 * (1 + α⁻¹) * (4 * (Fintype.card V : ℝ) ^ 3 * lamn ^ 2 * K_n ^ 2)
  have hC_step_nn : 0 ≤ C_step := by positivity
  set C_inv : ℝ :=
    2 / (κ_n * κ_l) + 16 * u ^ 2 * η ^ 2 * ((B : ℝ) + 1) ^ 2 * K_n * K_l * lamn ^ 2
  have hC_inv_pos : 0 < C_inv := by positivity
  set C_psi : ℝ := 16 * u ^ 2 * η ^ 2 * ((B : ℝ) + 1) ^ 2 * lamn
  set r_raw : ℝ := (η * δ₀) * (lam2 / C_inv) * (2 * v)
  set r : ℝ := min (1 / 2) r_raw
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_le : r ≤ 1 / 2 := min_le_left _ _
  set E_blk : ℝ := ((B : ℝ) + 1) * C_step +
    ((η * δ₀) * C_psi / C_inv) * ((B : ℝ) + 1) *
      (4 * (Fintype.card V : ℝ) ^ 3 * lamn ^ 2 * K_n ^ 2)
  have hE_blk_nn : 0 ≤ E_blk := by positivity
  set C_err : ℝ := E_blk / r + (B : ℝ) * C_step
  have hC_err_nn : 0 ≤ C_err := by positivity
  refine ⟨x_star, C_err, hx_star, hC_err_nn, fun g_l_tilde Δ hΔ_nn herr x₀ hx₀ ↦ ?_⟩
  have hfeas_tilde : ∀ k : ℕ, IsFeasibleAllocation b (allocSeq f' W_seq g_n g_l_tilde η x₀ k) :=
    fun k ↦ by
      rw [isFeasibleAllocation_iff,
        all_time_feasibility f' W_seq hsymm hodd_n g_l_tilde η x₀ k]
      exact hx₀
  let x_tilde : ℕ → V → ℝ := allocSeq f' W_seq g_n g_l_tilde η x₀
  let z_t : ℕ → V → ℝ := fun t i ↦ f' i (x_tilde t i)
  let φ_t : ℕ → V → ℝ := fun t i ↦
    ∑ j : V, W_seq t i j * g_n (g_l (z_t t i) - g_l (z_t t j))
  let ψ_t : ℕ → V → ℝ := fun t i ↦
    ∑ j : V, W_seq t i j * (g_n (g_l_tilde (z_t t i) - g_l_tilde (z_t t j)) -
      g_n (g_l (z_t t i) - g_l (z_t t j)))
  let D_t : ℕ → ℝ := fun t ↦ ∑ i : V, z_t t i * φ_t t i
  have hψ_sq_t : ∀ t : ℕ, ∑ i : V, ψ_t t i ^ 2 ≤
      4 * (Fintype.card V : ℝ) ^ 3 * lamn ^ 2 * K_n ^ 2 * Δ ^ 2 := by
    intro t
    have hH_le : ∀ i j : V,
        |g_n (g_l_tilde (z_t t i) - g_l_tilde (z_t t j)) -
          g_n (g_l (z_t t i) - g_l (z_t t j))| ≤ 2 * K_n * Δ := fun i j ↦ by
      refine (hgn_lip _ _).trans ?_
      have hdiff : (g_l_tilde (z_t t i) - g_l_tilde (z_t t j)) -
          (g_l (z_t t i) - g_l (z_t t j)) =
          (g_l_tilde (z_t t i) - g_l (z_t t i)) -
            (g_l_tilde (z_t t j) - g_l (z_t t j)) := by ring
      rw [hdiff]
      have h2Δ : |(g_l_tilde (z_t t i) - g_l (z_t t i)) -
          (g_l_tilde (z_t t j) - g_l (z_t t j))| ≤ 2 * Δ :=
        (abs_sub _ _).trans (by linarith [herr (z_t t i), herr (z_t t j)])
      calc K_n * |(g_l_tilde (z_t t i) - g_l (z_t t i)) -
              (g_l_tilde (z_t t j) - g_l (z_t t j))|
            ≤ K_n * (2 * Δ) := mul_le_mul_of_nonneg_left h2Δ hKn_pos.le
        _ = 2 * K_n * Δ := by ring
    have hi_le : ∀ i : V, |ψ_t t i| ≤ (Fintype.card V : ℝ) * lamn * (2 * K_n * Δ) := by
      intro i
      have hterm : ∀ j : V,
          |W_seq t i j * (g_n (g_l_tilde (z_t t i) - g_l_tilde (z_t t j)) -
            g_n (g_l (z_t t i) - g_l (z_t t j)))| ≤ lamn * (2 * K_n * Δ) := by
        intro j
        by_cases hij : i = j
        · subst hij; simp only [sub_self, mul_zero, abs_zero]; positivity
        · rw [abs_mul, abs_of_nonneg (hnonneg t i j)]
          exact mul_le_mul (offdiag_weight_le_lamn hspec' t hij) (hH_le i j)
            (abs_nonneg _) hn_pos.le
      calc |ψ_t t i|
            ≤ ∑ j : V, |W_seq t i j * (g_n (g_l_tilde (z_t t i) - g_l_tilde (z_t t j)) -
                g_n (g_l (z_t t i) - g_l (z_t t j)))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : V, lamn * (2 * K_n * Δ) := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (Fintype.card V : ℝ) * lamn * (2 * K_n * Δ) := by
              simp [Finset.card_univ, nsmul_eq_mul, mul_assoc]
    calc ∑ i : V, ψ_t t i ^ 2
          ≤ ∑ _i : V, ((Fintype.card V : ℝ) * lamn * (2 * K_n * Δ)) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [← sq_abs (ψ_t t i)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hi_le i) 2
      _ = 4 * (Fintype.card V : ℝ) ^ 3 * lamn ^ 2 * K_n ^ 2 * Δ ^ 2 := by
            simp [Finset.card_univ, nsmul_eq_mul]; ring
  have hsingle_pert : ∀ t : ℕ,
      totalObjective f (x_tilde (t + 1)) ≤
        totalObjective f (x_tilde t) - (η * δ₀) * D_t t + C_step * Δ ^ 2 := by
    intro t
    obtain ⟨hD_low, hφ_sq, _⟩ := single_step_bounds_at hloc' hspec' hnonlin' η t (x_tilde t)
    change κ_n * κ_l * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
      W_seq t i j * (z_t t i - z_t t j) ^ 2) ≤ D_t t at hD_low
    change ∑ i : V, φ_t t i ^ 2 ≤ K_n * K_l * lamn * D_t t at hφ_sq
    let H : V → V → ℝ := fun i j ↦
      g_n (g_l_tilde (z_t t i) - g_l_tilde (z_t t j)) - g_n (g_l (z_t t i) - g_l (z_t t j))
    have hH_le : ∀ i j : V, |H i j| ≤ 2 * K_n * Δ := fun i j ↦ by
      refine (hgn_lip _ _).trans ?_
      have hdiff : (g_l_tilde (z_t t i) - g_l_tilde (z_t t j)) -
          (g_l (z_t t i) - g_l (z_t t j)) =
          (g_l_tilde (z_t t i) - g_l (z_t t i)) -
            (g_l_tilde (z_t t j) - g_l (z_t t j)) := by ring
      rw [hdiff]
      have h2Δ : |(g_l_tilde (z_t t i) - g_l (z_t t i)) -
          (g_l_tilde (z_t t j) - g_l (z_t t j))| ≤ 2 * Δ :=
        (abs_sub _ _).trans (by linarith [herr (z_t t i), herr (z_t t j)])
      calc K_n * |(g_l_tilde (z_t t i) - g_l (z_t t i)) -
              (g_l_tilde (z_t t j) - g_l (z_t t j))|
            ≤ K_n * (2 * Δ) := mul_le_mul_of_nonneg_left h2Δ hKn_pos.le
        _ = 2 * K_n * Δ := by ring
    have hzψ_neg : -(∑ i : V, z_t t i * ψ_t t i) ≤
        δ₀ * D_t t + ((Fintype.card V : ℝ) ^ 2 * lamn * K_n ^ 2 / (δ₀ * (κ_n * κ_l))) * Δ ^ 2 := by
      have hskew : ∀ i j : V, H j i = -H i j := fun i j ↦ by
        dsimp [H]
        rw [← neg_sub (g_l_tilde (z_t t i)) (g_l_tilde (z_t t j)),
          ← neg_sub (g_l (z_t t i)) (g_l (z_t t j)), hodd_n, hodd_n]
        ring
      change -(∑ i : V, z_t t i * ∑ j : V, W_seq t i j * H i j) ≤ _
      rw [sum_mul_skew_eq (hsymm t) hskew (z_t t)]
      set ε_y : ℝ := δ₀ * (κ_n * κ_l)
      have hε_pos : 0 < ε_y := mul_pos hδ₀_pos (mul_pos hκn hκl)
      have hterm_ij : ∀ i j : V,
          W_seq t i j * (-(z_t t i - z_t t j) * H i j) ≤
            W_seq t i j * (ε_y * (z_t t i - z_t t j) ^ 2) +
              lamn * ((K_n ^ 2 / ε_y) * Δ ^ 2) := by
        intro i j
        by_cases hij : i = j
        · subst hij
          simp only [sub_self, neg_zero, zero_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, zero_add]
          positivity
        · have hyoung : -(z_t t i - z_t t j) * H i j ≤
              ε_y * (z_t t i - z_t t j) ^ 2 + (K_n ^ 2 / ε_y) * Δ ^ 2 := by
            have h1 : -(z_t t i - z_t t j) * H i j ≤ |z_t t i - z_t t j| * (2 * K_n * Δ) :=
              (le_abs_self _).trans (by
                rw [abs_mul, abs_neg]
                exact mul_le_mul_of_nonneg_left (hH_le i j) (abs_nonneg _))
            have hsq :
                0 ≤ (Real.sqrt ε_y * |z_t t i - z_t t j| - Real.sqrt (K_n ^ 2 / ε_y) * Δ) ^ 2 :=
              sq_nonneg _
            have hexp :
                (Real.sqrt ε_y * |z_t t i - z_t t j| - Real.sqrt (K_n ^ 2 / ε_y) * Δ) ^ 2 =
                  ε_y * (z_t t i - z_t t j) ^ 2 -
                    2 * (Real.sqrt ε_y * Real.sqrt (K_n ^ 2 / ε_y)) * (|z_t t i - z_t t j| * Δ) +
                    (K_n ^ 2 / ε_y) * Δ ^ 2 := by
              rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hε_pos.le, Real.sq_sqrt (by positivity),
                sq_abs]
              ring
            have hcross : Real.sqrt ε_y * Real.sqrt (K_n ^ 2 / ε_y) = K_n := by
              rw [← Real.sqrt_mul hε_pos.le, mul_div_cancel₀ _ hε_pos.ne',
                Real.sqrt_sq hKn_pos.le]
            rw [hcross] at hexp
            linarith
          have hmul := mul_le_mul_of_nonneg_left hyoung (hnonneg t i j)
          have hw_le :
              W_seq t i j * ((K_n ^ 2 / ε_y) * Δ ^ 2) ≤ lamn * ((K_n ^ 2 / ε_y) * Δ ^ 2) :=
            mul_le_mul_of_nonneg_right (offdiag_weight_le_lamn hspec' t hij) (by positivity)
          linarith
      have hW_sum : ∑ _i : V, ∑ _j : V, lamn * ((K_n ^ 2 / ε_y) * Δ ^ 2) ≤
          (Fintype.card V : ℝ) ^ 2 * lamn * ((K_n ^ 2 / ε_y) * Δ ^ 2) :=
        le_of_eq (by simp [Finset.card_univ, nsmul_eq_mul]; ring)
      have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm_ij i j
      simp only [Finset.sum_add_distrib] at hsum_all
      have hneg_eq :
          -(1 / 2 * ∑ i : V, ∑ j : V, W_seq t i j * (z_t t i - z_t t j) * H i j) =
            (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, W_seq t i j * (-(z_t t i - z_t t j) * H i j) := by
        rw [← mul_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hdir_bound :
          (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, W_seq t i j * (ε_y * (z_t t i - z_t t j) ^ 2) ≤
            δ₀ * D_t t := by
        have h1 : (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, W_seq t i j * (ε_y * (z_t t i - z_t t j) ^ 2) =
            δ₀ * (κ_n * κ_l * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
              W_seq t i j * (z_t t i - z_t t j) ^ 2)) := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [ε_y]; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left hD_low hδ₀_pos.le
      have hW_half :
          (1 / 2 : ℝ) * ((Fintype.card V : ℝ) ^ 2 * lamn * ((K_n ^ 2 / ε_y) * Δ ^ 2)) ≤
            ((Fintype.card V : ℝ) ^ 2 * lamn * K_n ^ 2 / (δ₀ * (κ_n * κ_l))) * Δ ^ 2 := by
        have hpos :
            0 ≤ ((Fintype.card V : ℝ) ^ 2 * lamn * K_n ^ 2 / (δ₀ * (κ_n * κ_l))) * Δ ^ 2 := by
          positivity
        have heq :
            (1 / 2 : ℝ) * ((Fintype.card V : ℝ) ^ 2 * lamn * ((K_n ^ 2 / ε_y) * Δ ^ 2)) =
              (1 / 2 : ℝ) * (((Fintype.card V : ℝ) ^ 2 * lamn * K_n ^ 2 /
                (δ₀ * (κ_n * κ_l))) * Δ ^ 2) := by
          dsimp [ε_y]; ring
        linarith
      rw [hneg_eq]
      have hmul_half := mul_le_mul_of_nonneg_left (hsum_all.trans (add_le_add le_rfl hW_sum))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [mul_add] at hmul_half
      linarith
    have hstep_desc : ∀ i : V,
        f i (x_tilde (t + 1) i) ≤
          f i (x_tilde t i) - η * z_t t i * φ_t t i - η * z_t t i * ψ_t t i +
            u * η ^ 2 * ((1 + α) * φ_t t i ^ 2 + (1 + α⁻¹) * ψ_t t i ^ 2) := by
      intro i
      dsimp only [x_tilde]
      rw [allocSeq_succ, allocStep_apply]
      have hφ_tot :
          ∑ j : V, W_seq t i j * g_n (g_l_tilde (z_t t i) - g_l_tilde (z_t t j)) =
            φ_t t i + ψ_t t i := by
        simp only [φ_t, ψ_t, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hdesc := descent_lemma_of_lipschitz_deriv (hderiv i) (hlip i)
        (x_tilde t i) (x_tilde t i - η * (φ_t t i + ψ_t t i))
      have hsq_split :
          (φ_t t i + ψ_t t i) ^ 2 ≤ (1 + α) * φ_t t i ^ 2 + (1 + α⁻¹) * ψ_t t i ^ 2 := by
        have h0 : 0 ≤ (Real.sqrt α * φ_t t i - Real.sqrt α⁻¹ * ψ_t t i) ^ 2 := sq_nonneg _
        have hexp :
            (Real.sqrt α * φ_t t i - Real.sqrt α⁻¹ * ψ_t t i) ^ 2 =
              α * φ_t t i ^ 2 - 2 * (Real.sqrt α * Real.sqrt α⁻¹) * (φ_t t i * ψ_t t i) +
                α⁻¹ * ψ_t t i ^ 2 := by
          rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hα_pos.le,
            Real.sq_sqrt (inv_nonneg.mpr hα_pos.le)]
          ring
        have h1 : Real.sqrt α * Real.sqrt α⁻¹ = 1 := by
          rw [← Real.sqrt_mul hα_pos.le, mul_inv_cancel₀ hα_pos.ne', Real.sqrt_one]
        rw [h1] at hexp
        linarith
      have hdx : (x_tilde t i - η * (φ_t t i + ψ_t t i)) - x_tilde t i =
          -η * (φ_t t i + ψ_t t i) := by ring
      have hrate : ((2 * u) / 2) * (-η * (φ_t t i + ψ_t t i)) ^ 2 =
          u * η ^ 2 * (φ_t t i + ψ_t t i) ^ 2 := by ring
      change f i (x_tilde t i - η * (φ_t t i + ψ_t t i)) ≤
        f i (x_tilde t i) + z_t t i * ((x_tilde t i - η * (φ_t t i + ψ_t t i)) - x_tilde t i) +
          ((2 * u) / 2) * ((x_tilde t i - η * (φ_t t i + ψ_t t i)) - x_tilde t i) ^ 2 at hdesc
      rw [hdx, hrate] at hdesc
      have hmul_u : u * η ^ 2 * (φ_t t i + ψ_t t i) ^ 2 ≤
          u * η ^ 2 * ((1 + α) * φ_t t i ^ 2 + (1 + α⁻¹) * ψ_t t i ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_split (by positivity)
      change f i (x_tilde t i - η * ∑ j : V, W_seq t i j *
        g_n (g_l_tilde (z_t t i) - g_l_tilde (z_t t j))) ≤ _
      rw [hφ_tot]
      linarith
    have hsum_step :
        totalObjective f (x_tilde (t + 1)) ≤
          totalObjective f (x_tilde t) - η * D_t t - η * ∑ i : V, z_t t i * ψ_t t i +
            u * η ^ 2 * (1 + α) * ∑ i : V, φ_t t i ^ 2 +
            u * η ^ 2 * (1 + α⁻¹) * ∑ i : V, ψ_t t i ^ 2 := by
      have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hstep_desc i
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h
      have h1 : ∑ i : V, η * z_t t i * φ_t t i = η * D_t t := by
        dsimp only [D_t]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h2' : ∑ i : V, η * z_t t i * ψ_t t i = η * ∑ i : V, z_t t i * ψ_t t i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h3 : ∑ i : V, u * η ^ 2 * ((1 + α) * φ_t t i ^ 2 + (1 + α⁻¹) * ψ_t t i ^ 2) =
          u * η ^ 2 * (1 + α) * ∑ i : V, φ_t t i ^ 2 +
            u * η ^ 2 * (1 + α⁻¹) * ∑ i : V, ψ_t t i ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
      rw [h1, h2', h3] at h
      change totalObjective f (x_tilde (t + 1)) ≤
        totalObjective f (x_tilde t) - η * D_t t - η * ∑ i : V, z_t t i * ψ_t t i +
          (u * η ^ 2 * (1 + α) * ∑ i : V, φ_t t i ^ 2 +
            u * η ^ 2 * (1 + α⁻¹) * ∑ i : V, ψ_t t i ^ 2) at h
      linarith
    have hcoeff_eq :
        -η * D_t t + η * δ₀ * D_t t + u * η ^ 2 * (1 + α) * (K_n * K_l * lamn * D_t t) =
          -(η * δ₀) * D_t t := by
      have h1a : (1 + α) * (u * η * K_n * K_l * lamn) = (1 + β) / 2 := by
        dsimp [α, β]; field_simp; ring
      calc -η * D_t t + η * δ₀ * D_t t + u * η ^ 2 * (1 + α) * (K_n * K_l * lamn * D_t t)
            = η * (-1 + δ₀ + (1 + α) * (u * η * K_n * K_l * lamn)) * D_t t := by ring
        _ = η * (-1 + (1 - β) / 4 + (1 + β) / 2) * D_t t := by rw [h1a]
        _ = -(η * ((1 - β) / 4)) * D_t t := by ring
        _ = -(η * δ₀) * D_t t := rfl
    have huφ : u * η ^ 2 * (1 + α) * ∑ i : V, φ_t t i ^ 2 ≤
        u * η ^ 2 * (1 + α) * (K_n * K_l * lamn * D_t t) :=
      mul_le_mul_of_nonneg_left hφ_sq (by positivity)
    have huψ : u * η ^ 2 * (1 + α⁻¹) * ∑ i : V, ψ_t t i ^ 2 ≤
        u * η ^ 2 * (1 + α⁻¹) * (4 * (Fintype.card V : ℝ) ^ 3 * lamn ^ 2 * K_n ^ 2 * Δ ^ 2) :=
      mul_le_mul_of_nonneg_left (hψ_sq_t t) (by positivity)
    have hηψ : -(η * ∑ i : V, z_t t i * ψ_t t i) ≤
        η * δ₀ * D_t t +
          η * ((Fintype.card V : ℝ) ^ 2 * lamn * K_n ^ 2 / (δ₀ * (κ_n * κ_l))) * Δ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hzψ_neg hη_pos.le
      linarith
    have hC_eq :
        η * ((Fintype.card V : ℝ) ^ 2 * lamn * K_n ^ 2 / (δ₀ * (κ_n * κ_l))) * Δ ^ 2 +
          u * η ^ 2 * (1 + α⁻¹) * (4 * (Fintype.card V : ℝ) ^ 3 * lamn ^ 2 * K_n ^ 2 * Δ ^ 2) =
          C_step * Δ ^ 2 := by
      dsimp [C_step]; ring
    linarith
  have hD_nn : ∀ t : ℕ, 0 ≤ D_t t := fun t ↦ by
    obtain ⟨hlow, _, _⟩ := single_step_bounds_at hloc' hspec' hnonlin' η t (x_tilde t)
    refine le_trans ?_ hlow
    exact mul_nonneg (mul_nonneg hκn.le hκl.le) (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hnonneg t i j) (sq_nonneg _)))
  have hstep_drift : ∀ t : ℕ,
      totalObjective f (x_tilde (t + 1)) ≤ totalObjective f (x_tilde t) + C_step * Δ ^ 2 :=
    fun t ↦ by
      have h1 := hsingle_pert t
      have h2 := mul_nonneg (mul_pos hη_pos hδ₀_pos).le (hD_nn t)
      linarith
  refine ⟨hfeas_tilde, fun ε hε ↦ ?_⟩
  let a : ℕ → ℝ := fun k ↦ totalObjective f (x_tilde k) - totalObjective f x_star
  have ha_nn : ∀ k : ℕ, 0 ≤ a k := fun k ↦ sub_nonneg.mpr (hx_star.2 (x_tilde k) (hfeas_tilde k))
  have hstep_a : ∀ t : ℕ, a (t + 1) ≤ a t + C_step * Δ ^ 2 := fun t ↦ by
    dsimp only [a]; linarith [hstep_drift t]
  have hwin_pert : ∀ k : ℕ, a (k + (B + 1)) ≤ (1 - r) * a k + E_blk * Δ ^ 2 := by
    intro k
    let S_B : ℝ := ∑ s : Fin (B + 1), D_t (k + s.val)
    let P_B : ℝ := ∑ r' : Fin (B + 1), ∑ i : V, ψ_t (k + r'.val) i ^ 2
    have htele : totalObjective f (x_tilde (k + B + 1)) ≤
        totalObjective f (x_tilde k) - (η * δ₀) * S_B + ((B : ℝ) + 1) * C_step * Δ ^ 2 := by
      have hs : ∀ s : Fin (B + 1),
          totalObjective f (x_tilde (k + s.val + 1)) - totalObjective f (x_tilde (k + s.val)) ≤
            -(η * δ₀) * D_t (k + s.val) + C_step * Δ ^ 2 := fun s ↦ by
        linarith [hsingle_pert (k + s.val)]
      have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hs s
      have htele_sum :
          ∑ s : Fin (B + 1),
            (totalObjective f (x_tilde (k + s.val + 1)) - totalObjective f (x_tilde (k + s.val))) =
            totalObjective f (x_tilde (k + B + 1)) - totalObjective f (x_tilde k) := by
        have hdiff := sum_fin_sub (fun m : ℕ ↦ totalObjective f (x_tilde (k + m))) (B + 1)
        simpa [add_assoc] using hdiff
      rw [htele_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin] at hsum
      push_cast at hsum
      linarith
    have hstep_xt : ∀ t i, x_tilde (t + 1) i = x_tilde t i - η * (φ_t t i + ψ_t t i) := by
      intro t i
      dsimp only [x_tilde]
      rw [allocSeq_succ, allocStep_apply]
      have hadd : φ_t t i + ψ_t t i =
          ∑ j : V, W_seq t i j * g_n (g_l_tilde (z_t t i) - g_l_tilde (z_t t j)) := by
        simp only [φ_t, ψ_t, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hadd]
    have hdir := window_dirichlet_lower hloc' hspec' hnonlin' x_tilde ψ_t η k hstep_xt
    have hP_le : P_B ≤
        ((B : ℝ) + 1) * (4 * (Fintype.card V : ℝ) ^ 3 * lamn ^ 2 * K_n ^ 2) * Δ ^ 2 := by
      calc P_B ≤ ∑ _r : Fin (B + 1), 4 * (Fintype.card V : ℝ) ^ 3 * lamn ^ 2 * K_n ^ 2 * Δ ^ 2 :=
            Finset.sum_le_sum fun r' _ ↦ hψ_sq_t (k + r'.val)
        _ = ((B : ℝ) + 1) * (4 * (Fintype.card V : ℝ) ^ 3 * lamn ^ 2 * K_n ^ 2) * Δ ^ 2 := by
            simp [Finset.card_univ, nsmul_eq_mul]; ring
    have hpl_k := hpl (x_tilde k) (hfeas_tilde k)
    have hdisp_ge : 2 * v * a k ≤ ∑ i : V, dispersion f' (x_tilde k) i ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hpl_k (by positivity : 0 ≤ 2 * v)
      have heq : 2 * v * (1 / (2 * v) * ∑ i : V, dispersion f' (x_tilde k) i ^ 2) =
          ∑ i : V, dispersion f' (x_tilde k) i ^ 2 := by
        field_simp
      linarith
    have hlam_ge : lam2 * (2 * v * a k) ≤ C_inv * S_B + C_psi * P_B :=
      (mul_le_mul_of_nonneg_left hdisp_ge h2.le).trans hdir
    have hSB_ge :
        r_raw * a k - ((η * δ₀) * C_psi / C_inv) * P_B ≤ (η * δ₀) * S_B := by
      have hdiv : (lam2 * (2 * v * a k)) / C_inv ≤ (C_inv * S_B + C_psi * P_B) / C_inv :=
        div_le_div_of_nonneg_right hlam_ge hC_inv_pos.le
      have hmul := mul_le_mul_of_nonneg_left hdiv (mul_pos hη_pos hδ₀_pos).le
      have heq1 : (η * δ₀) * ((lam2 * (2 * v * a k)) / C_inv) = r_raw * a k := by
        dsimp [r_raw]; ring
      have heq2 : (η * δ₀) * ((C_inv * S_B + C_psi * P_B) / C_inv) =
          (η * δ₀) * S_B + ((η * δ₀) * C_psi / C_inv) * P_B := by
        field_simp
      linarith
    have hr_le_a : r * a k ≤ r_raw * a k :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (ha_nn k)
    have hP_scaled :
        ((η * δ₀) * C_psi / C_inv) * P_B ≤
          ((η * δ₀) * C_psi / C_inv) * ((B : ℝ) + 1) *
            (4 * (Fintype.card V : ℝ) ^ 3 * lamn ^ 2 * K_n ^ 2) * Δ ^ 2 := by
      have hfac_nn : 0 ≤ (η * δ₀) * C_psi / C_inv := by positivity
      calc ((η * δ₀) * C_psi / C_inv) * P_B
            ≤ ((η * δ₀) * C_psi / C_inv) *
                (((B : ℝ) + 1) * (4 * (Fintype.card V : ℝ) ^ 3 * lamn ^ 2 * K_n ^ 2) * Δ ^ 2) :=
              mul_le_mul_of_nonneg_left hP_le hfac_nn
        _ = ((η * δ₀) * C_psi / C_inv) * ((B : ℝ) + 1) *
              (4 * (Fintype.card V : ℝ) ^ 3 * lamn ^ 2 * K_n ^ 2) * Δ ^ 2 := by ring
    have ha_succ : a (k + (B + 1)) =
        totalObjective f (x_tilde (k + B + 1)) - totalObjective f x_star := by
      simp [a, add_assoc]
    have hE_eq :
        ((B : ℝ) + 1) * C_step * Δ ^ 2 +
          ((η * δ₀) * C_psi / C_inv) * ((B : ℝ) + 1) *
            (4 * (Fintype.card V : ℝ) ^ 3 * lamn ^ 2 * K_n ^ 2) * Δ ^ 2 =
          E_blk * Δ ^ 2 := by
      dsimp [E_blk]; ring
    linarith
  exact window_recurrence_neighborhood ha_nn hr_pos hr_le hE_blk_nn hC_step_nn hε hstep_a hwin_pert

end QuantizedNeighborhood

/-! ### 2. Literal Assumption Counterexamples (Assumptions 1 and 3) -/

section LiteralAssumptionCounterexamples

private lemma strictConvexOn_of_hasDerivAt_strictMono_lt {g g' : ℝ → ℝ}
    (hg : ∀ x : ℝ, HasDerivAt g (g' x) x) (hmono : StrictMono g')
    {x y a c : ℝ} (hlt : x < y) (ha : 0 < a) (hc : 0 < c) (hac : a + c = 1) :
    g (a • x + c • y) < a • g x + c • g y := by
  let m : ℝ := a * x + c * y
  have ha_eq : a = 1 - c := eq_sub_of_add_eq hac
  have hc_eq : c = 1 - a := eq_sub_of_add_eq' hac
  have hmx_eq : m - x = c * (y - x) := by dsimp only [m]; rw [ha_eq]; ring
  have hym_eq : y - m = a * (y - x) := by dsimp only [m]; rw [hc_eq]; ring
  have hxm : x < m := by
    have : 0 < c * (y - x) := mul_pos hc (sub_pos.mpr hlt)
    linarith
  have hmy : m < y := by
    have : 0 < a * (y - x) := mul_pos ha (sub_pos.mpr hlt)
    linarith
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun z ↦ (hg z).continuousAt
  obtain ⟨ξ₁, hξ₁, hslope₁⟩ :=
    exists_hasDerivAt_eq_slope g g' hxm hcont.continuousOn fun z _ ↦ hg z
  obtain ⟨ξ₂, hξ₂, hslope₂⟩ :=
    exists_hasDerivAt_eq_slope g g' hmy hcont.continuousOn fun z _ ↦ hg z
  have hderiv_lt : g' ξ₁ < g' ξ₂ := hmono (hξ₁.2.trans hξ₂.1)
  have hm1 : g m - g x = g' ξ₁ * (m - x) :=
    ((eq_div_iff (sub_ne_zero.mpr hxm.ne')).mp hslope₁).symm
  have hm2 : g y - g m = g' ξ₂ * (y - m) :=
    ((eq_div_iff (sub_ne_zero.mpr hmy.ne')).mp hslope₂).symm
  have hac_pos : 0 < a * c * (y - x) := mul_pos (mul_pos ha hc) (sub_pos.mpr hlt)
  have hprod_lt : a * (g m - g x) < c * (g y - g m) := by
    have hl : a * (g m - g x) = (a * c * (y - x)) * g' ξ₁ := by rw [hm1, hmx_eq]; ring
    have hr : c * (g y - g m) = (a * c * (y - x)) * g' ξ₂ := by rw [hm2, hym_eq]; ring
    rw [hl, hr]
    exact mul_lt_mul_of_pos_left hderiv_lt hac_pos
  have hcomb_m : g m = a * g m + c * g m := by rw [← add_mul, hac, one_mul]
  simp only [smul_eq_mul]
  change g m < a * g x + c * g y
  linarith

private lemma strictConvexOn_of_hasDerivAt_strictMono {g g' : ℝ → ℝ}
    (hg : ∀ x : ℝ, HasDerivAt g (g' x) x) (hmono : StrictMono g') :
    StrictConvexOn ℝ Set.univ g := by
  refine ⟨convex_univ, fun x _ y _ hxy a c ha hc hac ↦ ?_⟩
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact strictConvexOn_of_hasDerivAt_strictMono_lt hg hmono hlt ha hc hac
  · have hsymm := strictConvexOn_of_hasDerivAt_strictMono_lt hg hmono hgt hc ha
      (by rw [add_comm]; exact hac)
    simpa [add_comm] using hsymm

/-- **Counterexample to literal Assumption 1 (`literal_assumption_1_counterexample`)**:
On `V = Fin 2` with $b = 0$ and $u = 1$, the smooth strictly convex functions
$f_0(x) = \sqrt{1 + x^2} - x$ and $f_1(x) = \sqrt{1 + x^2} + x$ satisfy every clause of
`LiteralLocalObjectiveAss f f' 1` (strict convexity on $\mathbb{R}$, everywhere differentiability,
$1$-Lipschitz derivatives, and $f_i'(y) - f_i'(x) \le y - x < 2 u (y - x)$ for all $x < y$), yet
$\inf_{x_0 + x_1 = 0} F(\mathbf{x}) = 0$ is unattained
(`¬ ∃ x_star, IsOptimalAllocation f 0 x_star`).
-/
theorem literal_assumption_1_counterexample :
    let f : Fin 2 → ℝ → ℝ := fun i x ↦ Real.sqrt (1 + x ^ 2) + if i = 0 then -x else x
    let f' : Fin 2 → ℝ → ℝ :=
      fun i x ↦ x / Real.sqrt (1 + x ^ 2) + if i = 0 then -1 else 1
    LiteralLocalObjectiveAss f f' 1 ∧
      (∃ f'' : Fin 2 → ℝ → ℝ,
        ∀ (i : Fin 2) (x : ℝ), HasDerivAt (f' i) (f'' i x) x ∧ 0 < f'' i x ∧ f'' i x < 2 * 1) ∧
      (∃ x₀ : Fin 2 → ℝ, IsFeasibleAllocation 0 x₀) ∧
      ¬ ∃ x_star : Fin 2 → ℝ, IsOptimalAllocation f 0 x_star := by
  intro f f'
  let s : ℝ → ℝ := fun x ↦ Real.sqrt (1 + x ^ 2)
  have hs_pos : ∀ x : ℝ, 0 < s x := fun x ↦ Real.sqrt_pos.mpr (by positivity)
  have hs_deriv : ∀ x : ℝ, HasDerivAt s (x / s x) x := fun x ↦ by
    have h0 : 1 + x ^ 2 ≠ 0 := by positivity
    have h1 := (Real.hasDerivAt_sqrt h0).comp_of_eq x ((hasDerivAt_pow 2 x).const_add 1) rfl
    exact h1.congr_deriv (by ring)
  have hf_deriv : ∀ (i : Fin 2) (x : ℝ), HasDerivAt (f i) (f' i x) x := by
    intro i x
    fin_cases i
    · refine ((hs_deriv x).add (hasDerivAt_id x).neg).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp [f, s]) |>.congr_deriv (by simp [f', s])
    · refine ((hs_deriv x).add (hasDerivAt_id x)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp [f, s]) |>.congr_deriv (by simp [f', s])
  let f'' : ℝ → ℝ := fun x ↦ ((1 + x ^ 2) * s x)⁻¹
  have hf'_deriv : ∀ (i : Fin 2) (x : ℝ), HasDerivAt (f' i) (f'' x) x := by
    intro i x
    have hq : HasDerivAt (fun t : ℝ ↦ t / s t) (f'' x) x := by
      have hd := (hasDerivAt_id x).div (hs_deriv x) (hs_pos x).ne'
      refine hd.congr_deriv ?_
      have hs2 : s x ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
      have hne : s x ≠ 0 := (hs_pos x).ne'
      have h1x : 1 + x ^ 2 ≠ 0 := by positivity
      dsimp [f'']
      field_simp
      rw [hs2]
      ring
    fin_cases i
    · refine (hq.add (hasDerivAt_const x (-1 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp [f', s]) |>.congr_deriv (by ring)
    · refine (hq.add (hasDerivAt_const x (1 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp [f', s]) |>.congr_deriv (by ring)
  have hf''_bounds : ∀ x : ℝ, 0 < f'' x ∧ f'' x ≤ 1 := by
    intro x
    have h1 : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
    have h2 : 1 ≤ s x := Real.one_le_sqrt.mpr h1
    have hprod : 1 ≤ (1 + x ^ 2) * s x := one_le_mul_of_one_le_of_one_le h1 h2
    exact ⟨inv_pos.mpr (by positivity), inv_le_one_of_one_le₀ hprod⟩
  have hslope_bounds : ∀ (i : Fin 2) {x y : ℝ}, x < y →
      0 < f' i y - f' i x ∧ f' i y - f' i x ≤ y - x := by
    intro i x y hxy
    have hcont : Continuous (f' i) :=
      continuous_iff_continuousAt.mpr fun z ↦ (hf'_deriv i z).continuousAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (f' i) f'' hxy hcont.continuousOn
      fun z _ ↦ hf'_deriv i z
    obtain ⟨hc0, hc1⟩ := hf''_bounds c
    have hdiff : f' i y - f' i x = f'' c * (y - x) :=
      ((eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp hc).symm
    rw [hdiff]
    exact ⟨mul_pos hc0 (sub_pos.mpr hxy), by nlinarith⟩
  refine ⟨⟨zero_lt_one, fun i ↦ ⟨?_, hf_deriv i, ?_, ?_⟩⟩,
    ⟨fun _ ↦ f'', fun i x ↦ ⟨hf'_deriv i x, (hf''_bounds x).1, by linarith [(hf''_bounds x).2]⟩⟩,
    ⟨fun _ ↦ 0, by simp [isFeasibleAllocation_iff]⟩, ?_⟩
  · exact strictConvexOn_of_hasDerivAt_strictMono (hf_deriv i)
      (fun x y hxy ↦ sub_pos.mp (hslope_bounds i hxy).1)
  · intro x
    refine ⟨1, 1, zero_lt_one, fun y z _ _ ↦ ?_⟩
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · obtain ⟨hpos, hle⟩ := hslope_bounds i hyz
      have hneg' : f' i y - f' i z < 0 := by linarith
      rw [abs_of_neg hneg', abs_of_neg (sub_neg.mpr hyz)]
      linarith
    · simp
    · obtain ⟨hpos, hle⟩ := hslope_bounds i hzy
      rw [abs_of_pos hpos, abs_of_pos (sub_pos.mpr hzy)]
      linarith
  · intro x y hxy
    linarith [(hslope_bounds i hxy).2]
  · rintro ⟨x_star, hfeas, hmin⟩
    have hstrict : ∀ i : Fin 2, StrictConvexOn ℝ Set.univ (f i) := fun i ↦
      strictConvexOn_of_hasDerivAt_strictMono (hf_deriv i)
        (fun x y hxy ↦ sub_pos.mp (hslope_bounds i hxy).1)
    obtain ⟨φ_star, hφ⟩ := (kkt_iff_optimal hstrict hf_deriv hfeas).mp ⟨hfeas, hmin⟩
    have hbound_div : ∀ z : ℝ, |z| < s z := by
      intro z
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg z) (by linarith)
    have h0_neg : f' 0 (x_star 0) < 0 := by
      have hlt : x_star 0 / s (x_star 0) < 1 :=
        (div_lt_one (hs_pos (x_star 0))).mpr ((le_abs_self _).trans_lt (hbound_div (x_star 0)))
      simp [f']; linarith
    have h1_pos : 0 < f' 1 (x_star 1) := by
      have hgt : -1 < x_star 1 / s (x_star 1) := by
        rw [lt_div_iff₀ (hs_pos (x_star 1))]
        linarith [(neg_le_abs (x_star 1)).trans_lt (hbound_div (x_star 1))]
      simp [f']; linarith
    linarith [hφ 0, hφ 1]

/-- **Counterexample to literal Assumption 3 (`literal_assumption_3_counterexample`)**:
On `V = Fin 2` with $b = 4$, $f_0(x) = \frac{1}{2} x^2$, $f_1(x) = \frac{3}{2}(x - 2)^2$
(satisfying both `StronglyConvexObjectiveAss f f' (1 / 2) (3 / 2)` and `LiteralLocalObjectiveAss f
f' 2` with unique optimizer $\mathbf{x}^* = (3/2, 5/2)$), constant connected weight matrix
$W = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ ($B = 0, \lambda_2 = \lambda_n = 2$), and
nonlinearities $g_n(w) = w$ and $g_l(z) = z \frac{11 + z^2}{1 + z^2}$, both $g_n$ and $g_l$
satisfy `LiteralNonlinearityAss` (with $\kappa_n = \mathcal{K}_n = 1$, $\kappa_l = 1,
\mathcal{K}_l = 11$, and nonzero limits $\lim_{z \to 0} g_n(z)/z = 1$,
$\lim_{z \to 0} g_l(z)/z = 11$). Yet $g_l(1) = g_l(3) = 6$, so from the feasible initialization
$\mathbf{x}_0 = (1, 3) \ne \mathbf{x}^*$, the iterates `allocSeq f' W_seq g_n g_l η x₀ k` remain
fixed at $(1, 3)$ for every $\eta \in (0, \overline{\eta})$ (with $\overline{\eta} > 0$) and never
converge to $\mathbf{x}^*$. -/
theorem literal_assumption_3_counterexample :
    let f : Fin 2 → ℝ → ℝ :=
      fun i x ↦ if i = 0 then (1 / 2 : ℝ) * x ^ 2 else (3 / 2 : ℝ) * (x - 2) ^ 2
    let f' : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then x else 3 * (x - 2)
    let W_seq : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = j then 0 else 1
    let g_n : ℝ → ℝ := id
    let g_l : ℝ → ℝ := fun z ↦ z * (11 + z ^ 2) / (1 + z ^ 2)
    let x₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 3
    let x_star : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 / 2 else 5 / 2
    StronglyConvexObjectiveAss f f' (1 / 2) (3 / 2) ∧
      LiteralLocalObjectiveAss f f' 2 ∧
      UniformSpectralBounds W_seq 0 2 2 ∧
      LiteralNonlinearityAss g_n 1 1 ∧
      Filter.Tendsto (fun z : ℝ ↦ g_n z / z) (nhdsWithin 0 {0}ᶜ) (nhds 1) ∧
      LiteralNonlinearityAss g_l 1 11 ∧
      Filter.Tendsto (fun z : ℝ ↦ g_l z / z) (nhdsWithin 0 {0}ᶜ) (nhds 11) ∧
      IsFeasibleAllocation 4 x₀ ∧
      IsOptimalAllocation f 4 x_star ∧
      0 < stepSizeThreshold 1 1 1 11 (3 / 2) 2 2 ∧
      (∀ η : ℝ, 0 < η → η < stepSizeThreshold 1 1 1 11 (3 / 2) 2 2 →
        (∀ k : ℕ, allocSeq f' W_seq g_n g_l η x₀ k = x₀) ∧
        ¬ Filter.Tendsto (fun k : ℕ ↦ allocSeq f' W_seq g_n g_l η x₀ k 0)
          Filter.atTop (nhds (x_star 0))) := by
  intro f f' W_seq g_n g_l x₀ x_star
  have hderiv : ∀ (i : Fin 2) (x : ℝ), HasDerivAt (f i) (f' i x) x := by
    intro i x
    fin_cases i
    · have h := (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)
      simpa [f, f'] using h.congr_deriv (by ring)
    · have h := ((hasDerivAt_pow 2 (x - 2)).comp_of_eq x
        ((hasDerivAt_id x).sub_const 2) rfl).const_mul (3 / 2 : ℝ)
      simpa [f, f'] using h.congr_deriv (by ring)
  have hmono : ∀ (i : Fin 2) (x y : ℝ), x ≤ y → 2 * (1 / 2) * (y - x) ≤ f' i y - f' i x := by
    intro i x y hxy
    fin_cases i <;> simp [f']; linarith
  have hlip : ∀ (i : Fin 2) (x y : ℝ), |f' i x - f' i y| ≤ 2 * (3 / 2) * |x - y| := by
    intro i x y
    fin_cases i
    · simp [f']; linarith [abs_nonneg (x - y)]
    · have heq : 3 * (x - 2) - 3 * (y - 2) = 3 * (x - y) := by ring
      have habs : |3 * (x - 2) - 3 * (y - 2)| = 3 * |x - y| := by
        rw [heq, abs_mul, show |(3 : ℝ)| = 3 by norm_num]
      simp [f']
      linarith [habs, abs_nonneg (x - y)]
  have hsc : StronglyConvexObjectiveAss f f' (1 / 2) (3 / 2) :=
    ⟨by norm_num, by norm_num, hderiv, hmono, hlip⟩
  have hspec : UniformSpectralBounds W_seq 0 2 2 := by
    refine ⟨by norm_num, le_rfl, fun _ i j ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [W_seq]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [W_seq]
    · set W₀ := ∑ s : Fin 1, W_seq (0 + s.val)
      have hW₀_eq : W₀ = W_seq 0 := by simp [W₀]
      rw [hW₀_eq]
      refine ⟨?_, ?_⟩
      · rw [Matrix.algebraicConnectivity_def]
        refine le_csInf
          ⟨2, fun i ↦ if i = 0 then (Real.sqrt 2)⁻¹ else -(Real.sqrt 2)⁻¹, ?_, ?_, ?_⟩ ?_
        · simp [inv_pow]
        · simp [Fin.sum_univ_two]
        · simp only [Fin.sum_univ_two, W_seq, Matrix.of_apply, Fin.isValue, ↓reduceIte,
            one_ne_zero, zero_ne_one]
          have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hne2 : Real.sqrt 2 ≠ 0 := by positivity
          calc (2 : ℝ) = ((Real.sqrt 2) ^ 2) * ((Real.sqrt 2)⁻¹ ^ 2) * 2 := by
                rw [← mul_pow, mul_inv_cancel₀ hne2]; norm_num
            _ = (1 / 2 : ℝ) * (0 * ((Real.sqrt 2)⁻¹ - (Real.sqrt 2)⁻¹) ^ 2 +
                  1 * ((Real.sqrt 2)⁻¹ - -(Real.sqrt 2)⁻¹) ^ 2 +
                  (1 * (-(Real.sqrt 2)⁻¹ - (Real.sqrt 2)⁻¹) ^ 2 +
                  0 * (-(Real.sqrt 2)⁻¹ - -(Real.sqrt 2)⁻¹) ^ 2)) := by
                rw [hsq2]; ring
        · rintro _ ⟨u, hu1, hu0, rfl⟩
          simp only [Fin.sum_univ_two, W_seq, Matrix.of_apply] at hu1 hu0 ⊢
          have hu_eq : u 1 = -u 0 := by linarith
          rw [hu_eq] at hu1 ⊢
          norm_num
          linarith
      · simpa using Matrix.maxLapEigenvalue_le_two_mul_of_forall_outWeight_le (A := W_seq 0)
          (d := 1)
          (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [W_seq])
          (fun i ↦ by
            fin_cases i <;> simp [Matrix.outWeight, Matrix.inWeight, Fin.sum_univ_two, W_seq])
          zero_le_one (fun i ↦ by fin_cases i <;> simp [Matrix.outWeight, W_seq])
  have hgn : LiteralNonlinearityAss g_n 1 1 :=
    ⟨zero_lt_one, le_rfl, fun z ↦ rfl, rfl, fun z hz ↦ by simp [g_n, mul_self_pos.mpr hz],
      fun z hz ↦ by simp [g_n, div_self hz]⟩
  have hgn_lim : Filter.Tendsto (fun z : ℝ ↦ g_n z / z) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hne : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
    simp [g_n, div_self hne]
  have hgl : LiteralNonlinearityAss g_l 1 11 := by
    refine ⟨zero_lt_one, by norm_num, fun z ↦ by dsimp [g_l]; ring, by simp [g_l], ?_, ?_⟩
    · intro z hz
      have hnum : 0 < z ^ 2 * (11 + z ^ 2) := mul_pos (sq_pos_of_ne_zero hz) (by positivity)
      have hden : 0 < 1 + z ^ 2 := by positivity
      have heq : g_l z * z = (z ^ 2 * (11 + z ^ 2)) / (1 + z ^ 2) := by dsimp [g_l]; ring
      rw [heq]
      exact div_pos hnum hden
    · intro z hz
      have hden : 0 < 1 + z ^ 2 := by positivity
      have heq : g_l z / z = (11 + z ^ 2) / (1 + z ^ 2) := by
        dsimp [g_l]; field_simp
      rw [heq, le_div_iff₀ hden, div_le_iff₀ hden]
      constructor <;> nlinarith [sq_nonneg z]
  have hgl_lim : Filter.Tendsto (fun z : ℝ ↦ g_l z / z) (nhdsWithin 0 {0}ᶜ) (nhds 11) := by
    have hcont : ContinuousAt (fun z : ℝ ↦ (11 + z ^ 2) / (1 + z ^ 2)) 0 :=
      (continuousAt_const.add (continuousAt_id.pow 2)).div
        (continuousAt_const.add (continuousAt_id.pow 2)) (by norm_num)
    have hlim : Filter.Tendsto (fun z : ℝ ↦ (11 + z ^ 2) / (1 + z ^ 2))
        (nhdsWithin 0 {0}ᶜ) (nhds 11) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hne : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
    dsimp [g_l]
    field_simp
  have hx₀_feas : IsFeasibleAllocation 4 x₀ := by
    simp [isFeasibleAllocation_iff, Fin.sum_univ_two, x₀]; norm_num
  have hconv : ∀ i : Fin 2, StrictConvexOn ℝ Set.univ (f i) :=
    (stronglyConvexObjectiveAss_to_repaired hsc ⟨x₀, hx₀_feas⟩).2.1
  have hlit_loc : LiteralLocalObjectiveAss f f' 2 := by
    refine ⟨by norm_num, fun i ↦ ⟨hconv i, hderiv i,
      fun _ ↦ ⟨3, 1, zero_lt_one, fun y z _ _ ↦ by linarith [hlip i y z]⟩, fun x y hxy ↦ ?_⟩⟩
    fin_cases i <;> simp [f'] <;> linarith
  have hx_star_opt : IsOptimalAllocation f 4 x_star := by
    have hxs_feas : IsFeasibleAllocation 4 x_star := by
      simp [isFeasibleAllocation_iff, Fin.sum_univ_two, x_star]; norm_num
    refine (kkt_iff_optimal hconv hderiv hxs_feas).mpr ⟨3 / 2, fun i ↦ ?_⟩
    fin_cases i <;> simp [f', x_star]; norm_num
  have hthresh_pos : 0 < stepSizeThreshold 1 1 1 11 (3 / 2) 2 2 :=
    stepSizeThreshold_pos zero_lt_one le_rfl zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) le_rfl
  refine ⟨hsc, hlit_loc, hspec, hgn, hgn_lim, hgl, hgl_lim, hx₀_feas, hx_star_opt,
    hthresh_pos, fun η _ _ ↦ ?_⟩
  have hfix : ∀ k : ℕ, allocSeq f' W_seq g_n g_l η x₀ k = x₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [allocSeq_succ, ih]
      ext i
      have hgl_eq : g_l (f' 0 (x₀ 0)) = g_l (f' 1 (x₀ 1)) := by
        have h0 : f' 0 (x₀ 0) = 1 := by simp [f', x₀]
        have h1 : f' 1 (x₀ 1) = 3 := by simp [f', x₀]; norm_num
        rw [h0, h1]
        dsimp [g_l]
        norm_num
      fin_cases i <;> simp [allocStep_apply, Fin.sum_univ_two, W_seq, g_n, hgl_eq]
  refine ⟨hfix, fun htend ↦ ?_⟩
  have hconst : (fun k : ℕ ↦ allocSeq f' W_seq g_n g_l η x₀ k 0) = fun _ ↦ (1 : ℝ) :=
    funext fun k ↦ by rw [hfix k]; simp [x₀]
  rw [hconst] at htend
  have h13 : (1 : ℝ) = 3 / 2 := by
    simpa [x_star] using tendsto_nhds_unique tendsto_const_nhds htend
  norm_num at h13

end LiteralAssumptionCounterexamples

end Papers.arxiv_2208_14116
