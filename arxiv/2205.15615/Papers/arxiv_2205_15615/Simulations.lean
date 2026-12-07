module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixiang Ren, Xianxin Song, Yuan Fang, Ling
   Qiu, Jie Xu, "Fundamental CRB-Rate Tradeoff in Multi-antenna Multicast Channel with ISAC",
   arXiv:2205.15615 (v2), https://arxiv.org/abs/2205.15615. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15615.BeamformingSCA
public import Papers.arxiv_2205_15615.OptimalCovariance

import Mathlib.Data.Finset.Basic

/-!
# Analytical Numerical Channel Benchmarks and Source-Errata Counterexamples

This module formalizes concrete multi-antenna multicast ISAC benchmark channels (`K = 3` with
rank-deficient rate-maximizing covariance and `crbCom = ⊤`, and `K = 35` with full-rank
rate-maximizing covariance and exact finite `crbCom = 1417 / 768 < ⊤`), joint beamforming and
successive convex approximation instantiations, and formal counterexamples to the dual-subgradient
and subspace-sign source discrepancies on `simChannel3` under standard Lean axioms.

## Main declarations

* `errata_sec3b2_subgradient_lam1_zero`: proves that at `λ₁ = 0` with `A(λ₂, μ) ≻ 0` on
  `simChannel3`, the full dual-cone `TauCeti.subdifferential` of `negDualReduced` is empty.
* `simChannel3_crbMin`, `simChannel3_sensingRate`, `simChannel3_maxRate`,
  `simChannel3_crbCom_eq_top`, `simChannel3_nondegenerate_subspace_split`,
  `simChannel3_exists_joint_beamforming`: exact analytical characterization of the `K = 3`
  benchmark channel, infinite `crbCom`, nontrivial sensing/ISAC subspace split (`S_sen ≠ 0` and
  `S_com ≠ 0`) at `Γbar = 1 / 2`, and strictly positive-rate joint beamforming / convergent SCA
  iterates.
* `errata_remark1_negWeightedChannelCov_counterexample`: proves on `simChannel3` at `Γbar = 1 / 2`
  that there exists an optimal dual multiplier tuple `(λ₁⋆, λ₂⋆, μ⋆)` for which
  `B = -∑ μ_k⋆ h_k h_k^H` is not positive semidefinite.
* `simChannel35`, `simChannel35_isWellPosed`, `simChannel35_crbMin`, `simChannel35_sensingRate`,
  `simChannel35_maxRate`, `simChannel35_crbCom`, `simChannel35_crbCom_bounds`,
  `simChannel35_exists_p11Optimal`: exact analytical characterization of the `K = 35` full-rank
  benchmark channel (`N_t = N_r = 4`, `L = 256`, `σ² = σ_r² = P = 1`, `Γbar = 1 / 2`) with
  `crbMin = 1 / 4 < 1 / 2 < crbCom = 1417 / 768 < ⊤`, strict Pareto monotonicity, and semi-closed
  primal-dual attainment.

## Source correspondence

Corresponds to Section V (Numerical Results, Figures 2--4) and errata counterexamples for Sections
III-B.2 and III-B.3 of Zixiang Ren, Xianxin Song, Yuan Fang, Ling Qiu, and Jie Xu, *Fundamental
CRB-Rate Tradeoff in Multi-antenna Multicast Channel with ISAC* (`arXiv:2205.15615v2`).

## Formalization Notes

* **Section III-B.2 dual subgradient at `λ₁ = 0`**: `errata_sec3b2_subgradient_lam1_zero` proves
  on `simChannel3` that `negDualReduced` has empty `TauCeti.subdifferential` at `λ₁ = 0` even when
  `A(λ₂, μ) ≻ 0`.
* **Section III-B.3 Remark 1 sign on `B`**: `errata_remark1_negWeightedChannelCov_counterexample`
  proves on `simChannel3` at `Γbar = 1 / 2` that `B = -∑ μ_k⋆ h_k h_k^H` at an optimal `(D1.1)`
  dual solution fails to be positive semidefinite.
-/

@[expose] public section

namespace Papers.arxiv_2205_15615

open Matrix
open scoped ComplexOrder MatrixOrder

/-! ### 1. Finite-Sum Helpers and `λ₁ = 0` Subgradient Counterexample -/

private theorem finset_inf'_eq_of_forall {n : ℕ} (h : 0 < n)
    {f : Fin n → ℝ} {c : ℝ} (hf : ∀ x, f x = c) :
    Finset.inf' Finset.univ ⟨⟨0, h⟩, Finset.mem_univ _⟩ f = c :=
  le_antisymm (le_trans (Finset.inf'_le f (Finset.mem_univ ⟨0, h⟩)) (hf _).le)
    (Finset.le_inf' _ f fun x _ ↦ (hf x).ge)

private theorem posSemidef_diag_re_nonneg {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosSemidef) (i : Fin n) : 0 ≤ (S i i).re := by
  let e : Fin n → ℂ := Pi.single i 1
  have hnn := hS.re_dotProduct_nonneg e
  have hquad : star e ⬝ᵥ (S *ᵥ e) = S i i := by
    simp only [e, dotProduct, mulVec, Pi.star_apply, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, star_one, one_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    · intro j _ hj; simp [hj]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  rwa [hquad] at hnn

private theorem vecMulVec_mulVec_eq {n : ℕ} (u v x : Fin n → ℂ) :
    Matrix.vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i
  simp [mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]

private theorem simChannel3_sum_users (f : Fin simChannel3.numUsers → ℝ) :
    (∑ k : Fin simChannel3.numUsers, f k) =
      f ⟨0, by rw [simChannel3_numUsers]; decide⟩ +
        f ⟨1, by rw [simChannel3_numUsers]; decide⟩ +
        f ⟨2, by rw [simChannel3_numUsers]; decide⟩ := by
  have heq : simChannel3.numUsers = 3 := simChannel3_numUsers
  let g : Fin 3 → ℝ := fun k ↦ f ⟨k.1, heq.symm ▸ k.2⟩
  have hnb : ∑ k : Fin simChannel3.numUsers, f k = ∑ k : Fin 3, g k := by
    refine Finset.sum_nbij' (fun k ↦ ⟨k.1, heq ▸ k.2⟩) (fun k ↦ ⟨k.1, heq.symm ▸ k.2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ rfl)
  rw [hnb, Fin.sum_univ_three]
  rfl

private theorem simChannel3_sum_nt (f : Fin simChannel3.nt → ℝ) :
    (∑ i : Fin simChannel3.nt, f i) =
      f ⟨0, by rw [simChannel3_nt]; decide⟩ +
        f ⟨1, by rw [simChannel3_nt]; decide⟩ +
        f ⟨2, by rw [simChannel3_nt]; decide⟩ +
        f ⟨3, by rw [simChannel3_nt]; decide⟩ := by
  have heq : simChannel3.nt = 4 := simChannel3_nt
  let g : Fin 4 → ℝ := fun i ↦ f ⟨i.1, heq.symm ▸ i.2⟩
  have hnb : ∑ i : Fin simChannel3.nt, f i = ∑ i : Fin 4, g i := by
    refine Finset.sum_nbij' (fun i ↦ ⟨i.1, heq ▸ i.2⟩) (fun i ↦ ⟨i.1, heq.symm ▸ i.2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ rfl)
  rw [hnb, Fin.sum_univ_four]
  rfl

private theorem simChannel3_dualMatrix_third_posDef :
    (simChannel3.dualMatrix 1
      (simChannel3.expandMu (fun _ ↦ (1 / 3 : ℝ)))).PosDef := by
  let mu : Fin simChannel3.numUsers → ℝ := simChannel3.expandMu (fun _ ↦ (1 / 3 : ℝ))
  have hmu_eq : ∀ k : Fin simChannel3.numUsers, mu k = 1 / 3 := by
    intro k
    dsimp only [mu]
    rw [MulticastISACChannel.expandMu_def]
    dsimp only
    split_ifs with hk
    · rfl
    · rw [simChannel3_numUsers]
      norm_num [Fin.sum_univ_two]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (simChannel3.dualMatrix_isHermitian 1 mu)
    fun v hv ↦ ?_
  have hre_eq : (star v ⬝ᵥ v).re = ∑ i : Fin simChannel3.nt, Complex.normSq (v i) := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hv_pos : 0 < (star v ⬝ᵥ v).re := by
    have hnn : 0 ≤ (star v ⬝ᵥ v).re := by
      rw [hre_eq]
      exact Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _
    refine lt_of_le_of_ne hnn fun heq ↦ hv ?_
    rw [hre_eq, eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg _] at heq
    ext i
    exact Complex.normSq_eq_zero.mp (heq i (Finset.mem_univ i))
  have him : (star v ⬝ᵥ (simChannel3.dualMatrix 1 mu *ᵥ v)).im = 0 :=
    (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr
      ((simChannel3.dualMatrix_isHermitian 1 mu).star_dotProduct_mulVec_comm v v)
  rw [RCLike.pos_iff]
  refine ⟨?_, him⟩
  simp only [RCLike.re_to_complex]
  change 0 < (star v ⬝ᵥ (simChannel3.dualMatrix 1 mu *ᵥ v)).re
  rw [simChannel3.re_dotProduct_dualMatrix]
  have hterm (k : Fin simChannel3.numUsers) :
      star (simChannel3.h k) ⬝ᵥ v = v ⟨k.1, lt_trans k.2 (by
        rw [simChannel3_numUsers, simChannel3_nt]; decide)⟩ := by
    let i₀ : Fin simChannel3.nt := ⟨k.1, lt_trans k.2 (by
      rw [simChannel3_numUsers, simChannel3_nt]; decide)⟩
    rw [dotProduct, Finset.sum_eq_single i₀]
    · simp [i₀, simChannel3_h_apply]
    · intro i _ hi
      have hne : (k : ℕ) ≠ (i : ℕ) := fun heq ↦ hi (Fin.ext heq.symm)
      simp [simChannel3_h_apply, hne]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  have hnorm_sum :
      ∑ k : Fin simChannel3.numUsers, mu k * Complex.normSq (star (simChannel3.h k) ⬝ᵥ v) ≤
        (1 / 3 : ℝ) * (star v ⬝ᵥ v).re := by
    have h1 :
        ∑ k : Fin simChannel3.numUsers, mu k * Complex.normSq (star (simChannel3.h k) ⬝ᵥ v) =
          ∑ k : Fin simChannel3.numUsers,
            (1 / 3 : ℝ) * Complex.normSq (v ⟨k.1, lt_trans k.2 (by
              rw [simChannel3_numUsers, simChannel3_nt]; decide)⟩) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hmu_eq k, hterm k]
    rw [h1, hre_eq, simChannel3_sum_users, simChannel3_sum_nt]
    have h3_nn : 0 ≤ Complex.normSq (v ⟨3, by rw [simChannel3_nt]; decide⟩) :=
      Complex.normSq_nonneg _
    linarith
  linarith

/-- At `λ₁ = 0` with `A(λ₂, μ) ≻ 0` on `simChannel3`, the full dual-cone
`TauCeti.subdifferential` of `negDualReduced` is empty because `√λ₁` has infinite right-hand
slope at `0⁺`. -/
theorem errata_sec3b2_subgradient_lam1_zero :
    let muRed : Fin (simChannel3.numUsers - 1) → ℝ := fun _ ↦ 1 / 3
    (simChannel3.dualMatrix 1 (simChannel3.expandMu muRed)).PosDef ∧
      TauCeti.subdifferential (dualSubgradPairing (simChannel3.numUsers - 1))
        (simChannel3.negDualReduced 1) (muRed, 0, 1) = ∅ := by
  intro muRed
  have hK : 0 < simChannel3.numUsers := simChannel3_isWellPosed.numUsers_pos
  have hA : (simChannel3.dualMatrix 1 (simChannel3.expandMu muRed)).PosDef :=
    simChannel3_dualMatrix_third_posDef
  refine ⟨hA, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro sg hmem
  classical
  let Ω : Set ((Fin (simChannel3.numUsers - 1) → ℝ) × ℝ × ℝ) :=
    {z | 0 ≤ z.2.1 ∧ (simChannel3.dualMatrix z.2.2 (simChannel3.expandMu z.1)).PosSemidef}
  have hfun :
      simChannel3.negDualReduced 1 =
        fun z ↦ if z ∈ Ω then ((-simChannel3.dualFun 1 z.2.1 z.2.2 (simChannel3.expandMu z.1) :
          ℝ) : EReal) else ⊤ := by
    ext z
    exact simChannel3.negDualReduced_def 1 z
  have hz : (muRed, (0 : ℝ), (1 : ℝ)) ∈ Ω := ⟨le_rfl, hA.posSemidef⟩
  rw [hfun, TauCeti.mem_subdifferential_ite_iff (dualSubgradPairing (simChannel3.numUsers - 1)) hz]
    at hmem
  let C : ℝ := ∑ i : Fin simChannel3.nt, Real.sqrt (hA.1.eigenvalues i)
  have hC_pos : 0 < C := by
    have h0 : 0 < Real.sqrt (hA.1.eigenvalues ⟨0, simChannel3_isWellPosed.nt_pos⟩) :=
      Real.sqrt_pos.mpr (hA.eigenvalues_pos _)
    have hnn : ∀ i : Fin simChannel3.nt, 0 ≤ Real.sqrt (hA.1.eigenvalues i) := fun _ ↦
      Real.sqrt_nonneg _
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ _))
  let D : ℝ := |64 - sg.2.1| + 1
  have hD_pos : 0 < D := by positivity
  let eps : ℝ := (C / D) ^ 2
  have heps_pos : 0 < eps := sq_pos_of_pos (div_pos hC_pos hD_pos)
  have hsqrt_eps : Real.sqrt eps = C / D := Real.sqrt_sq (div_pos hC_pos hD_pos).le
  have hz' : (muRed, eps, (1 : ℝ)) ∈ Ω := ⟨heps_pos.le, hA.posSemidef⟩
  have hineq := hmem (muRed, eps, (1 : ℝ)) hz'
  rw [dualSubgradPairing_apply] at hineq
  have hsub0 : (muRed - muRed) = 0 := sub_self muRed
  simp only [Prod.fst_sub, Prod.snd_sub, hsub0, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    zero_add, sub_self, sub_zero, add_zero] at hineq
  have hg0 : simChannel3.dualFun 1 0 1 (simChannel3.expandMu muRed) = -1 := by
    rw [simChannel3.dualFun_eq_of_lam1_zero 1 1 (simChannel3.sum_expandMu hK muRed)
      hA.posSemidef, simChannel3_power]
    ring
  have hgeps : simChannel3.dualFun 1 eps 1 (simChannel3.expandMu muRed) =
      2 * Real.sqrt eps * C - eps * 64 - 1 := by
    rw [simChannel3.dualFun_eq_of_lam1_pos 1 (simChannel3.sum_expandMu hK muRed) hA.posSemidef
      heps_pos, MulticastISACChannel.crbTraceBound_def, simChannel3_nr, simChannel3_radarSamples,
      simChannel3_sigmaRSq, simChannel3_power]
    dsimp only [C]
    norm_num
  rw [hg0, hgeps] at hineq
  have hle : 2 * Real.sqrt eps * C ≤ eps * (64 - sg.2.1) := by linarith
  have hrhs : eps * (64 - sg.2.1) ≤ eps * D := by
    refine mul_le_mul_of_nonneg_left ?_ heps_pos.le
    have := le_abs_self (64 - sg.2.1)
    dsimp only [D]
    linarith
  have hbad : 2 * Real.sqrt eps * C ≤ eps * D := le_trans hle hrhs
  have hprod : 2 * C ≤ Real.sqrt eps * D := by
    have hsq : Real.sqrt eps * Real.sqrt eps = eps := Real.mul_self_sqrt heps_pos.le
    exact le_of_mul_le_mul_left (by nlinarith : Real.sqrt eps * (2 * C) ≤
      Real.sqrt eps * (Real.sqrt eps * D)) (Real.sqrt_pos.mpr heps_pos)
  rw [hsqrt_eps, div_mul_cancel₀ _ hD_pos.ne'] at hprod
  linarith

/-! ### 2. Analytical `K = 3` Benchmark (`simChannel3`) and Optimal-Dual Sign Counterexample -/

/-- Minimum achievable radar CRB `crbMin = 1 / 4` on `simChannel3`. -/
theorem simChannel3_crbMin : simChannel3.crbMin = 1 / 4 := by
  rw [MulticastISACChannel.crbMin_def, simChannel3_nt, simChannel3_nr,
    simChannel3_radarSamples, simChannel3_sigmaRSq, simChannel3_power]
  norm_num

/-- Achievable multicast rate `log₂(1 + 1 / 4)` at the sensing-optimal covariance on `simChannel3`.
-/
theorem simChannel3_sensingRate :
    simChannel3.sensingRate simChannel3_isWellPosed.numUsers_pos =
      Real.logb 2 (1 + 1 / 4) := by
  have hK := simChannel3_isWellPosed.numUsers_pos
  rw [simChannel3.sensingRate_eq_logb hK simChannel3_isWellPosed.sigmaSq_pos
    simChannel3_isWellPosed.power_pos.le]
  have hnorm (k : Fin simChannel3.numUsers) :
      ∑ i : Fin simChannel3.nt, Complex.normSq (simChannel3.h k i) = 1 := by
    let i₀ : Fin simChannel3.nt := ⟨k.1, lt_trans k.2 (by
      rw [simChannel3_numUsers, simChannel3_nt]; decide)⟩
    rw [Finset.sum_eq_single i₀]
    · simp [i₀, simChannel3_h_apply]
    · intro i _ hi
      have hne : (k : ℕ) ≠ (i : ℕ) := fun heq ↦ hi (Fin.ext heq.symm)
      simp [simChannel3_h_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  rw [finset_inf'_eq_of_forall hK hnorm, simChannel3_power, simChannel3_nt, simChannel3_sigmaSq]
  norm_num

private theorem simChannel3_channelQuad_eq_diag (Sx : Matrix (Fin simChannel3.nt)
    (Fin simChannel3.nt) ℂ) (k : Fin simChannel3.numUsers) :
    simChannel3.channelQuad Sx k =
      (Sx ⟨k.1, lt_trans k.2 (by rw [simChannel3_numUsers, simChannel3_nt]; decide)⟩
          ⟨k.1, lt_trans k.2 (by rw [simChannel3_numUsers, simChannel3_nt]; decide)⟩).re := by
  let i₀ : Fin simChannel3.nt := ⟨k.1, lt_trans k.2 (by
    rw [simChannel3_numUsers, simChannel3_nt]; decide)⟩
  rw [MulticastISACChannel.channelQuad_def, dotProduct]
  have hmulVec (j : Fin simChannel3.nt) :
      (Sx *ᵥ simChannel3.h k) j = Sx j i₀ := by
    rw [mulVec, dotProduct, Finset.sum_eq_single i₀]
    · simp [i₀, simChannel3_h_apply]
    · intro r _ hr
      have hne : (k : ℕ) ≠ (r : ℕ) := fun heq ↦ hr (Fin.ext heq.symm)
      simp [simChannel3_h_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  rw [Finset.sum_eq_single i₀]
  · simp [i₀, simChannel3_h_apply, hmulVec i₀]
  · intro j _ hj
    have hne : (k : ℕ) ≠ (j : ℕ) := fun heq ↦ hj (Fin.ext heq.symm)
    simp [simChannel3_h_apply, hne]
  · intro hmem; exact absurd (Finset.mem_univ i₀) hmem

private theorem simChannel3_qMin_le_third {Sx : Matrix (Fin simChannel3.nt) (Fin simChannel3.nt) ℂ}
    (hFeas : Sx ∈ simChannel3.feasibleCovs) :
    (Finset.inf' Finset.univ ⟨⟨0, simChannel3_isWellPosed.numUsers_pos⟩, Finset.mem_univ _⟩
      fun k ↦ simChannel3.channelQuad Sx k) ≤ 1 / 3 := by
  let hK := simChannel3_isWellPosed.numUsers_pos
  let q := Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    fun k ↦ simChannel3.channelQuad Sx k
  have h0 :
      q ≤ (Sx ⟨0, by rw [simChannel3_nt]; decide⟩ ⟨0, by rw [simChannel3_nt]; decide⟩).re := by
    have h := Finset.inf'_le (fun k ↦ simChannel3.channelQuad Sx k)
      (Finset.mem_univ ⟨0, by rw [simChannel3_numUsers]; decide⟩)
    rwa [simChannel3_channelQuad_eq_diag] at h
  have h1 :
      q ≤ (Sx ⟨1, by rw [simChannel3_nt]; decide⟩ ⟨1, by rw [simChannel3_nt]; decide⟩).re := by
    have h := Finset.inf'_le (fun k ↦ simChannel3.channelQuad Sx k)
      (Finset.mem_univ ⟨1, by rw [simChannel3_numUsers]; decide⟩)
    rwa [simChannel3_channelQuad_eq_diag] at h
  have h2 :
      q ≤ (Sx ⟨2, by rw [simChannel3_nt]; decide⟩ ⟨2, by rw [simChannel3_nt]; decide⟩).re := by
    have h := Finset.inf'_le (fun k ↦ simChannel3.channelQuad Sx k)
      (Finset.mem_univ ⟨2, by rw [simChannel3_numUsers]; decide⟩)
    rwa [simChannel3_channelQuad_eq_diag] at h
  have h3 : 0 ≤ (Sx ⟨3, by rw [simChannel3_nt]; decide⟩ ⟨3, by rw [simChannel3_nt]; decide⟩).re :=
    posSemidef_diag_re_nonneg hFeas.1 ⟨3, by rw [simChannel3_nt]; decide⟩
  have htr :
      simChannel3.powerTrace Sx =
        (Sx ⟨0, by rw [simChannel3_nt]; decide⟩ ⟨0, by rw [simChannel3_nt]; decide⟩).re +
          (Sx ⟨1, by rw [simChannel3_nt]; decide⟩ ⟨1, by rw [simChannel3_nt]; decide⟩).re +
          (Sx ⟨2, by rw [simChannel3_nt]; decide⟩ ⟨2, by rw [simChannel3_nt]; decide⟩).re +
          (Sx ⟨3, by rw [simChannel3_nt]; decide⟩ ⟨3, by rw [simChannel3_nt]; decide⟩).re := by
    rw [MulticastISACChannel.powerTrace_def, Matrix.trace, Complex.re_sum]
    simp only [Matrix.diag_apply]
    exact simChannel3_sum_nt fun i ↦ (Sx i i).re
  have hpow : simChannel3.powerTrace Sx ≤ 1 := by
    simpa only [simChannel3_power] using hFeas.2
  linarith

/-- On `simChannel3`, the maximum multicast rate is `log₂(1 + 1/3)`, achieved by allocating
power `1/3` to each of the 3 active communication antennas and `0` to antenna `3`. -/
theorem simChannel3_maxRate :
    simChannel3.maxRate simChannel3_isWellPosed.numUsers_pos =
      Real.logb 2 (1 + 1 / 3) := by
  let hK := simChannel3_isWellPosed.numUsers_pos
  let Scom : Matrix (Fin simChannel3.nt) (Fin simChannel3.nt) ℂ :=
    diagonal fun i ↦ if (i : ℕ) < 3 then ((1 / 3 : ℝ) : ℂ) else 0
  have hScom_psd : Scom.PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    split_ifs
    · exact Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩
    · exact Complex.nonneg_iff.mpr ⟨le_rfl, rfl⟩
  have hScom_pow : simChannel3.powerTrace Scom = 1 := by
    rw [MulticastISACChannel.powerTrace_def, Matrix.trace, Complex.re_sum]
    simp only [Matrix.diag_apply]
    rw [simChannel3_sum_nt]
    simp only [Scom, diagonal_apply_eq]
    norm_num
  have hScom_feas : Scom ∈ simChannel3.feasibleCovs :=
    ⟨hScom_psd, by rw [hScom_pow, simChannel3_power]⟩
  have hScom_rate : simChannel3.rate hK Scom = Real.logb 2 (1 + 1 / 3) := by
    rw [simChannel3.rate_eq_logb_one_add_inf' hK hScom_psd simChannel3_isWellPosed.sigmaSq_pos]
    have hquad (k : Fin simChannel3.numUsers) : simChannel3.channelQuad Scom k = 1 / 3 := by
      rw [simChannel3_channelQuad_eq_diag]
      have hk3 : k.1 < 3 := simChannel3_numUsers ▸ k.2
      simp [Scom, hk3]
    rw [finset_inf'_eq_of_forall hK hquad, simChannel3_sigmaSq, div_one]
  have h_le (Sx : Matrix (Fin simChannel3.nt) (Fin simChannel3.nt) ℂ)
      (hFeas : Sx ∈ simChannel3.feasibleCovs) :
      simChannel3.rate hK Sx ≤ Real.logb 2 (1 + 1 / 3) := by
    rw [simChannel3.rate_eq_logb_one_add_inf' hK hFeas.1 simChannel3_isWellPosed.sigmaSq_pos,
      simChannel3_sigmaSq, div_one]
    let q := Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      fun k ↦ simChannel3.channelQuad Sx k
    have hq_nn : 0 ≤ q :=
      Finset.le_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _ fun k _ ↦
        simChannel3.channelQuad_nonneg hFeas.1 k
    have hpos1 : 0 < 1 + q := by linarith
    have harg : 1 + q ≤ 1 + 1 / 3 := by linarith [simChannel3_qMin_le_third hFeas]
    exact (Real.logb_le_logb one_lt_two hpos1 (lt_of_lt_of_le hpos1 harg)).mpr harg
  rw [MulticastISACChannel.maxRate_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨simChannel3.rate hK Scom, ⟨Scom, hScom_feas, rfl⟩⟩ ?_
    rintro _ ⟨Sx, hSx, rfl⟩
    exact h_le Sx hSx
  · rw [← hScom_rate]
    refine le_csSup ⟨Real.logb 2 (1 + 1 / 3), ?_⟩ ⟨Scom, hScom_feas, rfl⟩
    rintro _ ⟨Sx, hSx, rfl⟩
    exact h_le Sx hSx

/-- Every rate-maximizing feasible covariance for `simChannel3` allocates zero power to antenna `3`
and is singular, yielding `simChannel3.crbCom = ⊤`. -/
theorem simChannel3_crbCom_eq_top :
    simChannel3.crbCom simChannel3_isWellPosed.numUsers_pos = ⊤ := by
  let hK := simChannel3_isWellPosed.numUsers_pos
  rw [MulticastISACChannel.crbCom_def, eq_top_iff]
  refine le_csInf ?_ ?_
  · let Scom : Matrix (Fin simChannel3.nt) (Fin simChannel3.nt) ℂ :=
      diagonal fun i ↦ if (i : ℕ) < 3 then ((1 / 3 : ℝ) : ℂ) else 0
    have hScom_psd : Scom.PosSemidef := by
      refine Matrix.PosSemidef.diagonal fun i ↦ ?_
      split_ifs
      · exact Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩
      · exact Complex.nonneg_iff.mpr ⟨le_rfl, rfl⟩
    have hScom_pow : simChannel3.powerTrace Scom ≤ simChannel3.power := by
      rw [MulticastISACChannel.powerTrace_def, Matrix.trace, Complex.re_sum, simChannel3_power]
      simp only [Matrix.diag_apply]
      rw [simChannel3_sum_nt]
      simp only [Scom, diagonal_apply_eq]
      norm_num
    have hScom_rate : simChannel3.rate hK Scom = simChannel3.maxRate hK := by
      rw [simChannel3_maxRate,
        simChannel3.rate_eq_logb_one_add_inf' hK hScom_psd simChannel3_isWellPosed.sigmaSq_pos]
      have hquad (k : Fin simChannel3.numUsers) : simChannel3.channelQuad Scom k = 1 / 3 := by
        rw [simChannel3_channelQuad_eq_diag]
        have hk3 : k.1 < 3 := simChannel3_numUsers ▸ k.2
        simp [Scom, hk3]
      rw [finset_inf'_eq_of_forall hK hquad, simChannel3_sigmaSq, div_one]
    exact ⟨simChannel3.crb Scom, ⟨Scom, ⟨⟨hScom_psd, hScom_pow⟩, hScom_rate⟩, rfl⟩⟩
  · rintro _ ⟨Sx, ⟨hFeas, hMax⟩, rfl⟩
    rw [simChannel3_maxRate,
      simChannel3.rate_eq_logb_one_add_inf' hK hFeas.1 simChannel3_isWellPosed.sigmaSq_pos,
      simChannel3_sigmaSq, div_one] at hMax
    let q := Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      fun k ↦ simChannel3.channelQuad Sx k
    have hq_nn : 0 ≤ q :=
      Finset.le_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _ fun k _ ↦
        simChannel3.channelQuad_nonneg hFeas.1 k
    have hq_eq : q = 1 / 3 := by
      have hlog : Real.log (1 + q) = Real.log (1 + 1 / 3) := by
        simp only [Real.logb] at hMax
        exact mul_right_cancel₀ (inv_ne_zero (Real.log_pos one_lt_two).ne') hMax
      have hinj := Real.log_injOn_pos (by rw [Set.mem_Ioi]; linarith : 1 + q ∈ Set.Ioi 0)
        (by rw [Set.mem_Ioi]; norm_num : (1 + 1 / 3 : ℝ) ∈ Set.Ioi 0) hlog
      linarith
    have h0 : 1 / 3 ≤
        (Sx ⟨0, by rw [simChannel3_nt]; decide⟩ ⟨0, by rw [simChannel3_nt]; decide⟩).re := by
      have h := Finset.inf'_le (fun k ↦ simChannel3.channelQuad Sx k)
        (Finset.mem_univ ⟨0, by rw [simChannel3_numUsers]; decide⟩)
      rw [simChannel3_channelQuad_eq_diag] at h
      exact hq_eq ▸ h
    have h1 : 1 / 3 ≤
        (Sx ⟨1, by rw [simChannel3_nt]; decide⟩ ⟨1, by rw [simChannel3_nt]; decide⟩).re := by
      have h := Finset.inf'_le (fun k ↦ simChannel3.channelQuad Sx k)
        (Finset.mem_univ ⟨1, by rw [simChannel3_numUsers]; decide⟩)
      rw [simChannel3_channelQuad_eq_diag] at h
      exact hq_eq ▸ h
    have h2 : 1 / 3 ≤
        (Sx ⟨2, by rw [simChannel3_nt]; decide⟩ ⟨2, by rw [simChannel3_nt]; decide⟩).re := by
      have h := Finset.inf'_le (fun k ↦ simChannel3.channelQuad Sx k)
        (Finset.mem_univ ⟨2, by rw [simChannel3_numUsers]; decide⟩)
      rw [simChannel3_channelQuad_eq_diag] at h
      exact hq_eq ▸ h
    let i3 : Fin simChannel3.nt := ⟨3, by rw [simChannel3_nt]; decide⟩
    have hi3_nonneg : 0 ≤ (Sx i3 i3).re := posSemidef_diag_re_nonneg hFeas.1 i3
    have htr :
        simChannel3.powerTrace Sx =
          (Sx ⟨0, by rw [simChannel3_nt]; decide⟩ ⟨0, by rw [simChannel3_nt]; decide⟩).re +
            (Sx ⟨1, by rw [simChannel3_nt]; decide⟩ ⟨1, by rw [simChannel3_nt]; decide⟩).re +
            (Sx ⟨2, by rw [simChannel3_nt]; decide⟩ ⟨2, by rw [simChannel3_nt]; decide⟩).re +
            (Sx i3 i3).re := by
      rw [MulticastISACChannel.powerTrace_def, Matrix.trace, Complex.re_sum]
      simp only [Matrix.diag_apply]
      exact simChannel3_sum_nt fun i ↦ (Sx i i).re
    have hpow : simChannel3.powerTrace Sx ≤ 1 := by
      simpa only [simChannel3_power] using hFeas.2
    have hi3_zero : (Sx i3 i3).re = 0 := by linarith
    have hnotUnit : ¬ IsUnit Sx := by
      intro hu
      have hPos : Sx.PosDef := by
        refine Matrix.PosDef.of_dotProduct_mulVec_pos hFeas.1.isHermitian fun x hx ↦ ?_
        rw [RCLike.pos_iff]
        refine ⟨?_, (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr
          (hFeas.1.isHermitian.star_dotProduct_mulVec_comm x x)⟩
        refine lt_of_le_of_ne (hFeas.1.re_dotProduct_nonneg x) fun heq ↦ hx ?_
        classical
        let R : Matrix (Fin simChannel3.nt) (Fin simChannel3.nt) ℂ := CFC.sqrt Sx
        have hR : R.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Sx)).isHermitian
        have hRR : R * R = Sx := CFC.sqrt_mul_sqrt_self Sx hFeas.1.nonneg
        have hRx_zero : R *ᵥ x = 0 := by
          have hdot : star (R *ᵥ x) ⬝ᵥ (R *ᵥ x) = star x ⬝ᵥ (Sx *ᵥ x) := by
            rw [star_mulVec, hR.eq, dotProduct_mulVec, vecMul_vecMul, hRR, dotProduct_mulVec]
          have hre : (star (R *ᵥ x) ⬝ᵥ (R *ᵥ x)).re = 0 := by
            change 0 = (star x ⬝ᵥ (Sx *ᵥ x)).re at heq
            rw [hdot, ← heq]
          simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def] at hre
          simp_rw [mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.ofReal_re] at hre
          rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg _] at hre
          ext i
          exact Complex.normSq_eq_zero.mp (hre i (Finset.mem_univ i))
        have hSx_zero : Sx *ᵥ x = 0 := by rw [← hRR, ← mulVec_mulVec, hRx_zero, mulVec_zero]
        obtain ⟨Sinv, hSinv⟩ := hu.exists_left_inv
        calc
          x = (1 : Matrix (Fin simChannel3.nt) (Fin simChannel3.nt) ℂ) *ᵥ x := (one_mulVec x).symm
          _ = (Sinv * Sx) *ᵥ x := by rw [hSinv]
          _ = Sinv *ᵥ (Sx *ᵥ x) := (mulVec_mulVec x Sinv Sx).symm
          _ = 0 := by rw [hSx_zero, mulVec_zero]
      have hi3_pos : 0 < (Sx i3 i3).re := (RCLike.pos_iff.mp hPos.diag_pos).1
      linarith
    rw [simChannel3.crb_eq_top_of_not_isUnit hnotUnit]

/-- On `simChannel3` at `Γbar = 1 / 2` (`crbMin < 1 / 2 < crbCom`), there exists an optimal dual
solution `(λ₁⋆, λ₂⋆, μ⋆)` for which `B = -∑ μ_k⋆ h_k h_k^H` fails to be positive semidefinite. -/
theorem errata_remark1_negWeightedChannelCov_counterexample :
    ∃ (lam1Star lam2Star : ℝ) (muStar : Fin simChannel3.numUsers → ℝ),
      simChannel3.IsDualFeasible lam1Star lam2Star muStar ∧
      (∀ lam1 lam2 mu, simChannel3.IsDualFeasible lam1 lam2 mu →
        simChannel3.dualFun (1 / 2) lam1 lam2 mu ≤
          simChannel3.dualFun (1 / 2) lam1Star lam2Star muStar) ∧
      ¬ (simChannel3.negWeightedChannelCov muStar).PosSemidef := by
  have hΓ : simChannel3.crbMin < (1 / 2 : ℝ) := by
    rw [simChannel3_crbMin]; norm_num
  have hCom :
      ((1 / 2 : ℝ) : WithTop ℝ) < simChannel3.crbCom simChannel3_isWellPosed.numUsers_pos := by
    rw [simChannel3_crbCom_eq_top]; exact WithTop.coe_lt_top _
  obtain ⟨_, _, lam1Star, lam2Star, muStar, _, _, hD11, hDOpt, _⟩ :=
    simChannel3.exists_p11Optimal_semiClosedForm simChannel3_isWellPosed hΓ hCom
  refine ⟨lam1Star, lam2Star, muStar, hD11, hDOpt, fun hB_psd ↦ ?_⟩
  have h_ex_pos_mu : ∃ k₀ : Fin simChannel3.numUsers, 0 < muStar k₀ := by
    by_contra! hle
    have hsum_le : ∑ k : Fin simChannel3.numUsers, muStar k ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ hle k
    linarith [hD11.1]
  obtain ⟨k₀, hk₀_pos⟩ := h_ex_pos_mu
  let v0 := simChannel3.h k₀
  have hquad_nn : 0 ≤ (star v0 ⬝ᵥ (simChannel3.negWeightedChannelCov muStar *ᵥ v0)).re :=
    hB_psd.re_dotProduct_nonneg v0
  have hquad_neg : (star v0 ⬝ᵥ (simChannel3.negWeightedChannelCov muStar *ᵥ v0)).re < 0 := by
    rw [MulticastISACChannel.negWeightedChannelCov_def, Matrix.neg_mulVec, dotProduct_neg,
      Complex.neg_re, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    have hterm (k : Fin simChannel3.numUsers) :
        0 ≤ (star v0 ⬝ᵥ
          ((muStar k • Matrix.vecMulVec (simChannel3.h k) (star (simChannel3.h k))) *ᵥ
            v0)).re := by
      rw [Matrix.smul_mulVec, dotProduct_smul, dotProduct_vecMulVec_mulVec_self,
        ← star_dotProduct_comm_self (simChannel3.h k) v0,
        mul_comm (star (star (simChannel3.h k) ⬝ᵥ v0)), Complex.star_def, Complex.mul_conj,
        Complex.real_smul, Complex.re_ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg (hD11.2.2.2.2 k) (Complex.normSq_nonneg _)
    have hk0_pos_q :
        0 < (star v0 ⬝ᵥ
          ((muStar k₀ • Matrix.vecMulVec (simChannel3.h k₀) (star (simChannel3.h k₀))) *ᵥ
            v0)).re := by
      have hnorm : star (simChannel3.h k₀) ⬝ᵥ simChannel3.h k₀ = 1 := by
        let i₀ : Fin simChannel3.nt := ⟨k₀.1, lt_trans k₀.2 (by
          rw [simChannel3_numUsers, simChannel3_nt]; decide)⟩
        rw [dotProduct, Finset.sum_eq_single i₀]
        · simp [i₀, simChannel3_h_apply]
        · intro i _ hi
          have hne : (k₀ : ℕ) ≠ (i : ℕ) := fun heq ↦ hi (Fin.ext heq.symm)
          simp [simChannel3_h_apply, hne]
        · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
      dsimp only [v0]
      rw [Matrix.smul_mulVec, dotProduct_smul, dotProduct_vecMulVec_mulVec_self, hnorm]
      simpa [Complex.real_smul] using hk₀_pos
    have hsum_pos :
        0 < ∑ k : Fin simChannel3.numUsers,
          (star v0 ⬝ᵥ
            ((muStar k • Matrix.vecMulVec (simChannel3.h k) (star (simChannel3.h k))) *ᵥ
              v0)).re :=
      lt_of_lt_of_le hk0_pos_q
        (Finset.single_le_sum (fun k _ ↦ hterm k) (Finset.mem_univ k₀))
    linarith
  linarith

/-- At `Γbar = 1 / 2`, `simChannel3` lies strictly in the tradeoff interior
`crbMin < 1 / 2 < crbCom = ⊤`, and the optimal transmit covariance splits orthogonally as
`Sx⋆ = S_sen + S_com` with both `S_sen ≠ 0` and `S_com ≠ 0`. -/
theorem simChannel3_nondegenerate_subspace_split :
    simChannel3.crbMin < (1 / 2 : ℝ) ∧
      ((1 / 2 : ℝ) : WithTop ℝ) < simChannel3.crbCom simChannel3_isWellPosed.numUsers_pos ∧
      ∃ (SxStar : Matrix (Fin simChannel3.nt) (Fin simChannel3.nt) ℂ)
        (tStar lam1Star lam2Star : ℝ) (muStar : Fin simChannel3.numUsers → ℝ),
        let B := simChannel3.negWeightedChannelCov muStar
        let hB := simChannel3.negWeightedChannelCov_isHermitian muStar
        let U : Matrix (Fin simChannel3.nt) (Fin simChannel3.nt) ℂ := hB.eigenvectorUnitary
        let δ := hB.eigenvalues
        let S_sen : Matrix (Fin simChannel3.nt) (Fin simChannel3.nt) ℂ :=
          U * diagonal (fun i ↦
            ((if δ i = 0 then Real.sqrt (lam1Star / lam2Star) else 0 : ℝ) : ℂ)) * star U
        let S_com : Matrix (Fin simChannel3.nt) (Fin simChannel3.nt) ℂ :=
          U * diagonal (fun i ↦
            ((if δ i < 0 then Real.sqrt (lam1Star / (lam2Star + δ i)) else 0 : ℝ) : ℂ)) * star U
        simChannel3.IsP11Feasible (1 / 2) SxStar tStar ∧
        simChannel3.IsDualFeasible lam1Star lam2Star muStar ∧
        0 < lam1Star ∧ 0 < lam2Star ∧
        SxStar.PosDef ∧
        SxStar = S_sen + S_com ∧
        S_sen * S_com = 0 ∧ B * S_sen = 0 ∧
        S_sen ≠ 0 ∧ S_com ≠ 0 ∧
        simChannel3.crbReal SxStar = 1 / 2 ∧
        simChannel3.powerTrace SxStar = 1 := by
  have hΓ : simChannel3.crbMin < (1 / 2 : ℝ) := by
    rw [simChannel3_crbMin]; norm_num
  have hCom :
      ((1 / 2 : ℝ) : WithTop ℝ) < simChannel3.crbCom simChannel3_isWellPosed.numUsers_pos := by
    rw [simChannel3_crbCom_eq_top]; exact WithTop.coe_lt_top _
  obtain ⟨SxStar, tStar, lam1Star, lam2Star, muStar, hP11, _, hD11, _, hlam1, hlam2, hA, _, hSx_evd,
      _, _, hcrb, hpow⟩ :=
    simChannel3.exists_p11Optimal_semiClosedForm simChannel3_isWellPosed hΓ hCom
  have hSub :=
    simChannel3.optimalCov_subspace_decomposition hD11.2.2.2.2 hlam1 hlam2 hA
  dsimp only at hSub
  have hSx_eq :
      SxStar =
        Real.sqrt lam1Star • (simChannel3.dualMatrix_isHermitian lam2Star muStar).invSqrt := by
    rw [hSx_evd, Matrix.IsHermitian.invSqrt_def]
    convert rfl
  let B := simChannel3.negWeightedChannelCov muStar
  let hB := simChannel3.negWeightedChannelCov_isHermitian muStar
  let U : Matrix (Fin simChannel3.nt) (Fin simChannel3.nt) ℂ := hB.eigenvectorUnitary
  let δ := hB.eigenvalues
  let S_sen : Matrix (Fin simChannel3.nt) (Fin simChannel3.nt) ℂ :=
    U * diagonal (fun i ↦
      ((if δ i = 0 then Real.sqrt (lam1Star / lam2Star) else 0 : ℝ) : ℂ)) * star U
  let S_com : Matrix (Fin simChannel3.nt) (Fin simChannel3.nt) ℂ :=
    U * diagonal (fun i ↦
      ((if δ i < 0 then Real.sqrt (lam1Star / (lam2Star + δ i)) else 0 : ℝ) : ℂ)) * star U
  have hU_unit : IsUnit U := Unitary.isUnit_coe
  have hS_sen_ne : S_sen ≠ 0 := by
    let i3 : Fin simChannel3.nt := ⟨3, by rw [simChannel3_nt]; decide⟩
    let e3 : Fin simChannel3.nt → ℂ := Pi.single i3 1
    have he3_ne : e3 ≠ 0 := fun h0 ↦ by
      have := congrFun h0 i3
      simp [e3] at this
    have hBe3 : B *ᵥ e3 = 0 := by
      dsimp only [B]
      rw [MulticastISACChannel.negWeightedChannelCov_def, Matrix.neg_mulVec, Matrix.sum_mulVec]
      have h0 : ∑ k : Fin simChannel3.numUsers,
          (muStar k • Matrix.vecMulVec (simChannel3.h k) (star (simChannel3.h k))) *ᵥ e3 = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [Matrix.smul_mulVec]
        have hdot0 : star (simChannel3.h k) ⬝ᵥ e3 = 0 := by
          rw [dotProduct, Finset.sum_eq_single i3]
          · have hk3 : k.1 < 3 := simChannel3_numUsers ▸ k.2
            have hne : (k : ℕ) ≠ 3 := by omega
            simp [e3, i3, simChannel3_h_apply, hne]
          · intro j _ hj
            simp [e3, Pi.single_eq_of_ne hj]
          · intro hmem; exact absurd (Finset.mem_univ i3) hmem
        rw [vecMulVec_mulVec_eq, hdot0, zero_smul, smul_zero]
      rw [h0, neg_zero]
    have h_ex_zero : ∃ i₀ : Fin simChannel3.nt, δ i₀ = 0 := by
      by_contra! hall
      have hB_spec : B = U * diagonal (fun i ↦ (δ i : ℂ)) * star U := by
        simpa [B, U, δ, Unitary.conjStarAlgAut_apply, Function.comp_def] using hB.spectral_theorem
      have hB_unit : IsUnit B := by
        rw [hB_spec]
        have hdiag_unit : IsUnit (diagonal fun i : Fin simChannel3.nt ↦ (δ i : ℂ)) := by
          rw [isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
          intro i _
          exact Complex.ofReal_ne_zero.mpr (hall i)
        exact (hU_unit.mul hdiag_unit).mul hU_unit.star
      obtain ⟨Binv, hBinv⟩ := hB_unit.exists_left_inv
      have : e3 = 0 := by
        calc
          e3 = (1 : Matrix (Fin simChannel3.nt) (Fin simChannel3.nt) ℂ) *ᵥ e3 :=
              (one_mulVec e3).symm
          _ = (Binv * B) *ᵥ e3 := by rw [hBinv]
          _ = Binv *ᵥ (B *ᵥ e3) := (mulVec_mulVec e3 Binv B).symm
          _ = 0 := by rw [hBe3, mulVec_zero]
      exact he3_ne this
    obtain ⟨i₀, hi₀⟩ := h_ex_zero
    intro h0
    have hdiag0 :
        diagonal (fun i : Fin simChannel3.nt ↦
          ((if δ i = 0 then Real.sqrt (lam1Star / lam2Star) else 0 : ℝ) : ℂ)) = 0 := by
      have h_mul := congrArg (fun M ↦ (star U) * M * U) h0
      dsimp only [S_sen] at h_mul
      have hU1 : star U * U = 1 := by
        simpa only [U, Unitary.coe_star] using Unitary.coe_star_mul_self hB.eigenvectorUnitary
      have hlhs :
          star U * ((U * diagonal (fun i ↦
              ((if δ i = 0 then Real.sqrt (lam1Star / lam2Star) else 0 : ℝ) : ℂ)) *
              star U)) * U =
            diagonal (fun i ↦
              ((if δ i = 0 then Real.sqrt (lam1Star / lam2Star) else 0 : ℝ) : ℂ)) := by
        calc
          star U * (U * diagonal (fun i ↦
              ((if δ i = 0 then Real.sqrt (lam1Star / lam2Star) else 0 : ℝ) : ℂ)) *
              star U) * U
            = (star U * U) * diagonal (fun i ↦
                ((if δ i = 0 then Real.sqrt (lam1Star / lam2Star) else 0 : ℝ) : ℂ)) *
                (star U * U) := by simp only [Matrix.mul_assoc]
          _ = diagonal (fun i ↦
                ((if δ i = 0 then Real.sqrt (lam1Star / lam2Star) else 0 : ℝ) : ℂ)) := by
              rw [hU1, Matrix.one_mul, Matrix.mul_one]
      rw [hlhs, Matrix.mul_zero, Matrix.zero_mul] at h_mul
      exact h_mul
    have hii := congrFun (congrFun hdiag0 i₀) i₀
    simp only [diagonal_apply_eq, hi₀, ↓reduceIte, Matrix.zero_apply, Complex.ofReal_eq_zero] at hii
    exact (Real.sqrt_pos.mpr (div_pos hlam1 hlam2)).ne' hii
  have hS_com_ne : S_com ≠ 0 := by
    have h_ex_pos_mu : ∃ k₀ : Fin simChannel3.numUsers, 0 < muStar k₀ := by
      by_contra! hle
      have hsum_le : ∑ k : Fin simChannel3.numUsers, muStar k ≤ 0 :=
        Finset.sum_nonpos fun k _ ↦ hle k
      linarith [hD11.1]
    obtain ⟨k₀, hk₀_pos⟩ := h_ex_pos_mu
    have h_ex_neg : ∃ i₁ : Fin simChannel3.nt, δ i₁ < 0 := by
      by_contra! hge
      have hB_psd : B.PosSemidef := by
        have hB_spec : B = U * diagonal (fun i ↦ (δ i : ℂ)) * star U := by
          simpa [B, U, δ, Unitary.conjStarAlgAut_apply, Function.comp_def] using hB.spectral_theorem
        rw [hB_spec]
        exact (Matrix.PosSemidef.diagonal fun i ↦
          Complex.nonneg_iff.mpr ⟨hge i, rfl⟩).mul_mul_conjTranspose_same U
      let v0 := simChannel3.h k₀
      have hquad_nn : 0 ≤ (star v0 ⬝ᵥ (B *ᵥ v0)).re := hB_psd.re_dotProduct_nonneg v0
      have hquad_neg : (star v0 ⬝ᵥ (B *ᵥ v0)).re < 0 := by
        dsimp only [B]
        rw [MulticastISACChannel.negWeightedChannelCov_def, Matrix.neg_mulVec, dotProduct_neg,
          Complex.neg_re, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
        have hterm (k : Fin simChannel3.numUsers) :
            0 ≤ (star v0 ⬝ᵥ
              ((muStar k • Matrix.vecMulVec (simChannel3.h k) (star (simChannel3.h k))) *ᵥ
                v0)).re := by
          rw [Matrix.smul_mulVec, dotProduct_smul, dotProduct_vecMulVec_mulVec_self,
            ← star_dotProduct_comm_self (simChannel3.h k) v0,
            mul_comm (star (star (simChannel3.h k) ⬝ᵥ v0)), Complex.star_def, Complex.mul_conj,
            Complex.real_smul, Complex.re_ofReal_mul, Complex.ofReal_re]
          exact mul_nonneg (hD11.2.2.2.2 k) (Complex.normSq_nonneg _)
        have hk0_pos :
            0 < (star v0 ⬝ᵥ
              ((muStar k₀ • Matrix.vecMulVec (simChannel3.h k₀) (star (simChannel3.h k₀))) *ᵥ
                v0)).re := by
          have hnorm : star (simChannel3.h k₀) ⬝ᵥ simChannel3.h k₀ = 1 := by
            let i₀ : Fin simChannel3.nt := ⟨k₀.1, lt_trans k₀.2 (by
              rw [simChannel3_numUsers, simChannel3_nt]; decide)⟩
            rw [dotProduct, Finset.sum_eq_single i₀]
            · simp [i₀, simChannel3_h_apply]
            · intro i _ hi
              have hne : (k₀ : ℕ) ≠ (i : ℕ) := fun heq ↦ hi (Fin.ext heq.symm)
              simp [simChannel3_h_apply, hne]
            · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
          dsimp only [v0]
          rw [Matrix.smul_mulVec, dotProduct_smul, dotProduct_vecMulVec_mulVec_self, hnorm]
          simpa [Complex.real_smul] using hk₀_pos
        have hsum_pos :
            0 < ∑ k : Fin simChannel3.numUsers,
              (star v0 ⬝ᵥ
                ((muStar k • Matrix.vecMulVec (simChannel3.h k) (star (simChannel3.h k))) *ᵥ
                  v0)).re :=
          lt_of_lt_of_le hk0_pos
            (Finset.single_le_sum (fun k _ ↦ hterm k) (Finset.mem_univ k₀))
        linarith
      linarith
    obtain ⟨i₁, hi₁⟩ := h_ex_neg
    intro h0
    have hdiag0 :
        diagonal (fun i : Fin simChannel3.nt ↦
          ((if δ i < 0 then Real.sqrt (lam1Star / (lam2Star + δ i)) else 0 : ℝ) : ℂ)) = 0 := by
      have h_mul := congrArg (fun M ↦ (star U) * M * U) h0
      dsimp only [S_com] at h_mul
      have hU1 : star U * U = 1 := by
        simpa only [U, Unitary.coe_star] using Unitary.coe_star_mul_self hB.eigenvectorUnitary
      have hlhs :
          star U * ((U * diagonal (fun i ↦
              ((if δ i < 0 then Real.sqrt (lam1Star / (lam2Star + δ i)) else 0 : ℝ) : ℂ)) *
              star U)) * U =
            diagonal (fun i ↦
              ((if δ i < 0 then Real.sqrt (lam1Star / (lam2Star + δ i)) else 0 : ℝ) : ℂ)) := by
        calc
          star U * (U * diagonal (fun i ↦
              ((if δ i < 0 then Real.sqrt (lam1Star / (lam2Star + δ i)) else 0 : ℝ) : ℂ)) *
              star U) * U
            = (star U * U) * diagonal (fun i ↦
                ((if δ i < 0 then Real.sqrt (lam1Star / (lam2Star + δ i)) else 0 : ℝ) : ℂ)) *
                (star U * U) := by simp only [Matrix.mul_assoc]
          _ = diagonal (fun i ↦
                ((if δ i < 0 then Real.sqrt (lam1Star / (lam2Star + δ i)) else 0 : ℝ) : ℂ)) := by
              rw [hU1, Matrix.one_mul, Matrix.mul_one]
      rw [hlhs, Matrix.mul_zero, Matrix.zero_mul] at h_mul
      exact h_mul
    have hii := congrFun (congrFun hdiag0 i₁) i₁
    simp only [diagonal_apply_eq, hi₁, ↓reduceIte, Matrix.zero_apply, Complex.ofReal_eq_zero] at hii
    exact (Real.sqrt_pos.mpr (div_pos hlam1 (hSub.1 i₁).2)).ne' hii
  refine ⟨hΓ, hCom, SxStar, tStar, lam1Star, lam2Star, muStar,
    hP11, hD11, hlam1, hlam2, ?_, ?_, hSub.2.2.2.2.1, hSub.2.2.2.2.2.2.1, hS_sen_ne, hS_com_ne,
    by rw [hcrb], by rw [hpow, simChannel3_power]⟩
  · rw [hSx_eq]; exact hSub.2.2.2.2.2.2.2.1
  · rw [hSx_eq]; exact hSub.2.1

/-- On `simChannel3` at `Γbar = 1 / 2`, an explicit joint communication-and-sensing beamforming
pair `(w, Ss)` achieves a strictly positive multicast rate `t0 > 0`, and the SCA iterates
initialized from `(w, jointCov w Ss, t0)` converge monotonically to a strictly positive threshold
`tLim ≥ t0 > 0` with a subsequential limit `(wLim, SxLim)` achieving strictly positive multicast
rate. -/
theorem simChannel3_exists_joint_beamforming :
    let hK := simChannel3_isWellPosed.numUsers_pos
    let w : Fin simChannel3.nt → ℂ :=
      fun i ↦ if (i : ℕ) < 3 then ((Real.sqrt (1 / 6) : ℝ) : ℂ) else 0
    let Ss : Matrix (Fin simChannel3.nt) (Fin simChannel3.nt) ℂ := (1 / 8 : ℝ) • 1
    let t0 : ℝ := Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
      simChannel3.beamformingSinr w Ss k
    simChannel3.IsP2Feasible (1 / 2) w Ss ∧
      0 < t0 ∧
      0 < simChannel3.beamformingRate hK w Ss ∧
      simChannel3.IsP21Feasible (1 / 2) w (simChannel3.jointCov w Ss) t0 ∧
      ∃ (tLim : ℝ) (wLim : Fin simChannel3.nt → ℂ)
        (SxLim : Matrix (Fin simChannel3.nt) (Fin simChannel3.nt) ℂ) (φ : ℕ → ℕ),
        let it := simChannel3.scaIterate simChannel3_isWellPosed (1 / 2)
          (by rw [simChannel3_nr, simChannel3_nt, simChannel3_radarSamples,
            simChannel3_sigmaRSq, simChannel3_power]; norm_num)
          (w, simChannel3.jointCov w Ss, t0)
        t0 ≤ tLim ∧ 0 < tLim ∧
          Filter.Tendsto (fun i ↦ (it i).2.2) Filter.atTop (nhds tLim) ∧
          StrictMono φ ∧
          Filter.Tendsto (fun m ↦ ((it (φ m)).1, (it (φ m)).2.1))
            Filter.atTop (nhds (wLim, SxLim)) ∧
          simChannel3.IsP2Feasible (1 / 2) wLim (SxLim - Matrix.vecMulVec wLim (star wLim)) ∧
          0 < simChannel3.beamformingRate hK wLim (SxLim - Matrix.vecMulVec wLim (star wLim)) := by
  intro hK w Ss t0
  have hSs_pd : Ss.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 8)
  have hww_psd : (Matrix.vecMulVec w (star w)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star w
  have hSx_pd : (simChannel3.jointCov w Ss).PosDef := by
    rw [MulticastISACChannel.jointCov_def]
    exact hSs_pd.add_posSemidef hww_psd
  have hnorm_w : ∑ i : Fin simChannel3.nt, Complex.normSq (w i) = 1 / 2 := by
    rw [simChannel3_sum_nt]
    simp only [w]
    norm_num [Complex.normSq_ofReal]
  have hpow : simChannel3.powerTrace (simChannel3.jointCov w Ss) = simChannel3.power := by
    rw [simChannel3.powerTrace_jointCov, hnorm_w, MulticastISACChannel.powerTrace_smul,
      MulticastISACChannel.powerTrace_one, simChannel3_nt, simChannel3_power]
    norm_num
  have hdot_ww : star w ⬝ᵥ w = (1 / 2 : ℂ) := by
    have h1 : star w ⬝ᵥ w = ((∑ i : Fin simChannel3.nt, Complex.normSq (w i) : ℝ) : ℂ) := by
      simp only [dotProduct, Complex.ofReal_sum, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    rw [h1, hnorm_w]
    push_cast; norm_num
  have hvw_sq :
      Matrix.vecMulVec w (star w) * Matrix.vecMulVec w (star w) =
        (1 / 2 : ℝ) • Matrix.vecMulVec w (star w) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
      Complex.real_smul]
    have hsum :
        (∑ k : Fin simChannel3.nt, (w i * star (w k)) * (w k * star (w j))) =
          w i * (star w ⬝ᵥ w) * star (w j) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum, hdot_ww]
    push_cast; ring
  have hSx_inv :
      (simChannel3.jointCov w Ss)⁻¹ =
        (8 : ℝ) • (1 : Matrix (Fin simChannel3.nt) (Fin simChannel3.nt) ℂ) -
          (64 / 5 : ℝ) • Matrix.vecMulVec w (star w) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [MulticastISACChannel.jointCov_def]
    dsimp only [Ss]
    let W := Matrix.vecMulVec w (star w)
    change ((1 / 8 : ℝ) • (1 : Matrix (Fin simChannel3.nt) (Fin simChannel3.nt) ℂ) + W) *
        ((8 : ℝ) • (1 : Matrix (Fin simChannel3.nt) (Fin simChannel3.nt) ℂ) -
          (64 / 5 : ℝ) • W) = 1
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, smul_mul_smul_comm, smul_mul_smul_comm,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hvw_sq,
      smul_smul]
    dsimp only [W]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Complex.real_smul]
    split_ifs <;> push_cast <;> ring
  have hcrb : simChannel3.crb (simChannel3.jointCov w Ss) ≤ ↑(1 / 2 : ℝ) := by
    rw [simChannel3.crb_eq_coe_of_posDef hSx_pd, WithTop.coe_le_coe,
      MulticastISACChannel.crbReal_def, hSx_inv, trace_sub, trace_smul, trace_smul, trace_one,
      Fintype.card_fin]
    have htr_ww : (Matrix.vecMulVec w (star w)).trace = (1 / 2 : ℂ) := by
      rw [← hdot_ww]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [htr_ww, simChannel3_nr, simChannel3_radarSamples, simChannel3_sigmaRSq, simChannel3_nt]
    norm_num [Complex.real_smul]
  have hP2 : simChannel3.IsP2Feasible (1 / 2) w Ss := ⟨hSs_pd.posSemidef, hpow.le, hcrb⟩
  have hsinr_pos (k : Fin simChannel3.numUsers) : 0 < simChannel3.beamformingSinr w Ss k := by
    rw [MulticastISACChannel.beamformingSinr_def]
    have hk3 : k.1 < 3 := simChannel3_numUsers ▸ k.2
    have hdot : star (simChannel3.h k) ⬝ᵥ w = ((Real.sqrt (1 / 6) : ℝ) : ℂ) := by
      let i₀ : Fin simChannel3.nt := ⟨k.1, lt_trans k.2 (by
        rw [simChannel3_numUsers, simChannel3_nt]; decide)⟩
      rw [dotProduct, Finset.sum_eq_single i₀]
      · simp [i₀, w, simChannel3_h_apply, hk3]
      · intro i _ hi
        have hne : (k : ℕ) ≠ (i : ℕ) := fun heq ↦ hi (Fin.ext heq.symm)
        simp [simChannel3_h_apply, hne]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    have hnsq : Complex.normSq (star (simChannel3.h k) ⬝ᵥ w) = 1 / 6 := by
      rw [hdot, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
    have hden_pos : 0 < simChannel3.channelQuad Ss k + simChannel3.sigmaSq := by
      have hq := simChannel3.channelQuad_nonneg hSs_pd.posSemidef k
      linarith [simChannel3_isWellPosed.sigmaSq_pos]
    rw [hnsq]
    exact div_pos (by norm_num) hden_pos
  have ht0_pos : 0 < t0 :=
    (Finset.lt_inf'_iff ⟨⟨0, hK⟩, Finset.mem_univ _⟩).mpr fun k _ ↦ hsinr_pos k
  obtain ⟨hInit, hrate_eq⟩ :=
    simChannel3.p2_to_p21_feasible hK simChannel3_isWellPosed.sigmaSq_pos hP2
  have hrate_pos : 0 < simChannel3.beamformingRate hK w Ss := by
    rw [hrate_eq]
    exact Real.logb_pos one_lt_two (by linarith)
  have hΓ : simChannel3.crbMin ≤ (1 / 2 : ℝ) := by
    rw [simChannel3_crbMin]; norm_num
  have hconv :=
    simChannel3.scaIterate_converges simChannel3_isWellPosed hΓ
      (init := (w, simChannel3.jointCov w Ss, t0)) hInit ht0_pos.le
  obtain ⟨_, _, tLim, wLim, SxLim, φ, htLim_ge, htLim, hφ, hSubLim, _, hP2Lim, _, hpos_lim⟩ :=
    hconv
  obtain ⟨htLim_pos, hrateLim_pos⟩ := hpos_lim ht0_pos
  exact ⟨hP2, ht0_pos, hrate_pos, hInit, tLim, wLim, SxLim, φ, htLim_ge, htLim_pos, htLim, hφ,
    hSubLim, hP2Lim, hrateLim_pos⟩

/-! ### 3. Full-Rank `K = 35` Benchmark (`simChannel35`) -/

/-- Concrete `K = 35`, `N_t = N_r = 4`, `L = 256`, unit-noise, unit-power multicast ISAC
channel with gain `6` along antenna `0` and `1` along antennas `1..3`, so that the rate-maximizing
covariance is full-rank (`crbCom = 1417 / 768 < ⊤`) while `crbMin = 1 / 4 < 1 / 2 < crbCom`. -/
def simChannel35 : MulticastISACChannel where
  nt := 4
  nr := 4
  numUsers := 35
  radarSamples := 256
  h := fun k i ↦
    if (k : ℕ) % 4 = (i : ℕ) then (if (k : ℕ) % 4 = 0 then 6 else 1) else 0
  sigmaSq := 1
  sigmaRSq := 1
  power := 1

theorem simChannel35_nt : simChannel35.nt = 4 := rfl

theorem simChannel35_nr : simChannel35.nr = 4 := rfl

theorem simChannel35_numUsers : simChannel35.numUsers = 35 := rfl

theorem simChannel35_radarSamples : simChannel35.radarSamples = 256 := rfl

theorem simChannel35_h_apply (k : Fin simChannel35.numUsers) (i : Fin simChannel35.nt) :
    simChannel35.h k i =
      if (k : ℕ) % 4 = (i : ℕ) then (if (k : ℕ) % 4 = 0 then 6 else 1) else 0 := rfl

theorem simChannel35_sigmaSq : simChannel35.sigmaSq = 1 := rfl

theorem simChannel35_sigmaRSq : simChannel35.sigmaRSq = 1 := rfl

theorem simChannel35_power : simChannel35.power = 1 := rfl

private theorem simChannel35_sum_nt (f : Fin simChannel35.nt → ℝ) :
    (∑ i : Fin simChannel35.nt, f i) =
      f ⟨0, by rw [simChannel35_nt]; decide⟩ +
        f ⟨1, by rw [simChannel35_nt]; decide⟩ +
        f ⟨2, by rw [simChannel35_nt]; decide⟩ +
        f ⟨3, by rw [simChannel35_nt]; decide⟩ := by
  have heq : simChannel35.nt = 4 := simChannel35_nt
  let g : Fin 4 → ℝ := fun i ↦ f ⟨i.1, heq.symm ▸ i.2⟩
  have hnb : ∑ i : Fin simChannel35.nt, f i = ∑ i : Fin 4, g i := by
    refine Finset.sum_nbij' (fun i ↦ ⟨i.1, heq ▸ i.2⟩) (fun i ↦ ⟨i.1, heq.symm ▸ i.2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ rfl)
  rw [hnb, Fin.sum_univ_four]
  rfl

/-- Well-posedness of the 35-user benchmark channel `simChannel35`. -/
theorem simChannel35_isWellPosed : simChannel35.IsWellPosed := by
  rw [MulticastISACChannel.isWellPosed_iff]
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  norm_num [simChannel35_sigmaSq, simChannel35_sigmaRSq, simChannel35_power]

/-- Minimum achievable radar CRB `crbMin = 1 / 4` on `simChannel35`. -/
theorem simChannel35_crbMin : simChannel35.crbMin = 1 / 4 := by
  rw [MulticastISACChannel.crbMin_def, simChannel35_nt, simChannel35_nr,
    simChannel35_radarSamples, simChannel35_sigmaRSq, simChannel35_power]
  norm_num

/-- Achievable multicast rate `log₂(1 + 1 / 4)` at the sensing-optimal covariance on
`simChannel35`. -/
theorem simChannel35_sensingRate :
    simChannel35.sensingRate simChannel35_isWellPosed.numUsers_pos =
      Real.logb 2 (1 + 1 / 4) := by
  let hK := simChannel35_isWellPosed.numUsers_pos
  rw [simChannel35.sensingRate_eq_logb hK simChannel35_isWellPosed.sigmaSq_pos
    simChannel35_isWellPosed.power_pos.le]
  let u1 : Fin simChannel35.numUsers := ⟨1, by rw [simChannel35_numUsers]; decide⟩
  have hnorm_ge (k : Fin simChannel35.numUsers) :
      1 ≤ ∑ i : Fin simChannel35.nt, Complex.normSq (simChannel35.h k i) := by
    let i₀ : Fin simChannel35.nt :=
      ⟨k.1 % 4, by rw [simChannel35_nt]; exact Nat.mod_lt _ (by decide)⟩
    have hterm : 1 ≤ Complex.normSq (simChannel35.h k i₀) := by
      simp only [simChannel35_h_apply, i₀, ↓reduceIte]
      split_ifs <;> norm_num
    exact le_trans hterm (Finset.single_le_sum (fun i _ ↦ Complex.normSq_nonneg _)
      (Finset.mem_univ i₀))
  have hnorm_one :
      ∑ i : Fin simChannel35.nt, Complex.normSq (simChannel35.h u1 i) = 1 := by
    let i₁ : Fin simChannel35.nt := ⟨1, by rw [simChannel35_nt]; decide⟩
    rw [Finset.sum_eq_single i₁]
    · simp [u1, i₁, simChannel35_h_apply]
    · intro i _ hi
      have hne : (1 : ℕ) ≠ (i : ℕ) := fun heq ↦ hi (Fin.ext heq.symm)
      simp [u1, simChannel35_h_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ i₁) hmem
  have hinf :
      (Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
        ∑ i : Fin simChannel35.nt, Complex.normSq (simChannel35.h k i)) = 1 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun k _ ↦ hnorm_ge k)
    rw [← hnorm_one]
    exact Finset.inf'_le (fun k ↦ ∑ i, Complex.normSq (simChannel35.h k i)) (Finset.mem_univ u1)
  rw [hinf, simChannel35_power, simChannel35_nt, simChannel35_sigmaSq]
  norm_num

private theorem simChannel35_channelQuad_user (Sx : Matrix (Fin simChannel35.nt)
    (Fin simChannel35.nt) ℂ) (k : Fin simChannel35.numUsers) :
    let i₀ : Fin simChannel35.nt :=
      ⟨k.1 % 4, by rw [simChannel35_nt]; exact Nat.mod_lt _ (by decide)⟩
    simChannel35.channelQuad Sx k =
      (if k.1 % 4 = 0 then (36 : ℝ) else 1) * (Sx i₀ i₀).re := by
  intro i₀
  have hi₀ : (k : ℕ) % 4 = (i₀ : ℕ) := rfl
  rw [MulticastISACChannel.channelQuad_def, dotProduct]
  have hmulVec (j : Fin simChannel35.nt) :
      (Sx *ᵥ simChannel35.h k) j =
        (if k.1 % 4 = 0 then (6 : ℂ) else 1) * Sx j i₀ := by
    rw [mulVec, dotProduct, Finset.sum_eq_single i₀]
    · simp only [simChannel35_h_apply, hi₀, ↓reduceIte]
      split_ifs <;> ring
    · intro r _ hr
      have hne : k.1 % 4 ≠ (r : ℕ) := fun heq ↦ hr (Fin.ext heq.symm)
      simp [simChannel35_h_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  rw [Finset.sum_eq_single i₀]
  · simp only [Pi.star_apply, simChannel35_h_apply, hi₀, ↓reduceIte, hmulVec i₀]
    by_cases hi0_z : (i₀ : ℕ) = 0
    · simp [hi0_z]
      ring
    · simp [hi0_z]
  · intro j _ hj
    have hne : k.1 % 4 ≠ (j : ℕ) := fun heq ↦ hj (Fin.ext heq.symm)
    simp [simChannel35_h_apply, hne]
  · intro hmem; exact absurd (Finset.mem_univ i₀) hmem

private theorem simChannel35_qMin_le {Sx : Matrix (Fin simChannel35.nt) (Fin simChannel35.nt) ℂ}
    (hFeas : Sx ∈ simChannel35.feasibleCovs) :
    (Finset.inf' Finset.univ ⟨⟨0, simChannel35_isWellPosed.numUsers_pos⟩, Finset.mem_univ _⟩
      fun k ↦ simChannel35.channelQuad Sx k) ≤ 36 / 109 := by
  let hK := simChannel35_isWellPosed.numUsers_pos
  let q := Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    fun k ↦ simChannel35.channelQuad Sx k
  have hk0 : q ≤ 36 * (Sx ⟨0, by rw [simChannel35_nt]; decide⟩
      ⟨0, by rw [simChannel35_nt]; decide⟩).re := by
    have h := Finset.inf'_le (fun k ↦ simChannel35.channelQuad Sx k)
      (Finset.mem_univ ⟨0, by rw [simChannel35_numUsers]; decide⟩)
    rwa [simChannel35_channelQuad_user] at h
  have hk1 : q ≤ (Sx ⟨1, by rw [simChannel35_nt]; decide⟩
      ⟨1, by rw [simChannel35_nt]; decide⟩).re := by
    have h := Finset.inf'_le (fun k ↦ simChannel35.channelQuad Sx k)
      (Finset.mem_univ ⟨1, by rw [simChannel35_numUsers]; decide⟩)
    rw [simChannel35_channelQuad_user] at h
    simpa using h
  have hk2 : q ≤ (Sx ⟨2, by rw [simChannel35_nt]; decide⟩
      ⟨2, by rw [simChannel35_nt]; decide⟩).re := by
    have h := Finset.inf'_le (fun k ↦ simChannel35.channelQuad Sx k)
      (Finset.mem_univ ⟨2, by rw [simChannel35_numUsers]; decide⟩)
    rw [simChannel35_channelQuad_user] at h
    simpa using h
  have hk3 : q ≤ (Sx ⟨3, by rw [simChannel35_nt]; decide⟩
      ⟨3, by rw [simChannel35_nt]; decide⟩).re := by
    have h := Finset.inf'_le (fun k ↦ simChannel35.channelQuad Sx k)
      (Finset.mem_univ ⟨3, by rw [simChannel35_numUsers]; decide⟩)
    rw [simChannel35_channelQuad_user] at h
    simpa using h
  have htr :
      simChannel35.powerTrace Sx =
        (Sx ⟨0, by rw [simChannel35_nt]; decide⟩ ⟨0, by rw [simChannel35_nt]; decide⟩).re +
          (Sx ⟨1, by rw [simChannel35_nt]; decide⟩ ⟨1, by rw [simChannel35_nt]; decide⟩).re +
          (Sx ⟨2, by rw [simChannel35_nt]; decide⟩ ⟨2, by rw [simChannel35_nt]; decide⟩).re +
          (Sx ⟨3, by rw [simChannel35_nt]; decide⟩ ⟨3, by rw [simChannel35_nt]; decide⟩).re := by
    rw [MulticastISACChannel.powerTrace_def, Matrix.trace, Complex.re_sum]
    simp only [Matrix.diag_apply]
    exact simChannel35_sum_nt fun i ↦ (Sx i i).re
  have hpow : simChannel35.powerTrace Sx ≤ 1 := by
    simpa only [simChannel35_power] using hFeas.2
  linarith

private noncomputable def simChannel35ComCov :
    Matrix (Fin simChannel35.nt) (Fin simChannel35.nt) ℂ :=
  diagonal fun i ↦ if (i : ℕ) = 0 then ((1 / 109 : ℝ) : ℂ) else ((36 / 109 : ℝ) : ℂ)

private theorem simChannel35ComCov_posDef : simChannel35ComCov.PosDef := by
  unfold simChannel35ComCov
  refine posDef_diagonal_iff.mpr fun i ↦ ?_
  split_ifs
  · exact RCLike.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 109)
  · exact RCLike.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 36 / 109)

private theorem simChannel35ComCov_feasible :
    simChannel35ComCov ∈ simChannel35.feasibleCovs := by
  refine ⟨simChannel35ComCov_posDef.posSemidef, ?_⟩
  rw [MulticastISACChannel.powerTrace_def, Matrix.trace, Complex.re_sum, simChannel35_power]
  simp only [Matrix.diag_apply]
  rw [simChannel35_sum_nt]
  simp only [simChannel35ComCov, diagonal_apply_eq]
  norm_num

private theorem simChannel35ComCov_rate :
    simChannel35.rate simChannel35_isWellPosed.numUsers_pos simChannel35ComCov =
      Real.logb 2 (1 + 36 / 109) := by
  let hK := simChannel35_isWellPosed.numUsers_pos
  rw [simChannel35.rate_eq_logb_one_add_inf' hK simChannel35ComCov_posDef.posSemidef
    simChannel35_isWellPosed.sigmaSq_pos]
  have hq (k : Fin simChannel35.numUsers) :
      simChannel35.channelQuad simChannel35ComCov k = 36 / 109 := by
    rw [simChannel35_channelQuad_user]
    unfold simChannel35ComCov
    rw [diagonal_apply_eq]
    by_cases h0 : (k : ℕ) % 4 = 0
    · simp [h0]; norm_num
    · simp [h0]
  rw [finset_inf'_eq_of_forall hK hq, simChannel35_sigmaSq, div_one]

/-- Maximum achievable multicast rate `log₂(1 + 36 / 109)` on `simChannel35`. -/
theorem simChannel35_maxRate :
    simChannel35.maxRate simChannel35_isWellPosed.numUsers_pos =
      Real.logb 2 (1 + 36 / 109) := by
  let hK := simChannel35_isWellPosed.numUsers_pos
  have h_le (Sx : Matrix (Fin simChannel35.nt) (Fin simChannel35.nt) ℂ)
      (hFeas : Sx ∈ simChannel35.feasibleCovs) :
      simChannel35.rate hK Sx ≤ Real.logb 2 (1 + 36 / 109) := by
    rw [simChannel35.rate_eq_logb_one_add_inf' hK hFeas.1 simChannel35_isWellPosed.sigmaSq_pos,
      simChannel35_sigmaSq, div_one]
    let q := Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      fun k ↦ simChannel35.channelQuad Sx k
    have hq_nn : 0 ≤ q :=
      Finset.le_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _ fun k _ ↦
        simChannel35.channelQuad_nonneg hFeas.1 k
    have hpos1 : 0 < 1 + q := by linarith
    have harg : 1 + q ≤ 1 + 36 / 109 := by linarith [simChannel35_qMin_le hFeas]
    exact (Real.logb_le_logb one_lt_two hpos1 (lt_of_lt_of_le hpos1 harg)).mpr harg
  rw [MulticastISACChannel.maxRate_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨simChannel35.rate hK simChannel35ComCov,
      ⟨simChannel35ComCov, simChannel35ComCov_feasible, rfl⟩⟩ ?_
    rintro _ ⟨Sx, hSx, rfl⟩
    exact h_le Sx hSx
  · rw [← simChannel35ComCov_rate]
    refine le_csSup ⟨Real.logb 2 (1 + 36 / 109), ?_⟩
      ⟨simChannel35ComCov, simChannel35ComCov_feasible, rfl⟩
    rintro _ ⟨Sx, hSx, rfl⟩
    exact h_le Sx hSx

theorem simChannel35_sensingRate_lt_maxRate :
    simChannel35.sensingRate simChannel35_isWellPosed.numUsers_pos <
      simChannel35.maxRate simChannel35_isWellPosed.numUsers_pos := by
  rw [simChannel35_sensingRate, simChannel35_maxRate]
  simp only [Real.logb]
  exact div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num))
    (Real.log_pos one_lt_two)

/-- Exact closed-form communication-optimal CRB `crbCom = 1417 / 768` on `simChannel35`. -/
theorem simChannel35_crbCom :
    simChannel35.crbCom simChannel35_isWellPosed.numUsers_pos = ↑(1417 / 768 : ℝ) := by
  let hK := simChannel35_isWellPosed.numUsers_pos
  have hCom_max : simChannel35.rate hK simChannel35ComCov = simChannel35.maxRate hK := by
    rw [simChannel35_maxRate, simChannel35ComCov_rate]
  have hinv_com :
      simChannel35ComCov⁻¹ =
        diagonal fun i : Fin simChannel35.nt ↦
          if (i : ℕ) = 0 then ((109 : ℝ) : ℂ) else ((109 / 36 : ℝ) : ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    unfold simChannel35ComCov
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, one_apply_eq]
      split_ifs <;> norm_num
    · simp [hij]
  have hcrb_com : simChannel35.crb simChannel35ComCov = ↑(1417 / 768 : ℝ) := by
    rw [simChannel35.crb_eq_coe_of_posDef simChannel35ComCov_posDef]
    congr 1
    rw [MulticastISACChannel.crbReal_def, hinv_com, Matrix.trace, Complex.re_sum,
      simChannel35_nr, simChannel35_radarSamples, simChannel35_sigmaRSq]
    simp only [Matrix.diag_apply]
    rw [simChannel35_sum_nt]
    simp only [diagonal_apply_eq]
    norm_num
  refine le_antisymm ?_ ?_
  · have hle := simChannel35.crbCom_le_of_isMaxRate hK simChannel35_isWellPosed.radarSamples_pos
      simChannel35_isWellPosed.sigmaRSq_pos.le simChannel35ComCov_feasible hCom_max
    rwa [hcrb_com] at hle
  · rw [MulticastISACChannel.crbCom_def]
    refine le_csInf ⟨simChannel35.crb simChannel35ComCov,
      ⟨simChannel35ComCov, ⟨simChannel35ComCov_feasible, hCom_max⟩, rfl⟩⟩ ?_
    rintro _ ⟨Sx, ⟨hFeas, hMax⟩, rfl⟩
    by_cases hPos : Sx.PosDef
    · rw [simChannel35.crb_eq_coe_of_posDef hPos, WithTop.coe_le_coe]
      rw [simChannel35_maxRate,
        simChannel35.rate_eq_logb_one_add_inf' hK hFeas.1 simChannel35_isWellPosed.sigmaSq_pos,
        simChannel35_sigmaSq, div_one] at hMax
      let q := Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩
        fun k ↦ simChannel35.channelQuad Sx k
      have hq_nn : 0 ≤ q :=
        Finset.le_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _ fun k _ ↦
          simChannel35.channelQuad_nonneg hFeas.1 k
      have hq_eq : q = 36 / 109 := by
        have hlog : Real.log (1 + q) = Real.log (1 + 36 / 109) := by
          simp only [Real.logb] at hMax
          exact mul_right_cancel₀ (inv_ne_zero (Real.log_pos one_lt_two).ne') hMax
        have hinj := Real.log_injOn_pos (by rw [Set.mem_Ioi]; linarith : 1 + q ∈ Set.Ioi 0)
          (by rw [Set.mem_Ioi]; norm_num : (1 + 36 / 109 : ℝ) ∈ Set.Ioi 0) hlog
        linarith
      have hge0 : 36 / 109 ≤ 36 * (Sx ⟨0, by rw [simChannel35_nt]; decide⟩
          ⟨0, by rw [simChannel35_nt]; decide⟩).re := by
        rw [← hq_eq]
        have h := Finset.inf'_le (fun k ↦ simChannel35.channelQuad Sx k)
          (Finset.mem_univ ⟨0, by rw [simChannel35_numUsers]; decide⟩)
        rwa [simChannel35_channelQuad_user] at h
      have hge1 : 36 / 109 ≤ (Sx ⟨1, by rw [simChannel35_nt]; decide⟩
          ⟨1, by rw [simChannel35_nt]; decide⟩).re := by
        rw [← hq_eq]
        have h := Finset.inf'_le (fun k ↦ simChannel35.channelQuad Sx k)
          (Finset.mem_univ ⟨1, by rw [simChannel35_numUsers]; decide⟩)
        rw [simChannel35_channelQuad_user] at h
        simpa using h
      have hge2 : 36 / 109 ≤ (Sx ⟨2, by rw [simChannel35_nt]; decide⟩
          ⟨2, by rw [simChannel35_nt]; decide⟩).re := by
        rw [← hq_eq]
        have h := Finset.inf'_le (fun k ↦ simChannel35.channelQuad Sx k)
          (Finset.mem_univ ⟨2, by rw [simChannel35_numUsers]; decide⟩)
        rw [simChannel35_channelQuad_user] at h
        simpa using h
      have hge3 : 36 / 109 ≤ (Sx ⟨3, by rw [simChannel35_nt]; decide⟩
          ⟨3, by rw [simChannel35_nt]; decide⟩).re := by
        rw [← hq_eq]
        have h := Finset.inf'_le (fun k ↦ simChannel35.channelQuad Sx k)
          (Finset.mem_univ ⟨3, by rw [simChannel35_numUsers]; decide⟩)
        rw [simChannel35_channelQuad_user] at h
        simpa using h
      have htr :
          simChannel35.powerTrace Sx =
            (Sx ⟨0, by rw [simChannel35_nt]; decide⟩ ⟨0, by rw [simChannel35_nt]; decide⟩).re +
              (Sx ⟨1, by rw [simChannel35_nt]; decide⟩ ⟨1, by rw [simChannel35_nt]; decide⟩).re +
              (Sx ⟨2, by rw [simChannel35_nt]; decide⟩ ⟨2, by rw [simChannel35_nt]; decide⟩).re +
              (Sx ⟨3, by rw [simChannel35_nt]; decide⟩
                ⟨3, by rw [simChannel35_nt]; decide⟩).re := by
        rw [MulticastISACChannel.powerTrace_def, Matrix.trace, Complex.re_sum]
        simp only [Matrix.diag_apply]
        exact simChannel35_sum_nt fun i ↦ (Sx i i).re
      have hpow : simChannel35.powerTrace Sx ≤ 1 := by
        simpa only [simChannel35_power] using hFeas.2
      have hd0 : (Sx ⟨0, by rw [simChannel35_nt]; decide⟩
          ⟨0, by rw [simChannel35_nt]; decide⟩).re = 1 / 109 := by linarith
      have hd1 : (Sx ⟨1, by rw [simChannel35_nt]; decide⟩
          ⟨1, by rw [simChannel35_nt]; decide⟩).re = 36 / 109 := by linarith
      have hd2 : (Sx ⟨2, by rw [simChannel35_nt]; decide⟩
          ⟨2, by rw [simChannel35_nt]; decide⟩).re = 36 / 109 := by linarith
      have hd3 : (Sx ⟨3, by rw [simChannel35_nt]; decide⟩
          ⟨3, by rw [simChannel35_nt]; decide⟩).re = 36 / 109 := by linarith
      have hinv_lb := hPos.sum_inv_diag_le_trace_inv
      simp only [RCLike.re_to_complex] at hinv_lb
      rw [simChannel35_sum_nt, hd0, hd1, hd2, hd3] at hinv_lb
      rw [MulticastISACChannel.crbReal_def, simChannel35_nr, simChannel35_radarSamples,
        simChannel35_sigmaRSq]
      linarith
    · by_cases hu : IsUnit Sx
      · exfalso
        apply hPos
        refine Matrix.PosDef.of_dotProduct_mulVec_pos hFeas.1.isHermitian fun x hx ↦ ?_
        rw [RCLike.pos_iff]
        refine ⟨?_, (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr
          (hFeas.1.isHermitian.star_dotProduct_mulVec_comm x x)⟩
        refine lt_of_le_of_ne (hFeas.1.re_dotProduct_nonneg x) fun heq ↦ hx ?_
        classical
        let R : Matrix (Fin simChannel35.nt) (Fin simChannel35.nt) ℂ := CFC.sqrt Sx
        have hR : R.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Sx)).isHermitian
        have hRR : R * R = Sx := CFC.sqrt_mul_sqrt_self Sx hFeas.1.nonneg
        have hRx_zero : R *ᵥ x = 0 := by
          have hdot : star (R *ᵥ x) ⬝ᵥ (R *ᵥ x) = star x ⬝ᵥ (Sx *ᵥ x) := by
            rw [star_mulVec, hR.eq, dotProduct_mulVec, vecMul_vecMul, hRR, dotProduct_mulVec]
          have hre : (star (R *ᵥ x) ⬝ᵥ (R *ᵥ x)).re = 0 := by
            change 0 = (star x ⬝ᵥ (Sx *ᵥ x)).re at heq
            rw [hdot, ← heq]
          simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def] at hre
          simp_rw [mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.ofReal_re] at hre
          rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg _] at hre
          ext i
          exact Complex.normSq_eq_zero.mp (hre i (Finset.mem_univ i))
        have hSx_zero : Sx *ᵥ x = 0 := by rw [← hRR, ← mulVec_mulVec, hRx_zero, mulVec_zero]
        obtain ⟨Sinv, hSinv⟩ := hu.exists_left_inv
        calc
          x = (1 : Matrix (Fin simChannel35.nt) (Fin simChannel35.nt) ℂ) *ᵥ x :=
              (one_mulVec x).symm
          _ = (Sinv * Sx) *ᵥ x := by rw [hSinv]
          _ = Sinv *ᵥ (Sx *ᵥ x) := (mulVec_mulVec x Sinv Sx).symm
          _ = 0 := by rw [hSx_zero, mulVec_zero]
      · rw [simChannel35.crb_eq_top_of_not_isUnit hu]
        exact le_top

/-- Strict interiority `crbMin < 1 / 2 < crbCom < ⊤` on `simChannel35`. -/
theorem simChannel35_crbCom_bounds :
    simChannel35.crbMin < (1 / 2 : ℝ) ∧
      ((1 / 2 : ℝ) : WithTop ℝ) < simChannel35.crbCom simChannel35_isWellPosed.numUsers_pos ∧
      simChannel35.crbCom simChannel35_isWellPosed.numUsers_pos < ⊤ ∧
      (simChannel35.crbMin : WithTop ℝ) <
        simChannel35.crbCom simChannel35_isWellPosed.numUsers_pos := by
  have hΓ : simChannel35.crbMin < (1 / 2 : ℝ) := by
    rw [simChannel35_crbMin]; norm_num
  have h_half_lt :
      ((1 / 2 : ℝ) : WithTop ℝ) < simChannel35.crbCom simChannel35_isWellPosed.numUsers_pos := by
    rw [simChannel35_crbCom, WithTop.coe_lt_coe]
    norm_num
  have hCom_lt_top : simChannel35.crbCom simChannel35_isWellPosed.numUsers_pos < ⊤ := by
    rw [simChannel35_crbCom]
    exact WithTop.coe_lt_top _
  have h_strict :=
    (simChannel35.crbMin_lt_crbCom_iff_sensingRate_lt_maxRate simChannel35_isWellPosed).mpr
      simChannel35_sensingRate_lt_maxRate
  exact ⟨hΓ, h_half_lt, hCom_lt_top, h_strict⟩

/-- Strict Pareto-boundary monotonicity and semi-closed-form primal-dual attainment on the
finite-`crbCom` 35-user benchmark channel `simChannel35` at `Γbar = 1 / 2`. -/
theorem simChannel35_exists_p11Optimal :
    let hK := simChannel35_isWellPosed.numUsers_pos
    simChannel35.p1OptRate hK (1 / 2) < simChannel35.p1OptRate hK 1 ∧
      (1 / 2, simChannel35.p1OptRate hK (1 / 2)) ∈ simChannel35.crRegion hK ∧
      ∃ (SxStar : Matrix (Fin simChannel35.nt) (Fin simChannel35.nt) ℂ)
        (tStar lam1Star lam2Star : ℝ) (muStar : Fin simChannel35.numUsers → ℝ),
        simChannel35.IsP11Feasible (1 / 2) SxStar tStar ∧
        simChannel35.IsDualFeasible lam1Star lam2Star muStar ∧
        0 < lam1Star ∧ 0 < lam2Star ∧
        SxStar.PosDef ∧
        simChannel35.crbReal SxStar = 1 / 2 ∧
        simChannel35.powerTrace SxStar = 1 := by
  have hb := simChannel35_crbCom_bounds
  have hmono : simChannel35.p1OptRate simChannel35_isWellPosed.numUsers_pos (1 / 2) <
      simChannel35.p1OptRate simChannel35_isWellPosed.numUsers_pos 1 :=
    simChannel35.p1OptRate_strictMonoOn_crb simChannel35_isWellPosed hb.1.le (by norm_num) hb.2.1
  have hmem :=
    simChannel35.p1BoundaryPoint_mem_crRegion simChannel35_isWellPosed hb.1.le
  obtain ⟨SxStar, tStar, lam1Star, lam2Star, muStar, hP11, _, hD11, _, hlam1, hlam2, hA, _, hSx_evd,
      _, _, hcrb, hpow⟩ :=
    simChannel35.exists_p11Optimal_semiClosedForm simChannel35_isWellPosed hb.1 hb.2.1
  have hSx_pd : SxStar.PosDef := by
    have hSx_eq :
        SxStar =
          Real.sqrt lam1Star • (simChannel35.dualMatrix_isHermitian lam2Star muStar).invSqrt := by
      rw [hSx_evd, Matrix.IsHermitian.invSqrt_def]
      convert rfl
    rw [hSx_eq]
    exact hA.invSqrt_posDef.smul (Real.sqrt_pos.mpr hlam1)
  exact ⟨hmono, hmem, SxStar, tStar, lam1Star, lam2Star, muStar, hP11, hD11, hlam1, hlam2, hSx_pd,
    hcrb, by rw [hpow, simChannel35_power]⟩

end Papers.arxiv_2205_15615
