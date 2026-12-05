/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Gao, Nengkun Yu, "Sample optimal
   tomography of quantum Markov chains", arXiv:2209.02240, https://arxiv.org/abs/2209.02240,
   DOI: https://doi.org/10.1109/TIT.2025.3584694. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_02240.Defs
public import Papers.arxiv_2209_02240.MultipartiteQMC

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2209_02240.BuresDicke
import Papers.arxiv_2209_02240.MainTomography
import Papers.arxiv_2209_02240.PetzContinuity
import Papers.arxiv_2209_02240.Prelims
import Papers.arxiv_2209_02240.ProtocolLift

/-!
# Robustness Remarks and Multipartite QMC Tomography (Remarks 4.1–4.2 & Theorem 4)

This module proves **Remark 4.1** (`main.tex` L1031), **Remark 4.2** (`main.tex` L1114), and
**Theorem 4** (`main-4`, `main.tex` L378 & L1043–1112) unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2209_02240.remark_4_1_qmc_tomography_robust_infidelity` &
  `Papers.arxiv_2209_02240.remark_4_1_qmc_tomography_robust_trace_petz`: robustness of tripartite
  QMC tomography to approximate quantum Markov chains.
* `Papers.arxiv_2209_02240.remark_4_2_multipartite_qmc_tomography_nonuniform`: non-uniform `δ_i`
  multipartite QMC tomography.
* `Papers.arxiv_2209_02240.theorem_4_multipartite_qmc_tomography`:
  `Õ(m² max_i(d_i² d_{i+1}²) / δ)` multipartite QMC tomography via even/odd parallel HHJ.
-/

namespace Papers.arxiv_2209_02240

open Matrix ComplexOrder Cslib.Quantum
open scoped MatrixOrder BigOperators Kronecker ComplexConjugate

public section

/-! ### Remark 4.1: Robustness of Tripartite QMC Tomography -/

section Remark41

private theorem robust_infidelity_chain {ι : Type*} [Fintype ι] [DecidableEq ι]
    {δ : ℝ} (hδ : 0 < δ) {X Y Z : Matrix ι ι ℂ}
    (hX : IsDensityMatrix X) (hY : IsDensityMatrix Y) (hZ : IsDensityMatrix Z)
    (hXY : 1 - δ / 1000 ≤ rootFidelity X Y) (hYZ : 1 - (1 / 100 : ℝ) * δ ≤ rootFidelity Y Z) :
    1 - (4 / 100 : ℝ) * δ ≤ rootFidelity Z X := by
  have h1 : hilbertSchmidtNorm (CFC.sqrt X - CFC.sqrt Y) ≤ 2 * Real.sqrt (δ / 1000) :=
    (lemma_3_2_fidelity_sqrt_equiv hX hY).2.trans (by gcongr; linarith)
  have h2 : hilbertSchmidtNorm (CFC.sqrt Y - CFC.sqrt Z) ≤
      2 * Real.sqrt ((1 / 100 : ℝ) * δ) :=
    (lemma_3_2_fidelity_sqrt_equiv hY hZ).2.trans (by gcongr; linarith)
  have htri : hilbertSchmidtNorm (CFC.sqrt X - CFC.sqrt Z) ≤
      2 * Real.sqrt (δ / 1000) + 2 * Real.sqrt ((1 / 100 : ℝ) * δ) := by
    have hsp : CFC.sqrt X - CFC.sqrt Z =
        (CFC.sqrt X - CFC.sqrt Y) + (CFC.sqrt Y - CFC.sqrt Z) := by abel
    rw [hsp]; exact (hilbertSchmidtNorm_add_le _ _).trans (add_le_add h1 h2)
  have hr1 : Real.sqrt (δ / 1000) ≤ (4 / 100 : ℝ) * Real.sqrt δ := by
    rw [Real.sqrt_div hδ.le]
    have h1000 : (25 : ℝ) ≤ Real.sqrt 1000 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith [Real.sqrt_nonneg δ]
  have hr2 : Real.sqrt ((1 / 100 : ℝ) * δ) = (1 / 10 : ℝ) * Real.sqrt δ := by
    rw [Real.sqrt_mul (by norm_num),
      show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hhs : hilbertSchmidtNorm (CFC.sqrt X - CFC.sqrt Z) ≤
      (28 / 100 : ℝ) * Real.sqrt δ := by linarith
  have hsq := pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) hhs 2
  rw [mul_pow, Real.sq_sqrt hδ.le] at hsq
  have hlo := (lemma_3_2_fidelity_sqrt_equiv hX hZ).1
  have hlo2 : 2 * (1 - rootFidelity X Z) ≤ hilbertSchmidtNorm (CFC.sqrt X - CFC.sqrt Z) ^ 2 := by
    have hsq' := pow_le_pow_left₀ (by positivity) hlo 2
    have hle1 : rootFidelity X Z ≤ 1 := rootFidelity_le_one hX hZ
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith)] at hsq'
    exact hsq'
  rw [rootFidelity_comm]
  linarith

private theorem robust_infidelity_combine {A B C_sys : Type} [Fintype A] [Fintype B]
    [Fintype C_sys] [DecidableEq A] [DecidableEq B] [DecidableEq C_sys]
    [Nonempty A] [Nonempty B] [Nonempty C_sys]
    {δ : ℝ} (hδ : 0 < δ) {ρ τ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ}
    (hρ : IsDensityMatrix ρ) (hτ : IsQuantumMarkovChain τ)
    (hρτ : 1 - (1 / 100 : ℝ) * δ ≤ rootFidelity ρ τ)
    {σAB : Matrix (A × B) (A × B) ℂ} {σBC : Matrix (B × C_sys) (B × C_sys) ℂ}
    (hσAB : IsDensityMatrix σAB) (hσBC : IsDensityMatrix σBC)
    (hF1 : 1 - δ / 1000 ≤ rootFidelity σAB (partialTraceC ρ))
    (hF2 : 1 - δ / 1000 ≤ rootFidelity σBC (partialTraceA ρ)) :
    1 - δ ≤ rootFidelity (tripartitePetzEst σAB σBC) ρ := by
  have hρτ_AB : 1 - (1 / 100 : ℝ) * δ ≤ rootFidelity (partialTraceC ρ) (partialTraceC τ) := by
    let eC := (Equiv.prodAssoc A B C_sys).symm
    have h1 := rootFidelity_reindex eC hρ.posSemidef hτ.isDensity.posSemidef
    rw [← h1] at hρτ
    exact hρτ.trans (rootFidelity_le_partialTraceRight
      (hρ.posSemidef.submatrix eC.symm) (hτ.isDensity.posSemidef.submatrix eC.symm))
  have hρτ_BC : 1 - (1 / 100 : ℝ) * δ ≤ rootFidelity (partialTraceA ρ) (partialTraceA τ) :=
    hρτ.trans (rootFidelity_le_partialTraceLeft hρ.posSemidef hτ.isDensity.posSemidef)
  have hF1_τ := robust_infidelity_chain hδ hσAB (isDensityMatrix_partialTraceC hρ)
    (isDensityMatrix_partialTraceC hτ.isDensity) hF1 hρτ_AB
  have hF2_τ := robust_infidelity_chain hδ hσBC (isDensityMatrix_partialTraceA hρ)
    (isDensityMatrix_partialTraceA hτ.isDensity) hF2 hρτ_BC
  have hF3_τ : 1 - (4 / 100 : ℝ) * δ ≤ rootFidelity (marginalB τ) (partialTraceRight σBC) := by
    rw [marginalB_eq]
    exact hF2_τ.trans (rootFidelity_le_partialTraceRight
      (isDensityMatrix_partialTraceA hτ.isDensity).posSemidef hσBC.posSemidef)
  have hpetz := theorem_3_6_petz_fidelity
    (isDensityMatrix_partialTraceC hτ.isDensity) hσAB
    (isDensityMatrix_partialTraceA hτ.isDensity) hσBC
    (marginalB_eq_partialTraceLeft_partialTraceC τ) rfl hF1_τ hF2_τ hF3_τ
  rw [← petzRecoveryState_eq τ, ← hτ.eq_petzRecovery] at hpetz
  have hnorm := rootFidelity_le_normalizeSubState hτ.isDensity.posSemidef
    (posSemidef_petzTripartiteState hσAB.posSemidef)
    (trace_petzTripartiteState_le_one hσAB hσBC)
  have hτ_est : 1 - (72 / 100 : ℝ) * δ ≤ rootFidelity τ (tripartitePetzEst σAB σBC) := by
    have hsq : (Real.sqrt ((4 / 100 : ℝ) * δ) + Real.sqrt ((4 / 100 : ℝ) * δ) +
        Real.sqrt ((4 / 100 : ℝ) * δ)) ^ 2 = (36 / 100 : ℝ) * δ := by
      have h1 : (Real.sqrt ((4 / 100 : ℝ) * δ) + Real.sqrt ((4 / 100 : ℝ) * δ) +
          Real.sqrt ((4 / 100 : ℝ) * δ)) ^ 2 = 9 * Real.sqrt ((4 / 100 : ℝ) * δ) ^ 2 := by ring
      rw [h1, Real.sq_sqrt (by positivity)]; ring
    rw [hsq] at hpetz
    rw [tripartitePetzEst_eq]; linarith
  let eAll := Fintype.equivFin (A × B × C_sys)
  have htri_bures := sqrt_one_sub_rootFidelity_triangle
    (isDensityMatrix_reindex eAll hρ)
    (isDensityMatrix_reindex eAll hτ.isDensity)
    (isDensityMatrix_reindex eAll (isDensityMatrix_tripartitePetzEst hσAB hσBC))
  rw [rootFidelity_reindex eAll hρ.posSemidef
      (isDensityMatrix_tripartitePetzEst hσAB hσBC).posSemidef,
    rootFidelity_reindex eAll hρ.posSemidef hτ.isDensity.posSemidef,
    rootFidelity_reindex eAll hτ.isDensity.posSemidef
      (isDensityMatrix_tripartitePetzEst hσAB hσBC).posSemidef] at htri_bures
  have hs1 : Real.sqrt (1 - rootFidelity ρ τ) ≤ (1 / 10 : ℝ) * Real.sqrt δ := by
    calc Real.sqrt (1 - rootFidelity ρ τ)
        ≤ Real.sqrt ((1 / 100 : ℝ) * δ) := Real.sqrt_le_sqrt (by linarith)
      _ = (1 / 10 : ℝ) * Real.sqrt δ := by
          rw [Real.sqrt_mul (by norm_num),
            show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs2 : Real.sqrt (1 - rootFidelity τ (tripartitePetzEst σAB σBC)) ≤
      (85 / 100 : ℝ) * Real.sqrt δ := by
    calc Real.sqrt (1 - rootFidelity τ (tripartitePetzEst σAB σBC))
        ≤ Real.sqrt ((7225 / 10000 : ℝ) * δ) := Real.sqrt_le_sqrt (by linarith)
      _ = (85 / 100 : ℝ) * Real.sqrt δ := by
          rw [Real.sqrt_mul (by norm_num),
            show (7225 / 10000 : ℝ) = (85 / 100) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsum_s : Real.sqrt (1 - rootFidelity ρ (tripartitePetzEst σAB σBC)) ≤
      (95 / 100 : ℝ) * Real.sqrt δ := by linarith
  have hle1 := rootFidelity_le_one hρ (isDensityMatrix_tripartitePetzEst hσAB hσBC)
  have hsq_s := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum_s 2
  rw [Real.sq_sqrt (by linarith only [hle1]), mul_pow, Real.sq_sqrt hδ.le] at hsq_s
  rw [rootFidelity_comm]
  linarith

private theorem robust_trace_combine {A B C_sys : Type} [Fintype A] [Fintype B]
    [Fintype C_sys] [DecidableEq A] [DecidableEq B] [DecidableEq C_sys]
    [Nonempty A] [Nonempty B] [Nonempty C_sys]
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ}
    (hρ : IsDensityMatrix ρ) (hclose : traceDistance ρ (petzRecoveryState ρ) ≤ (1 / 100 : ℝ) * ε)
    {σAB : Matrix (A × B) (A × B) ℂ} {σBC : Matrix (B × C_sys) (B × C_sys) ℂ}
    (hσAB : IsDensityMatrix σAB) (hσBC : IsDensityMatrix σBC)
    (hF1 : 1 - ε ^ 2 / 100 ≤ rootFidelity σAB (partialTraceC ρ))
    (hF2 : 1 - ε ^ 2 / 100 ≤ rootFidelity σBC (partialTraceA ρ)) :
    traceDistance (tripartitePetzEst σAB σBC) ρ ≤ ε := by
  set δ' : ℝ := ε ^ 2 / 100
  have hδ' : 0 < δ' := by positivity
  have hF1' : 1 - δ' ≤ rootFidelity (partialTraceC ρ) σAB := by rwa [rootFidelity_comm]
  have hF2' : 1 - δ' ≤ rootFidelity (partialTraceA ρ) σBC := by rwa [rootFidelity_comm]
  have hF3' : 1 - δ' ≤ rootFidelity (marginalB ρ) (partialTraceRight σBC) := by
    rw [marginalB_eq]
    exact hF2'.trans (rootFidelity_le_partialTraceRight
      (isDensityMatrix_partialTraceA hρ).posSemidef hσBC.posSemidef)
  have hpetz := theorem_3_6_petz_fidelity
    (isDensityMatrix_partialTraceC hρ) hσAB
    (isDensityMatrix_partialTraceA hρ) hσBC
    (marginalB_eq_partialTraceLeft_partialTraceC ρ) rfl hF1' hF2' hF3'
  rw [← petzRecoveryState_eq ρ] at hpetz
  have hpr_d : IsDensityMatrix (petzRecoveryState ρ) := isDensityMatrix_petzRecoveryState hρ
  have hnorm := rootFidelity_le_normalizeSubState hpr_d.posSemidef
    (posSemidef_petzTripartiteState hσAB.posSemidef)
    (trace_petzTripartiteState_le_one hσAB hσBC)
  have hfid : 1 - 18 * δ' ≤
      rootFidelity (petzRecoveryState ρ) (tripartitePetzEst σAB σBC) := by
    have hsq : (Real.sqrt δ' + Real.sqrt δ' + Real.sqrt δ') ^ 2 = 9 * δ' := by
      have h1 : (Real.sqrt δ' + Real.sqrt δ' + Real.sqrt δ') ^ 2 =
          9 * Real.sqrt δ' ^ 2 := by ring
      rw [h1, Real.sq_sqrt hδ'.le]
    rw [hsq] at hpetz
    rw [tripartitePetzEst_eq]; linarith
  have htd_pr : traceDistance (petzRecoveryState ρ) (tripartitePetzEst σAB σBC) ≤
      (99 / 100 : ℝ) * ε := by
    have hfg := lemma_2_1_b_repaired hpr_d (isDensityMatrix_tripartitePetzEst hσAB hσBC)
    have htd_eq : traceDistance (petzRecoveryState ρ) (tripartitePetzEst σAB σBC) =
        (petzRecoveryState ρ - tripartitePetzEst σAB σBC).traceNorm / 2 := by
      simp [traceDistance, div_eq_inv_mul]
    have h1 : (1 - 18 * δ') ^ 2 ≤
        rootFidelity (petzRecoveryState ρ) (tripartitePetzEst σAB σBC) ^ 2 :=
      pow_le_pow_left₀ (by dsimp only [δ']; nlinarith) hfid 2
    have hsq : traceDistance (petzRecoveryState ρ) (tripartitePetzEst σAB σBC) ^ 2 ≤
        ((99 / 100 : ℝ) * ε) ^ 2 := by
      rw [htd_eq]; dsimp only [δ'] at h1; nlinarith [sq_nonneg δ']
    nlinarith [traceDistance_nonneg (petzRecoveryState ρ) (tripartitePetzEst σAB σBC)]
  rw [traceDistance_comm]
  exact (traceDistance_triangle ρ (petzRecoveryState ρ) (tripartitePetzEst σAB σBC)).trans
    (by linarith)

/-- **Remark 4.1 (Infidelity robustness)** (`main.tex` L1031): Theorem 1's tomography protocol
remains accurate for any state `ρ` that is `0.01 δ`-close in infidelity to some quantum Markov
chain `τ` (`1 - 0.01 δ ≤ F(ρ, τ)`), using `O((d_A² + d_C²) d_B² log(d_A d_B d_C / δ) / δ)`
copies. -/
theorem remark_4_1_qmc_tomography_robust_infidelity :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A B C_sys : Type) [Fintype A] [Fintype B] [Fintype C_sys]
        [DecidableEq A] [DecidableEq B] [DecidableEq C_sys]
        [Nonempty A] [Nonempty B] [Nonempty C_sys]
        {δ : ℝ}, 0 < δ → ∀ {n : ℕ},
        let dA : ℝ := Fintype.card A
        let dB : ℝ := Fintype.card B
        let dC : ℝ := Fintype.card C_sys
        C * ((dA ^ 2 + dC ^ 2) * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ) ≤ (n : ℝ) →
        ∃ P : TomographyProtocol (A × B × C_sys) n,
          ∀ {ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ}, IsDensityMatrix ρ →
            (∃ τ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ,
              IsQuantumMarkovChain τ ∧ 1 - (1 / 100 : ℝ) * δ ≤ rootFidelity ρ τ) →
            (2 : ℝ) / 3 ≤ P.successProb ρ (fun σ => 1 - δ ≤ rootFidelity σ ρ) := by
  refine ⟨2000000, by norm_num, ?_⟩
  intro A B C_sys _ _ _ _ _ _ _ _ _ δ hδ n dA dB dC hn
  by_cases hdeg : Fintype.card (A × B × C_sys) = 1 ∨ 1 ≤ δ
  · refine ⟨constantMaxMixedProtocol (A × B × C_sys) n, fun {ρ} hρ _ => ?_⟩
    have hgood : 1 - δ ≤ rootFidelity (maximallyMixed (A × B × C_sys)) ρ := by
      rcases hdeg with h1 | hδ1
      · have hsub : Subsingleton (A × B × C_sys) := Fintype.card_le_one_iff_subsingleton.mp h1.le
        have heq : maximallyMixed (A × B × C_sys) = ρ := by
          ext x y
          have hx : x = y := Subsingleton.elim x y
          subst hx
          have ht1 := (isDensityMatrix_maximallyMixed (A × B × C_sys)).trace_eq_one
          have ht2 := hρ.trace_eq_one
          simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_subsingleton _ x] at ht1 ht2
          exact ht1.trans ht2.symm
        rw [heq, rootFidelity_self hρ]; linarith
      · exact (by linarith : 1 - δ ≤ 0).trans (rootFidelity_nonneg _ _)
    rw [successProb_constantMaxMixedProtocol hρ hgood]; norm_num
  · push Not at hdeg
    rcases hdeg with ⟨hcard1, hδ1⟩
    have hcard_ge2 : 2 ≤ Fintype.card (A × B × C_sys) := by
      have hpos : 1 ≤ Fintype.card (A × B × C_sys) := Fintype.card_pos; omega
    have hdA1 : (1 : ℝ) ≤ dA := Nat.one_le_cast.mpr Fintype.card_pos
    have hdB1 : (1 : ℝ) ≤ dB := Nat.one_le_cast.mpr Fintype.card_pos
    have hdC1 : (1 : ℝ) ≤ dC := Nat.one_le_cast.mpr Fintype.card_pos
    have hprod_ge2 : (2 : ℝ) ≤ dA * dB * dC := by
      have hc : (2 : ℝ) ≤ (Fintype.card (A × B × C_sys) : ℝ) := by exact_mod_cast hcard_ge2
      simpa [dA, dB, dC, Fintype.card_prod, mul_assoc] using hc
    set δ' : ℝ := δ / 1000
    have hδ' : 0 < δ' := by positivity
    set dAB : ℕ := Fintype.card (A × B)
    set dBC : ℕ := Fintype.card (B × C_sys)
    have hdAB_pos : 1 ≤ dAB := Fintype.card_pos
    have hdBC_pos : 1 ≤ dBC := Fintype.card_pos
    have hdAB_r : (dAB : ℝ) = dA * dB := by simp [dAB, dA, dB]
    have hdBC_r : (dBC : ℝ) = dB * dC := by simp [dBC, dB, dC]
    set n₁ : ℕ := Nat.ceil (100 * (dAB : ℝ) ^ 2 * Real.log ((dAB : ℝ) / δ') / δ')
    set n₂ : ℕ := Nat.ceil (100 * (dBC : ℝ) ^ 2 * Real.log ((dBC : ℝ) / δ') / δ')
    have hx_ge2 : (2 : ℝ) ≤ dA * dB * dC / δ := by rw [le_div_iff₀ hδ]; nlinarith
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (dA * dB * dC / δ) := by
      have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have hlt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h := Real.log_le_log (Real.exp_pos _) (hexp.trans hx_ge2)
      rwa [Real.log_exp] at h
    have hlog1000 : Real.log (1000 * (dA * dB * dC / δ)) ≤ 11 * Real.log (dA * dB * dC / δ) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      have h1000 : Real.log 1000 ≤ 10 * Real.log (dA * dB * dC / δ) := by
        have h1 : (1000 : ℝ) ≤ (dA * dB * dC / δ) ^ 10 := by
          have h210 : (1000 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
          exact h210.trans (pow_le_pow_left₀ (by norm_num) hx_ge2 10)
        have h2 := Real.log_le_log (by norm_num) h1
        rwa [Real.log_pow] at h2
      linarith
    have hlog_AB : Real.log ((dAB : ℝ) / δ') ≤ 11 * Real.log (dA * dB * dC / δ) := by
      have hle : (dAB : ℝ) / δ' ≤ 1000 * (dA * dB * dC / δ) := by
        rw [hdAB_r]; dsimp only [δ']
        have h1 : dA * dB ≤ dA * dB * dC := by nlinarith
        rw [div_div_eq_mul_div, mul_comm (dA * dB), ← mul_div_assoc]; gcongr
      exact (Real.log_le_log (by positivity) hle).trans hlog1000
    have hlog_BC : Real.log ((dBC : ℝ) / δ') ≤ 11 * Real.log (dA * dB * dC / δ) := by
      have hle : (dBC : ℝ) / δ' ≤ 1000 * (dA * dB * dC / δ) := by
        rw [hdBC_r]; dsimp only [δ']
        have h1 : dB * dC ≤ dA * dB * dC := by nlinarith
        rw [div_div_eq_mul_div, mul_comm (dB * dC), ← mul_div_assoc]; gcongr
      exact (Real.log_le_log (by positivity) hle).trans hlog1000
    have hsum_le : n₁ + n₂ ≤ n := by
      have h1 : (n₁ : ℝ) < 100 * (dAB : ℝ) ^ 2 * Real.log ((dAB : ℝ) / δ') / δ' + 1 :=
        Nat.ceil_lt_add_one (by
          have : 0 ≤ Real.log ((dAB : ℝ) / δ') := Real.log_nonneg (by
            rw [one_le_div hδ', hdAB_r]; dsimp only [δ']; nlinarith)
          positivity)
      have h2 : (n₂ : ℝ) < 100 * (dBC : ℝ) ^ 2 * Real.log ((dBC : ℝ) / δ') / δ' + 1 :=
        Nat.ceil_lt_add_one (by
          have : 0 ≤ Real.log ((dBC : ℝ) / δ') := Real.log_nonneg (by
            rw [one_le_div hδ', hdBC_r]; dsimp only [δ']; nlinarith)
          positivity)
      have hb1 : 100 * (dAB : ℝ) ^ 2 * Real.log ((dAB : ℝ) / δ') / δ' ≤
          1100000 * dA ^ 2 * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ := by
        rw [hdAB_r]; dsimp only [δ']
        have hnum := mul_le_mul_of_nonneg_left (by simpa [hdAB_r, δ'] using hlog_AB)
          (show 0 ≤ 100 * (dA * dB) ^ 2 by positivity)
        have hdiv := div_le_div_of_nonneg_right hnum (show 0 ≤ δ / 1000 by positivity)
        calc 100 * (dA * dB) ^ 2 * Real.log (dA * dB / (δ / 1000)) / (δ / 1000)
            ≤ 100 * (dA * dB) ^ 2 * (11 * Real.log (dA * dB * dC / δ)) / (δ / 1000) := hdiv
          _ = 1100000 * dA ^ 2 * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ := by
              field_simp [hδ.ne']; ring
      have hb2 : 100 * (dBC : ℝ) ^ 2 * Real.log ((dBC : ℝ) / δ') / δ' ≤
          1100000 * dC ^ 2 * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ := by
        rw [hdBC_r]; dsimp only [δ']
        have hnum := mul_le_mul_of_nonneg_left (by simpa [hdBC_r, δ'] using hlog_BC)
          (show 0 ≤ 100 * (dB * dC) ^ 2 by positivity)
        have hdiv := div_le_div_of_nonneg_right hnum (show 0 ≤ δ / 1000 by positivity)
        calc 100 * (dB * dC) ^ 2 * Real.log (dB * dC / (δ / 1000)) / (δ / 1000)
            ≤ 100 * (dB * dC) ^ 2 * (11 * Real.log (dA * dB * dC / δ)) / (δ / 1000) := hdiv
          _ = 1100000 * dC ^ 2 * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ := by
              field_simp [hδ.ne']; ring
      have hterm_ge1 : (1 : ℝ) ≤
          (dA ^ 2 + dC ^ 2) * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ := by
        rw [one_le_div hδ]
        have hA2 : (1 : ℝ) ≤ dA ^ 2 := by nlinarith only [hdA1]
        have hB2 : (1 : ℝ) ≤ dB ^ 2 := by nlinarith only [hdB1]
        have hC2 : (1 : ℝ) ≤ dC ^ 2 := by nlinarith only [hdC1]
        have h2 : (2 : ℝ) ≤ (dA ^ 2 + dC ^ 2) * dB ^ 2 := by nlinarith only [hA2, hB2, hC2]
        calc δ ≤ 1 := hδ1.le
          _ = 2 * (1 / 2) := by norm_num
          _ ≤ ((dA ^ 2 + dC ^ 2) * dB ^ 2) * Real.log (dA * dB * dC / δ) :=
              mul_le_mul h2 hlog_ge (by norm_num) (by positivity)
      have hlt : ((n₁ + n₂ : ℕ) : ℝ) < (n : ℝ) := by
        push_cast
        have hcomb : 1100000 * dA ^ 2 * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ +
            1100000 * dC ^ 2 * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ =
            1100000 * ((dA ^ 2 + dC ^ 2) * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ) := by ring
        linarith
      exact le_of_lt (Nat.cast_lt.mp hlt)
    obtain ⟨P₁, hP₁⟩ := hhj_prob_five_sixths hdAB_pos hδ' (Nat.le_ceil _)
    obtain ⟨P₂, hP₂⟩ := hhj_prob_five_sixths hdBC_pos hδ' (Nat.le_ceil _)
    refine ⟨twoMarginalPetzProtocol hsum_le P₁ P₂, fun {ρ} hρ ⟨τ, hτ, hρτ⟩ => ?_⟩
    have hsucc := successProb_twoMarginalPetzProtocol_ge hsum_le P₁ P₂ hρ
      (fun σAB => 1 - δ' ≤ rootFidelity σAB (partialTraceC ρ))
      (fun σBC => 1 - δ' ≤ rootFidelity σBC (partialTraceA ρ))
      (fun σ => 1 - δ ≤ rootFidelity σ ρ)
      (fun hσAB hσBC hF1 hF2 => robust_infidelity_combine hδ hρ hτ hρτ hσAB hσBC hF1 hF2)
    let eAB : A × B ≃ Fin dAB := Fintype.equivFin (A × B)
    let eBC : B × C_sys ≃ Fin dBC := Fintype.equivFin (B × C_sys)
    have hρAB : IsDensityMatrix (Matrix.reindex eAB eAB (partialTraceC ρ)) :=
      isDensityMatrix_reindex eAB (isDensityMatrix_partialTraceC hρ)
    have hρBC : IsDensityMatrix (Matrix.reindex eBC eBC (partialTraceA ρ)) :=
      isDensityMatrix_reindex eBC (isDensityMatrix_partialTraceA hρ)
    have hp1 : (5 : ℝ) / 6 ≤ P₁.successProb (Matrix.reindex eAB eAB (partialTraceC ρ))
        (fun σ => 1 - δ' ≤
          rootFidelity (Matrix.reindex eAB.symm eAB.symm σ) (partialTraceC ρ)) := by
      have heq : ∀ σ : Matrix (Fin dAB) (Fin dAB) ℂ, IsDensityMatrix σ →
          rootFidelity (Matrix.reindex eAB.symm eAB.symm σ) (partialTraceC ρ) =
            rootFidelity σ (Matrix.reindex eAB eAB (partialTraceC ρ)) := fun σ hσ => by
        rw [← rootFidelity_reindex eAB.symm hσ.posSemidef hρAB.posSemidef]
        congr 1; ext x y; simp
      have hcongr : P₁.successProb (Matrix.reindex eAB eAB (partialTraceC ρ))
            (fun σ => 1 - δ' ≤
              rootFidelity (Matrix.reindex eAB.symm eAB.symm σ) (partialTraceC ρ)) =
          P₁.successProb (Matrix.reindex eAB eAB (partialTraceC ρ))
            (fun σ => 1 - δ' ≤ rootFidelity σ (Matrix.reindex eAB eAB (partialTraceC ρ))) := by
        classical
        let _ := P₁.fintypeOutcome
        rw [TomographyProtocol.successProb_eq, TomographyProtocol.successProb_eq]
        refine Finset.sum_congr rfl fun a _ => by
          simp only [heq (P₁.estimate a) (P₁.estimate_isDensity a)]
      rw [hcongr]; exact hP₁ hρAB
    have hp2 : (5 : ℝ) / 6 ≤ P₂.successProb (Matrix.reindex eBC eBC (partialTraceA ρ))
        (fun σ => 1 - δ' ≤
          rootFidelity (Matrix.reindex eBC.symm eBC.symm σ) (partialTraceA ρ)) := by
      have heq : ∀ σ : Matrix (Fin dBC) (Fin dBC) ℂ, IsDensityMatrix σ →
          rootFidelity (Matrix.reindex eBC.symm eBC.symm σ) (partialTraceA ρ) =
            rootFidelity σ (Matrix.reindex eBC eBC (partialTraceA ρ)) := fun σ hσ => by
        rw [← rootFidelity_reindex eBC.symm hσ.posSemidef hρBC.posSemidef]
        congr 1; ext x y; simp
      have hcongr : P₂.successProb (Matrix.reindex eBC eBC (partialTraceA ρ))
            (fun σ => 1 - δ' ≤
              rootFidelity (Matrix.reindex eBC.symm eBC.symm σ) (partialTraceA ρ)) =
          P₂.successProb (Matrix.reindex eBC eBC (partialTraceA ρ))
            (fun σ => 1 - δ' ≤ rootFidelity σ (Matrix.reindex eBC eBC (partialTraceA ρ))) := by
        classical
        let _ := P₂.fintypeOutcome
        rw [TomographyProtocol.successProb_eq, TomographyProtocol.successProb_eq]
        refine Finset.sum_congr rfl fun a _ => by
          simp only [heq (P₂.estimate a) (P₂.estimate_isDensity a)]
      rw [hcongr]; exact hP₂ hρBC
    nlinarith

/-- **Remark 4.1 (Trace-distance Petz robustness)** (`main.tex` L1031): any state `ρ` within trace
distance `0.01 ε` of its Petz recovery state is learned within trace distance `ε` using
`O((d_A² + d_C²) d_B² log(d_A d_B d_C / ε) / ε²)` copies. -/
theorem remark_4_1_qmc_tomography_robust_trace_petz :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A B C_sys : Type) [Fintype A] [Fintype B] [Fintype C_sys]
        [DecidableEq A] [DecidableEq B] [DecidableEq C_sys]
        [Nonempty A] [Nonempty B] [Nonempty C_sys]
        {ε : ℝ}, 0 < ε → ∀ {n : ℕ},
        let dA : ℝ := Fintype.card A
        let dB : ℝ := Fintype.card B
        let dC : ℝ := Fintype.card C_sys
        C * ((dA ^ 2 + dC ^ 2) * dB ^ 2 * Real.log (dA * dB * dC / ε) / ε ^ 2) ≤ (n : ℝ) →
        ∃ P : TomographyProtocol (A × B × C_sys) n,
          ∀ {ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ}, IsDensityMatrix ρ →
            traceDistance ρ (petzRecoveryState ρ) ≤ (1 / 100 : ℝ) * ε →
            (2 : ℝ) / 3 ≤ P.successProb ρ (fun σ => traceDistance σ ρ ≤ ε) := by
  refine ⟨1000000, by norm_num, ?_⟩
  intro A B C_sys _ _ _ _ _ _ _ _ _ ε hε n dA dB dC hn
  by_cases hdeg : Fintype.card (A × B × C_sys) = 1 ∨ 1 ≤ ε
  · refine ⟨constantMaxMixedProtocol (A × B × C_sys) n, fun {ρ} hρ _ => ?_⟩
    have hgood : traceDistance (maximallyMixed (A × B × C_sys)) ρ ≤ ε := by
      rcases hdeg with h1 | hε1
      · have hsub : Subsingleton (A × B × C_sys) := Fintype.card_le_one_iff_subsingleton.mp h1.le
        have heq : maximallyMixed (A × B × C_sys) = ρ := by
          ext x y
          have hx : x = y := Subsingleton.elim x y
          subst hx
          have ht1 := (isDensityMatrix_maximallyMixed (A × B × C_sys)).trace_eq_one
          have ht2 := hρ.trace_eq_one
          simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_subsingleton _ x] at ht1 ht2
          exact ht1.trans ht2.symm
        rw [heq, traceDistance_self]; exact hε.le
      · exact (traceDistance_le_one (isDensityMatrix_maximallyMixed _) hρ).trans hε1
    rw [successProb_constantMaxMixedProtocol hρ hgood]; norm_num
  · push Not at hdeg
    rcases hdeg with ⟨hcard1, hε1⟩
    have hcard_ge2 : 2 ≤ Fintype.card (A × B × C_sys) := by
      have hpos : 1 ≤ Fintype.card (A × B × C_sys) := Fintype.card_pos; omega
    have hdA1 : (1 : ℝ) ≤ dA := Nat.one_le_cast.mpr Fintype.card_pos
    have hdB1 : (1 : ℝ) ≤ dB := Nat.one_le_cast.mpr Fintype.card_pos
    have hdC1 : (1 : ℝ) ≤ dC := Nat.one_le_cast.mpr Fintype.card_pos
    have hprod_ge2 : (2 : ℝ) ≤ dA * dB * dC := by
      have hc : (2 : ℝ) ≤ (Fintype.card (A × B × C_sys) : ℝ) := by exact_mod_cast hcard_ge2
      simpa [dA, dB, dC, Fintype.card_prod, mul_assoc] using hc
    set δ' : ℝ := ε ^ 2 / 100
    have hδ' : 0 < δ' := by positivity
    set dAB : ℕ := Fintype.card (A × B)
    set dBC : ℕ := Fintype.card (B × C_sys)
    have hdAB_pos : 1 ≤ dAB := Fintype.card_pos
    have hdBC_pos : 1 ≤ dBC := Fintype.card_pos
    have hdAB_r : (dAB : ℝ) = dA * dB := by simp [dAB, dA, dB]
    have hdBC_r : (dBC : ℝ) = dB * dC := by simp [dBC, dB, dC]
    set n₁ : ℕ := Nat.ceil (100 * (dAB : ℝ) ^ 2 * Real.log ((dAB : ℝ) / δ') / δ')
    set n₂ : ℕ := Nat.ceil (100 * (dBC : ℝ) ^ 2 * Real.log ((dBC : ℝ) / δ') / δ')
    have hx_ge2 : (2 : ℝ) ≤ dA * dB * dC / ε := by rw [le_div_iff₀ hε]; nlinarith
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (dA * dB * dC / ε) := by
      have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have hlt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h := Real.log_le_log (Real.exp_pos _) (hexp.trans hx_ge2)
      rwa [Real.log_exp] at h
    have hlog_bd : Real.log (100 * dA * dB * dC / ε ^ 2) ≤ 9 * Real.log (dA * dB * dC / ε) := by
      have hpow : 100 * dA * dB * dC / ε ^ 2 ≤ (dA * dB * dC / ε) ^ 9 := by
        have h27 : (100 : ℝ) ≤ (dA * dB * dC / ε) ^ 7 :=
          (by norm_num : (100 : ℝ) ≤ (2 : ℝ) ^ 7).trans (pow_le_pow_left₀ (by norm_num) hx_ge2 7)
        have hsq : dA * dB * dC / ε ^ 2 ≤ (dA * dB * dC / ε) ^ 2 := by
          rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hε) (sq_pos_of_pos hε)]
          have h1 : dA * dB * dC ≤ (dA * dB * dC) ^ 2 := by nlinarith only [hprod_ge2]
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg ε)
        calc 100 * dA * dB * dC / ε ^ 2
            = 100 * (dA * dB * dC / ε ^ 2) := by ring
          _ ≤ (dA * dB * dC / ε) ^ 7 * (dA * dB * dC / ε) ^ 2 := by gcongr
          _ = (dA * dB * dC / ε) ^ 9 := by ring
      have h := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at h
    have hsum_le : n₁ + n₂ ≤ n := by
      have h1 : (n₁ : ℝ) < 100 * (dAB : ℝ) ^ 2 * Real.log ((dAB : ℝ) / δ') / δ' + 1 :=
        Nat.ceil_lt_add_one (by
          have : 0 ≤ Real.log ((dAB : ℝ) / δ') := Real.log_nonneg (by
            rw [one_le_div hδ', hdAB_r]; dsimp only [δ']; nlinarith)
          positivity)
      have h2 : (n₂ : ℝ) < 100 * (dBC : ℝ) ^ 2 * Real.log ((dBC : ℝ) / δ') / δ' + 1 :=
        Nat.ceil_lt_add_one (by
          have : 0 ≤ Real.log ((dBC : ℝ) / δ') := Real.log_nonneg (by
            rw [one_le_div hδ', hdBC_r]; dsimp only [δ']; nlinarith)
          positivity)
      have hlogAB : Real.log ((dAB : ℝ) / δ') ≤ 9 * Real.log (dA * dB * dC / ε) := by
        refine (Real.log_le_log (by positivity) ?_).trans hlog_bd
        rw [hdAB_r]; dsimp only [δ']
        rw [div_div_eq_mul_div]; apply div_le_div_of_nonneg_right _ (sq_nonneg ε); nlinarith
      have hlogBC : Real.log ((dBC : ℝ) / δ') ≤ 9 * Real.log (dA * dB * dC / ε) := by
        refine (Real.log_le_log (by positivity) ?_).trans hlog_bd
        rw [hdBC_r]; dsimp only [δ']
        rw [div_div_eq_mul_div]; apply div_le_div_of_nonneg_right _ (sq_nonneg ε); nlinarith
      have hb1 : 100 * (dAB : ℝ) ^ 2 * Real.log ((dAB : ℝ) / δ') / δ' ≤
          90000 * dA ^ 2 * dB ^ 2 * Real.log (dA * dB * dC / ε) / ε ^ 2 := by
        rw [hdAB_r]; dsimp only [δ']
        have hnum := mul_le_mul_of_nonneg_left (by simpa [hdAB_r, δ'] using hlogAB)
          (show 0 ≤ 100 * (dA * dB) ^ 2 by positivity)
        have hdiv := div_le_div_of_nonneg_right hnum (show 0 ≤ ε ^ 2 / 100 by positivity)
        calc 100 * (dA * dB) ^ 2 * Real.log (dA * dB / (ε ^ 2 / 100)) / (ε ^ 2 / 100)
            ≤ 100 * (dA * dB) ^ 2 * (9 * Real.log (dA * dB * dC / ε)) / (ε ^ 2 / 100) := hdiv
          _ = 90000 * dA ^ 2 * dB ^ 2 * Real.log (dA * dB * dC / ε) / ε ^ 2 := by
              field_simp [hε.ne']; ring
      have hb2 : 100 * (dBC : ℝ) ^ 2 * Real.log ((dBC : ℝ) / δ') / δ' ≤
          90000 * dC ^ 2 * dB ^ 2 * Real.log (dA * dB * dC / ε) / ε ^ 2 := by
        rw [hdBC_r]; dsimp only [δ']
        have hnum := mul_le_mul_of_nonneg_left (by simpa [hdBC_r, δ'] using hlogBC)
          (show 0 ≤ 100 * (dB * dC) ^ 2 by positivity)
        have hdiv := div_le_div_of_nonneg_right hnum (show 0 ≤ ε ^ 2 / 100 by positivity)
        calc 100 * (dB * dC) ^ 2 * Real.log (dB * dC / (ε ^ 2 / 100)) / (ε ^ 2 / 100)
            ≤ 100 * (dB * dC) ^ 2 * (9 * Real.log (dA * dB * dC / ε)) / (ε ^ 2 / 100) := hdiv
          _ = 90000 * dC ^ 2 * dB ^ 2 * Real.log (dA * dB * dC / ε) / ε ^ 2 := by
              field_simp [hε.ne']; ring
      have hterm_ge1 : (1 : ℝ) ≤
          (dA ^ 2 + dC ^ 2) * dB ^ 2 * Real.log (dA * dB * dC / ε) / ε ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hε)]
        have hA2 : (1 : ℝ) ≤ dA ^ 2 := by nlinarith only [hdA1]
        have hB2 : (1 : ℝ) ≤ dB ^ 2 := by nlinarith only [hdB1]
        have hC2 : (1 : ℝ) ≤ dC ^ 2 := by nlinarith only [hdC1]
        have h2 : (2 : ℝ) ≤ (dA ^ 2 + dC ^ 2) * dB ^ 2 := by nlinarith only [hA2, hB2, hC2]
        calc ε ^ 2 ≤ 1 := by nlinarith only [hε, hε1]
          _ = 2 * (1 / 2) := by norm_num
          _ ≤ ((dA ^ 2 + dC ^ 2) * dB ^ 2) * Real.log (dA * dB * dC / ε) :=
              mul_le_mul h2 hlog_ge (by norm_num) (by positivity)
      have hlt : ((n₁ + n₂ : ℕ) : ℝ) < (n : ℝ) := by
        push_cast
        have hcomb : 90000 * dA ^ 2 * dB ^ 2 * Real.log (dA * dB * dC / ε) / ε ^ 2 +
            90000 * dC ^ 2 * dB ^ 2 * Real.log (dA * dB * dC / ε) / ε ^ 2 =
            90000 * ((dA ^ 2 + dC ^ 2) * dB ^ 2 * Real.log (dA * dB * dC / ε) / ε ^ 2) := by ring
        linarith
      exact le_of_lt (Nat.cast_lt.mp hlt)
    obtain ⟨P₁, hP₁⟩ := hhj_prob_five_sixths hdAB_pos hδ' (Nat.le_ceil _)
    obtain ⟨P₂, hP₂⟩ := hhj_prob_five_sixths hdBC_pos hδ' (Nat.le_ceil _)
    refine ⟨twoMarginalPetzProtocol hsum_le P₁ P₂, fun {ρ} hρ hclose => ?_⟩
    have hsucc := successProb_twoMarginalPetzProtocol_ge hsum_le P₁ P₂ hρ
      (fun σAB => 1 - δ' ≤ rootFidelity σAB (partialTraceC ρ))
      (fun σBC => 1 - δ' ≤ rootFidelity σBC (partialTraceA ρ))
      (fun σ => traceDistance σ ρ ≤ ε)
      (fun hσAB hσBC hF1 hF2 => robust_trace_combine hε hε1 hρ hclose hσAB hσBC hF1 hF2)
    let eAB : A × B ≃ Fin dAB := Fintype.equivFin (A × B)
    let eBC : B × C_sys ≃ Fin dBC := Fintype.equivFin (B × C_sys)
    have hρAB : IsDensityMatrix (Matrix.reindex eAB eAB (partialTraceC ρ)) :=
      isDensityMatrix_reindex eAB (isDensityMatrix_partialTraceC hρ)
    have hρBC : IsDensityMatrix (Matrix.reindex eBC eBC (partialTraceA ρ)) :=
      isDensityMatrix_reindex eBC (isDensityMatrix_partialTraceA hρ)
    have hp1 : (5 : ℝ) / 6 ≤ P₁.successProb (Matrix.reindex eAB eAB (partialTraceC ρ))
        (fun σ => 1 - δ' ≤
          rootFidelity (Matrix.reindex eAB.symm eAB.symm σ) (partialTraceC ρ)) := by
      have heq : ∀ σ : Matrix (Fin dAB) (Fin dAB) ℂ, IsDensityMatrix σ →
          rootFidelity (Matrix.reindex eAB.symm eAB.symm σ) (partialTraceC ρ) =
            rootFidelity σ (Matrix.reindex eAB eAB (partialTraceC ρ)) := fun σ hσ => by
        rw [← rootFidelity_reindex eAB.symm hσ.posSemidef hρAB.posSemidef]
        congr 1; ext x y; simp
      have hcongr : P₁.successProb (Matrix.reindex eAB eAB (partialTraceC ρ))
            (fun σ => 1 - δ' ≤
              rootFidelity (Matrix.reindex eAB.symm eAB.symm σ) (partialTraceC ρ)) =
          P₁.successProb (Matrix.reindex eAB eAB (partialTraceC ρ))
            (fun σ => 1 - δ' ≤ rootFidelity σ (Matrix.reindex eAB eAB (partialTraceC ρ))) := by
        classical
        let _ := P₁.fintypeOutcome
        rw [TomographyProtocol.successProb_eq, TomographyProtocol.successProb_eq]
        refine Finset.sum_congr rfl fun a _ => by
          simp only [heq (P₁.estimate a) (P₁.estimate_isDensity a)]
      rw [hcongr]; exact hP₁ hρAB
    have hp2 : (5 : ℝ) / 6 ≤ P₂.successProb (Matrix.reindex eBC eBC (partialTraceA ρ))
        (fun σ => 1 - δ' ≤
          rootFidelity (Matrix.reindex eBC.symm eBC.symm σ) (partialTraceA ρ)) := by
      have heq : ∀ σ : Matrix (Fin dBC) (Fin dBC) ℂ, IsDensityMatrix σ →
          rootFidelity (Matrix.reindex eBC.symm eBC.symm σ) (partialTraceA ρ) =
            rootFidelity σ (Matrix.reindex eBC eBC (partialTraceA ρ)) := fun σ hσ => by
        rw [← rootFidelity_reindex eBC.symm hσ.posSemidef hρBC.posSemidef]
        congr 1; ext x y; simp
      have hcongr : P₂.successProb (Matrix.reindex eBC eBC (partialTraceA ρ))
            (fun σ => 1 - δ' ≤
              rootFidelity (Matrix.reindex eBC.symm eBC.symm σ) (partialTraceA ρ)) =
          P₂.successProb (Matrix.reindex eBC eBC (partialTraceA ρ))
            (fun σ => 1 - δ' ≤ rootFidelity σ (Matrix.reindex eBC eBC (partialTraceA ρ))) := by
        classical
        let _ := P₂.fintypeOutcome
        rw [TomographyProtocol.successProb_eq, TomographyProtocol.successProb_eq]
        refine Finset.sum_congr rfl fun a _ => by
          simp only [heq (P₂.estimate a) (P₂.estimate_isDensity a)]
      rw [hcongr]; exact hP₂ hρBC
    nlinarith

end Remark41

/-! ### Theorem 4 (`main-4`) & Remark 4.2: Multipartite QMC Tomography -/

section Theorem4

/-- Disjoint-pairs splitting equivalence on an `(m + 2)`-partite system for any set `P` of
non-overlapping adjacent pairs `(i, i + 1)`. -/
private noncomputable def disjointPairsEquiv {m : ℕ} (ι : Fin (m + 2) → Type)
    (P : Finset (Fin (m + 1)))
    (hdisj : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    ((j : Fin (m + 2)) → ι j) ≃
      ((i : P) → ι i.1.castSucc × ι i.1.succ) ×
        ((k : {k : Fin (m + 2) // ∀ i ∈ P, k ≠ i.castSucc ∧ k ≠ i.succ}) → ι k.1) := by
  classical
  let Rest := {k : Fin (m + 2) // ∀ i ∈ P, k ≠ i.castSucc ∧ k ≠ i.succ}
  refine
    { toFun := fun f => (fun i => (f i.1.castSucc, f i.1.succ), fun k => f k.1)
      invFun := fun p k =>
        if h1 : ∃ i ∈ P, k = i.castSucc then
          cast (congrArg ι (Classical.choose_spec h1).2.symm)
            (p.1 ⟨Classical.choose h1, (Classical.choose_spec h1).1⟩).1
        else if h2 : ∃ i ∈ P, k = i.succ then
          cast (congrArg ι (Classical.choose_spec h2).2.symm)
            (p.1 ⟨Classical.choose h2, (Classical.choose_spec h2).1⟩).2
        else
          p.2 ⟨k, fun i hi => ⟨fun hc => h1 ⟨i, hi, hc⟩, fun hc => h2 ⟨i, hi, hc⟩⟩⟩
      left_inv := fun f => by
        funext k
        dsimp only
        have hheq : ∀ a b : Fin (m + 2), a = b → f a ≍ f b := fun _ _ hab => by subst hab; rfl
        split_ifs with h1 h2
        · exact cast_eq_iff_heq.mpr (hheq _ _ (Classical.choose_spec h1).2.symm)
        · exact cast_eq_iff_heq.mpr (hheq _ _ (Classical.choose_spec h2).2.symm)
        · rfl
      right_inv := fun p => by
        ext
        · rename_i i
          have h1 : ∃ i' ∈ P, i.1.castSucc = i'.castSucc := ⟨i.1, i.2, rfl⟩
          simp only [h1, ↓reduceDIte]
          have heq : Classical.choose h1 = i.1 := by
            have hsp := (Classical.choose_spec h1).2
            exact Fin.ext (by simpa [Fin.ext_iff] using hsp.symm)
          have hsub : (⟨Classical.choose h1, (Classical.choose_spec h1).1⟩ : P) = i :=
            Subtype.ext heq
          have hval : (p.1 ⟨Classical.choose h1, (Classical.choose_spec h1).1⟩).1 ≍ (p.1 i).1 := by
            rw [hsub]
          exact eq_of_heq ((cast_heq _ _).trans hval)
        · rename_i i
          have hnot1 : ¬ ∃ i' ∈ P, i.1.succ = i'.castSucc := by
            rintro ⟨i', hi', heq⟩
            have hval : i.1.1 + 1 = i'.1 := by simpa [Fin.ext_iff] using heq
            have hne : i.1 ≠ i' := fun h => by rw [h] at hval; omega
            rcases hdisj i.1 i.2 i' hi' hne with h | h <;> omega
          have h2 : ∃ i' ∈ P, i.1.succ = i'.succ := ⟨i.1, i.2, rfl⟩
          simp only [hnot1, h2, ↓reduceDIte]
          have heq : Classical.choose h2 = i.1 := by
            have hsp := (Classical.choose_spec h2).2
            exact Fin.ext (by
              have : i.1.1 + 1 = (Classical.choose h2).1 + 1 := by simpa [Fin.ext_iff] using hsp
              omega)
          have hsub : (⟨Classical.choose h2, (Classical.choose_spec h2).1⟩ : P) = i :=
            Subtype.ext heq
          have hval : (p.1 ⟨Classical.choose h2, (Classical.choose_spec h2).1⟩).2 ≍ (p.1 i).2 := by
            rw [hsub]
          exact eq_of_heq ((cast_heq _ _).trans hval)
        · rename_i k
          have hnot1 : ¬ ∃ i ∈ P, k.1 = i.castSucc := fun ⟨i, hi, hc⟩ => (k.2 i hi).1 hc
          have hnot2 : ¬ ∃ i ∈ P, k.1 = i.succ := fun ⟨i, hi, hc⟩ => (k.2 i hi).2 hc
          simp only [hnot1, hnot2, ↓reduceDIte] }

/-- Coordinate marginal of `disjointPairsEquiv` at `i ∈ P` equals `multipartitePairMarginal ρ i`. -/
private theorem coordMarginal_disjointPairsEquiv {m : ℕ} {ι : Fin (m + 2) → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (P : Finset (Fin (m + 1)))
    (hdisj : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → i.1 + 1 < j.1 ∨ j.1 + 1 < i.1)
    (ρ : Matrix ((j : Fin (m + 2)) → ι j) ((j : Fin (m + 2)) → ι j) ℂ) (i : P) :
    coordMarginal (disjointPairsEquiv ι P hdisj) i ρ = multipartitePairMarginal ρ i.1 := by
  set e := disjointPairsEquiv ι P hdisj
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [coordMarginal_apply, multipartitePairMarginal_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h1 : (e f).1 i = (f i.1.castSucc, f i.1.succ) := rfl
  simp only [h1, Prod.mk.injEq]
  by_cases hcond : f i.1.castSucc = a₁ ∧ f i.1.succ = b₁
  · rw [ite_eq_left hcond, ite_eq_left hcond, e.symm_apply_apply]
    congr 1
    apply e.injective
    rw [e.apply_symm_apply]
    ext
    · rename_i j
      by_cases hji : j = i
      · subst hji
        have hne : j.1.castSucc ≠ j.1.succ := by intro hc; simp [Fin.ext_iff] at hc
        simp [e, disjointPairsEquiv, Function.update, hne]
      · have hne2 : j.1.castSucc ≠ i.1.succ := by
          intro hc
          have hval : j.1.1 = i.1.1 + 1 := by simpa [Fin.ext_iff] using hc
          rcases hdisj j.1 j.2 i.1 i.2 (fun h => hji (Subtype.ext h)) with h | h <;> omega
        simp [e, disjointPairsEquiv, Function.update, hji, hne2]
    · rename_i j
      by_cases hji : j = i
      · subst hji; simp [e, disjointPairsEquiv, Function.update]
      · have hne1 : j.1.succ ≠ i.1.castSucc := by
          intro hc
          have hval : j.1.1 + 1 = i.1.1 := by simpa [Fin.ext_iff] using hc
          rcases hdisj j.1 j.2 i.1 i.2 (fun h => hji (Subtype.ext h)) with h | h <;> omega
        simp [e, disjointPairsEquiv, Function.update, hji, hne1]
    · rename_i k
      have hne1 : k.1 ≠ i.1.castSucc := (k.2 i.1 i.2).1
      have hne2 : k.1 ≠ i.1.succ := (k.2 i.1 i.2).2
      simp [e, disjointPairsEquiv, Function.update, hne1, hne2]
  · simp [hcond]

/-- **Remark 4.2 (General non-uniform `δ_i` multipartite QMC tomography)** (`main.tex` L1095–1116):
given an `(m + 2)`-partite system with `m + 1` adjacent pairs and any non-uniform target
infidelities `δPairs : Fin (m + 1) → ℝ` satisfying `∑ i, √(δPairs i) ≤ √δ / (2 √2)`, running
parallel HHJ tomography on even pairs (`nEven` copies) and odd pairs (`nOdd` copies) with failure
`η_i = 1 / (100 (m + 2))` each reconstructs any multipartite QMC to infidelity `≤ δ` with
probability `≥ 98 / 100` (hence `≥ 2 / 3`). -/
theorem remark_4_2_multipartite_qmc_tomography_nonuniform {m : ℕ} (ι : Fin (m + 2) → Type)
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)]
    {δ : ℝ} (hδ : 0 < δ)
    (δPairs : Fin (m + 1) → ℝ) (hδP_pos : ∀ i, 0 < δPairs i)
    (hδP_sum : ∑ i : Fin (m + 1), Real.sqrt (δPairs i) ≤ Real.sqrt δ / (2 * Real.sqrt 2))
    {nEven nOdd n : ℕ} (hsum : nEven + nOdd ≤ n)
    (hEven : ∀ i : Fin (m + 1), i.1 % 2 = 0 →
      let d := Fintype.card (ι i.castSucc × ι i.succ)
      let k := max 1 (Nat.ceil (Real.log (100 * ((m + 2 : ℕ) : ℝ)) / 2))
      100 * (k : ℝ) * (d : ℝ) ^ 2 * Real.log ((d : ℝ) / δPairs i) / δPairs i ≤ (nEven : ℝ))
    (hOdd : ∀ i : Fin (m + 1), i.1 % 2 = 1 →
      let d := Fintype.card (ι i.castSucc × ι i.succ)
      let k := max 1 (Nat.ceil (Real.log (100 * ((m + 2 : ℕ) : ℝ)) / 2))
      100 * (k : ℝ) * (d : ℝ) ^ 2 * Real.log ((d : ℝ) / δPairs i) / δPairs i ≤ (nOdd : ℝ)) :
    ∃ P : TomographyProtocol ((j : Fin (m + 2)) → ι j) n,
      ∀ {ρ : Matrix ((j : Fin (m + 2)) → ι j) ((j : Fin (m + 2)) → ι j) ℂ},
        IsMultipartiteQMC ρ →
        (98 : ℝ) / 100 ≤ P.successProb ρ (fun σ => 1 - δ ≤ rootFidelity σ ρ) := by
  classical
  let P_even : Finset (Fin (m + 1)) := Finset.univ.filter fun i : Fin (m + 1) => i.1 % 2 = 0
  let P_odd : Finset (Fin (m + 1)) := Finset.univ.filter fun i : Fin (m + 1) => i.1 % 2 = 1
  have hdisj_even : ∀ i ∈ P_even, ∀ j ∈ P_even, i ≠ j → i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := by
    intro i hi j hj hne
    have hi0 : i.1 % 2 = 0 := (Finset.mem_filter.mp hi).2
    have hj0 : j.1 % 2 = 0 := (Finset.mem_filter.mp hj).2
    have hval : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    omega
  have hdisj_odd : ∀ i ∈ P_odd, ∀ j ∈ P_odd, i ≠ j → i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := by
    intro i hi j hj hne
    have hi1 : i.1 % 2 = 1 := (Finset.mem_filter.mp hi).2
    have hj1 : j.1 % 2 = 1 := (Finset.mem_filter.mp hj).2
    have hval : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    omega
  let η : ℝ := 1 / (100 * ((m + 2 : ℕ) : ℝ))
  have hη : 0 < η := by positivity
  have hinv_η : 1 / η = 100 * ((m + 2 : ℕ) : ℝ) := by dsimp only [η]; rw [one_div_one_div]
  -- Obtain HHJ protocols for every even pair and every odd pair
  have hexEven : ∀ i : P_even,
      ∃ Pi : TomographyProtocol (Fin (Fintype.card (ι i.1.castSucc × ι i.1.succ))) nEven,
        ∀ {τ}, IsDensityMatrix τ →
          1 - η ≤ Pi.successProb τ (fun σ => 1 - δPairs i.1 ≤ rootFidelity σ τ) := fun i => by
    have hbd := hEven i.1 (Finset.mem_filter.mp i.2).2
    rw [← hinv_η] at hbd
    exact hhj_high_prob Fintype.card_pos (hδP_pos i.1) hη hbd
  have hexOdd : ∀ i : P_odd,
      ∃ Pi : TomographyProtocol (Fin (Fintype.card (ι i.1.castSucc × ι i.1.succ))) nOdd,
        ∀ {τ}, IsDensityMatrix τ →
          1 - η ≤ Pi.successProb τ (fun σ => 1 - δPairs i.1 ≤ rootFidelity σ τ) := fun i => by
    have hbd := hOdd i.1 (Finset.mem_filter.mp i.2).2
    rw [← hinv_η] at hbd
    exact hhj_high_prob Fintype.card_pos (hδP_pos i.1) hη hbd
  choose Pe hPe using hexEven
  choose Po hPo using hexOdd
  let eEven := disjointPairsEquiv ι P_even hdisj_even
  let eOdd := disjointPairsEquiv ι P_odd hdisj_odd
  let eFin : (i : Fin (m + 1)) →
      (ι i.castSucc × ι i.succ) ≃ Fin (Fintype.card (ι i.castSucc × ι i.succ)) :=
    fun i => Fintype.equivFin (ι i.castSucc × ι i.succ)
  let _ : ∀ i : P_even, Fintype (Pe i).Outcome := fun i => (Pe i).fintypeOutcome
  let _ : ∀ i : P_odd, Fintype (Po i).Outcome := fun i => (Po i).fintypeOutcome
  let M_even := parallelPOVM eEven (fun i : P_even => reindexCopiesPOVM (eFin i.1) (Pe i).povm)
  let M_odd := parallelPOVM eOdd (fun i : P_odd => reindexCopiesPOVM (eFin i.1) (Po i).povm)
  let estPair : (((i : P_even) → (Pe i).Outcome) × ((i : P_odd) → (Po i).Outcome)) →
      (i : Fin (m + 1)) → Matrix (ι i.castSucc × ι i.succ) (ι i.castSucc × ι i.succ) ℂ :=
    fun a i =>
      if h : i ∈ P_even then
        Matrix.reindex (eFin i).symm (eFin i).symm ((Pe ⟨i, h⟩).estimate (a.1 ⟨i, h⟩))
      else
        have ho : i ∈ P_odd := by
          simp only [P_even, P_odd, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; omega
        Matrix.reindex (eFin i).symm (eFin i).symm ((Po ⟨i, ho⟩).estimate (a.2 ⟨i, ho⟩))
  have hestPair_d : ∀ a i, IsDensityMatrix (estPair a i) := fun a i => by
    dsimp only [estPair]
    split_ifs with h
    · exact isDensityMatrix_reindex _ ((Pe ⟨i, h⟩).estimate_isDensity _)
    · exact isDensityMatrix_reindex _ ((Po ⟨i, _⟩).estimate_isDensity _)
  let estSite : (((i : P_even) → (Pe i).Outcome) × ((i : P_odd) → (Po i).Outcome)) →
      (j : Fin (m + 2)) → Matrix (ι j) (ι j) ℂ :=
    fun a j =>
      if h : j.1 = 0 then maximallyMixed (ι j)
      else if h2 : j.1 < m + 1 then
        let k : Fin m := ⟨j.1 - 1, by omega⟩
        have hjk : k.castSucc.succ = j := by ext; simp [k]; omega
        cast (congrArg (fun r => Matrix (ι r) (ι r) ℂ) hjk)
          (partialTraceRight (estPair a k.succ))
      else maximallyMixed (ι j)
  have hestSite_eq : ∀ a (k : Fin m),
      estSite a k.castSucc.succ = partialTraceRight (estPair a k.succ) := fun a k => by
    dsimp only [estSite]
    have h1 : ¬ (k.castSucc.succ.1 = 0) := by simp
    have h2 : k.castSucc.succ.1 < m + 1 := by simp
    simp only [h1, h2, ↓reduceDIte]
    have hk_eq : (⟨k.castSucc.succ.1 - 1, by omega⟩ : Fin m) = k := by ext; simp
    cases hk_eq; rfl
  let P_all : TomographyProtocol ((j : Fin (m + 2)) → ι j) n :=
    { Outcome := ((i : P_even) → (Pe i).Outcome) × ((i : P_odd) → (Po i).Outcome)
      fintypeOutcome := inferInstance
      povm := padPOVM (tensorSplitPOVM M_even M_odd) hsum
      estimate := fun a =>
        normalizeSubState (multipartitePetzReconstruction (estPair a) (estSite a))
      estimate_isDensity := fun a => by
        have hpsd : (multipartitePetzReconstruction (estPair a) (estSite a)).PosSemidef := by
          let eTop : PrefixIdx ι ⟨m + 1, Nat.lt_succ_self _⟩ ≃ ((j : Fin (m + 2)) → ι j) :=
            { toFun := fun f j => f j, invFun := fun f j => f j,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          have hfac := multipartitePetzFactor_mul_conjTranspose (estSite a)
            (fun i => (hestPair_d a i).posSemidef) ⟨m, Nat.lt_succ_self m⟩
          change (Matrix.reindex eTop eTop
            (multipartitePetzStep (estPair a) (estSite a) ⟨m, Nat.lt_succ_self m⟩)).PosSemidef
          rw [← hfac]
          have hps : (multipartitePetzFactor (estPair a) (estSite a) ⟨m, Nat.lt_succ_self m⟩ *
              (multipartitePetzFactor (estPair a) (estSite a) ⟨m, Nat.lt_succ_self m⟩)ᴴ).PosSemidef
              := by
            simpa only [conjTranspose_conjTranspose] using
              Matrix.posSemidef_conjTranspose_mul_self
                (multipartitePetzFactor (estPair a) (estSite a) ⟨m, Nat.lt_succ_self m⟩)ᴴ
          exact hps.submatrix eTop.symm
        exact isDensityMatrix_normalizeSubState hpsd }
  refine ⟨P_all, fun {ρ} hρ => ?_⟩
  let GoodE : (i : P_even) → (Pe i).Outcome → Prop := fun i x =>
    1 - δPairs i.1 ≤
      rootFidelity (Matrix.reindex (eFin i.1).symm (eFin i.1).symm ((Pe i).estimate x))
      (multipartitePairMarginal ρ i.1)
  let GoodO : (i : P_odd) → (Po i).Outcome → Prop := fun i x =>
    1 - δPairs i.1 ≤
      rootFidelity (Matrix.reindex (eFin i.1).symm (eFin i.1).symm ((Po i).estimate x))
      (multipartitePairMarginal ρ i.1)
  have hprobE : 1 - (P_even.card : ℝ) * η ≤
      ∑ a : (i : P_even) → (Pe i).Outcome,
        if ∀ i, GoodE i (a i) then M_even.densityProb (tensorPowerState nEven ρ) a else 0 := by
    have hu := parallelPOVM_union_bound eEven
      (fun i : P_even => reindexCopiesPOVM (eFin i.1) (Pe i).povm) hρ.isDensity GoodE
      (fun _ => η) (fun i => by
        have hm := coordMarginal_disjointPairsEquiv P_even hdisj_even ρ i
        have hτ : IsDensityMatrix (Matrix.reindex (eFin i.1) (eFin i.1)
            (multipartitePairMarginal ρ i.1)) :=
          isDensityMatrix_reindex _ (isDensityMatrix_multipartitePairMarginal hρ.isDensity i.1)
        have hp := hPe i hτ
        refine hp.trans_eq ?_
        classical
        rw [TomographyProtocol.successProb_eq]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hdp : (reindexCopiesPOVM (eFin i.1) (Pe i).povm).densityProb
              (tensorPowerState nEven (coordMarginal eEven i ρ)) x =
            (Pe i).povm.densityProb (tensorPowerState nEven
              (Matrix.reindex (eFin i.1) (eFin i.1) (multipartitePairMarginal ρ i.1))) x := by
          rw [densityProb_reindexCopiesPOVM, hm]
        have hf : rootFidelity ((Pe i).estimate x)
              (Matrix.reindex (eFin i.1) (eFin i.1) (multipartitePairMarginal ρ i.1)) =
            rootFidelity (Matrix.reindex (eFin i.1).symm (eFin i.1).symm ((Pe i).estimate x))
              (multipartitePairMarginal ρ i.1) := by
          rw [← rootFidelity_reindex (eFin i.1).symm ((Pe i).estimate_isDensity x).posSemidef
            hτ.posSemidef]
          congr 1; ext p q; simp
        simp only [GoodE, hdp, hf])
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] using hu
  have hprobO : 1 - (P_odd.card : ℝ) * η ≤
      ∑ a : (i : P_odd) → (Po i).Outcome,
        if ∀ i, GoodO i (a i) then M_odd.densityProb (tensorPowerState nOdd ρ) a else 0 := by
    have hu := parallelPOVM_union_bound eOdd
      (fun i : P_odd => reindexCopiesPOVM (eFin i.1) (Po i).povm) hρ.isDensity GoodO
      (fun _ => η) (fun i => by
        have hm := coordMarginal_disjointPairsEquiv P_odd hdisj_odd ρ i
        have hτ : IsDensityMatrix (Matrix.reindex (eFin i.1) (eFin i.1)
            (multipartitePairMarginal ρ i.1)) :=
          isDensityMatrix_reindex _ (isDensityMatrix_multipartitePairMarginal hρ.isDensity i.1)
        have hp := hPo i hτ
        refine hp.trans_eq ?_
        classical
        rw [TomographyProtocol.successProb_eq]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hdp : (reindexCopiesPOVM (eFin i.1) (Po i).povm).densityProb
              (tensorPowerState nOdd (coordMarginal eOdd i ρ)) x =
            (Po i).povm.densityProb (tensorPowerState nOdd
              (Matrix.reindex (eFin i.1) (eFin i.1) (multipartitePairMarginal ρ i.1))) x := by
          rw [densityProb_reindexCopiesPOVM, hm]
        have hf : rootFidelity ((Po i).estimate x)
              (Matrix.reindex (eFin i.1) (eFin i.1) (multipartitePairMarginal ρ i.1)) =
            rootFidelity (Matrix.reindex (eFin i.1).symm (eFin i.1).symm ((Po i).estimate x))
              (multipartitePairMarginal ρ i.1) := by
          rw [← rootFidelity_reindex (eFin i.1).symm ((Po i).estimate_isDensity x).posSemidef
            hτ.posSemidef]
          congr 1; ext p q; simp
        simp only [GoodO, hdp, hf])
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] using hu
  have hprod_le : (1 - (P_even.card : ℝ) * η) * (1 - (P_odd.card : ℝ) * η) ≤
      P_all.successProb ρ (fun σ => 1 - δ ≤ rootFidelity σ ρ) := by
    have hnnE : 0 ≤ 1 - (P_even.card : ℝ) * η := by
      have hc : (P_even.card : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
        exact_mod_cast (P_even.card_le_univ.trans (by simp))
      dsimp only [η]
      have h1 : (P_even.card : ℝ) * (1 / (100 * ((m + 2 : ℕ) : ℝ))) ≤ 1 / 100 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hnnO : 0 ≤ 1 - (P_odd.card : ℝ) * η := by
      have hc : (P_odd.card : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
        exact_mod_cast (P_odd.card_le_univ.trans (by simp))
      dsimp only [η]
      have h1 : (P_odd.card : ℝ) * (1 / (100 * ((m + 2 : ℕ) : ℝ))) ≤ 1 / 100 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hmul := mul_le_mul hprobE hprobO hnnO (hnnE.trans hprobE)
    refine hmul.trans ?_
    classical
    rw [TomographyProtocol.successProb_eq]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [show (∑ a : ((i : P_even) → (Pe i).Outcome) × ((i : P_odd) → (Po i).Outcome),
          if 1 - δ ≤ rootFidelity (P_all.estimate a) ρ then
            P_all.povm.densityProb (tensorPowerState n ρ) a
          else 0) =
        ∑ a₁ : (i : P_even) → (Pe i).Outcome, ∑ a₂ : (i : P_odd) → (Po i).Outcome,
          if 1 - δ ≤ rootFidelity (P_all.estimate (a₁, a₂)) ρ then
            P_all.povm.densityProb (tensorPowerState n ρ) (a₁, a₂)
          else 0 from Fintype.sum_prod_type _]
    refine Finset.sum_le_sum fun a₁ _ => Finset.sum_le_sum fun a₂ _ => ?_
    set a : ((i : P_even) → (Pe i).Outcome) × ((i : P_odd) → (Po i).Outcome) := (a₁, a₂)
    have hprob : P_all.povm.densityProb (tensorPowerState n ρ) a =
        M_even.densityProb (tensorPowerState nEven ρ) a.1 *
        M_odd.densityProb (tensorPowerState nOdd ρ) a.2 := by
      change (padPOVM (tensorSplitPOVM M_even M_odd) hsum).densityProb (tensorPowerState n ρ) a = _
      rw [densityProb_padPOVM _ hsum hρ.isDensity, densityProb_tensorSplitPOVM _ _ hρ.isDensity]
    have hnn := POVM.densityProb_nonneg P_all.povm
      (isDensityMatrix_tensorPowerState n hρ.isDensity).posSemidef a
    by_cases hE : ∀ i, GoodE i (a.1 i)
    · by_cases hO : ∀ i, GoodO i (a.2 i)
      · have hF_all : ∀ i : Fin (m + 1),
            1 - δPairs i ≤ rootFidelity (multipartitePairMarginal ρ i) (estPair a i) := fun i => by
          rw [rootFidelity_comm]
          dsimp only [estPair]
          split_ifs with h
          · exact hE ⟨i, h⟩
          · exact hO ⟨i, by
              simp only [P_even, P_odd, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; omega⟩
        have hm_fid := (multipartite_petz_fidelity_normalized hρ (hestPair_d a) (hestSite_eq a)
          hF_all).2
        have h8 : 8 * (∑ i : Fin (m + 1), Real.sqrt (δPairs i)) ^ 2 ≤ δ := by
          have hsq := pow_le_pow_left₀
            (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg (δPairs i)) hδP_sum 2
          rw [div_pow, mul_pow, Real.sq_sqrt hδ.le, Real.sq_sqrt (by norm_num)] at hsq
          linarith
        have hf_good : 1 - δ ≤ rootFidelity (P_all.estimate a) ρ := by
          rw [rootFidelity_comm]
          have hle : 1 - δ ≤ 1 - 8 * (∑ i : Fin (m + 1), Real.sqrt (δPairs i)) ^ 2 := by
            linarith only [h8]
          exact hle.trans hm_fid
        rw [ite_eq_left hE, ite_eq_left hO, ite_eq_left hf_good, hprob]
      · rw [ite_eq_left hE, ite_eq_right hO, mul_zero]; split_ifs <;> linarith
    · rw [ite_eq_right hE, zero_mul]; split_ifs <;> linarith
  have hcard_sum : (P_even.card : ℝ) + (P_odd.card : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
    have hdisj_set : Disjoint P_even P_odd := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hnat : P_even.card + P_odd.card ≤ m + 2 := by
      rw [← Finset.card_union_of_disjoint hdisj_set]
      exact (Finset.card_le_univ _).trans (by simp)
    exact_mod_cast hnat
  have h98 : (98 : ℝ) / 100 ≤ (1 - (P_even.card : ℝ) * η) * (1 - (P_odd.card : ℝ) * η) := by
    have h1 : ((P_even.card : ℝ) + (P_odd.card : ℝ)) * η ≤ 1 / 100 := by
      dsimp only [η]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) P_even.card)
      (Nat.cast_nonneg (α := ℝ) P_odd.card), sq_nonneg η]
  exact h98.trans hprod_le

/-- **Theorem 4 (`main-4`, Multipartite QMC Tomography)** (`main.tex` L378, L1043–1112):
for an `(m + 2)`-partite system `⊗_{j=1}^{m+2} H_j` with `M := m + 2` subsystems and maximum
adjacent-pair squared dimension `D_max := max_i (d_i² d_{i+1}²)`,
`O(M² D_max log(M) log(M² D_max / δ) / δ) = Õ(M² max_i(d_i² d_{i+1}²) / δ)` copies suffice to
learn any multipartite quantum Markov chain within infidelity `δ` with probability `≥ 2/3`. -/
theorem theorem_4_multipartite_qmc_tomography :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ) (ι : Fin (m + 2) → Type)
        [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)]
        {δ : ℝ}, 0 < δ → ∀ {n : ℕ},
        let M : ℝ := ((m + 2 : ℕ) : ℝ)
        let Dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty
          fun i : Fin (m + 1) => (Fintype.card (ι i.castSucc) : ℝ) ^ 2 *
            (Fintype.card (ι i.succ) : ℝ) ^ 2
        C * (M ^ 2 * Dmax * Real.log (100 * M) * Real.log (8 * M ^ 2 * Dmax / δ) / δ) ≤ (n : ℝ) →
        ∃ P : TomographyProtocol ((j : Fin (m + 2)) → ι j) n,
          ∀ {ρ : Matrix ((j : Fin (m + 2)) → ι j) ((j : Fin (m + 2)) → ι j) ℂ},
            IsMultipartiteQMC ρ →
            (2 : ℝ) / 3 ≤ P.successProb ρ (fun σ => 1 - δ ≤ rootFidelity σ ρ) := by
  refine ⟨100000, by norm_num, ?_⟩
  intro m ι _ _ _ δ hδ n M Dmax hn
  by_cases hδ1 : 1 ≤ δ
  · refine ⟨constantMaxMixedProtocol ((j : Fin (m + 2)) → ι j) n, fun {ρ} hρ => ?_⟩
    have hgood : 1 - δ ≤ rootFidelity (maximallyMixed ((j : Fin (m + 2)) → ι j)) ρ :=
      (by linarith : 1 - δ ≤ 0).trans (rootFidelity_nonneg _ _)
    rw [successProb_constantMaxMixedProtocol hρ.isDensity hgood]; norm_num
  · push Not at hδ1
    set δ₀ : ℝ := δ / (8 * M ^ 2)
    have hM2 : (2 : ℝ) ≤ M := by dsimp only [M]; exact_mod_cast (by omega : 2 ≤ m + 2)
    have hDmax1 : (1 : ℝ) ≤ Dmax := by
      have hle := Finset.le_sup' (f := fun i : Fin (m + 1) =>
          (Fintype.card (ι i.castSucc) : ℝ) ^ 2 * (Fintype.card (ι i.succ) : ℝ) ^ 2)
        (Finset.mem_univ (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)))
      have h1 : (1 : ℝ) ≤ (Fintype.card (ι (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).castSucc) : ℝ) :=
        Nat.one_le_cast.mpr Fintype.card_pos
      have h2 : (1 : ℝ) ≤ (Fintype.card (ι (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).succ) : ℝ) :=
        Nat.one_le_cast.mpr Fintype.card_pos
      have h1sq : (1 : ℝ) ≤
          (Fintype.card (ι (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).castSucc) : ℝ) ^ 2 := by
        nlinarith only [h1]
      have h2sq : (1 : ℝ) ≤
          (Fintype.card (ι (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).succ) : ℝ) ^ 2 := by
        nlinarith only [h2]
      have h12 : (1 : ℝ) ≤
          (Fintype.card (ι (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).castSucc) : ℝ) ^ 2 *
          (Fintype.card (ι (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).succ) : ℝ) ^ 2 := by
        nlinarith only [h1sq, h2sq]
      exact h12.trans hle
    have hδ₀ : 0 < δ₀ := by positivity
    have hsum_δ : ∑ _i : Fin (m + 1), Real.sqrt δ₀ ≤ Real.sqrt δ / (2 * Real.sqrt 2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsqrt : Real.sqrt δ₀ = Real.sqrt δ / (2 * Real.sqrt 2 * M) := by
        dsimp only [δ₀]
        rw [Real.sqrt_div hδ.le, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith),
          show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      rw [hsqrt]
      have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ M := by
        dsimp only [M]; exact_mod_cast (by omega : m + 1 ≤ m + 2)
      calc ((m + 1 : ℕ) : ℝ) * (Real.sqrt δ / (2 * Real.sqrt 2 * M))
          ≤ M * (Real.sqrt δ / (2 * Real.sqrt 2 * M)) :=
            mul_le_mul_of_nonneg_right hm1_le (by positivity)
        _ = Real.sqrt δ / (2 * Real.sqrt 2) := by
            have hM0 : M ≠ 0 := by linarith
            field_simp [hM0]
    set k : ℕ := max 1 (Nat.ceil (Real.log (100 * M) / 2))
    set B : ℝ := 100 * (k : ℝ) * Dmax * Real.log (8 * M ^ 2 * Dmax / δ) / δ₀
    have hlog100M_ge : (2 : ℝ) ≤ Real.log (100 * M) := by
      have hexp2 : Real.exp 2 < 200 := by
        have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      have h := Real.log_le_log (Real.exp_pos 2)
        (hexp2.le.trans (by linarith : (200 : ℝ) ≤ 100 * M))
      rwa [Real.log_exp] at h
    have hk_le : (k : ℝ) ≤ Real.log (100 * M) := by
      have hc : (Nat.ceil (Real.log (100 * M) / 2) : ℝ) < Real.log (100 * M) / 2 + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      have hk_max : (k : ℝ) = max (1 : ℝ) (Nat.ceil (Real.log (100 * M) / 2) : ℝ) := by
        dsimp only [k]; push_cast; rfl
      rw [hk_max, max_le_iff]; constructor <;> linarith
    have hlogD_ge : (1 : ℝ) ≤ Real.log (8 * M ^ 2 * Dmax / δ) := by
      have hge32 : (32 : ℝ) ≤ 8 * M ^ 2 * Dmax / δ := by
        rw [le_div_iff₀ hδ]; nlinarith
      have hexp1 : Real.exp 1 ≤ 32 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have h := Real.log_le_log (Real.exp_pos 1) (hexp1.trans hge32)
      rwa [Real.log_exp] at h
    have hB_nn : 0 ≤ B := by positivity
    set nHalf : ℕ := Nat.ceil B
    have hsum_n : nHalf + nHalf ≤ n := by
      have hceil : (nHalf : ℝ) < B + 1 := Nat.ceil_lt_add_one hB_nn
      have hB_le : B ≤ 800 * (M ^ 2 * Dmax * Real.log (100 * M) *
          Real.log (8 * M ^ 2 * Dmax / δ) / δ) := by
        dsimp only [B, δ₀]
        have h1 : 100 * (k : ℝ) * Dmax * Real.log (8 * M ^ 2 * Dmax / δ) ≤
            100 * Real.log (100 * M) * Dmax * Real.log (8 * M ^ 2 * Dmax / δ) := by
          have : 0 ≤ Dmax * Real.log (8 * M ^ 2 * Dmax / δ) := by positivity
          nlinarith
        have hdiv := div_le_div_of_nonneg_right h1 (show 0 ≤ δ / (8 * M ^ 2) by positivity)
        calc 100 * (k : ℝ) * Dmax * Real.log (8 * M ^ 2 * Dmax / δ) / (δ / (8 * M ^ 2))
            ≤ 100 * Real.log (100 * M) * Dmax * Real.log (8 * M ^ 2 * Dmax / δ) /
                (δ / (8 * M ^ 2)) := hdiv
          _ = 800 * (M ^ 2 * Dmax * Real.log (100 * M) *
                Real.log (8 * M ^ 2 * Dmax / δ) / δ) := by
              field_simp [hδ.ne', (show M ≠ 0 by linarith)]; ring
      have hterm_ge1 : (1 : ℝ) ≤
          M ^ 2 * Dmax * Real.log (100 * M) * Real.log (8 * M ^ 2 * Dmax / δ) / δ := by
        rw [one_le_div hδ]
        have hM4 : (4 : ℝ) ≤ M ^ 2 := by nlinarith only [hM2]
        calc δ ≤ 1 := hδ1.le
          _ ≤ 4 * 1 * 2 * 1 := by norm_num
          _ ≤ M ^ 2 * Dmax * Real.log (100 * M) * Real.log (8 * M ^ 2 * Dmax / δ) := by gcongr
      have hlt : ((nHalf + nHalf : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
      exact le_of_lt (Nat.cast_lt.mp hlt)
    have hpair_bd : ∀ i : Fin (m + 1),
        let d := Fintype.card (ι i.castSucc × ι i.succ)
        100 * (k : ℝ) * (d : ℝ) ^ 2 * Real.log ((d : ℝ) / δ₀) / δ₀ ≤ (nHalf : ℝ) := fun i => by
      intro d
      have hd2_le : (d : ℝ) ^ 2 ≤ Dmax := by
        have h1 := Finset.le_sup' (f := fun j : Fin (m + 1) =>
            (Fintype.card (ι j.castSucc) : ℝ) ^ 2 * (Fintype.card (ι j.succ) : ℝ) ^ 2)
          (Finset.mem_univ i)
        simpa only [d, Fintype.card_prod, Nat.cast_mul, mul_pow] using h1
      have hd_le_Dmax : (d : ℝ) ≤ Dmax := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
        nlinarith
      have hlog_le : Real.log ((d : ℝ) / δ₀) ≤ Real.log (8 * M ^ 2 * Dmax / δ) := by
        refine Real.log_le_log (by positivity) ?_
        dsimp only [δ₀]
        rw [div_div_eq_mul_div, mul_comm (d : ℝ)]
        have h1 : 8 * M ^ 2 * (d : ℝ) ≤ 8 * M ^ 2 * Dmax := by nlinarith
        exact div_le_div_of_nonneg_right h1 hδ.le
      have hle_B : 100 * (k : ℝ) * (d : ℝ) ^ 2 * Real.log ((d : ℝ) / δ₀) / δ₀ ≤ B := by
        dsimp only [B]
        refine div_le_div_of_nonneg_right ?_ hδ₀.le
        have h1 : (d : ℝ) ^ 2 * Real.log ((d : ℝ) / δ₀) ≤
            Dmax * Real.log (8 * M ^ 2 * Dmax / δ) := by
          have hlog_nn : 0 ≤ Real.log ((d : ℝ) / δ₀) := Real.log_nonneg (by
            rw [one_le_div hδ₀]
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
            dsimp only [δ₀]; rw [div_le_iff₀ (by positivity)]; nlinarith)
          exact mul_le_mul hd2_le hlog_le hlog_nn (by positivity)
        have h100k : 0 ≤ 100 * (k : ℝ) := by positivity
        nlinarith
      exact hle_B.trans (Nat.le_ceil B)
    obtain ⟨P, hP⟩ := remark_4_2_multipartite_qmc_tomography_nonuniform ι hδ (fun _ => δ₀)
      (fun _ => hδ₀) hsum_δ hsum_n (fun i _ => hpair_bd i) (fun i _ => hpair_bd i)
    exact ⟨P, fun hρ => (by norm_num : (2 : ℝ) / 3 ≤ 98 / 100).trans (hP hρ)⟩

end Theorem4

end

end Papers.arxiv_2209_02240
