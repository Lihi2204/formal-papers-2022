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

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Papers.arxiv_2209_02240.BuresChiSq
import Papers.arxiv_2209_02240.PetzContinuity
import Papers.arxiv_2209_02240.Prelims
import Papers.arxiv_2209_02240.ProtocolLift
import Papers.arxiv_2209_02240.StateCertification
import Papers.arxiv_2209_02240.StateCertificationLower

/-!
# Sample-Optimal Quantum Markov Chain Certification (Theorem 2)

This module proves **Theorem 2** (`main-2`, `main.tex` L351 & L1131–1184) unconditionally under
standard Lean axioms: the sample complexity of known-state quantum Markov chain certification is
`Θ((d_A + d_C) d_B / δ)` for infidelity `δ` and `Θ((d_A + d_C) d_B / ε²)` for trace distance `ε`.

## Main results

* `Papers.arxiv_2209_02240.theorem_2_qmc_certification_upper_infidelity`: `O((d_A + d_C) d_B / δ)`
  upper bound for infidelity certification of any known QMC `σ`.
* `Papers.arxiv_2209_02240.theorem_2_qmc_certification_upper_trace`: `O((d_A + d_C) d_B / ε²)`
  upper bound for trace-norm (and trace-distance) certification of any known QMC `σ`.
* `Papers.arxiv_2209_02240.theorem_2_qmc_certification_lower_infidelity`: `Ω((d_A + d_C) d_B / δ)`
  matching lower bound for infidelity certification against the maximally mixed QMC.
* `Papers.arxiv_2209_02240.theorem_2_qmc_certification_lower_trace`: `Ω((d_A + d_C) d_B / ε²)`
  matching lower bound for trace-distance (and trace-norm) certification.
-/

namespace Papers.arxiv_2209_02240

open Matrix ComplexOrder Cslib.Quantum
open scoped MatrixOrder BigOperators Kronecker ComplexConjugate

public section

section CertificationHelpers

/-- Fidelity is preserved under tensoring both arguments with the maximally mixed state
`I_κ / |κ|`. -/
private theorem rootFidelity_kronecker_maxMixed {α κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {ρ σ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    let m : Matrix κ κ ℂ := ((Fintype.card κ : ℂ)⁻¹) • (1 : Matrix κ κ ℂ)
    rootFidelity (ρ ⊗ₖ m) (σ ⊗ₖ m) = rootFidelity ρ σ := by
  intro m
  have hk_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hk_ne : (Fintype.card κ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm_d : IsDensityMatrix m := by
    refine ⟨?_, ?_⟩
    · have heq : m = ((Fintype.card κ : ℝ)⁻¹ : ℝ) • (1 : Matrix κ κ ℂ) := by
        ext i j; simp [m, Complex.real_smul]
      rw [heq]; exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr hk_pos.le)
    · simp only [m, trace_smul, trace_one, smul_eq_mul, inv_mul_cancel₀ hk_ne]
  have hle : rootFidelity (ρ ⊗ₖ m) (σ ⊗ₖ m) ≤ rootFidelity ρ σ := by
    have hpt := rootFidelity_le_partialTraceRight (hρ.posSemidef.kronecker hm_d.posSemidef)
      (hσ.posSemidef.kronecker hm_d.posSemidef)
    have hpt_eq : ∀ X : Matrix α α ℂ, partialTraceRight (X ⊗ₖ m) = X := fun X => by
      ext i j
      simp only [partialTraceRight_apply, kroneckerMap_apply, m, Matrix.smul_apply,
        Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      field_simp [hk_ne]
    rwa [hpt_eq ρ, hpt_eq σ] at hpt
  have hge : rootFidelity ρ σ ≤ rootFidelity (ρ ⊗ₖ m) (σ ⊗ₖ m) := by
    have hsρ : CFC.sqrt (ρ ⊗ₖ m) =
        CFC.sqrt ρ ⊗ₖ ((Real.sqrt (Fintype.card κ : ℝ)⁻¹ : ℂ) • (1 : Matrix κ κ ℂ)) := by
      have hsM : ((Real.sqrt (Fintype.card κ : ℝ)⁻¹ : ℂ) • (1 : Matrix κ κ ℂ)).PosSemidef := by
        have heq : ((Real.sqrt (Fintype.card κ : ℝ)⁻¹ : ℂ) • (1 : Matrix κ κ ℂ)) =
            (Real.sqrt (Fintype.card κ : ℝ)⁻¹ : ℝ) • (1 : Matrix κ κ ℂ) := by
          ext i j; simp [Complex.real_smul]
        rw [heq]; exact Matrix.PosSemidef.one.smul (Real.sqrt_nonneg _)
      refine (CFC.sqrt_eq_iff _ _ (hρ.posSemidef.kronecker hm_d.posSemidef).nonneg
        ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).kronecker hsM).nonneg).mpr ?_
      rw [← Matrix.mul_kronecker_mul, CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (inv_nonneg.mpr hk_pos.le)]
      push_cast; rfl
    have hsσ : CFC.sqrt (σ ⊗ₖ m) =
        CFC.sqrt σ ⊗ₖ ((Real.sqrt (Fintype.card κ : ℝ)⁻¹ : ℂ) • (1 : Matrix κ κ ℂ)) := by
      have hsM : ((Real.sqrt (Fintype.card κ : ℝ)⁻¹ : ℂ) • (1 : Matrix κ κ ℂ)).PosSemidef := by
        have heq : ((Real.sqrt (Fintype.card κ : ℝ)⁻¹ : ℂ) • (1 : Matrix κ κ ℂ)) =
            (Real.sqrt (Fintype.card κ : ℝ)⁻¹ : ℝ) • (1 : Matrix κ κ ℂ) := by
          ext i j; simp [Complex.real_smul]
        rw [heq]; exact Matrix.PosSemidef.one.smul (Real.sqrt_nonneg _)
      refine (CFC.sqrt_eq_iff _ _ (hσ.posSemidef.kronecker hm_d.posSemidef).nonneg
        ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).kronecker hsM).nonneg).mpr ?_
      rw [← Matrix.mul_kronecker_mul, CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (inv_nonneg.mpr hk_pos.le)]
      push_cast; rfl
    obtain ⟨U, hU, hmax, _⟩ := Matrix.traceNorm_eq_max_re_trace (CFC.sqrt ρ * CFC.sqrt σ)
    have hU_kr : (U ⊗ₖ (1 : Matrix κ κ ℂ)) ∈ Matrix.unitaryGroup (α × κ) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      change (U ⊗ₖ (1 : Matrix κ κ ℂ)) * (U ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ = 1
      rw [Matrix.conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul]
      have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
      rw [hUU, Matrix.one_kronecker_one]
    obtain ⟨_, _, hmax2, hle_tr_fn⟩ :=
      Matrix.traceNorm_eq_max_re_trace (CFC.sqrt (ρ ⊗ₖ m) * CFC.sqrt (σ ⊗ₖ m))
    have hle_tr := (hle_tr_fn (U ⊗ₖ (1 : Matrix κ κ ℂ)) hU_kr).trans_eq hmax2
    have hprod : (U ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ * (CFC.sqrt (ρ ⊗ₖ m) * CFC.sqrt (σ ⊗ₖ m)) =
        (Uᴴ * (CFC.sqrt ρ * CFC.sqrt σ)) ⊗ₖ m := by
      rw [hsρ, hsσ, Matrix.conjTranspose_kronecker, conjTranspose_one,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (inv_nonneg.mpr hk_pos.le)]
      push_cast; rfl
    have htr : ((U ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ * (CFC.sqrt (ρ ⊗ₖ m) * CFC.sqrt (σ ⊗ₖ m))).trace.re =
        rootFidelity ρ σ := by
      rw [hprod, Matrix.trace_kronecker, hm_d.trace_eq_one, mul_one, hmax]
      rfl
    change rootFidelity ρ σ ≤ (CFC.sqrt (ρ ⊗ₖ m) * CFC.sqrt (σ ⊗ₖ m)).traceNorm
    rw [← htr]
    exact hle_tr
  exact le_antisymm hle hge

/-- Trace distance is preserved under tensoring both arguments with `I_κ / |κ|`. -/
private theorem traceDistance_kronecker_maxMixed {α κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] (ρ σ : Matrix α α ℂ) :
    let m : Matrix κ κ ℂ := ((Fintype.card κ : ℂ)⁻¹) • (1 : Matrix κ κ ℂ)
    traceDistance (ρ ⊗ₖ m) (σ ⊗ₖ m) = traceDistance ρ σ := by
  intro m
  have hk_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hk_ne : (Fintype.card κ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm_d : IsDensityMatrix m := by
    refine ⟨?_, ?_⟩
    · have heq : m = ((Fintype.card κ : ℝ)⁻¹ : ℝ) • (1 : Matrix κ κ ℂ) := by
        ext i j; simp [m, Complex.real_smul]
      rw [heq]; exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr hk_pos.le)
    · simp only [m, trace_smul, trace_one, smul_eq_mul, inv_mul_cancel₀ hk_ne]
  have hdiff : ρ ⊗ₖ m - σ ⊗ₖ m = (ρ - σ) ⊗ₖ m := by
    ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩; simp [kroneckerMap_apply]; ring
  have htn_eq : ((ρ - σ) ⊗ₖ m).traceNorm = (ρ - σ).traceNorm := by
    have hle : ((ρ - σ) ⊗ₖ m).traceNorm ≤ (ρ - σ).traceNorm := by
      have hm_tn : m.traceNorm = 1 := by
        unfold Matrix.traceNorm
        rw [hm_d.posSemidef.isHermitian.eq, CFC.sqrt_mul_self _ hm_d.posSemidef.nonneg,
          hm_d.trace_eq_one, Complex.one_re]
      -- Upper bound via Kraus-free spectral/unitary characterization: Tr(Vᴴ ((ρ-σ)⊗m))
      obtain ⟨U, hU, hmax, _⟩ := Matrix.traceNorm_eq_max_re_trace ((ρ - σ) ⊗ₖ m)
      rw [← hmax]
      -- Use traceNorm_kronecker_le via unitary blocks U_{·, k; ·, k}
      have hbd : ∀ k : κ,
          (Matrix.of (fun a₁ a₂ : α => U (a₁, k) (a₂, k))ᴴ * (ρ - σ)).trace.re ≤
            (ρ - σ).traceNorm := fun k => by
        set Bk : Matrix α α ℂ := Matrix.of fun a₁ a₂ : α => U (a₁, k) (a₂, k)
        let Vk : Matrix α (α × κ) ℂ := Matrix.of fun a p => if p = (a, k) then 1 else 0
        let Wk : Matrix (α × κ) α ℂ := U * Vkᴴ
        have hblk : Bk = Vk * Wk := by
          ext a₁ a₂
          simp only [Bk, Matrix.mul_apply, Wk, Vk, conjTranspose_apply, of_apply,
            Fintype.sum_prod_type, Prod.mk.injEq]
          rw [Finset.sum_eq_single a₁]
          · rw [Finset.sum_eq_single k]
            · simp only [true_and, ↓reduceIte, one_mul]
              rw [Finset.sum_eq_single a₂]
              · rw [Finset.sum_eq_single k]
                · simp
                · intro k' _ hk'; simp [hk']
                · simp
              · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [ha']
              · simp
            · intro k' _ hk'; simp [hk']
            · simp
          · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [ha']
          · simp
        change (Bkᴴ * (ρ - σ)).trace.re ≤ (ρ - σ).traceNorm
        rw [hblk, conjTranspose_mul]
        have hVk_iso : (Vkᴴ)ᴴ * Vkᴴ = 1 := by
          rw [conjTranspose_conjTranspose]
          ext a₁ a₂
          simp only [Matrix.mul_apply, conjTranspose_apply, Vk, of_apply, Matrix.one_apply,
            Fintype.sum_prod_type, Prod.mk.injEq]
          rw [Finset.sum_eq_single a₁]
          · rw [Finset.sum_eq_single k]
            · simp
            · intro k' _ hk'; simp [hk']
            · simp
          · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [ha']
          · simp
        have hcyc : (Wkᴴ * Vkᴴ * (ρ - σ)).trace =
            (Uᴴ * (Vkᴴ * (ρ - σ) * Vk)).trace := by
          have h1 : Wkᴴ = Vk * Uᴴ := by
            simp only [Wk, conjTranspose_mul, conjTranspose_conjTranspose]
          rw [h1]
          calc (Vk * Uᴴ * Vkᴴ * (ρ - σ)).trace
              = (Vk * (Uᴴ * (Vkᴴ * (ρ - σ)))).trace := by simp only [Matrix.mul_assoc]
            _ = (Uᴴ * (Vkᴴ * (ρ - σ)) * Vk).trace := Matrix.trace_mul_comm _ _
            _ = (Uᴴ * (Vkᴴ * (ρ - σ) * Vk)).trace := by simp only [Matrix.mul_assoc]
        rw [hcyc]
        obtain ⟨_, _, hmax2, hle_tr_fn⟩ := Matrix.traceNorm_eq_max_re_trace (Vkᴴ * (ρ - σ) * Vk)
        have h1 := (hle_tr_fn U hU).trans_eq hmax2
        have h2 : (Vkᴴ * (ρ - σ) * Vk).traceNorm = (ρ - σ).traceNorm := by
          simpa only [conjTranspose_conjTranspose] using
            Matrix.traceNorm_isometry_conj hVk_iso (ρ - σ)
        rw [← h2]
        exact h1
      have hsum : (Uᴴ * ((ρ - σ) ⊗ₖ m)).trace.re =
          (Fintype.card κ : ℝ)⁻¹ *
            ∑ k : κ, (Matrix.of (fun a₁ a₂ : α => U (a₁, k) (a₂, k))ᴴ * (ρ - σ)).trace.re := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
          kroneckerMap_apply, m, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Fintype.sum_prod_type, Complex.re_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, mul_one]
          have h1 : star (U (a₂, k) (a₁, k)) * ((ρ - σ) a₂ a₁ * (Fintype.card κ : ℂ)⁻¹) =
              (((Fintype.card κ : ℝ)⁻¹ : ℝ) : ℂ) * (star (U (a₂, k) (a₁, k)) * (ρ - σ) a₂ a₁) := by
            push_cast; ring
          rw [h1, Complex.re_ofReal_mul]
          rfl
        · intro k' _ hk'; simp [hk']
        · simp
      rw [hsum]
      calc (Fintype.card κ : ℝ)⁻¹ *
              ∑ k : κ, (Matrix.of (fun a₁ a₂ : α => U (a₁, k) (a₂, k))ᴴ * (ρ - σ)).trace.re
          ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ _k : κ, (ρ - σ).traceNorm :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hbd k)
              (inv_nonneg.mpr hk_pos.le)
        _ = (ρ - σ).traceNorm := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp [hk_pos.ne']
    have hge : (ρ - σ).traceNorm ≤ ((ρ - σ) ⊗ₖ m).traceNorm := by
      have hpt : partialTraceRight ((ρ - σ) ⊗ₖ m) = ρ - σ := by
        ext i j
        simp only [partialTraceRight_apply, kroneckerMap_apply, m, Matrix.smul_apply,
          Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        field_simp [hk_ne]
      have h := traceNorm_partialTraceRight_le ((ρ - σ) ⊗ₖ m)
      rwa [hpt] at h
    exact le_antisymm hle hge
  simp only [traceDistance, hdiff, htn_eq]

end CertificationHelpers

/-! ### Theorem 2 (`main-2`): Sample-Optimal QMC Certification -/

section Theorem2

/-- **Theorem 2 (`main-2`, infidelity upper bound)** (`main.tex` L351 & L1131–1158):
`O((d_A + d_C) d_B / δ)` copies suffice to certify whether an unknown quantum Markov chain `ρ`
equals a known quantum Markov chain `σ` or satisfies `F(ρ, σ) < 1 - δ`. -/
theorem theorem_2_qmc_certification_upper_infidelity :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A B C_sys : Type) [Fintype A] [Fintype B] [Fintype C_sys]
        [DecidableEq A] [DecidableEq B] [DecidableEq C_sys]
        [Nonempty A] [Nonempty B] [Nonempty C_sys]
        {δ : ℝ}, 0 < δ → ∀ {n : ℕ},
        let dA : ℝ := Fintype.card A
        let dB : ℝ := Fintype.card B
        let dC : ℝ := Fintype.card C_sys
        C * ((dA + dC) * dB / δ) ≤ (n : ℝ) →
        ∀ {σ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ}, IsQuantumMarkovChain σ →
          ∃ M : CertificationProtocol (A × B × C_sys) n,
            (2 : ℝ) / 3 ≤ acceptProb M σ ∧
            ∀ {ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ}, IsQuantumMarkovChain ρ →
              rootFidelity ρ σ < 1 - δ → acceptProb M ρ ≤ (1 : ℝ) / 3 := by
  refine ⟨300000, by norm_num, ?_⟩
  intro A B C_sys _ _ _ _ _ _ _ _ _ δ hδ n dA dB dC hn σ hσ
  by_cases hδ1 : 1 < δ
  · refine ⟨alwaysAcceptPOVM (A × B × C_sys) n, ?_, ?_⟩
    · rw [acceptProb_alwaysAcceptPOVM n hσ.isDensity]; norm_num
    · intro ρ _ hfar; exfalso; linarith [rootFidelity_nonneg ρ σ]
  · push Not at hδ1
    set δ' : ℝ := δ / 100
    have hδ' : 0 < δ' := by positivity
    set η : ℝ := 1 / 6
    have hη : 0 < η := by norm_num
    have hη1 : η ≤ 1 := by norm_num
    set dAB : ℕ := Fintype.card (A × B)
    set dBC : ℕ := Fintype.card (B × C_sys)
    have hdAB_pos : 1 ≤ dAB := Fintype.card_pos
    have hdBC_pos : 1 ≤ dBC := Fintype.card_pos
    have hdAB_r : (dAB : ℝ) = dA * dB := by simp [dAB, dA, dB]
    have hdBC_r : (dBC : ℝ) = dB * dC := by simp [dBC, dB, dC]
    set n₁ : ℕ := Nat.ceil (400 * (dAB : ℝ) / (η * δ'))
    set n₂ : ℕ := Nat.ceil (400 * (dBC : ℝ) / (η * δ'))
    have hsum_le : n₁ + n₂ ≤ n := by
      have h1 : (n₁ : ℝ) < 400 * (dAB : ℝ) / (η * δ') + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (n₂ : ℝ) < 400 * (dBC : ℝ) / (η * δ') + 1 := Nat.ceil_lt_add_one (by positivity)
      have hsum_eq : 400 * (dAB : ℝ) / (η * δ') + 400 * (dBC : ℝ) / (η * δ') =
          240000 * ((dA + dC) * dB / δ) := by
        rw [hdAB_r, hdBC_r]; dsimp only [η, δ']; field_simp [hδ.ne']; ring
      have hdA1 : (1 : ℝ) ≤ dA := Nat.one_le_cast.mpr Fintype.card_pos
      have hdB1 : (1 : ℝ) ≤ dB := Nat.one_le_cast.mpr Fintype.card_pos
      have hdC1 : (1 : ℝ) ≤ dC := Nat.one_le_cast.mpr Fintype.card_pos
      have hterm_ge1 : (1 : ℝ) ≤ (dA + dC) * dB / δ := by rw [one_le_div hδ]; nlinarith
      have hlt : ((n₁ + n₂ : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
      exact le_of_lt (Nat.cast_lt.mp hlt)
    let eAB : A × B ≃ Fin dAB := Fintype.equivFin (A × B)
    let eBC : B × C_sys ≃ Fin dBC := Fintype.equivFin (B × C_sys)
    let eC : A × B × C_sys ≃ (A × B) × C_sys := (Equiv.prodAssoc A B C_sys).symm
    let eA : A × B × C_sys ≃ (B × C_sys) × A := Equiv.prodComm A (B × C_sys)
    have hσAB_d : IsDensityMatrix (Matrix.reindex eAB eAB (partialTraceC σ)) :=
      isDensityMatrix_reindex eAB (isDensityMatrix_partialTraceC hσ.isDensity)
    have hσBC_d : IsDensityMatrix (Matrix.reindex eBC eBC (partialTraceA σ)) :=
      isDensityMatrix_reindex eBC (isDensityMatrix_partialTraceA hσ.isDensity)
    obtain ⟨M₁, hM₁_comp, hM₁_sound⟩ :=
      certification_upper_infidelity_general hdAB_pos hδ' hη hη1 (Nat.le_ceil _) hσAB_d
    obtain ⟨M₂, hM₂_comp, hM₂_sound⟩ :=
      certification_upper_infidelity_general hdBC_pos hδ' hη hη1 (Nat.le_ceil _) hσBC_d
    let L₁ : CertificationProtocol (A × B × C_sys) n₁ :=
      marginalLiftPOVM eC (reindexCopiesPOVM eAB M₁)
    let L₂ : CertificationProtocol (A × B × C_sys) n₂ :=
      marginalLiftPOVM eA (reindexCopiesPOVM eBC M₂)
    let M : CertificationProtocol (A × B × C_sys) n :=
      padCertificationPOVM (combineCertificationPOVM L₁ L₂) hsum_le
    have hL₁_prob : ∀ ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ,
        acceptProb L₁ ρ = acceptProb M₁ (Matrix.reindex eAB eAB (partialTraceC ρ)) := fun ρ => by
      have hptC : partialTraceRight (Matrix.reindex eC eC ρ) = partialTraceC ρ := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp [partialTraceC_eq, partialTraceRight_apply, Matrix.reindex_apply, eC]
      change (marginalLiftPOVM eC (reindexCopiesPOVM eAB M₁)).densityProb
          (tensorPowerState n₁ ρ) true =
        M₁.densityProb (tensorPowerState n₁ (Matrix.reindex eAB eAB (partialTraceC ρ))) true
      rw [densityProb_marginalLiftPOVM, densityProb_reindexCopiesPOVM, hptC]
    have hL₂_prob : ∀ ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ,
        acceptProb L₂ ρ = acceptProb M₂ (Matrix.reindex eBC eBC (partialTraceA ρ)) := fun ρ => by
      have hptA : partialTraceRight (Matrix.reindex eA eA ρ) = partialTraceA ρ := by
        ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
        simp [partialTraceA_eq, partialTraceLeft_apply, partialTraceRight_apply,
          Matrix.reindex_apply,
          eA]
      change (marginalLiftPOVM eA (reindexCopiesPOVM eBC M₂)).densityProb
          (tensorPowerState n₂ ρ) true =
        M₂.densityProb (tensorPowerState n₂ (Matrix.reindex eBC eBC (partialTraceA ρ))) true
      rw [densityProb_marginalLiftPOVM, densityProb_reindexCopiesPOVM, hptA]
    refine ⟨M, ?_, ?_⟩
    · rw [acceptProb_padCertificationPOVM _ hsum_le hσ.isDensity,
        acceptProb_combineCertificationPOVM L₁ L₂ hσ.isDensity, hL₁_prob, hL₂_prob]
      have h1 : (5 : ℝ) / 6 ≤ acceptProb M₁ (Matrix.reindex eAB eAB (partialTraceC σ)) := by
        dsimp only [η] at hM₁_comp; linarith
      have h2 : (5 : ℝ) / 6 ≤ acceptProb M₂ (Matrix.reindex eBC eBC (partialTraceA σ)) := by
        dsimp only [η] at hM₂_comp; linarith
      nlinarith
    · intro ρ hρ hfar
      rw [acceptProb_padCertificationPOVM _ hsum_le hρ.isDensity,
        acceptProb_combineCertificationPOVM L₁ L₂ hρ.isDensity, hL₁_prob, hL₂_prob]
      have hρAB_d : IsDensityMatrix (Matrix.reindex eAB eAB (partialTraceC ρ)) :=
        isDensityMatrix_reindex eAB (isDensityMatrix_partialTraceC hρ.isDensity)
      have hρBC_d : IsDensityMatrix (Matrix.reindex eBC eBC (partialTraceA ρ)) :=
        isDensityMatrix_reindex eBC (isDensityMatrix_partialTraceA hρ.isDensity)
      have hor : rootFidelity (partialTraceC ρ) (partialTraceC σ) < 1 - δ' ∨
          rootFidelity (partialTraceA ρ) (partialTraceA σ) < 1 - δ' := by
        by_contra hboth
        push Not at hboth
        rcases hboth with ⟨hF1, hF2⟩
        have hF3 : 1 - δ' ≤ rootFidelity (marginalB ρ) (marginalB σ) := by
          rw [marginalB_eq, marginalB_eq]
          exact hF2.trans (rootFidelity_le_partialTraceRight
            (isDensityMatrix_partialTraceA hρ.isDensity).posSemidef
            (isDensityMatrix_partialTraceA hσ.isDensity).posSemidef)
        have hcor := corollary_3_7_qmc_fidelity hρ hσ hF1 hF2 hF3
        have hsq : (Real.sqrt δ' + Real.sqrt δ' + Real.sqrt δ') ^ 2 = 9 * δ' := by
          have h1 : (Real.sqrt δ' + Real.sqrt δ' + Real.sqrt δ') ^ 2 = 9 * Real.sqrt δ' ^ 2 := by
            ring
          rw [h1, Real.sq_sqrt hδ'.le]
        rw [hsq] at hcor
        dsimp only [δ'] at hcor
        linarith
      rcases hor with hbad1 | hbad2
      · have hbad1' : rootFidelity (Matrix.reindex eAB eAB (partialTraceC ρ))
            (Matrix.reindex eAB eAB (partialTraceC σ)) < 1 - δ' := by
          rwa [rootFidelity_reindex eAB (isDensityMatrix_partialTraceC hρ.isDensity).posSemidef
            (isDensityMatrix_partialTraceC hσ.isDensity).posSemidef]
        have hs1 := hM₁_sound hρAB_d hbad1'
        have hs2_le := acceptProb_le_one M₂ hρBC_d
        have hs1_nn := acceptProb_nonneg M₁ hρAB_d
        have hs2_nn := acceptProb_nonneg M₂ hρBC_d
        dsimp only [η] at hs1; nlinarith
      · have hbad2' : rootFidelity (Matrix.reindex eBC eBC (partialTraceA ρ))
            (Matrix.reindex eBC eBC (partialTraceA σ)) < 1 - δ' := by
          rwa [rootFidelity_reindex eBC (isDensityMatrix_partialTraceA hρ.isDensity).posSemidef
            (isDensityMatrix_partialTraceA hσ.isDensity).posSemidef]
        have hs2 := hM₂_sound hρBC_d hbad2'
        have hs1_le := acceptProb_le_one M₁ hρAB_d
        have hs1_nn := acceptProb_nonneg M₁ hρAB_d
        have hs2_nn := acceptProb_nonneg M₂ hρBC_d
        dsimp only [η] at hs2; nlinarith

/-- **Theorem 2 (`main-2`, trace-distance/trace-norm upper bound)** (`main.tex` L351 & L1160–1164):
`O((d_A + d_C) d_B / ε²)` copies suffice to certify whether an unknown quantum Markov chain `ρ`
equals a known quantum Markov chain `σ` or satisfies `‖ρ - σ‖₁ > ε` (in particular
`traceDistance ρ σ > ε`). -/
theorem theorem_2_qmc_certification_upper_trace :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A B C_sys : Type) [Fintype A] [Fintype B] [Fintype C_sys]
        [DecidableEq A] [DecidableEq B] [DecidableEq C_sys]
        [Nonempty A] [Nonempty B] [Nonempty C_sys]
        {ε : ℝ}, 0 < ε → ∀ {n : ℕ},
        let dA : ℝ := Fintype.card A
        let dB : ℝ := Fintype.card B
        let dC : ℝ := Fintype.card C_sys
        C * ((dA + dC) * dB / ε ^ 2) ≤ (n : ℝ) →
        ∀ {σ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ}, IsQuantumMarkovChain σ →
          ∃ M : CertificationProtocol (A × B × C_sys) n,
            (2 : ℝ) / 3 ≤ acceptProb M σ ∧
            ∀ {ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ}, IsQuantumMarkovChain ρ →
              ε < (ρ - σ).traceNorm → acceptProb M ρ ≤ (1 : ℝ) / 3 := by
  obtain ⟨C₀, hC₀, hup⟩ := theorem_2_qmc_certification_upper_infidelity
  refine ⟨8 * C₀, by positivity, ?_⟩
  intro A B C_sys _ _ _ _ _ _ _ _ _ ε hε n dA dB dC hn σ hσ
  by_cases hε2 : 2 < ε
  · refine ⟨alwaysAcceptPOVM (A × B × C_sys) n, ?_, ?_⟩
    · rw [acceptProb_alwaysAcceptPOVM n hσ.isDensity]; norm_num
    · intro ρ hρ hfar
      exfalso
      have htri : (ρ - σ).traceNorm ≤ ρ.traceNorm + σ.traceNorm := by
        rw [sub_eq_add_neg]
        exact (Matrix.traceNorm_add_le _ _).trans_eq (by rw [Matrix.traceNorm_neg])
      have h1 : ρ.traceNorm = 1 := by
        unfold Matrix.traceNorm
        rw [hρ.isDensity.posSemidef.isHermitian.eq,
          CFC.sqrt_mul_self _ hρ.isDensity.posSemidef.nonneg, hρ.isDensity.trace_eq_one,
          Complex.one_re]
      have h2 : σ.traceNorm = 1 := by
        unfold Matrix.traceNorm
        rw [hσ.isDensity.posSemidef.isHermitian.eq,
          CFC.sqrt_mul_self _ hσ.isDensity.posSemidef.nonneg, hσ.isDensity.trace_eq_one,
          Complex.one_re]
      linarith
  · push Not at hε2
    have hδ : 0 < ε ^ 2 / 8 := by positivity
    have hn' : C₀ * ((dA + dC) * dB / (ε ^ 2 / 8)) ≤ (n : ℝ) := by
      have : C₀ * ((dA + dC) * dB / (ε ^ 2 / 8)) = 8 * C₀ * ((dA + dC) * dB / ε ^ 2) := by ring
      linarith
    obtain ⟨M, hcomp, hsound⟩ := hup A B C_sys hδ hn' hσ
    refine ⟨M, hcomp, fun {ρ} hρ hfar => hsound hρ ?_⟩
    have hfg := lemma_2_1_b_repaired hρ.isDensity hσ.isDensity
    have hsq : ε ^ 2 / 4 < (ρ - σ).traceNorm ^ 2 / 4 := by
      have h1 : ε ^ 2 < (ρ - σ).traceNorm ^ 2 := pow_lt_pow_left₀ hfar hε.le (by norm_num)
      linarith
    have hF2 : rootFidelity ρ σ ^ 2 < 1 - ε ^ 2 / 4 := by linarith
    have h1m : 0 < 1 - ε ^ 2 / 8 := by nlinarith
    have hsq_le : 1 - ε ^ 2 / 4 ≤ (1 - ε ^ 2 / 8) ^ 2 := by nlinarith [sq_nonneg (ε ^ 2)]
    nlinarith [rootFidelity_nonneg ρ σ]

/-- **Theorem 2 (`main-2`, infidelity lower bound)** (`main.tex` L351 & L1166–1183):
for every non-trivial tripartite system (`2 ≤ d_A d_B d_C`) and `0 < δ ≤ 1 / 720000`, there exists
a known quantum Markov chain `σ` (namely `I_{ABC} / (d_A d_B d_C)`) such that any certification
protocol distinguishing `ρ = σ` from quantum Markov chains `ρ` with `F(ρ, σ) < 1 - δ` requires
`Ω((d_A + d_C) d_B / δ)` copies. -/
theorem theorem_2_qmc_certification_lower_infidelity :
    ∃ c : ℝ, 0 < c ∧
      ∀ (A B C_sys : Type) [Fintype A] [Fintype B] [Fintype C_sys]
        [DecidableEq A] [DecidableEq B] [DecidableEq C_sys]
        [Nonempty A] [Nonempty B] [Nonempty C_sys]
        (_hcard : 2 ≤ Fintype.card (A × B × C_sys))
        {δ : ℝ}, 0 < δ → δ ≤ 1 / 720000 →
        ∃ σ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ, IsQuantumMarkovChain σ ∧
          ∀ {n : ℕ} (M : CertificationProtocol (A × B × C_sys) n),
            (2 : ℝ) / 3 ≤ acceptProb M σ →
            (∀ {ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ}, IsQuantumMarkovChain ρ →
              rootFidelity ρ σ < 1 - δ → acceptProb M ρ ≤ (1 : ℝ) / 3) →
            let dA : ℝ := Fintype.card A
            let dB : ℝ := Fintype.card B
            let dC : ℝ := Fintype.card C_sys
            c * ((dA + dC) * dB / δ) ≤ (n : ℝ) := by
  refine ⟨1 / 20000, by norm_num, ?_⟩
  intro A B C_sys _ _ _ _ _ _ _ _ _ hcard2 δ hδ hδ_le
  let dAB : ℕ := Fintype.card (A × B)
  let dBC : ℕ := Fintype.card (B × C_sys)
  let eAB : A × B ≃ Fin dAB := Fintype.equivFin (A × B)
  let eBC : B × C_sys ≃ Fin dBC := Fintype.equivFin (B × C_sys)
  let eC : A × B × C_sys ≃ (A × B) × C_sys := (Equiv.prodAssoc A B C_sys).symm
  let eA : A × B × C_sys ≃ (B × C_sys) × A := Equiv.prodComm A (B × C_sys)
  let σAB : Matrix (A × B) (A × B) ℂ := ((dAB : ℂ)⁻¹) • (1 : Matrix (A × B) (A × B) ℂ)
  let σBC : Matrix (B × C_sys) (B × C_sys) ℂ :=
    ((dBC : ℂ)⁻¹) • (1 : Matrix (B × C_sys) (B × C_sys) ℂ)
  let σ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ := embedABProdMaxMixed (C := C_sys) σAB
  have hdAB_pos : (0 : ℝ) < (dAB : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdBC_pos : (0 : ℝ) < (dBC : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdAB_ne : (dAB : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdBC_ne : (dBC : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hσAB_d : IsDensityMatrix σAB := by
    refine ⟨?_, ?_⟩
    · have heq : σAB = ((dAB : ℝ)⁻¹ : ℝ) • (1 : Matrix (A × B) (A × B) ℂ) := by
        ext i j; simp [σAB, Complex.real_smul]
      rw [heq]; exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr hdAB_pos.le)
    · simp only [σAB, trace_smul, trace_one, smul_eq_mul, dAB, inv_mul_cancel₀ hdAB_ne]
  have hσBC_d : IsDensityMatrix σBC := by
    refine ⟨?_, ?_⟩
    · have heq : σBC = ((dBC : ℝ)⁻¹ : ℝ) • (1 : Matrix (B × C_sys) (B × C_sys) ℂ) := by
        ext i j; simp [σBC, Complex.real_smul]
      rw [heq]; exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr hdBC_pos.le)
    · simp only [σBC, trace_smul, trace_one, smul_eq_mul, dBC, inv_mul_cancel₀ hdBC_ne]
  have hσ_eq_BC : σ = embedBCProdMaxMixed (A := A) σBC := by
    change embedABProdMaxMixed (C := C_sys) σAB = embedBCProdMaxMixed (A := A) σBC
    rw [embedABProdMaxMixed_eq_reindex, embedBCProdMaxMixed_eq_reindex]
    ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, kroneckerMap_apply, σAB, σBC,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq, dAB, dBC, Fintype.card_prod,
      Nat.cast_mul]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hc : c₁ = c₂ <;>
      simp [ha, hb, hc]; ring
  refine ⟨σ, isQuantumMarkovChain_embedABProdMaxMixed hσAB_d, fun {n} M hacc hrej => ?_⟩
  dsimp only
  have hAB_lb : 2 ≤ dAB → (dAB : ℝ) / (10000 * δ) ≤ (n : ℝ) := fun hd2 => by
    let M_ab : CertificationProtocol (Fin dAB) n :=
      reindexCopiesPOVM eAB.symm (pullbackProdMaxMixedPOVM eC M)
    have hprob : ∀ τ : Matrix (Fin dAB) (Fin dAB) ℂ,
        acceptProb M_ab τ =
          acceptProb M (embedABProdMaxMixed (C := C_sys) (Matrix.reindex eAB.symm eAB.symm τ)) := by
      intro τ
      rw [acceptProb_eq]
      simp only [M_ab, densityProb_reindexCopiesPOVM, densityProb_pullbackProdMaxMixedPOVM]
      congr 2
      have h1 : Matrix.reindex eC.symm eC.symm
            (Matrix.reindex eAB.symm eAB.symm τ ⊗ₖ
              (((Fintype.card C_sys : ℂ)⁻¹) • (1 : Matrix C_sys C_sys ℂ))) =
          embedABProdMaxMixed (C := C_sys) (Matrix.reindex eAB.symm eAB.symm τ) := by
        rw [embedABProdMaxMixed_eq_reindex]; rfl
      exact h1
    have hre_mm : Matrix.reindex eAB.symm eAB.symm
          (((dAB : ℂ)⁻¹) • (1 : Matrix (Fin dAB) (Fin dAB) ℂ)) = σAB := by
      ext x y
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
        σAB, smul_eq_mul, Equiv.symm_symm, eAB.injective.eq_iff]
    refine lemma_2_4_certification_lower_maximallyMixed_infidelity hd2 hδ hδ_le M_ab ?_ ?_
    · rw [hprob, hre_mm]; exact hacc
    · intro ρ hρ hfar
      rw [hprob]
      have hρ' := isDensityMatrix_reindex eAB.symm hρ
      refine hrej (isQuantumMarkovChain_embedABProdMaxMixed hρ') ?_
      have hfid : rootFidelity (embedABProdMaxMixed (C :=
        C_sys) (Matrix.reindex eAB.symm eAB.symm ρ))
            σ = rootFidelity ρ (((dAB : ℂ)⁻¹) • (1 : Matrix (Fin dAB) (Fin dAB) ℂ)) := by
        rw [embedABProdMaxMixed_eq_reindex, show σ = embedABProdMaxMixed (C := C_sys) σAB from rfl,
          embedABProdMaxMixed_eq_reindex, rootFidelity_reindex,
          rootFidelity_kronecker_maxMixed hρ' hσAB_d, ← hre_mm,
          rootFidelity_reindex eAB.symm hρ.posSemidef]
        · have heq : (((dAB : ℂ)⁻¹) • (1 : Matrix (Fin dAB) (Fin dAB) ℂ)) =
              ((dAB : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin dAB) (Fin dAB) ℂ) := by
            ext i j; simp [Complex.real_smul]
          rw [heq]; exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr hdAB_pos.le)
        · exact hρ'.posSemidef.kronecker (by
            have hc_pos : (0 : ℝ) < (Fintype.card C_sys : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
            have heq : (((Fintype.card C_sys : ℂ)⁻¹) • (1 : Matrix C_sys C_sys ℂ)) =
                ((Fintype.card C_sys : ℝ)⁻¹ : ℝ) • (1 : Matrix C_sys C_sys ℂ) := by
              ext i j; simp [Complex.real_smul]
            rw [heq]; exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr hc_pos.le))
        · exact hσAB_d.posSemidef.kronecker (by
            have hc_pos : (0 : ℝ) < (Fintype.card C_sys : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
            have heq : (((Fintype.card C_sys : ℂ)⁻¹) • (1 : Matrix C_sys C_sys ℂ)) =
                ((Fintype.card C_sys : ℝ)⁻¹ : ℝ) • (1 : Matrix C_sys C_sys ℂ) := by
              ext i j; simp [Complex.real_smul]
            rw [heq]; exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr hc_pos.le))
      rwa [hfid]
  have hBC_lb : 2 ≤ dBC → (dBC : ℝ) / (10000 * δ) ≤ (n : ℝ) := fun hd2 => by
    let M_bc : CertificationProtocol (Fin dBC) n :=
      reindexCopiesPOVM eBC.symm (pullbackProdMaxMixedPOVM eA M)
    have hprob : ∀ τ : Matrix (Fin dBC) (Fin dBC) ℂ,
        acceptProb M_bc τ =
          acceptProb M (embedBCProdMaxMixed (A := A) (Matrix.reindex eBC.symm eBC.symm τ)) := by
      intro τ
      rw [acceptProb_eq]
      simp only [M_bc, densityProb_reindexCopiesPOVM, densityProb_pullbackProdMaxMixedPOVM]
      congr 2
      rw [embedBCProdMaxMixed_eq_reindex]; rfl
    have hre_mm : Matrix.reindex eBC.symm eBC.symm
          (((dBC : ℂ)⁻¹) • (1 : Matrix (Fin dBC) (Fin dBC) ℂ)) = σBC := by
      ext x y
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
        σBC, smul_eq_mul, Equiv.symm_symm, eBC.injective.eq_iff]
    refine lemma_2_4_certification_lower_maximallyMixed_infidelity hd2 hδ hδ_le M_bc ?_ ?_
    · rw [hprob, hre_mm, ← hσ_eq_BC]; exact hacc
    · intro ρ hρ hfar
      rw [hprob]
      have hρ' := isDensityMatrix_reindex eBC.symm hρ
      refine hrej (isQuantumMarkovChain_embedBCProdMaxMixed hρ') ?_
      have hfid : rootFidelity (embedBCProdMaxMixed (A := A) (Matrix.reindex eBC.symm eBC.symm ρ))
            σ = rootFidelity ρ (((dBC : ℂ)⁻¹) • (1 : Matrix (Fin dBC) (Fin dBC) ℂ)) := by
        rw [hσ_eq_BC, embedBCProdMaxMixed_eq_reindex, embedBCProdMaxMixed_eq_reindex,
          rootFidelity_reindex, rootFidelity_kronecker_maxMixed hρ' hσBC_d, ← hre_mm,
          rootFidelity_reindex eBC.symm hρ.posSemidef]
        · have heq : (((dBC : ℂ)⁻¹) • (1 : Matrix (Fin dBC) (Fin dBC) ℂ)) =
              ((dBC : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin dBC) (Fin dBC) ℂ) := by
            ext i j; simp [Complex.real_smul]
          rw [heq]; exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr hdBC_pos.le)
        · exact hρ'.posSemidef.kronecker (by
            have ha_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
            have heq : (((Fintype.card A : ℂ)⁻¹) • (1 : Matrix A A ℂ)) =
                ((Fintype.card A : ℝ)⁻¹ : ℝ) • (1 : Matrix A A ℂ) := by
              ext i j; simp [Complex.real_smul]
            rw [heq]; exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr ha_pos.le))
        · exact hσBC_d.posSemidef.kronecker (by
            have ha_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
            have heq : (((Fintype.card A : ℂ)⁻¹) • (1 : Matrix A A ℂ)) =
                ((Fintype.card A : ℝ)⁻¹ : ℝ) • (1 : Matrix A A ℂ) := by
              ext i j; simp [Complex.real_smul]
            rw [heq]; exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr ha_pos.le))
      rwa [hfid]
  have hdAB_r : (dAB : ℝ) = (Fintype.card A : ℝ) * (Fintype.card B : ℝ) := by simp [dAB]
  have hdBC_r : (dBC : ℝ) = (Fintype.card B : ℝ) * (Fintype.card C_sys : ℝ) := by simp [dBC]
  by_cases hle : Fintype.card C_sys ≤ Fintype.card A
  · have h2 : 2 ≤ dAB := by
      have hA_pos : 1 ≤ Fintype.card A := Fintype.card_pos
      have hB_pos : 1 ≤ Fintype.card B := Fintype.card_pos
      have hC_pos : 1 ≤ Fintype.card C_sys := Fintype.card_pos
      have h1 : 2 ≤ Fintype.card A * (Fintype.card B * Fintype.card C_sys) := by
        simpa only [Fintype.card_prod] using hcard2
      have : Fintype.card (A × B) = Fintype.card A * Fintype.card B := Fintype.card_prod A B
      dsimp only [dAB]; rw [this]; nlinarith
    have hb := hAB_lb h2
    have hle_r : (Fintype.card C_sys : ℝ) ≤ (Fintype.card A : ℝ) := Nat.cast_le.mpr hle
    have hcomb : (1 / 20000 : ℝ) *
          (((Fintype.card A : ℝ) + (Fintype.card C_sys : ℝ)) * (Fintype.card B : ℝ) / δ) ≤
        (dAB : ℝ) / (10000 * δ) := by
      rw [hdAB_r]
      have hB_nn : (0 : ℝ) ≤ (Fintype.card B : ℝ) := Nat.cast_nonneg _
      have hnum : ((Fintype.card A : ℝ) + (Fintype.card C_sys : ℝ)) * (Fintype.card B : ℝ) ≤
          2 * ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) := by nlinarith
      calc (1 / 20000 : ℝ) *
              (((Fintype.card A : ℝ) + (Fintype.card C_sys : ℝ)) * (Fintype.card B : ℝ) / δ)
          ≤ (1 / 20000 : ℝ) * (2 * ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) / δ) := by
            gcongr
        _ = (Fintype.card A : ℝ) * (Fintype.card B : ℝ) / (10000 * δ) := by ring
    exact hcomb.trans hb
  · push Not at hle
    have h2 : 2 ≤ dBC := by
      have hB_pos : 1 ≤ Fintype.card B := Fintype.card_pos
      have hC2 : 2 ≤ Fintype.card C_sys := by
        have hA_pos : 1 ≤ Fintype.card A := Fintype.card_pos; omega
      have : Fintype.card (B × C_sys) = Fintype.card B * Fintype.card C_sys :=
        Fintype.card_prod B C_sys
      dsimp only [dBC]; rw [this]; nlinarith
    have hb := hBC_lb h2
    have hle_r : (Fintype.card A : ℝ) ≤ (Fintype.card C_sys : ℝ) := Nat.cast_le.mpr hle.le
    have hcomb : (1 / 20000 : ℝ) *
          (((Fintype.card A : ℝ) + (Fintype.card C_sys : ℝ)) * (Fintype.card B : ℝ) / δ) ≤
        (dBC : ℝ) / (10000 * δ) := by
      rw [hdBC_r]
      have hB_nn : (0 : ℝ) ≤ (Fintype.card B : ℝ) := Nat.cast_nonneg _
      have hnum : ((Fintype.card A : ℝ) + (Fintype.card C_sys : ℝ)) * (Fintype.card B : ℝ) ≤
          2 * ((Fintype.card B : ℝ) * (Fintype.card C_sys : ℝ)) := by nlinarith
      calc (1 / 20000 : ℝ) *
              (((Fintype.card A : ℝ) + (Fintype.card C_sys : ℝ)) * (Fintype.card B : ℝ) / δ)
          ≤ (1 / 20000 : ℝ) * (2 * ((Fintype.card B : ℝ) * (Fintype.card C_sys : ℝ)) / δ) := by
            gcongr
        _ = (Fintype.card B : ℝ) * (Fintype.card C_sys : ℝ) / (10000 * δ) := by ring
    exact hcomb.trans hb

/-- **Theorem 2 (`main-2`, trace-distance lower bound)** (`main.tex` L351 & L1166–1183):
for every non-trivial tripartite system (`2 ≤ d_A d_B d_C`) and `0 < ε ≤ 1 / 600`, there exists
a known quantum Markov chain `σ` (`I_{ABC} / (d_A d_B d_C)`) such that any certification protocol
distinguishing `ρ = σ` from quantum Markov chains `ρ` with `traceDistance ρ σ > ε` requires
`Ω((d_A + d_C) d_B / ε²)` copies. -/
theorem theorem_2_qmc_certification_lower_trace :
    ∃ c : ℝ, 0 < c ∧
      ∀ (A B C_sys : Type) [Fintype A] [Fintype B] [Fintype C_sys]
        [DecidableEq A] [DecidableEq B] [DecidableEq C_sys]
        [Nonempty A] [Nonempty B] [Nonempty C_sys]
        (_hcard : 2 ≤ Fintype.card (A × B × C_sys))
        {ε : ℝ}, 0 < ε → ε ≤ 1 / 600 →
        ∃ σ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ, IsQuantumMarkovChain σ ∧
          ∀ {n : ℕ} (M : CertificationProtocol (A × B × C_sys) n),
            (2 : ℝ) / 3 ≤ acceptProb M σ →
            (∀ {ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ}, IsQuantumMarkovChain ρ →
              ε < traceDistance ρ σ → acceptProb M ρ ≤ (1 : ℝ) / 3) →
            let dA : ℝ := Fintype.card A
            let dB : ℝ := Fintype.card B
            let dC : ℝ := Fintype.card C_sys
            c * ((dA + dC) * dB / ε ^ 2) ≤ (n : ℝ) := by
  refine ⟨1 / 10000, by norm_num, ?_⟩
  intro A B C_sys _ _ _ _ _ _ _ _ _ hcard2 ε hε hε_le
  let dAB : ℕ := Fintype.card (A × B)
  let dBC : ℕ := Fintype.card (B × C_sys)
  let eAB : A × B ≃ Fin dAB := Fintype.equivFin (A × B)
  let eBC : B × C_sys ≃ Fin dBC := Fintype.equivFin (B × C_sys)
  let eC : A × B × C_sys ≃ (A × B) × C_sys := (Equiv.prodAssoc A B C_sys).symm
  let eA : A × B × C_sys ≃ (B × C_sys) × A := Equiv.prodComm A (B × C_sys)
  let σAB : Matrix (A × B) (A × B) ℂ := ((dAB : ℂ)⁻¹) • (1 : Matrix (A × B) (A × B) ℂ)
  let σBC : Matrix (B × C_sys) (B × C_sys) ℂ :=
    ((dBC : ℂ)⁻¹) • (1 : Matrix (B × C_sys) (B × C_sys) ℂ)
  let σ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ := embedABProdMaxMixed (C := C_sys) σAB
  have hdAB_pos : (0 : ℝ) < (dAB : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdBC_pos : (0 : ℝ) < (dBC : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdAB_ne : (dAB : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdBC_ne : (dBC : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hσAB_d : IsDensityMatrix σAB := by
    refine ⟨?_, ?_⟩
    · have heq : σAB = ((dAB : ℝ)⁻¹ : ℝ) • (1 : Matrix (A × B) (A × B) ℂ) := by
        ext i j; simp [σAB, Complex.real_smul]
      rw [heq]; exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr hdAB_pos.le)
    · simp only [σAB, trace_smul, trace_one, smul_eq_mul, dAB, inv_mul_cancel₀ hdAB_ne]
  have hσ_eq_BC : σ = embedBCProdMaxMixed (A := A) σBC := by
    change embedABProdMaxMixed (C := C_sys) σAB = embedBCProdMaxMixed (A := A) σBC
    rw [embedABProdMaxMixed_eq_reindex, embedBCProdMaxMixed_eq_reindex]
    ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, kroneckerMap_apply, σAB, σBC,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq, dAB, dBC, Fintype.card_prod,
      Nat.cast_mul]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hc : c₁ = c₂ <;>
      simp [ha, hb, hc]; ring
  refine ⟨σ, isQuantumMarkovChain_embedABProdMaxMixed hσAB_d, fun {n} M hacc hrej => ?_⟩
  dsimp only
  have hAB_lb : 2 ≤ dAB → (dAB : ℝ) / (5000 * ε ^ 2) ≤ (n : ℝ) := fun hd2 => by
    let M_ab : CertificationProtocol (Fin dAB) n :=
      reindexCopiesPOVM eAB.symm (pullbackProdMaxMixedPOVM eC M)
    have hprob : ∀ τ : Matrix (Fin dAB) (Fin dAB) ℂ,
        acceptProb M_ab τ =
          acceptProb M (embedABProdMaxMixed (C := C_sys) (Matrix.reindex eAB.symm eAB.symm τ)) := by
      intro τ
      rw [acceptProb_eq]
      simp only [M_ab, densityProb_reindexCopiesPOVM, densityProb_pullbackProdMaxMixedPOVM]
      congr 2
      rw [embedABProdMaxMixed_eq_reindex]; rfl
    have hre_mm : Matrix.reindex eAB.symm eAB.symm
          (((dAB : ℂ)⁻¹) • (1 : Matrix (Fin dAB) (Fin dAB) ℂ)) = σAB := by
      ext x y
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
        σAB, smul_eq_mul, Equiv.symm_symm, eAB.injective.eq_iff]
    refine lemma_2_4_certification_lower_maximallyMixed_trace hd2 hε hε_le M_ab ?_ ?_
    · rw [hprob, hre_mm]; exact hacc
    · intro ρ hρ hfar
      rw [hprob]
      have hρ' := isDensityMatrix_reindex eAB.symm hρ
      refine hrej (isQuantumMarkovChain_embedABProdMaxMixed hρ') ?_
      have htd : traceDistance (embedABProdMaxMixed (C :=
        C_sys) (Matrix.reindex eAB.symm eAB.symm ρ))
            σ = traceDistance ρ (((dAB : ℂ)⁻¹) • (1 : Matrix (Fin dAB) (Fin dAB) ℂ)) := by
        have hsub : ∀ {α β : Type} (e : α ≃ β) (X Y : Matrix α α ℂ),
            Matrix.reindex e e X - Matrix.reindex e e Y = Matrix.reindex e e (X - Y) :=
          fun _ _ _ => by ext i j; simp
        rw [embedABProdMaxMixed_eq_reindex, show σ = embedABProdMaxMixed (C := C_sys) σAB from rfl,
          embedABProdMaxMixed_eq_reindex]
        simp only [traceDistance]
        rw [hsub, traceNorm_reindex]
        have h1 := traceDistance_kronecker_maxMixed (κ :=
          C_sys) (Matrix.reindex eAB.symm eAB.symm ρ)
          σAB
        simp only [traceDistance] at h1
        have h2 : (Matrix.reindex eAB.symm eAB.symm ρ ⊗ₖ
              (((Fintype.card C_sys : ℂ)⁻¹) • (1 : Matrix C_sys C_sys ℂ)) -
            σAB ⊗ₖ (((Fintype.card C_sys : ℂ)⁻¹) • (1 : Matrix C_sys C_sys ℂ))).traceNorm =
            (Matrix.reindex eAB.symm eAB.symm ρ - σAB).traceNorm := by linarith
        rw [h2, ← hre_mm, hsub, traceNorm_reindex]
      rwa [htd]
  have hBC_lb : 2 ≤ dBC → (dBC : ℝ) / (5000 * ε ^ 2) ≤ (n : ℝ) := fun hd2 => by
    let M_bc : CertificationProtocol (Fin dBC) n :=
      reindexCopiesPOVM eBC.symm (pullbackProdMaxMixedPOVM eA M)
    have hprob : ∀ τ : Matrix (Fin dBC) (Fin dBC) ℂ,
        acceptProb M_bc τ =
          acceptProb M (embedBCProdMaxMixed (A := A) (Matrix.reindex eBC.symm eBC.symm τ)) := by
      intro τ
      rw [acceptProb_eq]
      simp only [M_bc, densityProb_reindexCopiesPOVM, densityProb_pullbackProdMaxMixedPOVM]
      congr 2
      rw [embedBCProdMaxMixed_eq_reindex]; rfl
    have hre_mm : Matrix.reindex eBC.symm eBC.symm
          (((dBC : ℂ)⁻¹) • (1 : Matrix (Fin dBC) (Fin dBC) ℂ)) = σBC := by
      ext x y
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
        σBC, smul_eq_mul, Equiv.symm_symm, eBC.injective.eq_iff]
    refine lemma_2_4_certification_lower_maximallyMixed_trace hd2 hε hε_le M_bc ?_ ?_
    · rw [hprob, hre_mm, ← hσ_eq_BC]; exact hacc
    · intro ρ hρ hfar
      rw [hprob]
      have hρ' := isDensityMatrix_reindex eBC.symm hρ
      refine hrej (isQuantumMarkovChain_embedBCProdMaxMixed hρ') ?_
      have htd : traceDistance (embedBCProdMaxMixed (A := A) (Matrix.reindex eBC.symm eBC.symm ρ))
            σ = traceDistance ρ (((dBC : ℂ)⁻¹) • (1 : Matrix (Fin dBC) (Fin dBC) ℂ)) := by
        have hsub : ∀ {α β : Type} (e : α ≃ β) (X Y : Matrix α α ℂ),
            Matrix.reindex e e X - Matrix.reindex e e Y = Matrix.reindex e e (X - Y) :=
          fun _ _ _ => by ext i j; simp
        rw [hσ_eq_BC, embedBCProdMaxMixed_eq_reindex, embedBCProdMaxMixed_eq_reindex]
        simp only [traceDistance]
        rw [hsub, traceNorm_reindex]
        have h1 := traceDistance_kronecker_maxMixed (κ := A) (Matrix.reindex eBC.symm eBC.symm ρ)
          σBC
        simp only [traceDistance] at h1
        have h2 : (Matrix.reindex eBC.symm eBC.symm ρ ⊗ₖ
              (((Fintype.card A : ℂ)⁻¹) • (1 : Matrix A A ℂ)) -
            σBC ⊗ₖ (((Fintype.card A : ℂ)⁻¹) • (1 : Matrix A A ℂ))).traceNorm =
            (Matrix.reindex eBC.symm eBC.symm ρ - σBC).traceNorm := by linarith
        rw [h2, ← hre_mm, hsub, traceNorm_reindex]
      rwa [htd]
  have hdAB_r : (dAB : ℝ) = (Fintype.card A : ℝ) * (Fintype.card B : ℝ) := by simp [dAB]
  have hdBC_r : (dBC : ℝ) = (Fintype.card B : ℝ) * (Fintype.card C_sys : ℝ) := by simp [dBC]
  by_cases hle : Fintype.card C_sys ≤ Fintype.card A
  · have h2 : 2 ≤ dAB := by
      have hA_pos : 1 ≤ Fintype.card A := Fintype.card_pos
      have hB_pos : 1 ≤ Fintype.card B := Fintype.card_pos
      have hC_pos : 1 ≤ Fintype.card C_sys := Fintype.card_pos
      have h1 : 2 ≤ Fintype.card A * (Fintype.card B * Fintype.card C_sys) := by
        simpa only [Fintype.card_prod] using hcard2
      have : Fintype.card (A × B) = Fintype.card A * Fintype.card B := Fintype.card_prod A B
      dsimp only [dAB]; rw [this]; nlinarith
    have hb := hAB_lb h2
    have hle_r : (Fintype.card C_sys : ℝ) ≤ (Fintype.card A : ℝ) := Nat.cast_le.mpr hle
    have hcomb : (1 / 10000 : ℝ) *
          (((Fintype.card A : ℝ) + (Fintype.card C_sys : ℝ)) * (Fintype.card B : ℝ) / ε ^ 2) ≤
        (dAB : ℝ) / (5000 * ε ^ 2) := by
      rw [hdAB_r]
      have hB_nn : (0 : ℝ) ≤ (Fintype.card B : ℝ) := Nat.cast_nonneg _
      have hnum : ((Fintype.card A : ℝ) + (Fintype.card C_sys : ℝ)) * (Fintype.card B : ℝ) ≤
          2 * ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) := by nlinarith
      calc (1 / 10000 : ℝ) *
              (((Fintype.card A : ℝ) + (Fintype.card C_sys : ℝ)) * (Fintype.card B : ℝ) / ε ^ 2)
          ≤ (1 / 10000 : ℝ) * (2 * ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) / ε ^ 2) := by
            gcongr
        _ = (Fintype.card A : ℝ) * (Fintype.card B : ℝ) / (5000 * ε ^ 2) := by ring
    exact hcomb.trans hb
  · push Not at hle
    have h2 : 2 ≤ dBC := by
      have hB_pos : 1 ≤ Fintype.card B := Fintype.card_pos
      have hC2 : 2 ≤ Fintype.card C_sys := by
        have hA_pos : 1 ≤ Fintype.card A := Fintype.card_pos; omega
      have : Fintype.card (B × C_sys) = Fintype.card B * Fintype.card C_sys :=
        Fintype.card_prod B C_sys
      dsimp only [dBC]; rw [this]; nlinarith
    have hb := hBC_lb h2
    have hle_r : (Fintype.card A : ℝ) ≤ (Fintype.card C_sys : ℝ) := Nat.cast_le.mpr hle.le
    have hcomb : (1 / 10000 : ℝ) *
          (((Fintype.card A : ℝ) + (Fintype.card C_sys : ℝ)) * (Fintype.card B : ℝ) / ε ^ 2) ≤
        (dBC : ℝ) / (5000 * ε ^ 2) := by
      rw [hdBC_r]
      have hB_nn : (0 : ℝ) ≤ (Fintype.card B : ℝ) := Nat.cast_nonneg _
      have hnum : ((Fintype.card A : ℝ) + (Fintype.card C_sys : ℝ)) * (Fintype.card B : ℝ) ≤
          2 * ((Fintype.card B : ℝ) * (Fintype.card C_sys : ℝ)) := by nlinarith
      calc (1 / 10000 : ℝ) *
              (((Fintype.card A : ℝ) + (Fintype.card C_sys : ℝ)) * (Fintype.card B : ℝ) / ε ^ 2)
          ≤ (1 / 10000 : ℝ) * (2 * ((Fintype.card B : ℝ) * (Fintype.card C_sys : ℝ)) / ε ^ 2) := by
            gcongr
        _ = (Fintype.card B : ℝ) * (Fintype.card C_sys : ℝ) / (5000 * ε ^ 2) := by ring
    exact hcomb.trans hb

end Theorem2

end

end Papers.arxiv_2209_02240
