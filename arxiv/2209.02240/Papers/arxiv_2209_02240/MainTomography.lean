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
import Papers.arxiv_2209_02240.PetzContinuity
import Papers.arxiv_2209_02240.Prelims
import Papers.arxiv_2209_02240.ProtocolLift
import Papers.arxiv_2209_02240.TomographyLowerBounds

/-!
# Tripartite Quantum Markov Chain Tomography (Theorem 1)

This module proves **Theorem 1** (`main`, `main.tex` L339 & L960–1030) unconditionally under
standard Lean axioms, along with the shared two-marginal Petz reconstruction helpers reused by
`MainMultipartiteTomography.lean` (Remarks 4.1–4.2 and Theorem 4).

## Main results

* `Papers.arxiv_2209_02240.theorem_1_qmc_tomography_upper_infidelity`: upper bound
  `O(min{(d_A² + d_C²) d_B² log(d_A d_B d_C / δ) / δ, (d_A² + d_C²) d_B² / δ⁴})` for infidelity `δ`.
* `Papers.arxiv_2209_02240.theorem_1_qmc_tomography_upper_trace`: upper bound
  `O(min{(d_A² + d_C²) d_B² log(d_A d_B d_C / ε) / ε², (d_A² + d_C²) d_B² / ε⁴})` for trace
  distance `ε`.
* `Papers.arxiv_2209_02240.theorem_1_qmc_tomography_lower_infidelity` &
  `Papers.arxiv_2209_02240.theorem_1_qmc_tomography_lower_trace`: matching lower bounds
  `Ω((d_A² + d_C²) d_B² / δ)` and `Ω((d_A² + d_C²) d_B² / ε²)`.
-/

namespace Papers.arxiv_2209_02240

open Matrix ComplexOrder Cslib.Quantum
open scoped MatrixOrder BigOperators Kronecker ComplexConjugate

public section

/-! ### Helper: Tripartite Petz reconstruction and two-marginal tomography protocol -/

section TripartiteHelpers

private theorem reindex_sub_eq {α β : Type*} (e : α ≃ β) (X Y : Matrix α α ℂ) :
    Matrix.reindex e e (X - Y) = Matrix.reindex e e X - Matrix.reindex e e Y := by
  ext i j; simp

private theorem partialTraceRight_sub_eq {α β : Type*} [Fintype β]
    (X Y : Matrix (α × β) (α × β) ℂ) :
    partialTraceRight (X - Y) = partialTraceRight X - partialTraceRight Y := by
  ext i j; simp [partialTraceRight_apply, Finset.sum_sub_distrib]

private theorem partialTraceLeft_sub_eq {α β : Type*} [Fintype α]
    (X Y : Matrix (α × β) (α × β) ℂ) :
    partialTraceLeft (X - Y) = partialTraceLeft X - partialTraceLeft Y := by
  ext i j; simp [partialTraceLeft_apply, Finset.sum_sub_distrib]

/-- Normalized Petz reconstruction density matrix from bipartite estimates `σAB` and `σBC`. -/
noncomputable def tripartitePetzEst {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (σAB : Matrix (A × B) (A × B) ℂ) (σBC : Matrix (B × C) (B × C) ℂ) :
    Matrix (A × B × C) (A × B × C) ℂ :=
  normalizeSubState (petzTripartiteState σAB σBC (partialTraceRight σBC))

theorem tripartitePetzEst_eq {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (σAB : Matrix (A × B) (A × B) ℂ) (σBC : Matrix (B × C) (B × C) ℂ) :
    tripartitePetzEst σAB σBC =
      normalizeSubState (petzTripartiteState σAB σBC (partialTraceRight σBC)) := by rfl

theorem isDensityMatrix_tripartitePetzEst {A B C : Type*} [Fintype A] [Fintype B]
    [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [Nonempty A] [Nonempty B] [Nonempty C]
    {σAB : Matrix (A × B) (A × B) ℂ} {σBC : Matrix (B × C) (B × C) ℂ}
    (hσAB : IsDensityMatrix σAB) (_hσBC : IsDensityMatrix σBC) :
    IsDensityMatrix (tripartitePetzEst σAB σBC) :=
  isDensityMatrix_normalizeSubState (posSemidef_petzTripartiteState hσAB.posSemidef)

theorem trace_petzTripartiteState_le_one {A B C : Type*} [Fintype A] [Fintype B]
    [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {σAB : Matrix (A × B) (A × B) ℂ} {σBC : Matrix (B × C) (B × C) ℂ}
    (hσAB : IsDensityMatrix σAB) (hσBC : IsDensityMatrix σBC) :
    (petzTripartiteState σAB σBC (partialTraceRight σBC)).trace.re ≤ 1 := by
  have hfac := petzTripartiteFactor_mul_conjTranspose (ρBC := σBC) (ρB := partialTraceRight σBC)
    hσAB.posSemidef
  have h1 := hilbertSchmidtNorm_petzTripartiteFactor_le_one_right hσAB hσBC rfl
  have htr : (petzTripartiteState σAB σBC (partialTraceRight σBC)).trace.re =
      hilbertSchmidtNorm (petzTripartiteFactor σAB σBC (partialTraceRight σBC)) ^ 2 := by
    rw [hilbertSchmidtNorm_sq, Matrix.trace_mul_comm, hfac]
  rw [htr]
  nlinarith [hilbertSchmidtNorm_nonneg (petzTripartiteFactor σAB σBC (partialTraceRight σBC))]

/-- Build a tripartite tomography protocol on `n` copies from an `n₁`-copy tomography protocol on
`Fin (|A × B|)` and an `n₂`-copy tomography protocol on `Fin (|B × C|)` (`n₁ + n₂ ≤ n`),
measuring `ρ_{AB}` and `ρ_{BC}` on disjoint copy blocks and outputting `tripartitePetzEst`. -/
noncomputable def twoMarginalPetzProtocol {A B C : Type} [Fintype A] [Fintype B]
    [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [Nonempty A] [Nonempty B] [Nonempty C] {n₁ n₂ n : ℕ} (hsum : n₁ + n₂ ≤ n)
    (P₁ : TomographyProtocol (Fin (Fintype.card (A × B))) n₁)
    (P₂ : TomographyProtocol (Fin (Fintype.card (B × C))) n₂) :
    TomographyProtocol (A × B × C) n :=
  let _ := P₁.fintypeOutcome
  let _ := P₂.fintypeOutcome
  let eAB : A × B ≃ Fin (Fintype.card (A × B)) := Fintype.equivFin (A × B)
  let eBC : B × C ≃ Fin (Fintype.card (B × C)) := Fintype.equivFin (B × C)
  let eC : A × B × C ≃ (A × B) × C := (Equiv.prodAssoc A B C).symm
  let eA : A × B × C ≃ (B × C) × A := Equiv.prodComm A (B × C)
  let M₁ := marginalLiftPOVM eC (reindexCopiesPOVM eAB P₁.povm)
  let M₂ := marginalLiftPOVM eA (reindexCopiesPOVM eBC P₂.povm)
  { Outcome := P₁.Outcome × P₂.Outcome
    fintypeOutcome := inferInstance
    povm := padPOVM (tensorSplitPOVM M₁ M₂) hsum
    estimate := fun p =>
      tripartitePetzEst
        (Matrix.reindex eAB.symm eAB.symm (P₁.estimate p.1))
        (Matrix.reindex eBC.symm eBC.symm (P₂.estimate p.2))
    estimate_isDensity := fun p =>
      isDensityMatrix_tripartitePetzEst
        (isDensityMatrix_reindex eAB.symm (P₁.estimate_isDensity p.1))
        (isDensityMatrix_reindex eBC.symm (P₂.estimate_isDensity p.2)) }

/-- Product lower bound on the success probability of `twoMarginalPetzProtocol`. -/
theorem successProb_twoMarginalPetzProtocol_ge {A B C : Type} [Fintype A] [Fintype B]
    [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [Nonempty A] [Nonempty B] [Nonempty C] {n₁ n₂ n : ℕ} (hsum : n₁ + n₂ ≤ n)
    (P₁ : TomographyProtocol (Fin (Fintype.card (A × B))) n₁)
    (P₂ : TomographyProtocol (Fin (Fintype.card (B × C))) n₂)
    {ρ : Matrix (A × B × C) (A × B × C) ℂ} (hρ : IsDensityMatrix ρ)
    (Q₁ : Matrix (A × B) (A × B) ℂ → Prop) (Q₂ : Matrix (B × C) (B × C) ℂ → Prop)
    (Q : Matrix (A × B × C) (A × B × C) ℂ → Prop)
    (himp : ∀ {σAB : Matrix (A × B) (A × B) ℂ} {σBC : Matrix (B × C) (B × C) ℂ},
      IsDensityMatrix σAB → IsDensityMatrix σBC → Q₁ σAB → Q₂ σBC →
      Q (tripartitePetzEst σAB σBC)) :
    let eAB : A × B ≃ Fin (Fintype.card (A × B)) := Fintype.equivFin (A × B)
    let eBC : B × C ≃ Fin (Fintype.card (B × C)) := Fintype.equivFin (B × C)
    P₁.successProb (Matrix.reindex eAB eAB (partialTraceC ρ))
        (fun σ => Q₁ (Matrix.reindex eAB.symm eAB.symm σ)) *
      P₂.successProb (Matrix.reindex eBC eBC (partialTraceA ρ))
        (fun σ => Q₂ (Matrix.reindex eBC.symm eBC.symm σ)) ≤
      (twoMarginalPetzProtocol hsum P₁ P₂).successProb ρ Q := by
  classical
  let _ := P₁.fintypeOutcome
  let _ := P₂.fintypeOutcome
  intro eAB eBC
  let eC : A × B × C ≃ (A × B) × C := (Equiv.prodAssoc A B C).symm
  let eA : A × B × C ≃ (B × C) × A := Equiv.prodComm A (B × C)
  let M₁ := marginalLiftPOVM eC (reindexCopiesPOVM eAB P₁.povm)
  let M₂ := marginalLiftPOVM eA (reindexCopiesPOVM eBC P₂.povm)
  have hptC : partialTraceRight (Matrix.reindex eC eC ρ) = partialTraceC ρ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [partialTraceC_eq, partialTraceRight_apply, Matrix.reindex_apply, eC]
  have hptA : partialTraceRight (Matrix.reindex eA eA ρ) = partialTraceA ρ := by
    ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    simp [partialTraceA_eq, partialTraceLeft_apply, partialTraceRight_apply, Matrix.reindex_apply,
      eA]
  have hp1 : ∀ a : P₁.Outcome,
      M₁.densityProb (tensorPowerState n₁ ρ) a =
        P₁.povm.densityProb (tensorPowerState n₁ (Matrix.reindex eAB eAB (partialTraceC ρ))) a :=
    fun a => by
      simp only [M₁, densityProb_marginalLiftPOVM, densityProb_reindexCopiesPOVM, hptC]
  have hp2 : ∀ b : P₂.Outcome,
      M₂.densityProb (tensorPowerState n₂ ρ) b =
        P₂.povm.densityProb (tensorPowerState n₂ (Matrix.reindex eBC eBC (partialTraceA ρ))) b :=
    fun b => by
      simp only [M₂, densityProb_marginalLiftPOVM, densityProb_reindexCopiesPOVM, hptA]
  classical
  let _ := (twoMarginalPetzProtocol hsum P₁ P₂).fintypeOutcome
  rw [TomographyProtocol.successProb_eq, TomographyProtocol.successProb_eq,
    TomographyProtocol.successProb_eq]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  change (∑ a₁ : P₁.Outcome, ∑ a₂ : P₂.Outcome,
      (if Q₁ (Matrix.reindex eAB.symm eAB.symm (P₁.estimate a₁)) then
        P₁.povm.densityProb (tensorPowerState n₁ (Matrix.reindex eAB eAB (partialTraceC ρ))) a₁
      else 0) *
      (if Q₂ (Matrix.reindex eBC.symm eBC.symm (P₂.estimate a₂)) then
        P₂.povm.densityProb (tensorPowerState n₂ (Matrix.reindex eBC eBC (partialTraceA ρ))) a₂
      else 0)) ≤
    ∑ a : P₁.Outcome × P₂.Outcome,
      if Q ((twoMarginalPetzProtocol hsum P₁ P₂).estimate a) then
        (twoMarginalPetzProtocol hsum P₁ P₂).povm.densityProb (tensorPowerState n ρ) a
      else 0
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun a₁ _ => Finset.sum_le_sum fun a₂ _ => ?_
  have hprob : (twoMarginalPetzProtocol hsum P₁ P₂).povm.densityProb (tensorPowerState n ρ)
        (a₁, a₂) =
      P₁.povm.densityProb (tensorPowerState n₁ (Matrix.reindex eAB eAB (partialTraceC ρ))) a₁ *
      P₂.povm.densityProb (tensorPowerState n₂ (Matrix.reindex eBC eBC (partialTraceA ρ))) a₂ := by
    change (padPOVM (tensorSplitPOVM M₁ M₂) hsum).densityProb (tensorPowerState n ρ) (a₁, a₂) = _
    rw [densityProb_padPOVM _ hsum hρ, densityProb_tensorSplitPOVM M₁ M₂ hρ, hp1, hp2]
  have hnn : 0 ≤ (twoMarginalPetzProtocol hsum P₁ P₂).povm.densityProb (tensorPowerState n ρ)
      (a₁, a₂) :=
    POVM.densityProb_nonneg _ (isDensityMatrix_tensorPowerState n hρ).posSemidef (a₁, a₂)
  by_cases h1 : Q₁ (Matrix.reindex eAB.symm eAB.symm (P₁.estimate a₁))
  · by_cases h2 : Q₂ (Matrix.reindex eBC.symm eBC.symm (P₂.estimate a₂))
    · have hq : Q ((twoMarginalPetzProtocol hsum P₁ P₂).estimate (a₁, a₂)) :=
        himp (isDensityMatrix_reindex eAB.symm (P₁.estimate_isDensity a₁))
          (isDensityMatrix_reindex eBC.symm (P₂.estimate_isDensity a₂)) h1 h2
      simp only [h1, h2, hq, ↓reduceIte, hprob]
      exact le_rfl
    · simp only [h1, h2, ↓reduceIte, mul_zero]; split_ifs <;> linarith
  · simp only [h1, ↓reduceIte, zero_mul]; split_ifs <;> linarith

/-- Constant maximally-mixed protocol succeeding with probability `1` whenever every estimate
satisfies `Q`. -/
noncomputable def constantMaxMixedProtocol (ι : Type) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (n : ℕ) : TomographyProtocol ι n where
  Outcome := Unit
  fintypeOutcome := inferInstance
  povm := {
    effect := fun _ => 1
    posSemidef := fun _ => Matrix.PosSemidef.one
    sum_effect := by simp }
  estimate := fun _ => maximallyMixed ι
  estimate_isDensity := fun _ => isDensityMatrix_maximallyMixed ι

theorem successProb_constantMaxMixedProtocol {ι : Type} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {n : ℕ} {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    {Q : Matrix ι ι ℂ → Prop} (hQ : Q (maximallyMixed ι)) :
    (constantMaxMixedProtocol ι n).successProb ρ Q = 1 := by
  classical
  rw [TomographyProtocol.successProb_eq]
  dsimp only [constantMaxMixedProtocol]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hQ, ↓reduceIte]
  change ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) * tensorPowerState n ρ).trace.re = 1
  rw [Matrix.one_mul, (isDensityMatrix_tensorPowerState n hρ).trace_eq_one, Complex.one_re]

end TripartiteHelpers

/-! ### Theorem 1 (`main`): Tripartite Quantum Markov Chain Tomography -/

private lemma eq_maximallyMixed_of_subsingleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Subsingleton ι] {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    maximallyMixed ι = ρ := by
  ext x y
  have hx : x = y := Subsingleton.elim x y
  subst hx
  have ht1 := (isDensityMatrix_maximallyMixed ι).trace_eq_one
  have ht2 := hρ.trace_eq_one
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_subsingleton _ x] at ht1 ht2
  exact ht1.trans ht2.symm

section Theorem1

/-- **Theorem 1 (`main`, HHJ infidelity upper bound)** (`main.tex` L339, L963, L972–995):
`O((d_A² + d_C²) d_B² log(d_A d_B d_C / δ) / δ)` copies suffice for tripartite QMC tomography
with infidelity `δ` and success probability `≥ 2/3`. -/
theorem theorem_1_qmc_tomography_upper_infidelity_hhj :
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
          ∀ {ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ}, IsQuantumMarkovChain ρ →
            (2 : ℝ) / 3 ≤ P.successProb ρ (fun σ => 1 - δ ≤ rootFidelity σ ρ) := by
  refine ⟨100000, by norm_num, ?_⟩
  intro A B C_sys _ _ _ _ _ _ _ _ _ δ hδ n dA dB dC hn
  by_cases hdeg : Fintype.card (A × B × C_sys) = 1 ∨ 1 ≤ δ
  · refine ⟨constantMaxMixedProtocol (A × B × C_sys) n, fun {ρ} hρ => ?_⟩
    have hgood : 1 - δ ≤ rootFidelity (maximallyMixed (A × B × C_sys)) ρ := by
      rcases hdeg with h1 | hδ1
      · have _ : Subsingleton (A × B × C_sys) := Fintype.card_le_one_iff_subsingleton.mp h1.le
        rw [eq_maximallyMixed_of_subsingleton hρ.isDensity,
          rootFidelity_self hρ.isDensity]; linarith
      · exact (by linarith : 1 - δ ≤ 0).trans (rootFidelity_nonneg _ _)
    rw [successProb_constantMaxMixedProtocol hρ.isDensity hgood]; norm_num
  · push Not at hdeg
    rcases hdeg with ⟨hcard1, hδ1⟩
    have hcard_ge2 : 2 ≤ Fintype.card (A × B × C_sys) := by
      have hpos : 1 ≤ Fintype.card (A × B × C_sys) := Fintype.card_pos
      omega
    have hdA1 : (1 : ℝ) ≤ dA := Nat.one_le_cast.mpr Fintype.card_pos
    have hdB1 : (1 : ℝ) ≤ dB := Nat.one_le_cast.mpr Fintype.card_pos
    have hdC1 : (1 : ℝ) ≤ dC := Nat.one_le_cast.mpr Fintype.card_pos
    have hprod_ge2 : (2 : ℝ) ≤ dA * dB * dC := by
      have hc : (2 : ℝ) ≤ (Fintype.card (A × B × C_sys) : ℝ) := by exact_mod_cast hcard_ge2
      simpa [dA, dB, dC, Fintype.card_prod, mul_assoc] using hc
    set δ' : ℝ := δ / 100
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
    have hlog100 : Real.log (100 * (dA * dB * dC / δ)) ≤ 8 * Real.log (dA * dB * dC / δ) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      have h100 : Real.log 100 ≤ 7 * Real.log (dA * dB * dC / δ) := by
        have h1 : (100 : ℝ) ≤ (dA * dB * dC / δ) ^ 7 := by
          have h27 : (100 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
          exact h27.trans (pow_le_pow_left₀ (by norm_num) hx_ge2 7)
        have h2 := Real.log_le_log (by norm_num) h1
        rwa [Real.log_pow] at h2
      linarith
    have hlog_AB : Real.log ((dAB : ℝ) / δ') ≤ 8 * Real.log (dA * dB * dC / δ) := by
      have hle : (dAB : ℝ) / δ' ≤ 100 * (dA * dB * dC / δ) := by
        rw [hdAB_r]; dsimp only [δ']
        have h1 : dA * dB ≤ dA * dB * dC := by nlinarith
        rw [div_div_eq_mul_div, mul_comm (dA * dB), ← mul_div_assoc]
        gcongr
      exact (Real.log_le_log (by positivity) hle).trans hlog100
    have hlog_BC : Real.log ((dBC : ℝ) / δ') ≤ 8 * Real.log (dA * dB * dC / δ) := by
      have hle : (dBC : ℝ) / δ' ≤ 100 * (dA * dB * dC / δ) := by
        rw [hdBC_r]; dsimp only [δ']
        have h1 : dB * dC ≤ dA * dB * dC := by nlinarith
        rw [div_div_eq_mul_div, mul_comm (dB * dC), ← mul_div_assoc]
        gcongr
      exact (Real.log_le_log (by positivity) hle).trans hlog100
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
          80000 * dA ^ 2 * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ := by
        rw [hdAB_r]; dsimp only [δ']
        have hnum : 100 * (dA * dB) ^ 2 * Real.log (dA * dB / (δ / 100)) ≤
            100 * (dA * dB) ^ 2 * (8 * Real.log (dA * dB * dC / δ)) :=
          mul_le_mul_of_nonneg_left (by simpa [hdAB_r, δ'] using hlog_AB) (by positivity)
        have hdiv := div_le_div_of_nonneg_right hnum (show 0 ≤ δ / 100 by positivity)
        calc 100 * (dA * dB) ^ 2 * Real.log (dA * dB / (δ / 100)) / (δ / 100)
            ≤ 100 * (dA * dB) ^ 2 * (8 * Real.log (dA * dB * dC / δ)) / (δ / 100) := hdiv
          _ = 80000 * dA ^ 2 * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ := by
              field_simp [hδ.ne']; ring
      have hb2 : 100 * (dBC : ℝ) ^ 2 * Real.log ((dBC : ℝ) / δ') / δ' ≤
          80000 * dC ^ 2 * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ := by
        rw [hdBC_r]; dsimp only [δ']
        have hnum : 100 * (dB * dC) ^ 2 * Real.log (dB * dC / (δ / 100)) ≤
            100 * (dB * dC) ^ 2 * (8 * Real.log (dA * dB * dC / δ)) :=
          mul_le_mul_of_nonneg_left (by simpa [hdBC_r, δ'] using hlog_BC) (by positivity)
        have hdiv := div_le_div_of_nonneg_right hnum (show 0 ≤ δ / 100 by positivity)
        calc 100 * (dB * dC) ^ 2 * Real.log (dB * dC / (δ / 100)) / (δ / 100)
            ≤ 100 * (dB * dC) ^ 2 * (8 * Real.log (dA * dB * dC / δ)) / (δ / 100) := hdiv
          _ = 80000 * dC ^ 2 * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ := by
              field_simp [hδ.ne']; ring
      have hterm_ge1 : (1 : ℝ) ≤
          (dA ^ 2 + dC ^ 2) * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ := by
        rw [one_le_div hδ]
        have hA2 : (1 : ℝ) ≤ dA ^ 2 := by nlinarith
        have hB2 : (1 : ℝ) ≤ dB ^ 2 := by nlinarith
        have hC2 : (1 : ℝ) ≤ dC ^ 2 := by nlinarith
        have hsq : (2 : ℝ) ≤ (dA ^ 2 + dC ^ 2) * dB ^ 2 := by
          calc (2 : ℝ) = (1 + 1) * 1 := by norm_num
            _ ≤ (dA ^ 2 + dC ^ 2) * dB ^ 2 :=
              mul_le_mul (by linarith) hB2 zero_le_one (by positivity)
        calc δ ≤ 1 := hδ1.le
          _ = 2 * (1 / 2) := by norm_num
          _ ≤ (dA ^ 2 + dC ^ 2) * dB ^ 2 * Real.log (dA * dB * dC / δ) :=
              mul_le_mul hsq hlog_ge (by norm_num) (by positivity)
      have hlt : ((n₁ + n₂ : ℕ) : ℝ) < (n : ℝ) := by
        push_cast
        have hcomb : 80000 * dA ^ 2 * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ +
            80000 * dC ^ 2 * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ =
            80000 * ((dA ^ 2 + dC ^ 2) * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ) := by ring
        linarith
      exact le_of_lt (Nat.cast_lt.mp hlt)
    obtain ⟨P₁, hP₁⟩ := hhj_prob_five_sixths hdAB_pos hδ' (Nat.le_ceil _)
    obtain ⟨P₂, hP₂⟩ := hhj_prob_five_sixths hdBC_pos hδ' (Nat.le_ceil _)
    refine ⟨twoMarginalPetzProtocol hsum_le P₁ P₂, fun {ρ} hρ => ?_⟩
    have hsucc := successProb_twoMarginalPetzProtocol_ge hsum_le P₁ P₂ hρ.isDensity
      (fun σAB => 1 - δ' ≤ rootFidelity σAB (partialTraceC ρ))
      (fun σBC => 1 - δ' ≤ rootFidelity σBC (partialTraceA ρ))
      (fun σ => 1 - δ ≤ rootFidelity σ ρ)
      (fun {σAB} {σBC} hσAB hσBC hF1 hF2 => by
        have hF1' : 1 - δ' ≤ rootFidelity (partialTraceC ρ) σAB := by
          rwa [rootFidelity_comm]
        have hF2' : 1 - δ' ≤ rootFidelity (partialTraceA ρ) σBC := by
          rwa [rootFidelity_comm]
        have hF3' : 1 - δ' ≤ rootFidelity (marginalB ρ) (partialTraceRight σBC) := by
          rw [marginalB_eq]
          exact hF2'.trans (rootFidelity_le_partialTraceRight
            (isDensityMatrix_partialTraceA hρ.isDensity).posSemidef hσBC.posSemidef)
        have hpetz := theorem_3_6_petz_fidelity
          (isDensityMatrix_partialTraceC hρ.isDensity) hσAB
          (isDensityMatrix_partialTraceA hρ.isDensity) hσBC
          (marginalB_eq_partialTraceLeft_partialTraceC ρ) rfl hF1' hF2' hF3'
        rw [← petzRecoveryState_eq ρ, ← hρ.eq_petzRecovery] at hpetz
        have hnorm := rootFidelity_le_normalizeSubState hρ.isDensity.posSemidef
          (posSemidef_petzTripartiteState hσAB.posSemidef)
          (trace_petzTripartiteState_le_one hσAB hσBC)
        have h18 : 1 - δ ≤ 1 - 2 * (Real.sqrt δ' + Real.sqrt δ' + Real.sqrt δ') ^ 2 := by
          have hsq : (Real.sqrt δ' + Real.sqrt δ' + Real.sqrt δ') ^ 2 = 9 * δ' := by
            have h1 : (Real.sqrt δ' + Real.sqrt δ' + Real.sqrt δ') ^ 2 =
                9 * Real.sqrt δ' ^ 2 := by ring
            rw [h1, Real.sq_sqrt hδ'.le]
          rw [hsq]; dsimp only [δ']; linarith
        rw [rootFidelity_comm]
        exact h18.trans (hpetz.trans hnorm))
    let eAB : A × B ≃ Fin dAB := Fintype.equivFin (A × B)
    let eBC : B × C_sys ≃ Fin dBC := Fintype.equivFin (B × C_sys)
    have hρAB : IsDensityMatrix (Matrix.reindex eAB eAB (partialTraceC ρ)) :=
      isDensityMatrix_reindex eAB (isDensityMatrix_partialTraceC hρ.isDensity)
    have hρBC : IsDensityMatrix (Matrix.reindex eBC eBC (partialTraceA ρ)) :=
      isDensityMatrix_reindex eBC (isDensityMatrix_partialTraceA hρ.isDensity)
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
          simp_rw [heq (P₁.estimate a) (P₁.estimate_isDensity a)]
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
          simp_rw [heq (P₂.estimate a) (P₂.estimate_isDensity a)]
      rw [hcongr]; exact hP₂ hρBC
    nlinarith

/-- **Theorem 1 (`main`, OW16 trace-distance upper bound)** (`main.tex` L967, L1005–1014):
`O((d_A² + d_C²) d_B² / ε⁴)` copies suffice for tripartite QMC tomography with trace distance `ε`
and success probability `≥ 2/3`. -/
theorem theorem_1_qmc_tomography_upper_trace_ow16 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A B C_sys : Type) [Fintype A] [Fintype B] [Fintype C_sys]
        [DecidableEq A] [DecidableEq B] [DecidableEq C_sys]
        [Nonempty A] [Nonempty B] [Nonempty C_sys]
        {ε : ℝ}, 0 < ε → ∀ {n : ℕ},
        let dA : ℝ := Fintype.card A
        let dB : ℝ := Fintype.card B
        let dC : ℝ := Fintype.card C_sys
        C * ((dA ^ 2 + dC ^ 2) * dB ^ 2 / ε ^ 4) ≤ (n : ℝ) →
        ∃ P : TomographyProtocol (A × B × C_sys) n,
          ∀ {ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ}, IsQuantumMarkovChain ρ →
            (2 : ℝ) / 3 ≤ P.successProb ρ (fun σ => traceDistance σ ρ ≤ ε) := by
  refine ⟨100000, by norm_num, ?_⟩
  intro A B C_sys _ _ _ _ _ _ _ _ _ ε hε n dA dB dC hn
  by_cases hdeg : Fintype.card (A × B × C_sys) = 1 ∨ 1 ≤ ε
  · refine ⟨constantMaxMixedProtocol (A × B × C_sys) n, fun {ρ} hρ => ?_⟩
    have hgood : traceDistance (maximallyMixed (A × B × C_sys)) ρ ≤ ε := by
      rcases hdeg with h1 | hε1
      · have _ : Subsingleton (A × B × C_sys) := Fintype.card_le_one_iff_subsingleton.mp h1.le
        rw [eq_maximallyMixed_of_subsingleton hρ.isDensity, traceDistance_self]; exact hε.le
      · exact (traceDistance_le_one (isDensityMatrix_maximallyMixed _) hρ.isDensity).trans hε1
    rw [successProb_constantMaxMixedProtocol hρ.isDensity hgood]; norm_num
  · push Not at hdeg
    rcases hdeg with ⟨_, hε1⟩
    have hdA1 : (1 : ℝ) ≤ dA := Nat.one_le_cast.mpr Fintype.card_pos
    have hdB1 : (1 : ℝ) ≤ dB := Nat.one_le_cast.mpr Fintype.card_pos
    have hdC1 : (1 : ℝ) ≤ dC := Nat.one_le_cast.mpr Fintype.card_pos
    set ε' : ℝ := ε ^ 2 / 36
    have hε' : 0 < ε' := by positivity
    set dAB : ℕ := Fintype.card (A × B)
    set dBC : ℕ := Fintype.card (B × C_sys)
    have hdAB_pos : 1 ≤ dAB := Fintype.card_pos
    have hdBC_pos : 1 ≤ dBC := Fintype.card_pos
    have hdAB_r : (dAB : ℝ) = dA * dB := by simp [dAB, dA, dB]
    have hdBC_r : (dBC : ℝ) = dB * dC := by simp [dBC, dB, dC]
    set n₁ : ℕ := Nat.ceil (8 * (dAB : ℝ) ^ 2 / (((1 : ℝ) / 6) * ε' ^ 2))
    set n₂ : ℕ := Nat.ceil (8 * (dBC : ℝ) ^ 2 / (((1 : ℝ) / 6) * ε' ^ 2))
    have hsum_le : n₁ + n₂ ≤ n := by
      have h1 : (n₁ : ℝ) < 8 * (dAB : ℝ) ^ 2 / (((1 : ℝ) / 6) * ε' ^ 2) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : (n₂ : ℝ) < 8 * (dBC : ℝ) ^ 2 / (((1 : ℝ) / 6) * ε' ^ 2) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hsum_eq : 8 * (dAB : ℝ) ^ 2 / (((1 : ℝ) / 6) * ε' ^ 2) +
          8 * (dBC : ℝ) ^ 2 / (((1 : ℝ) / 6) * ε' ^ 2) =
          62208 * ((dA ^ 2 + dC ^ 2) * dB ^ 2 / ε ^ 4) := by
        rw [hdAB_r, hdBC_r]; dsimp only [ε']; field_simp [hε.ne']; ring
      have hterm_ge1 : (1 : ℝ) ≤ (dA ^ 2 + dC ^ 2) * dB ^ 2 / ε ^ 4 := by
        rw [one_le_div (by positivity)]
        have hε4 : ε ^ 4 ≤ 1 := pow_le_one₀ hε.le hε1.le
        have hA2 : (1 : ℝ) ≤ dA ^ 2 := by nlinarith
        have hB2 : (1 : ℝ) ≤ dB ^ 2 := by nlinarith
        have hC2 : (1 : ℝ) ≤ dC ^ 2 := by nlinarith
        nlinarith
      have hlt : ((n₁ + n₂ : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
      exact le_of_lt (Nat.cast_lt.mp hlt)
    obtain ⟨P₁, hP₁⟩ :=
      ow16_high_prob hdAB_pos hε' (η := (1 : ℝ) / 6) (by norm_num) (by norm_num) (Nat.le_ceil _)
    obtain ⟨P₂, hP₂⟩ :=
      ow16_high_prob hdBC_pos hε' (η := (1 : ℝ) / 6) (by norm_num) (by norm_num) (Nat.le_ceil _)
    refine ⟨twoMarginalPetzProtocol hsum_le P₁ P₂, fun {ρ} hρ => ?_⟩
    have hsucc := successProb_twoMarginalPetzProtocol_ge hsum_le P₁ P₂ hρ.isDensity
      (fun σAB => (σAB - partialTraceC ρ).traceNorm < ε')
      (fun σBC => (σBC - partialTraceA ρ).traceNorm < ε')
      (fun σ => traceDistance σ ρ ≤ ε)
      (fun {σAB} {σBC} hσAB hσBC h1 h2 => by
        have h1' : (partialTraceC ρ - σAB).traceNorm ≤ ε' := by
          have : partialTraceC ρ - σAB = -(σAB - partialTraceC ρ) := by abel
          rw [this, Matrix.traceNorm_neg]; exact h1.le
        have h2' : (partialTraceA ρ - σBC).traceNorm ≤ ε' := by
          have : partialTraceA ρ - σBC = -(σBC - partialTraceA ρ) := by abel
          rw [this, Matrix.traceNorm_neg]; exact h2.le
        have h3' : (marginalB ρ - partialTraceRight σBC).traceNorm ≤ ε' := by
          rw [marginalB_eq, ← partialTraceRight_sub_eq]
          exact (traceNorm_partialTraceRight_le _).trans h2'
        have hpetz := theorem_3_8_petz_distance
          (isDensityMatrix_partialTraceC hρ.isDensity) hσAB
          (isDensityMatrix_partialTraceA hρ.isDensity) hσBC
          (marginalB_eq_partialTraceLeft_partialTraceC ρ) rfl h1' h2' h3'
        rw [← petzRecoveryState_eq ρ, ← hρ.eq_petzRecovery] at hpetz
        have hnorm := traceNorm_sub_normalizeSubState_le hρ.isDensity
          (trace_petzTripartiteState_le_one hσAB hσBC)
        have hsqrt : Real.sqrt ε' = ε / 6 := by
          dsimp only [ε']
          rw [Real.sqrt_div (sq_nonneg ε), Real.sqrt_sq hε.le,
            show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have htn : (ρ - tripartitePetzEst σAB σBC).traceNorm ≤ 2 * ε := by
          have h6 : 2 * (Real.sqrt ε' + Real.sqrt ε' + Real.sqrt ε') = ε := by
            rw [hsqrt]; ring
          unfold tripartitePetzEst; linarith
        rw [traceDistance_comm]
        have htd : traceDistance ρ (tripartitePetzEst σAB σBC) =
            (ρ - tripartitePetzEst σAB σBC).traceNorm / 2 := by
          simp [traceDistance, div_eq_inv_mul]
        linarith)
    let eAB : A × B ≃ Fin dAB := Fintype.equivFin (A × B)
    let eBC : B × C_sys ≃ Fin dBC := Fintype.equivFin (B × C_sys)
    have hρAB : IsDensityMatrix (Matrix.reindex eAB eAB (partialTraceC ρ)) :=
      isDensityMatrix_reindex eAB (isDensityMatrix_partialTraceC hρ.isDensity)
    have hρBC : IsDensityMatrix (Matrix.reindex eBC eBC (partialTraceA ρ)) :=
      isDensityMatrix_reindex eBC (isDensityMatrix_partialTraceA hρ.isDensity)
    have hp1 : (5 : ℝ) / 6 ≤ P₁.successProb (Matrix.reindex eAB eAB (partialTraceC ρ))
        (fun σ => (Matrix.reindex eAB.symm eAB.symm σ - partialTraceC ρ).traceNorm < ε') := by
      have heq : ∀ σ : Matrix (Fin dAB) (Fin dAB) ℂ,
          (Matrix.reindex eAB.symm eAB.symm σ - partialTraceC ρ).traceNorm =
            (σ - Matrix.reindex eAB eAB (partialTraceC ρ)).traceNorm := fun σ => by
        rw [← traceNorm_reindex eAB.symm, reindex_sub_eq]
        congr 1; ext x y; simp
      have hcongr : P₁.successProb (Matrix.reindex eAB eAB (partialTraceC ρ))
            (fun σ => (Matrix.reindex eAB.symm eAB.symm σ - partialTraceC ρ).traceNorm < ε') =
          P₁.successProb (Matrix.reindex eAB eAB (partialTraceC ρ))
            (fun σ => (σ - Matrix.reindex eAB eAB (partialTraceC ρ)).traceNorm < ε') := by
        classical
        let _ := P₁.fintypeOutcome
        rw [TomographyProtocol.successProb_eq, TomographyProtocol.successProb_eq]
        refine Finset.sum_congr rfl fun a _ => by simp_rw [heq (P₁.estimate a)]
      rw [hcongr]; linarith [hP₁ hρAB]
    have hp2 : (5 : ℝ) / 6 ≤ P₂.successProb (Matrix.reindex eBC eBC (partialTraceA ρ))
        (fun σ => (Matrix.reindex eBC.symm eBC.symm σ - partialTraceA ρ).traceNorm < ε') := by
      have heq : ∀ σ : Matrix (Fin dBC) (Fin dBC) ℂ,
          (Matrix.reindex eBC.symm eBC.symm σ - partialTraceA ρ).traceNorm =
            (σ - Matrix.reindex eBC eBC (partialTraceA ρ)).traceNorm := fun σ => by
        rw [← traceNorm_reindex eBC.symm, reindex_sub_eq]
        congr 1; ext x y; simp
      have hcongr : P₂.successProb (Matrix.reindex eBC eBC (partialTraceA ρ))
            (fun σ => (Matrix.reindex eBC.symm eBC.symm σ - partialTraceA ρ).traceNorm < ε') =
          P₂.successProb (Matrix.reindex eBC eBC (partialTraceA ρ))
            (fun σ => (σ - Matrix.reindex eBC eBC (partialTraceA ρ)).traceNorm < ε') := by
        classical
        let _ := P₂.fintypeOutcome
        rw [TomographyProtocol.successProb_eq, TomographyProtocol.successProb_eq]
        refine Finset.sum_congr rfl fun a _ => by simp_rw [heq (P₂.estimate a)]
      rw [hcongr]; linarith [hP₂ hρBC]
    nlinarith

/-- **Theorem 1 (`main`, combined `min` infidelity upper bound)** (`main.tex` L339, L963):
`O(min{(d_A² + d_C²) d_B² log(d_A d_B d_C / δ) / δ, (d_A² + d_C²) d_B² / δ⁴})` copies suffice for
tripartite QMC tomography with infidelity `δ`. -/
theorem theorem_1_qmc_tomography_upper_infidelity :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A B C_sys : Type) [Fintype A] [Fintype B] [Fintype C_sys]
        [DecidableEq A] [DecidableEq B] [DecidableEq C_sys]
        [Nonempty A] [Nonempty B] [Nonempty C_sys]
        {δ : ℝ}, 0 < δ → ∀ {n : ℕ},
        let dA : ℝ := Fintype.card A
        let dB : ℝ := Fintype.card B
        let dC : ℝ := Fintype.card C_sys
        C * min ((dA ^ 2 + dC ^ 2) * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ)
          ((dA ^ 2 + dC ^ 2) * dB ^ 2 / δ ^ 4) ≤ (n : ℝ) →
        ∃ P : TomographyProtocol (A × B × C_sys) n,
          ∀ {ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ}, IsQuantumMarkovChain ρ →
            (2 : ℝ) / 3 ≤ P.successProb ρ (fun σ => 1 - δ ≤ rootFidelity σ ρ) := by
  obtain ⟨C₁, hC₁, hHHJ⟩ := theorem_1_qmc_tomography_upper_infidelity_hhj
  obtain ⟨C₂, hC₂, hOW⟩ := theorem_1_qmc_tomography_upper_trace_ow16
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  intro A B C_sys _ _ _ _ _ _ _ _ _ δ hδ n dA dB dC hn
  rcases le_total
      ((dA ^ 2 + dC ^ 2) * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ)
      ((dA ^ 2 + dC ^ 2) * dB ^ 2 / δ ^ 4) with hle | hle
  · rw [min_eq_left hle] at hn
    by_cases hlog : 0 ≤ Real.log (dA * dB * dC / δ)
    · have h1 : C₁ * ((dA ^ 2 + dC ^ 2) * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ) ≤ (n : ℝ) :=
        (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity)).trans hn
      exact hHHJ A B C_sys hδ h1
    · have h1 : C₁ * ((dA ^ 2 + dC ^ 2) * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ) ≤ (n : ℝ) := by
        have hneg : C₁ * ((dA ^ 2 + dC ^ 2) * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ) ≤ 0 := by
          have : (dA ^ 2 + dC ^ 2) * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hlog)) hδ.le
          exact mul_nonpos_of_nonneg_of_nonpos hC₁.le this
        exact hneg.trans (Nat.cast_nonneg n)
      exact hHHJ A B C_sys hδ h1
  · rw [min_eq_right hle] at hn
    have h2 : C₂ * ((dA ^ 2 + dC ^ 2) * dB ^ 2 / δ ^ 4) ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity)).trans hn
    obtain ⟨P, hP⟩ := hOW A B C_sys hδ h2
    refine ⟨P, fun {ρ} hρ => (hP hρ).trans ?_⟩
    classical
    classical
    let _ := P.fintypeOutcome
    rw [TomographyProtocol.successProb_eq, TomographyProtocol.successProb_eq]
    refine Finset.sum_le_sum fun a _ => ?_
    have hp :=
      POVM.densityProb_nonneg P.povm (isDensityMatrix_tensorPowerState n hρ.isDensity).posSemidef a
    by_cases htd : traceDistance (P.estimate a) ρ ≤ δ
    · have hf : 1 - δ ≤ rootFidelity (P.estimate a) ρ := by
        have ha := lemma_2_1_a (P.estimate_isDensity a) hρ.isDensity
        have htd_eq : traceDistance (P.estimate a) ρ = (P.estimate a - ρ).traceNorm / 2 := by
          simp [traceDistance, div_eq_inv_mul]
        linarith
      simp [htd, hf]
    · simp only [htd, ↓reduceIte]; split_ifs <;> linarith

/-- **Theorem 1 (`main`, combined `min` trace-distance upper bound)** (`main.tex` L339, L967):
`O(min{(d_A² + d_C²) d_B² log(d_A d_B d_C / ε) / ε², (d_A² + d_C²) d_B² / ε⁴})` copies suffice for
tripartite QMC tomography with trace distance `ε`. -/
theorem theorem_1_qmc_tomography_upper_trace :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A B C_sys : Type) [Fintype A] [Fintype B] [Fintype C_sys]
        [DecidableEq A] [DecidableEq B] [DecidableEq C_sys]
        [Nonempty A] [Nonempty B] [Nonempty C_sys]
        {ε : ℝ}, 0 < ε → ∀ {n : ℕ},
        let dA : ℝ := Fintype.card A
        let dB : ℝ := Fintype.card B
        let dC : ℝ := Fintype.card C_sys
        C * min ((dA ^ 2 + dC ^ 2) * dB ^ 2 * Real.log (dA * dB * dC / ε) / ε ^ 2)
          ((dA ^ 2 + dC ^ 2) * dB ^ 2 / ε ^ 4) ≤ (n : ℝ) →
        ∃ P : TomographyProtocol (A × B × C_sys) n,
          ∀ {ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ}, IsQuantumMarkovChain ρ →
            (2 : ℝ) / 3 ≤ P.successProb ρ (fun σ => traceDistance σ ρ ≤ ε) := by
  obtain ⟨C₁, hC₁, hHHJ⟩ := theorem_1_qmc_tomography_upper_infidelity_hhj
  obtain ⟨C₂, hC₂, hOW⟩ := theorem_1_qmc_tomography_upper_trace_ow16
  refine ⟨max (6 * C₁) C₂, by positivity, ?_⟩
  intro A B C_sys _ _ _ _ _ _ _ _ _ ε hε n dA dB dC hn
  rcases le_total
      ((dA ^ 2 + dC ^ 2) * dB ^ 2 * Real.log (dA * dB * dC / ε) / ε ^ 2)
      ((dA ^ 2 + dC ^ 2) * dB ^ 2 / ε ^ 4) with hle | hle
  · rw [min_eq_left hle] at hn
    by_cases hdeg : Fintype.card (A × B × C_sys) = 1 ∨ 1 ≤ ε
    · refine ⟨constantMaxMixedProtocol (A × B × C_sys) n, fun {ρ} hρ => ?_⟩
      have hgood : traceDistance (maximallyMixed (A × B × C_sys)) ρ ≤ ε := by
        rcases hdeg with h1 | hε1
        · have _ : Subsingleton (A × B × C_sys) := Fintype.card_le_one_iff_subsingleton.mp h1.le
          rw [eq_maximallyMixed_of_subsingleton hρ.isDensity, traceDistance_self]; exact hε.le
        · exact (traceDistance_le_one (isDensityMatrix_maximallyMixed _) hρ.isDensity).trans hε1
      rw [successProb_constantMaxMixedProtocol hρ.isDensity hgood]; norm_num
    · push Not at hdeg
      rcases hdeg with ⟨hcard1, hε1⟩
      have hdA1 : (1 : ℝ) ≤ dA := Nat.one_le_cast.mpr Fintype.card_pos
      have hdB1 : (1 : ℝ) ≤ dB := Nat.one_le_cast.mpr Fintype.card_pos
      have hdC1 : (1 : ℝ) ≤ dC := Nat.one_le_cast.mpr Fintype.card_pos
      have hprod_ge2 : (2 : ℝ) ≤ dA * dB * dC := by
        have hpos : 1 ≤ Fintype.card (A × B × C_sys) := Fintype.card_pos
        have hc : (2 : ℝ) ≤ (Fintype.card (A × B × C_sys) : ℝ) := by
          exact_mod_cast (by omega : 2 ≤ _)
        simpa [dA, dB, dC, Fintype.card_prod, mul_assoc] using hc
      set δ : ℝ := ε ^ 2 / 2
      have hδ : 0 < δ := by positivity
      have hlog3 : Real.log (dA * dB * dC / δ) ≤ 3 * Real.log (dA * dB * dC / ε) := by
        have hpow : dA * dB * dC / δ ≤ (dA * dB * dC / ε) ^ 3 := by
          dsimp only [δ]
          rw [div_pow, div_div_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos hε) (by positivity)]
          have h1 : (2 : ℝ) ≤ dA * dB * dC / ε := by rw [le_div_iff₀ hε]; nlinarith
          have h2 : (dA * dB * dC) ^ 2 ≥ 2 * (dA * dB * dC) := by nlinarith
          have h3 : (dA * dB * dC) ^ 3 ≥ 2 * (dA * dB * dC) * ε := by
            have : (dA * dB * dC) ^ 3 = (dA * dB * dC) ^ 2 * (dA * dB * dC) := by ring
            nlinarith
          nlinarith [sq_pos_of_pos hε]
        have h := Real.log_le_log (by positivity) hpow
        rwa [Real.log_pow] at h
      have hn' : C₁ * ((dA ^ 2 + dC ^ 2) * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ) ≤ (n : ℝ) := by
        have h1 : C₁ * ((dA ^ 2 + dC ^ 2) * dB ^ 2 * Real.log (dA * dB * dC / δ) / δ) ≤
            (6 * C₁) * ((dA ^ 2 + dC ^ 2) * dB ^ 2 * Real.log (dA * dB * dC / ε) / ε ^ 2) := by
          dsimp only [δ]
          have hnum := mul_le_mul_of_nonneg_left hlog3
            (show 0 ≤ (dA ^ 2 + dC ^ 2) * dB ^ 2 by positivity)
          have hdiv := div_le_div_of_nonneg_right hnum (show 0 ≤ ε ^ 2 / 2 by positivity)
          have hm := mul_le_mul_of_nonneg_left hdiv hC₁.le
          calc C₁ * ((dA ^ 2 + dC ^ 2) * dB ^ 2 * Real.log (dA * dB * dC / (ε ^ 2 / 2)) /
                  (ε ^ 2 / 2))
              ≤ C₁ * ((dA ^ 2 + dC ^ 2) * dB ^ 2 * (3 * Real.log (dA * dB * dC / ε)) /
                  (ε ^ 2 / 2)) := hm
            _ = (6 * C₁) * ((dA ^ 2 + dC ^ 2) * dB ^ 2 * Real.log (dA * dB * dC / ε) / ε ^ 2) := by
                field_simp [hε.ne']; ring
        have hlog_nn : 0 ≤ Real.log (dA * dB * dC / ε) := Real.log_nonneg (by
          rw [one_le_div hε]; nlinarith)
        exact h1.trans
          ((mul_le_mul_of_nonneg_right (le_max_left (6 * C₁) C₂) (by positivity)).trans hn)
      obtain ⟨P, hP⟩ := hHHJ A B C_sys hδ hn'
      refine ⟨P, fun {ρ} hρ => (hP hρ).trans ?_⟩
      classical
      classical
      let _ := P.fintypeOutcome
      rw [TomographyProtocol.successProb_eq, TomographyProtocol.successProb_eq]
      refine Finset.sum_le_sum fun a _ => ?_
      have hp :=
      POVM.densityProb_nonneg P.povm (isDensityMatrix_tensorPowerState n hρ.isDensity).posSemidef a
      by_cases hf : 1 - δ ≤ rootFidelity (P.estimate a) ρ
      · have htd : traceDistance (P.estimate a) ρ ≤ ε := by
          have hfg := lemma_2_1_b_repaired (P.estimate_isDensity a) hρ.isDensity
          have htd_eq : traceDistance (P.estimate a) ρ = (P.estimate a - ρ).traceNorm / 2 := by
            simp [traceDistance, div_eq_inv_mul]
          have h1 : (1 - δ) ^ 2 ≤ rootFidelity (P.estimate a) ρ ^ 2 :=
            pow_le_pow_left₀ (by dsimp only [δ]; nlinarith) hf 2
          have hsq : traceDistance (P.estimate a) ρ ^ 2 ≤ ε ^ 2 := by
            rw [htd_eq]; dsimp only [δ] at h1; nlinarith [sq_nonneg δ]
          nlinarith [traceDistance_nonneg (P.estimate a) ρ]
        simp [hf, htd]
      · simp only [hf, ↓reduceIte]; split_ifs <;> linarith
  · rw [min_eq_right hle] at hn
    have h2 : C₂ * ((dA ^ 2 + dC ^ 2) * dB ^ 2 / ε ^ 4) ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_right (6 * C₁) C₂) (by positivity)).trans hn
    exact hOW A B C_sys hε h2

/-- **Theorem 1 (`main`, lower bound for infidelity `δ`)** (`main.tex` L963, L1019–1029):
there exists `c > 0` such that whenever `2 ≤ |A × B × C|` and `0 < δ ≤ 1 / 144000000`, any
`n`-copy tomography protocol recovering every tripartite QMC with infidelity `≤ δ` and probability
`≥ 2/3` requires `c * (d_A² + d_C²) * d_B² / δ ≤ n`. -/
theorem theorem_1_qmc_tomography_lower_infidelity :
    ∃ c : ℝ, 0 < c ∧
      ∀ (A B C_sys : Type) [Fintype A] [Fintype B] [Fintype C_sys]
        [DecidableEq A] [DecidableEq B] [DecidableEq C_sys]
        [Nonempty A] [Nonempty B] [Nonempty C_sys],
        2 ≤ Fintype.card (A × B × C_sys) →
        ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 144000000 →
        ∀ {n : ℕ} (P : TomographyProtocol (A × B × C_sys) n),
          (∀ {ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ}, IsQuantumMarkovChain ρ →
            (2 : ℝ) / 3 ≤ P.successProb ρ (fun σ => 1 - δ ≤ rootFidelity σ ρ)) →
          let dA : ℝ := Fintype.card A
          let dB : ℝ := Fintype.card B
          let dC : ℝ := Fintype.card C_sys
          c * ((dA ^ 2 + dC ^ 2) * dB ^ 2 / δ) ≤ (n : ℝ) := by
  obtain ⟨c₀, hc₀, hlow⟩ := hhj_lower_infidelity_fullRank
  refine ⟨c₀ / 2, by positivity, ?_⟩
  intro A B C_sys _ _ _ _ _ _ _ _ _ hcard2 δ hδ_pos hδ_le n P hsucc dA dB dC
  let _ := P.fintypeOutcome
  -- Pull back P to A × B via ρ_AB ↦ ρ_AB ⊗ (I_C / d_C)
  have hAB_lb : 2 ≤ Fintype.card (A × B) → c₀ * (dA * dB) ^ 2 / δ ≤ (n : ℝ) := fun h2 => by
    let eAB : A × B ≃ Fin (Fintype.card (A × B)) := Fintype.equivFin (A × B)
    let eC : A × B × C_sys ≃ (A × B) × C_sys := (Equiv.prodAssoc A B C_sys).symm
    let PAB : TomographyProtocol (Fin (Fintype.card (A × B))) n :=
      { Outcome := P.Outcome
        fintypeOutcome := P.fintypeOutcome
        povm := reindexCopiesPOVM eAB.symm (pullbackProdMaxMixedPOVM eC P.povm)
        estimate := fun a => Matrix.reindex eAB eAB (partialTraceC (P.estimate a))
        estimate_isDensity := fun a =>
          isDensityMatrix_reindex eAB (isDensityMatrix_partialTraceC (P.estimate_isDensity a)) }
    have hPAB : ∀ ρ, IsDensityMatrix ρ →
        (2 : ℝ) / 3 ≤ PAB.successProb ρ (fun σ => 1 - δ ≤ rootFidelity σ ρ) := fun ρ hρ => by
      let ρAB := Matrix.reindex eAB.symm eAB.symm ρ
      have hρAB : IsDensityMatrix ρAB := isDensityMatrix_reindex eAB.symm hρ
      have hqmc := isQuantumMarkovChain_embedABProdMaxMixed (C := C_sys) hρAB
      refine (hsucc hqmc).trans ?_
      classical
      rw [TomographyProtocol.successProb_eq, TomographyProtocol.successProb_eq]
      refine Finset.sum_le_sum fun a _ => ?_
      have hp : PAB.povm.densityProb (tensorPowerState n ρ) a =
          P.povm.densityProb (tensorPowerState n (embedABProdMaxMixed (C := C_sys) ρAB)) a := by
        change (reindexCopiesPOVM eAB.symm (pullbackProdMaxMixedPOVM eC P.povm)).densityProb
            (tensorPowerState n ρ) a = _
        rw [densityProb_reindexCopiesPOVM, densityProb_pullbackProdMaxMixedPOVM]
        congr 2
        simpa [eC, ρAB] using (embedABProdMaxMixed_eq_reindex (C := C_sys) ρAB).symm
      rw [hp]
      have hnn := POVM.densityProb_nonneg P.povm
        (isDensityMatrix_tensorPowerState n hqmc.isDensity).posSemidef a
      by_cases hf : 1 - δ ≤ rootFidelity (P.estimate a) (embedABProdMaxMixed (C := C_sys) ρAB)
      · have hf' : 1 - δ ≤ rootFidelity (PAB.estimate a) ρ := by
          have hpt : partialTraceC (embedABProdMaxMixed (C := C_sys) ρAB) = ρAB := by
            ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
            have hc_ne : (Fintype.card C_sys : ℂ) ≠ 0 :=
              Nat.cast_ne_zero.mpr Fintype.card_ne_zero
            simp only [partialTraceC_eq, partialTraceRight_apply, embedABProdMaxMixed_eq_reindex,
              Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
              Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, kroneckerMap_apply,
              Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp [hc_ne]
          have hdpi : rootFidelity (P.estimate a) (embedABProdMaxMixed (C := C_sys) ρAB) ≤
              rootFidelity (partialTraceC (P.estimate a)) ρAB := by
            have hre := rootFidelity_reindex eC (P.estimate_isDensity a).posSemidef
              hqmc.isDensity.posSemidef
            have h1 := rootFidelity_le_partialTraceRight
              ((P.estimate_isDensity a).posSemidef.submatrix eC.symm)
              (hqmc.isDensity.posSemidef.submatrix eC.symm)
            change rootFidelity (Matrix.reindex eC eC (P.estimate a))
                (Matrix.reindex eC eC (embedABProdMaxMixed (C := C_sys) ρAB)) ≤
              rootFidelity (partialTraceC (P.estimate a))
                (partialTraceC (embedABProdMaxMixed (C := C_sys) ρAB)) at h1
            rw [hre, hpt] at h1
            exact h1
          have hre2 : rootFidelity (PAB.estimate a) ρ =
              rootFidelity (partialTraceC (P.estimate a)) ρAB := by
            change rootFidelity (Matrix.reindex eAB eAB (partialTraceC (P.estimate a))) ρ = _
            have h1 := rootFidelity_reindex eAB
              (isDensityMatrix_partialTraceC (P.estimate_isDensity a)).posSemidef hρAB.posSemidef
            have h2 : Matrix.reindex eAB eAB ρAB = ρ := by ext x y; simp [ρAB]
            rwa [h2] at h1
          linarith
        simp [hf, hf']
      · simp only [hf, ↓reduceIte]; split_ifs <;> linarith
    have hm := hlow (Fintype.card (A × B)) h2 δ hδ_pos hδ_le n PAB hPAB
    simpa [dA, dB, Fintype.card_prod] using hm
  -- Symmetrically pull back P to B × C via ρ_BC ↦ (I_A / d_A) ⊗ ρ_BC
  have hBC_lb : 2 ≤ Fintype.card (B × C_sys) → c₀ * (dB * dC) ^ 2 / δ ≤ (n : ℝ) := fun h2 => by
    let eBC : B × C_sys ≃ Fin (Fintype.card (B × C_sys)) := Fintype.equivFin (B × C_sys)
    let eA : A × B × C_sys ≃ (B × C_sys) × A := Equiv.prodComm A (B × C_sys)
    let PBC : TomographyProtocol (Fin (Fintype.card (B × C_sys))) n :=
      { Outcome := P.Outcome
        fintypeOutcome := P.fintypeOutcome
        povm := reindexCopiesPOVM eBC.symm (pullbackProdMaxMixedPOVM eA P.povm)
        estimate := fun a => Matrix.reindex eBC eBC (partialTraceA (P.estimate a))
        estimate_isDensity := fun a =>
          isDensityMatrix_reindex eBC (isDensityMatrix_partialTraceA (P.estimate_isDensity a)) }
    have hPBC : ∀ ρ, IsDensityMatrix ρ →
        (2 : ℝ) / 3 ≤ PBC.successProb ρ (fun σ => 1 - δ ≤ rootFidelity σ ρ) := fun ρ hρ => by
      let ρBC := Matrix.reindex eBC.symm eBC.symm ρ
      have hρBC : IsDensityMatrix ρBC := isDensityMatrix_reindex eBC.symm hρ
      have hqmc := isQuantumMarkovChain_embedBCProdMaxMixed (A := A) hρBC
      refine (hsucc hqmc).trans ?_
      classical
      rw [TomographyProtocol.successProb_eq, TomographyProtocol.successProb_eq]
      refine Finset.sum_le_sum fun a _ => ?_
      have hp : PBC.povm.densityProb (tensorPowerState n ρ) a =
          P.povm.densityProb (tensorPowerState n (embedBCProdMaxMixed (A := A) ρBC)) a := by
        change (reindexCopiesPOVM eBC.symm (pullbackProdMaxMixedPOVM eA P.povm)).densityProb
            (tensorPowerState n ρ) a = _
        rw [densityProb_reindexCopiesPOVM, densityProb_pullbackProdMaxMixedPOVM]
        congr 2
        simpa [eA, ρBC] using (embedBCProdMaxMixed_eq_reindex (A := A) ρBC).symm
      rw [hp]
      have hnn := POVM.densityProb_nonneg P.povm
        (isDensityMatrix_tensorPowerState n hqmc.isDensity).posSemidef a
      by_cases hf : 1 - δ ≤ rootFidelity (P.estimate a) (embedBCProdMaxMixed (A := A) ρBC)
      · have hf' : 1 - δ ≤ rootFidelity (PBC.estimate a) ρ := by
          have hpt : partialTraceA (embedBCProdMaxMixed (A := A) ρBC) = ρBC := by
            ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
            have ha_ne : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
            simp only [partialTraceA_eq, partialTraceLeft_apply, embedBCProdMaxMixed_eq_reindex,
              Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
              Equiv.prodComm_apply, Prod.swap_prod_mk, kroneckerMap_apply, Matrix.smul_apply,
              Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul]
            field_simp [ha_ne]
          have hdpi : rootFidelity (P.estimate a) (embedBCProdMaxMixed (A := A) ρBC) ≤
              rootFidelity (partialTraceA (P.estimate a)) ρBC := by
            have h1 := rootFidelity_le_partialTraceLeft (P.estimate_isDensity a).posSemidef
              hqmc.isDensity.posSemidef
            change rootFidelity (P.estimate a) (embedBCProdMaxMixed (A := A) ρBC) ≤
              rootFidelity (partialTraceA (P.estimate a))
                (partialTraceA (embedBCProdMaxMixed (A := A) ρBC)) at h1
            rwa [hpt] at h1
          have hre2 : rootFidelity (PBC.estimate a) ρ =
              rootFidelity (partialTraceA (P.estimate a)) ρBC := by
            change rootFidelity (Matrix.reindex eBC eBC (partialTraceA (P.estimate a))) ρ = _
            have h1 := rootFidelity_reindex eBC
              (isDensityMatrix_partialTraceA (P.estimate_isDensity a)).posSemidef hρBC.posSemidef
            have h2 : Matrix.reindex eBC eBC ρBC = ρ := by ext x y; simp [ρBC]
            rwa [h2] at h1
          linarith
        simp [hf, hf']
      · simp only [hf, ↓reduceIte]; split_ifs <;> linarith
    have hm := hlow (Fintype.card (B × C_sys)) h2 δ hδ_pos hδ_le n PBC hPBC
    simpa [dB, dC, Fintype.card_prod] using hm
  by_cases h1 : 2 ≤ Fintype.card (A × B)
  · by_cases h2 : 2 ≤ Fintype.card (B × C_sys)
    · have ha := hAB_lb h1; have hb := hBC_lb h2
      have havg : (c₀ / 2) * ((dA ^ 2 + dC ^ 2) * dB ^ 2 / δ) =
          (c₀ * (dA * dB) ^ 2 / δ + c₀ * (dB * dC) ^ 2 / δ) / 2 := by ring
      linarith
    · have hbc1 : Fintype.card (B × C_sys) = 1 := by
        have := Fintype.card_pos (α := B × C_sys); omega
      have hdC_eq1 : dC = 1 := by
        have hmul : Fintype.card B * Fintype.card C_sys = 1 := by simpa using hbc1
        have hC1 : Fintype.card C_sys = 1 := Nat.eq_one_of_mul_eq_one_left hmul
        simp [dC, hC1]
      have hdA_ge1 : (1 : ℝ) ≤ dA := Nat.one_le_cast.mpr Fintype.card_pos
      have ha := hAB_lb h1
      have hle : (c₀ / 2) * ((dA ^ 2 + dC ^ 2) * dB ^ 2 / δ) ≤ c₀ * (dA * dB) ^ 2 / δ := by
        rw [hdC_eq1]
        have hA2 : (1 : ℝ) ≤ dA ^ 2 := by nlinarith
        have h1' : (dA ^ 2 + 1 ^ 2) * dB ^ 2 ≤ 2 * (dA * dB) ^ 2 := by
          calc (dA ^ 2 + 1 ^ 2) * dB ^ 2
              ≤ (dA ^ 2 + dA ^ 2) * dB ^ 2 := by gcongr
            _ = 2 * (dA * dB) ^ 2 := by ring
        have hdiv := div_le_div_of_nonneg_right h1' hδ_pos.le
        have hmul := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ c₀ / 2 by positivity)
        calc (c₀ / 2) * ((dA ^ 2 + 1 ^ 2) * dB ^ 2 / δ)
            ≤ (c₀ / 2) * (2 * (dA * dB) ^ 2 / δ) := hmul
          _ = c₀ * (dA * dB) ^ 2 / δ := by ring
      exact hle.trans ha
  · have hab1 : Fintype.card (A × B) = 1 := by
      have := Fintype.card_pos (α := A × B); omega
    have hmul : Fintype.card A * Fintype.card B = 1 := by simpa using hab1
    have hA1 : Fintype.card A = 1 := Nat.eq_one_of_mul_eq_one_right hmul
    have hB1 : Fintype.card B = 1 := Nat.eq_one_of_mul_eq_one_left hmul
    have h2 : 2 ≤ Fintype.card (B × C_sys) := by
      have hc : Fintype.card A * (Fintype.card B * Fintype.card C_sys) =
          Fintype.card (A × B × C_sys) := by simp [Fintype.card_prod]
      rw [hA1, one_mul] at hc
      simpa [Fintype.card_prod] using hc.symm ▸ hcard2
    have hdA_eq1 : dA = 1 := by simp [dA, hA1]
    have hdC_ge1 : (1 : ℝ) ≤ dC := Nat.one_le_cast.mpr Fintype.card_pos
    have hb := hBC_lb h2
    have hle : (c₀ / 2) * ((dA ^ 2 + dC ^ 2) * dB ^ 2 / δ) ≤ c₀ * (dB * dC) ^ 2 / δ := by
      rw [hdA_eq1]
      have hC2 : (1 : ℝ) ≤ dC ^ 2 := by nlinarith
      have h1' : (1 ^ 2 + dC ^ 2) * dB ^ 2 ≤ 2 * (dB * dC) ^ 2 := by
        calc (1 ^ 2 + dC ^ 2) * dB ^ 2
            ≤ (dC ^ 2 + dC ^ 2) * dB ^ 2 := by gcongr
          _ = 2 * (dB * dC) ^ 2 := by ring
      have hdiv := div_le_div_of_nonneg_right h1' hδ_pos.le
      have hmul' := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ c₀ / 2 by positivity)
      calc (c₀ / 2) * ((1 ^ 2 + dC ^ 2) * dB ^ 2 / δ)
          ≤ (c₀ / 2) * (2 * (dB * dC) ^ 2 / δ) := hmul'
        _ = c₀ * (dB * dC) ^ 2 / δ := by ring
    exact hle.trans hb

/-- **Theorem 1 (`main`, lower bound for trace distance `ε`)** (`main.tex` L967, L1019–1025):
there exists `c > 0` such that whenever `2 ≤ |A × B × C|` and `0 < ε ≤ 1 / 8000`, any `n`-copy
tomography protocol recovering every tripartite QMC within trace distance `ε` with probability
`≥ 2/3` requires `c * (d_A² + d_C²) * d_B² / ε² ≤ n`. -/
theorem theorem_1_qmc_tomography_lower_trace :
    ∃ c : ℝ, 0 < c ∧
      ∀ (A B C_sys : Type) [Fintype A] [Fintype B] [Fintype C_sys]
        [DecidableEq A] [DecidableEq B] [DecidableEq C_sys]
        [Nonempty A] [Nonempty B] [Nonempty C_sys],
        2 ≤ Fintype.card (A × B × C_sys) →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 8000 →
        ∀ {n : ℕ} (P : TomographyProtocol (A × B × C_sys) n),
          (∀ {ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ}, IsQuantumMarkovChain ρ →
            (2 : ℝ) / 3 ≤ P.successProb ρ (fun σ => traceDistance σ ρ ≤ ε)) →
          let dA : ℝ := Fintype.card A
          let dB : ℝ := Fintype.card B
          let dC : ℝ := Fintype.card C_sys
          c * ((dA ^ 2 + dC ^ 2) * dB ^ 2 / ε ^ 2) ≤ (n : ℝ) := by
  obtain ⟨c₀, hc₀, hlow⟩ := lemma_2_2_hhj_lower_trace
  refine ⟨c₀ / 8, by positivity, ?_⟩
  intro A B C_sys _ _ _ _ _ _ _ _ _ hcard2 ε hε_pos hε_le n P hsucc dA dB dC
  let _ := P.fintypeOutcome
  have h2ε_pos : 0 < 2 * ε := by positivity
  have h2ε_le : 2 * ε ≤ 1 / 4000 := by linarith
  have hAB_lb : 2 ≤ Fintype.card (A × B) → c₀ * (dA * dB) ^ 2 / (2 * ε) ^ 2 ≤ (n : ℝ) :=
    fun h2 => by
    let eAB : A × B ≃ Fin (Fintype.card (A × B)) := Fintype.equivFin (A × B)
    let eC : A × B × C_sys ≃ (A × B) × C_sys := (Equiv.prodAssoc A B C_sys).symm
    let PAB : TomographyProtocol (Fin (Fintype.card (A × B))) n :=
      { Outcome := P.Outcome
        fintypeOutcome := P.fintypeOutcome
        povm := reindexCopiesPOVM eAB.symm (pullbackProdMaxMixedPOVM eC P.povm)
        estimate := fun a => Matrix.reindex eAB eAB (partialTraceC (P.estimate a))
        estimate_isDensity := fun a =>
          isDensityMatrix_reindex eAB (isDensityMatrix_partialTraceC (P.estimate_isDensity a)) }
    have hPAB : ∀ ρ, IsDensityMatrix ρ →
        (2 : ℝ) / 3 ≤ PAB.successProb ρ (fun σ => (σ - ρ).traceNorm ≤ 2 * ε) := fun ρ hρ => by
      let ρAB := Matrix.reindex eAB.symm eAB.symm ρ
      have hρAB : IsDensityMatrix ρAB := isDensityMatrix_reindex eAB.symm hρ
      have hqmc := isQuantumMarkovChain_embedABProdMaxMixed (C := C_sys) hρAB
      refine (hsucc hqmc).trans ?_
      classical
      rw [TomographyProtocol.successProb_eq, TomographyProtocol.successProb_eq]
      refine Finset.sum_le_sum fun a _ => ?_
      have hp : PAB.povm.densityProb (tensorPowerState n ρ) a =
          P.povm.densityProb (tensorPowerState n (embedABProdMaxMixed (C := C_sys) ρAB)) a := by
        change (reindexCopiesPOVM eAB.symm (pullbackProdMaxMixedPOVM eC P.povm)).densityProb
            (tensorPowerState n ρ) a = _
        rw [densityProb_reindexCopiesPOVM, densityProb_pullbackProdMaxMixedPOVM]
        congr 2
        simpa [eC, ρAB] using (embedABProdMaxMixed_eq_reindex (C := C_sys) ρAB).symm
      rw [hp]
      have hnn := POVM.densityProb_nonneg P.povm
        (isDensityMatrix_tensorPowerState n hqmc.isDensity).posSemidef a
      by_cases htd : traceDistance (P.estimate a) (embedABProdMaxMixed (C := C_sys) ρAB) ≤ ε
      · have htn' : (PAB.estimate a - ρ).traceNorm ≤ 2 * ε := by
          have hpt : partialTraceC (embedABProdMaxMixed (C := C_sys) ρAB) = ρAB := by
            ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
            have hc_ne : (Fintype.card C_sys : ℂ) ≠ 0 :=
              Nat.cast_ne_zero.mpr Fintype.card_ne_zero
            simp only [partialTraceC_eq, partialTraceRight_apply, embedABProdMaxMixed_eq_reindex,
              Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
              Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, kroneckerMap_apply,
              Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp [hc_ne]
          have h1 : (PAB.estimate a - ρ).traceNorm =
              (partialTraceC (P.estimate a) - ρAB).traceNorm := by
            change (Matrix.reindex eAB eAB (partialTraceC (P.estimate a)) - ρ).traceNorm = _
            have h2 : Matrix.reindex eAB eAB ρAB = ρ := by ext x y; simp [ρAB]
            rw [← h2, ← reindex_sub_eq, traceNorm_reindex]
          rw [h1, ← hpt]
          have hsub : partialTraceC (P.estimate a) -
                partialTraceC (embedABProdMaxMixed (C := C_sys) ρAB) =
              partialTraceRight (Matrix.reindex eC eC
                (P.estimate a - embedABProdMaxMixed (C := C_sys) ρAB)) := by
            ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
            simp [partialTraceC_eq, partialTraceRight_apply, Matrix.reindex_apply, eC,
              Finset.sum_sub_distrib]
          rw [hsub]
          calc (partialTraceRight (Matrix.reindex eC eC
                  (P.estimate a - embedABProdMaxMixed (C := C_sys) ρAB))).traceNorm
              ≤ (Matrix.reindex eC eC
                  (P.estimate a - embedABProdMaxMixed (C := C_sys) ρAB)).traceNorm :=
                traceNorm_partialTraceRight_le _
            _ = (P.estimate a - embedABProdMaxMixed (C := C_sys) ρAB).traceNorm :=
                traceNorm_reindex eC _
            _ ≤ 2 * ε := by
                have htd_eq : traceDistance (P.estimate a) (embedABProdMaxMixed (C := C_sys) ρAB) =
                    (P.estimate a - embedABProdMaxMixed (C := C_sys) ρAB).traceNorm / 2 := by
                  simp [traceDistance, div_eq_inv_mul]
                linarith
        simp [htd, htn']
      · simp only [htd, ↓reduceIte]; split_ifs <;> linarith
    have hm := hlow (Fintype.card (A × B)) h2 (2 * ε) h2ε_pos h2ε_le n PAB hPAB
    simpa [dA, dB, Fintype.card_prod] using hm
  have hBC_lb : 2 ≤ Fintype.card (B × C_sys) → c₀ * (dB * dC) ^ 2 / (2 * ε) ^ 2 ≤ (n : ℝ) :=
    fun h2 => by
      let eBC : B × C_sys ≃ Fin (Fintype.card (B × C_sys)) := Fintype.equivFin (B × C_sys)
      let eA : A × B × C_sys ≃ (B × C_sys) × A := Equiv.prodComm A (B × C_sys)
      let PBC : TomographyProtocol (Fin (Fintype.card (B × C_sys))) n :=
        { Outcome := P.Outcome
          fintypeOutcome := P.fintypeOutcome
          povm := reindexCopiesPOVM eBC.symm (pullbackProdMaxMixedPOVM eA P.povm)
          estimate := fun a => Matrix.reindex eBC eBC (partialTraceA (P.estimate a))
          estimate_isDensity := fun a =>
            isDensityMatrix_reindex eBC (isDensityMatrix_partialTraceA (P.estimate_isDensity a)) }
      have hPBC : ∀ ρ, IsDensityMatrix ρ →
          (2 : ℝ) / 3 ≤ PBC.successProb ρ (fun σ => (σ - ρ).traceNorm ≤ 2 * ε) := fun ρ hρ => by
        let ρBC := Matrix.reindex eBC.symm eBC.symm ρ
        have hρBC : IsDensityMatrix ρBC := isDensityMatrix_reindex eBC.symm hρ
        have hqmc := isQuantumMarkovChain_embedBCProdMaxMixed (A := A) hρBC
        refine (hsucc hqmc).trans ?_
        classical
        rw [TomographyProtocol.successProb_eq, TomographyProtocol.successProb_eq]
        refine Finset.sum_le_sum fun a _ => ?_
        have hp : PBC.povm.densityProb (tensorPowerState n ρ) a =
            P.povm.densityProb (tensorPowerState n (embedBCProdMaxMixed (A := A) ρBC)) a := by
          change (reindexCopiesPOVM eBC.symm (pullbackProdMaxMixedPOVM eA P.povm)).densityProb
              (tensorPowerState n ρ) a = _
          rw [densityProb_reindexCopiesPOVM, densityProb_pullbackProdMaxMixedPOVM]
          congr 2
          simpa [eA, ρBC] using (embedBCProdMaxMixed_eq_reindex (A := A) ρBC).symm
        rw [hp]
        have hnn := POVM.densityProb_nonneg P.povm
          (isDensityMatrix_tensorPowerState n hqmc.isDensity).posSemidef a
        by_cases htd : traceDistance (P.estimate a) (embedBCProdMaxMixed (A := A) ρBC) ≤ ε
        · have htn' : (PBC.estimate a - ρ).traceNorm ≤ 2 * ε := by
            have hpt : partialTraceA (embedBCProdMaxMixed (A := A) ρBC) = ρBC := by
              ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
              have ha_ne : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
              simp only [partialTraceA_eq, partialTraceLeft_apply, embedBCProdMaxMixed_eq_reindex,
                Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
                Equiv.prodComm_apply, Prod.swap_prod_mk, kroneckerMap_apply, Matrix.smul_apply,
                Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one, Finset.sum_const,
                Finset.card_univ, nsmul_eq_mul]
              field_simp [ha_ne]
            have h1 : (PBC.estimate a - ρ).traceNorm =
                (partialTraceA (P.estimate a) - ρBC).traceNorm := by
              change (Matrix.reindex eBC eBC (partialTraceA (P.estimate a)) - ρ).traceNorm = _
              have h2 : Matrix.reindex eBC eBC ρBC = ρ := by ext x y; simp [ρBC]
              rw [← h2, ← reindex_sub_eq, traceNorm_reindex]
            rw [h1, ← hpt]
            change (partialTraceLeft (P.estimate a) -
                partialTraceLeft (embedBCProdMaxMixed (A := A) ρBC)).traceNorm ≤ 2 * ε
            rw [← partialTraceLeft_sub_eq]
            calc (partialTraceLeft (P.estimate a - embedBCProdMaxMixed (A := A) ρBC)).traceNorm
                ≤ (P.estimate a - embedBCProdMaxMixed (A := A) ρBC).traceNorm :=
                  traceNorm_partialTraceLeft_le _
              _ ≤ 2 * ε := by
                  have htd_eq : traceDistance (P.estimate a) (embedBCProdMaxMixed (A := A) ρBC) =
                      (P.estimate a - embedBCProdMaxMixed (A := A) ρBC).traceNorm / 2 := by
                    simp [traceDistance, div_eq_inv_mul]
                  linarith
          simp [htd, htn']
        · simp only [htd, ↓reduceIte]; split_ifs <;> linarith
      have hm := hlow (Fintype.card (B × C_sys)) h2 (2 * ε) h2ε_pos h2ε_le n PBC hPBC
      simpa [dB, dC, Fintype.card_prod] using hm
  by_cases h1 : 2 ≤ Fintype.card (A × B)
  · by_cases h2 : 2 ≤ Fintype.card (B × C_sys)
    · have ha := hAB_lb h1; have hb := hBC_lb h2
      have havg : (c₀ / 8) * ((dA ^ 2 + dC ^ 2) * dB ^ 2 / ε ^ 2) =
          (c₀ * (dA * dB) ^ 2 / (2 * ε) ^ 2 + c₀ * (dB * dC) ^ 2 / (2 * ε) ^ 2) / 2 := by ring
      linarith
    · have hbc1 : Fintype.card (B × C_sys) = 1 := by
        have := Fintype.card_pos (α := B × C_sys); omega
      have hdC_eq1 : dC = 1 := by
        have hmul : Fintype.card B * Fintype.card C_sys = 1 := by simpa using hbc1
        simp [dC, Nat.eq_one_of_mul_eq_one_left hmul]
      have hdA_ge1 : (1 : ℝ) ≤ dA := Nat.one_le_cast.mpr Fintype.card_pos
      have ha := hAB_lb h1
      have hle : (c₀ / 8) * ((dA ^ 2 + dC ^ 2) * dB ^ 2 / ε ^ 2) ≤
          c₀ * (dA * dB) ^ 2 / (2 * ε) ^ 2 := by
        rw [hdC_eq1]
        have hA2 : (1 : ℝ) ≤ dA ^ 2 := by nlinarith
        have h1' : (dA ^ 2 + 1 ^ 2) * dB ^ 2 ≤ 2 * (dA * dB) ^ 2 := by
          calc (dA ^ 2 + 1 ^ 2) * dB ^ 2
              ≤ (dA ^ 2 + dA ^ 2) * dB ^ 2 := by gcongr
            _ = 2 * (dA * dB) ^ 2 := by ring
        have hdiv := div_le_div_of_nonneg_right h1' (sq_nonneg ε)
        have hmul := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ c₀ / 8 by positivity)
        calc (c₀ / 8) * ((dA ^ 2 + 1 ^ 2) * dB ^ 2 / ε ^ 2)
            ≤ (c₀ / 8) * (2 * (dA * dB) ^ 2 / ε ^ 2) := hmul
          _ = c₀ * (dA * dB) ^ 2 / (2 * ε) ^ 2 := by ring
      exact hle.trans ha
  · have hab1 : Fintype.card (A × B) = 1 := by
      have := Fintype.card_pos (α := A × B); omega
    have hmul : Fintype.card A * Fintype.card B = 1 := by simpa using hab1
    have hA1 : Fintype.card A = 1 := Nat.eq_one_of_mul_eq_one_right hmul
    have h2 : 2 ≤ Fintype.card (B × C_sys) := by
      have hc : Fintype.card A * (Fintype.card B * Fintype.card C_sys) =
          Fintype.card (A × B × C_sys) := by simp [Fintype.card_prod]
      rw [hA1, one_mul] at hc
      simpa [Fintype.card_prod] using hc.symm ▸ hcard2
    have hdA_eq1 : dA = 1 := by simp [dA, hA1]
    have hdC_ge1 : (1 : ℝ) ≤ dC := Nat.one_le_cast.mpr Fintype.card_pos
    have hb := hBC_lb h2
    have hle : (c₀ / 8) * ((dA ^ 2 + dC ^ 2) * dB ^ 2 / ε ^ 2) ≤
        c₀ * (dB * dC) ^ 2 / (2 * ε) ^ 2 := by
      rw [hdA_eq1]
      have hC2 : (1 : ℝ) ≤ dC ^ 2 := by nlinarith
      have h1' : (1 ^ 2 + dC ^ 2) * dB ^ 2 ≤ 2 * (dB * dC) ^ 2 := by
        calc (1 ^ 2 + dC ^ 2) * dB ^ 2
            ≤ (dC ^ 2 + dC ^ 2) * dB ^ 2 := by gcongr
          _ = 2 * (dB * dC) ^ 2 := by ring
      have hdiv := div_le_div_of_nonneg_right h1' (sq_nonneg ε)
      have hmul' := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ c₀ / 8 by positivity)
      calc (c₀ / 8) * ((1 ^ 2 + dC ^ 2) * dB ^ 2 / ε ^ 2)
          ≤ (c₀ / 8) * (2 * (dB * dC) ^ 2 / ε ^ 2) := hmul'
        _ = c₀ * (dB * dC) ^ 2 / (2 * ε) ^ 2 := by ring
    exact hle.trans hb

end Theorem1

end

end Papers.arxiv_2209_02240
