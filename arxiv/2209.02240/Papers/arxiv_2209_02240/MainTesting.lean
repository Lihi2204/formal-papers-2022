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

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2209_02240.PetzContinuity
import Papers.arxiv_2209_02240.Prelims
import Papers.arxiv_2209_02240.ProtocolLift
import Papers.arxiv_2209_02240.QMCSymmetry
import Papers.arxiv_2209_02240.StateCertification
import Papers.arxiv_2209_02240.StateCloseness

/-!
# Quantum Markov Chain Testing (Theorem 3 of `arXiv:2209.02240`)

This module proves **Theorem 3** (`main-3`, `main.tex` L366 & L1213–1246) of Li Gao and Nengkun Yu,
*Sample optimal tomography of quantum Markov chains* (`arXiv:2209.02240`), unconditionally under
standard Lean axioms via a genuine adaptive two-stage Heisenberg-picture measurement combining
HHJ tomography (`hhj_prob_five_sixths`), full-support Petz channel reconstruction
(`petzFromBCChannel`), Corollary 6.1 (`corollary_6_1_petz_l2_same_AB`), and the BOW17 `ℓ₂`
closeness tester (`closeness_upper_general`):

* `theorem_3_qmc_testing_upper_right`: `O(d_A d_B³ d_C³ log(d_A d_B d_C / ε) / ε²)` copies
  suffice to distinguish quantum Markov chains from states `ε`-far from `petzRecoveryState ρ`.
* `theorem_3_qmc_testing_upper_left`: `O(d_A³ d_B³ d_C log(d_A d_B d_C / ε) / ε²)` copies
  suffice to distinguish quantum Markov chains from states `ε`-far from `petzRecoveryStateLeft ρ`.
* `theorem_3_qmc_testing_upper_min`: `O(min(d_A d_B³ d_C³, d_A³ d_B³ d_C) log(d_A d_B d_C / ε) /
  ε²)` copies suffice to distinguish quantum Markov chains from states `ε`-far from both Petz
  recovery states.
-/

namespace Papers.arxiv_2209_02240

open Matrix ComplexOrder Cslib.Quantum
open scoped MatrixOrder BigOperators Kronecker ComplexConjugate

public section

/-! ### Full-Support Mixing and Adaptive Two-Stage Heisenberg POVM -/

section AdaptiveTestingHelpers

/-- Mix a state `σ` with `η` weight of the maximally mixed state `I / d` to ensure full support. -/
private noncomputable def mixWithMaxMixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : ℝ) (σ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((1 - η : ℝ) : ℂ) • σ + (η : ℂ) • (((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ))

private theorem isDensityMatrix_maxMixed_local (ι : Type*) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    IsDensityMatrix (((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)) := by
  have hc : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨?_, ?_⟩
  · have heq : (((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)) =
        ((Fintype.card ι : ℝ)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [heq]; exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr hc.le)
  · simp [trace_smul, trace_one]

private theorem isDensityMatrix_mixWithMaxMixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (mixWithMaxMixed η σ) := by
  have hm := isDensityMatrix_maxMixed_local ι
  refine ⟨?_, ?_⟩
  · have heq : mixWithMaxMixed η σ =
        (1 - η) • σ + η • (((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)) := by
      ext i j; simp [mixWithMaxMixed, Complex.real_smul]
    rw [heq]
    exact (hσ.posSemidef.smul (by linarith)).add (hm.posSemidef.smul hη0)
  · simp only [mixWithMaxMixed, trace_add, trace_smul, hσ.trace_eq_one, hm.trace_eq_one,
      smul_eq_mul, mul_one]
    push_cast; ring

private theorem posDef_partialTraceRight_mixWithMaxMixed {B C : Type*} [Fintype B] [Fintype C]
    [DecidableEq B] [DecidableEq C] [Nonempty B] [Nonempty C]
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {σ : Matrix (B × C) (B × C) ℂ} (hσ : IsDensityMatrix σ) :
    (partialTraceRight (mixWithMaxMixed η σ)).PosDef := by
  have hpt : partialTraceRight (mixWithMaxMixed η σ) =
      (1 - η) • partialTraceRight σ + (η / (Fintype.card B : ℝ)) • (1 : Matrix B B ℂ) := by
    have hc_ne : (Fintype.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hb_ne : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    ext b₁ b₂
    simp only [partialTraceRight_apply, mixWithMaxMixed, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Complex.real_smul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Prod.mk.injEq, Fintype.card_prod, Nat.cast_mul, and_true]
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    by_cases hb : b₁ = b₂
    · subst hb; simp only [↓reduceIte, mul_one]; push_cast; field_simp [hb_ne, hc_ne]
    · simp [hb]
  rw [hpt]
  have h1 : ((1 - η) • partialTraceRight σ).PosSemidef :=
    hσ.partialTraceRight.posSemidef.smul (by linarith)
  have hpos_c : (0 : ℝ) < η / (Fintype.card B : ℝ) :=
    div_pos hη0 (Nat.cast_pos.mpr Fintype.card_pos)
  have h2 : ((η / (Fintype.card B : ℝ)) • (1 : Matrix B B ℂ)).PosDef := by
    have hdiag : ((η / (Fintype.card B : ℝ)) • (1 : Matrix B B ℂ)) =
        Matrix.diagonal fun _ => ((η / (Fintype.card B : ℝ) : ℝ) : ℂ) := by
      ext i j; by_cases h : i = j <;> simp [h, Complex.real_smul]
    rw [hdiag]
    exact Matrix.PosDef.diagonal fun _ => Complex.pos_iff.mpr ⟨hpos_c, rfl⟩
  exact Matrix.PosDef.posSemidef_add h1 h2

private theorem rootFidelity_mixWithMaxMixed_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    Real.sqrt (1 - η) * rootFidelity ρ σ ≤ rootFidelity ρ (mixWithMaxMixed η σ) := by
  let mm : Matrix ι ι ℂ := ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)
  obtain ⟨U, hU, hmax, _⟩ := Matrix.traceNorm_eq_max_re_trace (CFC.sqrt ρ * CFC.sqrt σ)
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hsρ : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hsσ : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
  have hm := isDensityMatrix_maxMixed_local ι
  have hsm : (CFC.sqrt mm)ᴴ = CFC.sqrt mm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  let X : Matrix ι (ι ⊕ ι) ℂ := Matrix.of fun i s =>
    match s with | Sum.inl j => (CFC.sqrt ρ * U) i j | Sum.inr _ => 0
  let Y : Matrix ι (ι ⊕ ι) ℂ := Matrix.of fun i s =>
    match s with
    | Sum.inl j => (Real.sqrt (1 - η) : ℂ) * CFC.sqrt σ i j
    | Sum.inr j => (Real.sqrt η : ℂ) * CFC.sqrt mm i j
  have hXX : X * Xᴴ = ρ := by
    have hmul : (CFC.sqrt ρ * U) * (CFC.sqrt ρ * U)ᴴ = ρ := by
      calc (CFC.sqrt ρ * U) * (CFC.sqrt ρ * U)ᴴ
          = CFC.sqrt ρ * (U * Uᴴ) * (CFC.sqrt ρ)ᴴ := by
            rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = CFC.sqrt ρ * CFC.sqrt ρ := by rw [hUU, Matrix.mul_one, hsρ]
        _ = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
    rw [← hmul]
    ext i k
    simp only [X, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_sum_type,
      star_zero, mul_zero, Finset.sum_const_zero, add_zero]
  have hYY : Y * Yᴴ = mixWithMaxMixed η σ := by
    ext i k
    simp only [Y, mixWithMaxMixed, Matrix.mul_apply, conjTranspose_apply, of_apply,
      Fintype.sum_sum_type, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : ∑ j : ι,
        ((Real.sqrt (1 - η) : ℂ) * CFC.sqrt σ i j) *
          star ((Real.sqrt (1 - η) : ℂ) * CFC.sqrt σ k j) =
        ((1 - η : ℝ) : ℂ) * σ i k := by
      have hsq : CFC.sqrt σ * (CFC.sqrt σ)ᴴ = σ := by
        rw [hsσ, CFC.sqrt_mul_sqrt_self σ hσ.nonneg]
      conv_rhs => rw [← hsq]
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [conjTranspose_apply, star_mul']
      have hconj : star (Real.sqrt (1 - η) : ℂ) = (Real.sqrt (1 - η) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      have hr : (Real.sqrt (1 - η) : ℂ) * (Real.sqrt (1 - η) : ℂ) = ((1 - η : ℝ) : ℂ) := by
        norm_cast; exact Real.mul_self_sqrt (by linarith)
      rw [hconj, ← hr]
      ring
    have h2 : ∑ j : ι,
        ((Real.sqrt η : ℂ) * CFC.sqrt mm i j) *
          star ((Real.sqrt η : ℂ) * CFC.sqrt mm k j) =
        (η : ℂ) * mm i k := by
      have hsq : CFC.sqrt mm * (CFC.sqrt mm)ᴴ = mm := by
        rw [hsm, CFC.sqrt_mul_sqrt_self _ hm.posSemidef.nonneg]
      conv_rhs => rw [← hsq]
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [conjTranspose_apply, star_mul']
      have hconj : star (Real.sqrt η : ℂ) = (Real.sqrt η : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      have hr : (Real.sqrt η : ℂ) * (Real.sqrt η : ℂ) = (η : ℂ) := by
        norm_cast; exact Real.mul_self_sqrt hη0
      rw [hconj, ← hr]
      ring
    rw [h1, h2]
    rfl
  have htr : (Xᴴ * Y).trace.re = Real.sqrt (1 - η) * rootFidelity ρ σ := by
    have hmul : (Xᴴ * Y).trace =
        (Real.sqrt (1 - η) : ℂ) * (Uᴴ * (CFC.sqrt ρ * CFC.sqrt σ)).trace := by
      have hprod : (CFC.sqrt ρ * U)ᴴ * CFC.sqrt σ = Uᴴ * (CFC.sqrt ρ * CFC.sqrt σ) := by
        rw [conjTranspose_mul, hsρ, Matrix.mul_assoc]
      rw [← hprod, Matrix.trace, Matrix.trace, Finset.mul_sum]
      simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_sum_type,
        X, Y, of_apply, star_zero, zero_mul, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmul, Complex.re_ofReal_mul, hmax]; rfl
  have h := re_trace_conjTranspose_mul_le_rootFidelity_mul_conjTranspose X Y
  rwa [hXX, hYY, htr] at h

/-- The CPTP channel `ρ ↦ petzTripartiteState (partialTraceC ρ) σBC (partialTraceRight σBC)` for
a full-support `B`-marginal `σBC`. -/
private noncomputable def petzFromBCChannel {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {σBC : Matrix (B × C) (B × C) ℂ} (hσBC : σBC.PosSemidef)
    (hσB : (partialTraceRight σBC).PosDef) :
    QuantumChannel (A × B × C) (A × B × C) (C × C) where
  kraus cc :=
    ((1 : Matrix A A ℂ) ⊗ₖ tripartitePetzKraus σBC (partialTraceRight σBC) cc.2) *
      (partialTraceCChannel A B C).kraus cc.1
  trace_preserving := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ c₁ : C,
        ∑ c₂ : C,
          (((1 : Matrix A A ℂ) ⊗ₖ tripartitePetzKraus σBC (partialTraceRight σBC) c₂) *
            (partialTraceCChannel A B C).kraus c₁)ᴴ *
          (((1 : Matrix A A ℂ) ⊗ₖ tripartitePetzKraus σBC (partialTraceRight σBC) c₂) *
            (partialTraceCChannel A B C).kraus c₁) =
        ((partialTraceCChannel A B C).kraus c₁)ᴴ * (partialTraceCChannel A B C).kraus c₁ := by
      intro c₁
      calc ∑ c₂ : C,
              (((1 : Matrix A A ℂ) ⊗ₖ tripartitePetzKraus σBC (partialTraceRight σBC) c₂) *
                (partialTraceCChannel A B C).kraus c₁)ᴴ *
              (((1 : Matrix A A ℂ) ⊗ₖ tripartitePetzKraus σBC (partialTraceRight σBC) c₂) *
                (partialTraceCChannel A B C).kraus c₁)
          = ((partialTraceCChannel A B C).kraus c₁)ᴴ *
              (∑ c₂ : C, (1 : Matrix A A ℂ) ⊗ₖ
                ((tripartitePetzKraus σBC (partialTraceRight σBC) c₂)ᴴ *
                  tripartitePetzKraus σBC (partialTraceRight σBC) c₂)) *
              (partialTraceCChannel A B C).kraus c₁ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun c₂ _ => ?_
            simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
              Matrix.mul_assoc]
            rw [← Matrix.mul_assoc ((1 : Matrix A A ℂ) ⊗ₖ _), ← Matrix.mul_kronecker_mul,
              Matrix.mul_one]
        _ = ((partialTraceCChannel A B C).kraus c₁)ᴴ *
              ((1 : Matrix A A ℂ) ⊗ₖ
                ∑ c₂ : C, (tripartitePetzKraus σBC (partialTraceRight σBC) c₂)ᴴ *
                  tripartitePetzKraus σBC (partialTraceRight σBC) c₂) *
              (partialTraceCChannel A B C).kraus c₁ := by
            congr 2; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
            simp [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]
        _ = ((partialTraceCChannel A B C).kraus c₁)ᴴ * (partialTraceCChannel A B C).kraus c₁ := by
            rw [sum_conjTranspose_tripartitePetzKraus hσBC, supportProj_eq_one_of_posDef hσB,
              Matrix.one_kronecker_one, Matrix.mul_one]
    simp_rw [hinner]
    exact (partialTraceCChannel A B C).trace_preserving

private theorem petzFromBCChannel_apply {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {σBC : Matrix (B × C) (B × C) ℂ} (hσBC : σBC.PosSemidef)
    (hσB : (partialTraceRight σBC).PosDef) (ρ : Matrix (A × B × C) (A × B × C) ℂ) :
    (petzFromBCChannel (A := A) hσBC hσB).apply ρ =
      petzTripartiteState (partialTraceC ρ) σBC (partialTraceRight σBC) := by
  rw [QuantumChannel.apply_eq_sum, petzTripartiteState_eq_tensorChannel, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  rw [← partialTraceCChannel_apply (A := A) (B := B) (C := C) ρ, QuantumChannel.apply_eq_sum,
    Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  simp only [petzFromBCChannel, conjTranspose_mul, Matrix.mul_assoc]

/-- Tensor-power product of `n` matrices on `ι`. -/
private def piTensorMatHom {ι : Type*} (n : ℕ) (M : Fin n → Matrix ι ι ℂ) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun f g => ∏ j : Fin n, M j (f j) (g j)

private theorem piTensorMatHom_mul {ι : Type*} [Fintype ι] (n : ℕ)
    (M N : Fin n → Matrix ι ι ℂ) :
    piTensorMatHom n M * piTensorMatHom n N = piTensorMatHom n (fun j => M j * N j) := by
  ext f g
  simp only [piTensorMatHom, Matrix.mul_apply, of_apply]
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_mul_distrib]

private theorem piTensorMatHom_conjTranspose {ι : Type*} (n : ℕ)
    (M : Fin n → Matrix ι ι ℂ) :
    (piTensorMatHom n M)ᴴ = piTensorMatHom n (fun j => (M j)ᴴ) := by
  ext f g
  simp only [piTensorMatHom, conjTranspose_apply, of_apply, star_prod]

/-- The CPTP channel `id_{ι^{⊗ n}} ⊗ Φ^{⊗ n}` acting on pairs of `n`-copy states. -/
private noncomputable def idTensorPowerChannel {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] (n : ℕ) (Φ : QuantumChannel ι ι α) :
    QuantumChannel ((Fin n → ι) × (Fin n → ι)) ((Fin n → ι) × (Fin n → ι)) (Fin n → α) where
  kraus f := (1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ⊗ₖ piTensorMatHom n (fun j => Φ.kraus (f j))
  trace_preserving := by
    have h1 : ∀ f : Fin n → α,
        ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ⊗ₖ piTensorMatHom n (fun j => Φ.kraus (f j)))ᴴ *
        ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ⊗ₖ piTensorMatHom n (fun j => Φ.kraus (f j))) =
        (1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ⊗ₖ
          piTensorMatHom n (fun j => (Φ.kraus (f j))ᴴ * Φ.kraus (f j)) := fun f => by
      rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        piTensorMatHom_conjTranspose, piTensorMatHom_mul]
    simp_rw [h1]
    ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
    simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.one_apply, piTensorMatHom, of_apply,
      ← Finset.mul_sum, Prod.mk.injEq]
    have hsum : ∑ f : Fin n → α, ∏ j : Fin n, ((Φ.kraus (f j))ᴴ * Φ.kraus (f j)) (q₁ j) (q₂ j) =
        ∏ j : Fin n, ∑ a : α, ((Φ.kraus a)ᴴ * Φ.kraus a) (q₁ j) (q₂ j) := by
      rw [Fintype.prod_sum]
    have htp : ∀ j : Fin n, ∑ a : α, ((Φ.kraus a)ᴴ * Φ.kraus a) (q₁ j) (q₂ j) =
        if q₁ j = q₂ j then 1 else 0 := fun j => by
      have h := congrFun (congrFun Φ.trace_preserving (q₁ j)) (q₂ j)
      simpa only [Matrix.sum_apply, Matrix.one_apply] using h
    rw [hsum]
    simp_rw [htp]
    by_cases hp : p₁ = p₂
    · subst hp; simp only [↓reduceIte, one_mul, true_and]
      by_cases hq : q₁ = q₂
      · subst hq; simp
      · simp only [hq, ↓reduceIte]
        have hex : ∃ j : Fin n, q₁ j ≠ q₂ j := by
          by_contra hall; push Not at hall; exact hq (funext hall)
        rcases hex with ⟨j₀, hj₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    · simp [hp]

private theorem idTensorPowerChannel_apply_tensorPower {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] (n : ℕ) (Φ : QuantumChannel ι ι α) (ρ : Matrix ι ι ℂ) :
    (idTensorPowerChannel n Φ).apply (tensorPowerState n ρ ⊗ₖ tensorPowerState n ρ) =
      tensorPowerState n ρ ⊗ₖ tensorPowerState n (Φ.apply ρ) := by
  rw [QuantumChannel.apply_eq_sum]
  have h1 : ∀ f : Fin n → α,
      (idTensorPowerChannel n Φ).kraus f * (tensorPowerState n ρ ⊗ₖ tensorPowerState n ρ) *
        ((idTensorPowerChannel n Φ).kraus f)ᴴ =
      tensorPowerState n ρ ⊗ₖ
        piTensorMatHom n (fun j => Φ.kraus (f j) * ρ * (Φ.kraus (f j))ᴴ) := fun f => by
    simp only [idTensorPowerChannel, conjTranspose_kronecker, conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, piTensorMatHom_conjTranspose]
    congr 1
    have htp : tensorPowerState n ρ = piTensorMatHom n (fun _ => ρ) := by
      ext p q; simp [tensorPowerState_apply, piTensorMatHom]
    rw [htp, piTensorMatHom_mul, piTensorMatHom_mul]
  simp_rw [h1]
  ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, piTensorMatHom, of_apply,
    ← Finset.mul_sum, tensorPowerState_apply]
  congr 1
  simp_rw [QuantumChannel.apply_eq_sum, Matrix.sum_apply]
  rw [Fintype.prod_sum]

/-- Splitting equivalence `(Fin (n₁ + n₂) → ι) ≃ (Fin n₁ → ι) × (Fin n₂ → ι)`. -/
private def splitCopiesEquiv' (ι : Type*) (n₁ n₂ : ℕ) :
    (Fin (n₁ + n₂) → ι) ≃ (Fin n₁ → ι) × (Fin n₂ → ι) where
  toFun f := (fun j => f (Fin.castAdd n₂ j), fun k => f (Fin.natAdd n₁ k))
  invFun p i := if h : i.1 < n₁ then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - n₁, by omega⟩
  left_inv f := by
    funext i
    by_cases h : i.1 < n₁
    · simp only [h, ↓reduceDIte]; congr 1
    · simp only [h, ↓reduceDIte]; congr 1; ext; dsimp; omega
  right_inv := fun ⟨g, h⟩ => by
    ext j
    · simp [Fin.castAdd]
    · simp [Fin.natAdd]

private theorem reindex_tensorPowerState_add' {ι : Type*} (n₁ n₂ : ℕ) (ρ : Matrix ι ι ℂ) :
    Matrix.reindex (splitCopiesEquiv' ι n₁ n₂) (splitCopiesEquiv' ι n₁ n₂)
        (tensorPowerState (n₁ + n₂) ρ) =
      tensorPowerState n₁ ρ ⊗ₖ tensorPowerState n₂ ρ := by
  ext ⟨f₁, f₂⟩ ⟨g₁, g₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, tensorPowerState_apply,
    kroneckerMap_apply, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp [splitCopiesEquiv', Fin.castAdd]
  · refine Finset.prod_congr rfl fun k _ => ?_
    simp [splitCopiesEquiv', Fin.natAdd]

/-- Adaptive two-stage certification POVM: measures `n₁` copies with `M₁`, applies a
measurement-outcome-dependent CPTP channel `Φ a` to `n₂` copies while keeping `n₂` copies
untouched, and runs a two-state closeness protocol `M_close` on the resulting `(n₂, n₂)` pair. -/
private noncomputable def adaptiveTwoStagePOVM {ι Ω α : Type*} [Fintype ι] [Fintype Ω] [Fintype α]
    [DecidableEq ι] {n₁ n₂ : ℕ}
    (M₁ : POVM Ω (Fin n₁ → ι)) (Φ : Ω → QuantumChannel ι ι α)
    (M_close : ClosenessProtocol ι n₂) :
    CertificationProtocol ι (n₁ + (n₂ + n₂)) :=
  let eAll : (Fin (n₁ + (n₂ + n₂)) → ι) ≃ (Fin n₁ → ι) × ((Fin n₂ → ι) × (Fin n₂ → ι)) :=
    (splitCopiesEquiv' ι n₁ (n₂ + n₂)).trans
      (Equiv.prodCongr (Equiv.refl _) (splitCopiesEquiv' ι n₂ n₂))
  { effect := fun b =>
      Matrix.reindex eAll.symm eAll.symm
        (∑ a : Ω, M₁.effect a ⊗ₖ (idTensorPowerChannel n₂ (Φ a)).adjoint (M_close.effect b))
    posSemidef := fun b => by
      refine (Matrix.posSemidef_sum Finset.univ fun a _ => ?_).submatrix eAll
      refine (M₁.posSemidef a).kronecker ?_
      rw [QuantumChannel.adjoint_eq_sum]
      refine Matrix.posSemidef_sum Finset.univ fun f _ => ?_
      have hct : ((idTensorPowerChannel n₂ (Φ a)).kraus f)ᴴ * M_close.effect b *
          (idTensorPowerChannel n₂ (Φ a)).kraus f =
          ((idTensorPowerChannel n₂ (Φ a)).kraus f)ᴴ * M_close.effect b *
            (((idTensorPowerChannel n₂ (Φ a)).kraus f)ᴴ)ᴴ := by
        rw [conjTranspose_conjTranspose]
      rw [hct]
      exact (M_close.posSemidef b).mul_mul_conjTranspose_same _
    sum_effect := by
      have hsum : ∑ b : Bool, ∑ a : Ω,
            M₁.effect a ⊗ₖ (idTensorPowerChannel n₂ (Φ a)).adjoint (M_close.effect b) = 1 := by
        rw [Finset.sum_comm]
        have hinner : ∀ a : Ω,
            ∑ b : Bool, M₁.effect a ⊗ₖ (idTensorPowerChannel n₂ (Φ a)).adjoint (M_close.effect b) =
              M₁.effect a ⊗ₖ (1 : Matrix ((Fin n₂ → ι) × (Fin n₂ → ι))
                ((Fin n₂ → ι) × (Fin n₂ → ι)) ℂ) := fun a => by
          have h1 : ∀ (X : Matrix (Fin n₁ → ι) (Fin n₁ → ι) ℂ)
              (Y : Bool → Matrix ((Fin n₂ → ι) × (Fin n₂ → ι))
                ((Fin n₂ → ι) × (Fin n₂ → ι)) ℂ),
              ∑ b : Bool, X ⊗ₖ Y b = X ⊗ₖ ∑ b : Bool, Y b := fun X Y => by
            ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩; simp [Matrix.sum_apply, kroneckerMap_apply]; ring
          rw [h1]
          congr 1
          have hlin : ∑ b : Bool, (idTensorPowerChannel n₂ (Φ a)).adjoint (M_close.effect b) =
              (idTensorPowerChannel n₂ (Φ a)).adjoint (∑ b : Bool, M_close.effect b) := by
            simp only [QuantumChannel.adjoint_eq_sum, Matrix.mul_sum, Finset.sum_mul]
            exact Finset.sum_comm
          rw [hlin, M_close.sum_effect, QuantumChannel.adjoint_one]
        simp_rw [hinner]
        have h2 : ∑ a : Ω,
              M₁.effect a ⊗ₖ (1 : Matrix ((Fin n₂ → ι) × (Fin n₂ → ι))
                ((Fin n₂ → ι) × (Fin n₂ → ι)) ℂ) =
            (∑ a : Ω, M₁.effect a) ⊗ₖ (1 : Matrix ((Fin n₂ → ι) × (Fin n₂ → ι))
              ((Fin n₂ → ι) × (Fin n₂ → ι)) ℂ) := by
          ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩; simp [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
        rw [h2, M₁.sum_effect, Matrix.one_kronecker_one]
      ext p q
      simp only [Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.one_apply]
      have h1 := congrFun (congrFun hsum (eAll p)) (eAll q)
      simp only [Matrix.sum_apply, Matrix.one_apply] at h1
      rw [h1]
      by_cases h : p = q
      · subst h; simp
      · simp [h, eAll.injective.ne h] }

private theorem acceptProb_adaptiveTwoStagePOVM {ι Ω α : Type*} [Fintype ι] [Fintype Ω] [Fintype α]
    [DecidableEq ι] {n₁ n₂ : ℕ}
    (M₁ : POVM Ω (Fin n₁ → ι)) (Φ : Ω → QuantumChannel ι ι α)
    (M_close : ClosenessProtocol ι n₂) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    acceptProb (adaptiveTwoStagePOVM M₁ Φ M_close) ρ =
      ∑ a : Ω, M₁.densityProb (tensorPowerState n₁ ρ) a *
        closenessAcceptProb M_close ρ ((Φ a).apply ρ) := by
  let e1 := splitCopiesEquiv' ι n₁ (n₂ + n₂)
  let e2 := splitCopiesEquiv' ι n₂ n₂
  let eAll := e1.trans (Equiv.prodCongr (Equiv.refl _) e2)
  have hre : Matrix.reindex eAll eAll (tensorPowerState (n₁ + (n₂ + n₂)) ρ) =
      tensorPowerState n₁ ρ ⊗ₖ (tensorPowerState n₂ ρ ⊗ₖ tensorPowerState n₂ ρ) := by
    have h1 := reindex_tensorPowerState_add' n₁ (n₂ + n₂) ρ
    have h2 := reindex_tensorPowerState_add' n₂ n₂ ρ
    ext ⟨f₁, f₂, f₃⟩ ⟨g₁, g₂, g₃⟩
    have h1' := congrFun (congrFun h1 (f₁, e2.symm (f₂, f₃))) (g₁, e2.symm (g₂, g₃))
    have h2' := congrFun (congrFun h2 (f₂, f₃)) (g₂, g₃)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, kroneckerMap_apply] at h1' h2' ⊢
    change tensorPowerState (n₁ + (n₂ + n₂)) ρ (e1.symm (f₁, e2.symm (f₂, f₃)))
      (e1.symm (g₁, e2.symm (g₂, g₃))) = _
    rw [h1', h2']
  have htr_re : ∀ (X Y : Matrix ((Fin n₁ → ι) × ((Fin n₂ → ι) × (Fin n₂ → ι)))
      ((Fin n₁ → ι) × ((Fin n₂ → ι) × (Fin n₂ → ι))) ℂ),
      (Matrix.reindex eAll.symm eAll.symm X * Matrix.reindex eAll.symm eAll.symm Y).trace =
        (X * Y).trace := fun X Y => by
    have hmul : Matrix.reindex eAll.symm eAll.symm X * Matrix.reindex eAll.symm eAll.symm Y =
        Matrix.reindex eAll.symm eAll.symm (X * Y) := by
      simpa only [Matrix.reindex_apply, Equiv.symm_symm] using
        Matrix.submatrix_mul_equiv X Y eAll eAll eAll
    rw [hmul]
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm] using eAll.sum_comp fun p => (X * Y) p p
  have hre_inv : tensorPowerState (n₁ + (n₂ + n₂)) ρ =
      Matrix.reindex eAll.symm eAll.symm
        (Matrix.reindex eAll eAll (tensorPowerState (n₁ + (n₂ + n₂)) ρ)) := by
    ext p q; simp
  change ((adaptiveTwoStagePOVM M₁ Φ M_close).effect true *
      tensorPowerState (n₁ + (n₂ + n₂)) ρ).trace.re = _
  dsimp only [adaptiveTwoStagePOVM]
  conv_lhs => rw [hre_inv]
  rw [htr_re, hre, Finset.sum_mul, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  have hadj : ((idTensorPowerChannel n₂ (Φ a)).adjoint (M_close.effect true) *
      (tensorPowerState n₂ ρ ⊗ₖ tensorPowerState n₂ ρ)).trace =
      (M_close.effect true * (tensorPowerState n₂ ρ ⊗ₖ
        tensorPowerState n₂ ((Φ a).apply ρ))).trace := by
    rw [← idTensorPowerChannel_apply_tensorPower n₂ (Φ a) ρ,
      QuantumChannel.adjoint_eq_sum, QuantumChannel.apply_eq_sum, Matrix.sum_mul, Matrix.mul_sum,
      trace_sum, trace_sum]
    refine Finset.sum_congr rfl fun f _ => by
      rw [Matrix.mul_assoc, (Matrix.trace_mul_cycle _ _ _).symm, Matrix.mul_assoc]
  rw [hadj]
  have him1 : (M₁.effect a * tensorPowerState n₁ ρ).trace.im = 0 := by
    have hnn := (M₁.posSemidef a).trace_mul_nonneg
      (isDensityMatrix_tensorPowerState n₁ hρ).posSemidef
    exact (Complex.nonneg_iff.mp hnn).2.symm
  have him2 : (M_close.effect true * (tensorPowerState n₂ ρ ⊗ₖ
      tensorPowerState n₂ ((Φ a).apply ρ))).trace.im = 0 := by
    have h2_psd : (tensorPowerState n₂ ρ ⊗ₖ tensorPowerState n₂ ((Φ a).apply ρ)).PosSemidef :=
      (isDensityMatrix_tensorPowerState n₂ hρ).posSemidef.kronecker
        (isDensityMatrix_tensorPowerState n₂ ((Φ a).isDensityMatrix_apply hρ)).posSemidef
    exact (Complex.nonneg_iff.mp ((M_close.posSemidef true).trace_mul_nonneg h2_psd)).2.symm
  rw [Complex.mul_re, him1, him2, mul_zero, sub_zero]
  rfl

/-- Every density matrix on `A × B × C` with `|A| = 1` is automatically a quantum Markov chain. -/
private theorem eq_petzRecoveryState_of_card_A_eq_one {A B C : Type*} [Fintype A] [Fintype B]
    [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (hA1 : Fintype.card A = 1) {ρ : Matrix (A × B × C) (A × B × C) ℂ} (hρ : IsDensityMatrix ρ) :
    ρ = petzRecoveryState ρ := by
  have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp hA1.le
  have hAB_eq : liftAB (C := C) (partialTraceC ρ) = liftB (A := A) (C := C) (marginalB ρ) := by
    ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
    have ha : a₁ = a₂ := Subsingleton.elim a₁ a₂
    subst ha
    have hpt : partialTraceC ρ (a₁, b₁) (a₁, b₂) = marginalB ρ b₁ b₂ := by
      rw [marginalB_eq_partialTraceLeft_partialTraceC, partialTraceLeft_apply,
        Finset.sum_eq_single a₁]
      · intro a _ hne; exact (hne (Subsingleton.elim a a₁)).elim
      · simp
    simp [liftAB_apply, liftB_apply, hpt]
  have hρ_eq : ρ = liftBC (A := A) (partialTraceA ρ) := by
    ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
    have ha : a₁ = a₂ := Subsingleton.elim a₁ a₂
    subst ha
    simp only [liftBC_apply, ↓reduceIte, one_mul, partialTraceA_eq, partialTraceLeft_apply]
    rw [Finset.sum_eq_single a₁]
    · intro a _ hne; exact (hne (Subsingleton.elim a a₁)).elim
    · simp
  have hB_psd := (isDensityMatrix_marginalB hρ).posSemidef
  have hBC_psd := (isDensityMatrix_partialTraceA hρ).posSemidef
  have hsupp_bc : (supportProj (marginalB ρ) ⊗ₖ (1 : Matrix C C ℂ)) * partialTraceA ρ =
      partialTraceA ρ := by
    rw [marginalB_eq]
    exact supportProj_partialTraceRight_kronecker_one_mul hBC_psd
  have hsupp_sqrt : (supportProj (marginalB ρ) ⊗ₖ (1 : Matrix C C ℂ)) *
      CFC.sqrt (partialTraceA ρ) = CFC.sqrt (partialTraceA ρ) := by
    set P : Matrix (B × C) (B × C) ℂ := supportProj (marginalB ρ) ⊗ₖ (1 : Matrix C C ℂ)
    have hPh : Pᴴ = P := by
      simp only [P, conjTranspose_kronecker, conjTranspose_one,
        (posSemidef_supportProj _).isHermitian.eq]
    have hPid : P * P = P := by
      simp only [P, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        supportProj_mul_supportProj hB_psd.isHermitian]
    have hQh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hPh]
    have hQid : (1 - P) * (1 - P) = 1 - P := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPid]; abel
    have hsBC : (CFC.sqrt (partialTraceA ρ))ᴴ = CFC.sqrt (partialTraceA ρ) :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
    have htr0 : (((1 - P) * CFC.sqrt (partialTraceA ρ)) *
        ((1 - P) * CFC.sqrt (partialTraceA ρ))ᴴ).trace.re = 0 := by
      have h1 : (((1 - P) * CFC.sqrt (partialTraceA ρ)) *
          ((1 - P) * CFC.sqrt (partialTraceA ρ))ᴴ).trace = ((1 - P) * partialTraceA ρ).trace := by
        calc (((1 - P) * CFC.sqrt (partialTraceA ρ)) *
                ((1 - P) * CFC.sqrt (partialTraceA ρ))ᴴ).trace
            = ((1 - P) * (CFC.sqrt (partialTraceA ρ) * CFC.sqrt (partialTraceA ρ)) *
                (1 - P)).trace := by
              simp only [conjTranspose_mul, hsBC, hQh, Matrix.mul_assoc]
          _ = ((1 - P) * (1 - P) * partialTraceA ρ).trace := by
              rw [CFC.sqrt_mul_sqrt_self _ hBC_psd.nonneg, trace_mul_comm _ (1 - P)]
              simp only [Matrix.mul_assoc]
          _ = ((1 - P) * partialTraceA ρ).trace := by rw [hQid]
      rw [h1, Matrix.sub_mul, Matrix.one_mul, hsupp_bc, sub_self, trace_zero, Complex.zero_re]
    have h0 : (1 - P) * CFC.sqrt (partialTraceA ρ) = 0 := by
      have hhs : hilbertSchmidtNorm ((1 - P) * CFC.sqrt (partialTraceA ρ)) ^ 2 = 0 := by
        rw [hilbertSchmidtNorm_sq, trace_mul_comm, htr0]
      exact (hilbertSchmidtNorm_eq_zero_iff _).mp
        (by nlinarith [hilbertSchmidtNorm_nonneg ((1 - P) * CFC.sqrt (partialTraceA ρ))])
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0
    exact h0.symm
  rw [petzRecoveryState_eq, petzTripartiteState_eq, hAB_eq]
  calc ρ = liftBC (partialTraceA ρ) := hρ_eq
    _ = liftBC (CFC.sqrt (partialTraceA ρ) * CFC.sqrt (partialTraceA ρ)) := by
        rw [CFC.sqrt_mul_sqrt_self _ hBC_psd.nonneg]
    _ = liftBC (CFC.sqrt (partialTraceA ρ) *
          ((supportProj (marginalB ρ) ⊗ₖ (1 : Matrix C C ℂ)) * CFC.sqrt (partialTraceA ρ))) := by
        rw [hsupp_sqrt]
    _ = liftBC (CFC.sqrt (partialTraceA ρ)) * liftB (supportProj (marginalB ρ)) *
          liftBC (CFC.sqrt (partialTraceA ρ)) := by
        rw [liftBC_mul, liftBC_mul, ← liftB_eq_liftBC, Matrix.mul_assoc]
    _ = liftBC (CFC.sqrt (partialTraceA ρ)) *
          liftB (matrixInvSqrt (marginalB ρ) * marginalB ρ * matrixInvSqrt (marginalB ρ)) *
          liftBC (CFC.sqrt (partialTraceA ρ)) := by
        rw [matrixInvSqrt_mul_self_mul_matrixInvSqrt hB_psd]
    _ = _ := by simp only [liftB_mul, Matrix.mul_assoc]

/-- Every density matrix on `A × B × C` with `|C| = 1` is automatically a quantum Markov chain. -/
private theorem eq_petzRecoveryState_of_card_C_eq_one {A B C : Type*} [Fintype A] [Fintype B]
    [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (hC1 : Fintype.card C = 1) {ρ : Matrix (A × B × C) (A × B × C) ℂ} (hρ : IsDensityMatrix ρ) :
    ρ = petzRecoveryState ρ := by
  have : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp hC1.le
  have hBC_eq : liftBC (A := A) (partialTraceA ρ) = liftB (A := A) (C := C) (marginalB ρ) := by
    ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
    have hc : c₁ = c₂ := Subsingleton.elim c₁ c₂
    subst hc
    have hpt : partialTraceA ρ (b₁, c₁) (b₂, c₁) = marginalB ρ b₁ b₂ := by
      rw [marginalB_eq, partialTraceRight_apply, Finset.sum_eq_single c₁]
      · intro c _ hne; exact (hne (Subsingleton.elim c c₁)).elim
      · simp
    simp [liftBC_apply, liftB_apply, hpt]
  have hρ_eq : ρ = liftAB (C := C) (partialTraceC ρ) := by
    ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
    have hc : c₁ = c₂ := Subsingleton.elim c₁ c₂
    subst hc
    simp only [liftAB_apply, ↓reduceIte, mul_one, partialTraceC_apply]
    rw [Finset.sum_eq_single c₁]
    · intro c _ hne; exact (hne (Subsingleton.elim c c₁)).elim
    · simp
  have hB_psd := (isDensityMatrix_marginalB hρ).posSemidef
  have hAB_psd := (isDensityMatrix_partialTraceC hρ).posSemidef
  have hBC_psd := (isDensityMatrix_partialTraceA hρ).posSemidef
  have h1BC_psd : (liftBC (A := A) (partialTraceA ρ)).PosSemidef := by
    have heq : liftBC (A := A) (partialTraceA ρ) = (1 : Matrix A A ℂ) ⊗ₖ partialTraceA ρ := by
      ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩; simp [liftBC_apply, kroneckerMap_apply, Matrix.one_apply]
    rw [heq]; exact Matrix.PosSemidef.one.kronecker hBC_psd
  have h1B_psd : (liftB (A := A) (C := C) (marginalB ρ)).PosSemidef := by
    rw [liftB_eq_liftBC]
    have heq : liftBC (A := A) (marginalB ρ ⊗ₖ (1 : Matrix C C ℂ)) =
        (1 : Matrix A A ℂ) ⊗ₖ (marginalB ρ ⊗ₖ (1 : Matrix C C ℂ)) := by
      ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩; simp [liftBC_apply, kroneckerMap_apply, Matrix.one_apply]
    rw [heq]; exact Matrix.PosSemidef.one.kronecker (hB_psd.kronecker Matrix.PosSemidef.one)
  have hsqrt_eq : liftBC (A := A) (CFC.sqrt (partialTraceA ρ)) =
      liftB (A := A) (C := C) (CFC.sqrt (marginalB ρ)) := by
    have h1 : CFC.sqrt (liftBC (A := A) (partialTraceA ρ)) =
        liftBC (A := A) (CFC.sqrt (partialTraceA ρ)) := by
      rw [cfcSqrt_eq_cfc_real_sqrt h1BC_psd, cfc_liftBC Real.sqrt hBC_psd.isHermitian,
        ← cfcSqrt_eq_cfc_real_sqrt hBC_psd]
    have h2 : CFC.sqrt (liftB (A := A) (C := C) (marginalB ρ)) =
        liftB (A := A) (C := C) (CFC.sqrt (marginalB ρ)) := by
      rw [cfcSqrt_eq_cfc_real_sqrt h1B_psd, liftB_eq_liftBC,
        cfc_liftBC Real.sqrt (hB_psd.kronecker Matrix.PosSemidef.one).isHermitian,
        cfc_kronecker_one Real.sqrt hB_psd.isHermitian, ← cfcSqrt_eq_cfc_real_sqrt hB_psd,
        ← liftB_eq_liftBC]
    rw [← h1, hBC_eq, h2]
  have hsupp_ab : ((1 : Matrix A A ℂ) ⊗ₖ supportProj (marginalB ρ)) * partialTraceC ρ =
      partialTraceC ρ := by
    rw [marginalB_eq_partialTraceLeft_partialTraceC]
    exact one_kronecker_supportProj_partialTraceLeft_mul hAB_psd
  have hsupp_ab_r : partialTraceC ρ * ((1 : Matrix A A ℂ) ⊗ₖ supportProj (marginalB ρ)) =
      partialTraceC ρ := by
    have hct := congrArg Matrix.conjTranspose hsupp_ab
    rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
      (posSemidef_supportProj _).isHermitian.eq, hAB_psd.isHermitian.eq] at hct
    exact hct
  rw [petzRecoveryState_eq, petzTripartiteState_eq, hsqrt_eq]
  calc ρ = liftAB (partialTraceC ρ) := hρ_eq
    _ = liftAB (((1 : Matrix A A ℂ) ⊗ₖ supportProj (marginalB ρ)) * partialTraceC ρ *
          ((1 : Matrix A A ℂ) ⊗ₖ supportProj (marginalB ρ))) := by rw [hsupp_ab, hsupp_ab_r]
    _ = liftB (supportProj (marginalB ρ)) * liftAB (partialTraceC ρ) *
          liftB (supportProj (marginalB ρ)) := by
        rw [liftAB_mul, liftAB_mul, ← liftB_eq_liftAB]
    _ = liftB (CFC.sqrt (marginalB ρ) * matrixInvSqrt (marginalB ρ)) * liftAB (partialTraceC ρ) *
          liftB (matrixInvSqrt (marginalB ρ) * CFC.sqrt (marginalB ρ)) := by
        rw [sqrt_mul_matrixInvSqrt hB_psd, matrixInvSqrt_mul_sqrt hB_psd]
    _ = _ := by simp only [liftB_mul, Matrix.mul_assoc]

/-- Helper for Theorem 3: mixing a `δ₀`-accurate `BC` estimate with `δ₀ I / d_{BC}` yields an
`α = 2ε / (5√D)` Hilbert–Schmidt approximation to the right Petz recovery state via
Corollary 6.1. -/
private theorem petz_mix_l2_le {A B C_sys : Type*} [Fintype A] [Fintype B] [Fintype C_sys]
    [DecidableEq A] [DecidableEq B] [DecidableEq C_sys]
    [Nonempty B] [Nonempty C_sys]
    {ε D : ℝ} (hε : 0 < ε) (hD_pos : 0 < D) (hε2 : ε ≤ 2) (hD4 : 4 ≤ D)
    {ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ} (hρ : IsDensityMatrix ρ)
    {σBC : Matrix (B × C_sys) (B × C_sys) ℂ} (hσBC : IsDensityMatrix σBC)
    (hF : 1 - (ε ^ 2 / (400 * D)) / 2 ≤ rootFidelity σBC (partialTraceA ρ)) :
    let δ₀ : ℝ := (ε ^ 2 / (400 * D)) / 2
    let σ_mix := mixWithMaxMixed δ₀ σBC
    hilbertSchmidtNorm
      (petzRecoveryState ρ -
        petzTripartiteState (partialTraceC ρ) σ_mix (partialTraceRight σ_mix)) ≤
      2 * ε / (5 * Real.sqrt D) := by
  intro δ₀ σ_mix
  set δ : ℝ := ε ^ 2 / (400 * D)
  have hδ_pos : 0 < δ := by positivity
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_le : δ₀ ≤ 1 / 200 := by
    dsimp only [δ₀]
    have h1 : ε ^ 2 ≤ 4 := by nlinarith
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hρBC := isDensityMatrix_partialTraceA hρ
  have hσ_mix_d : IsDensityMatrix σ_mix :=
    isDensityMatrix_mixWithMaxMixed hδ₀_pos.le (by linarith) hσBC
  have hF_mix : 1 - δ ≤ rootFidelity (partialTraceA ρ) σ_mix := by
    have h1 := rootFidelity_mixWithMaxMixed_ge hδ₀_pos.le (by linarith) hρBC.posSemidef
      hσBC.posSemidef
    have hcomm : 1 - δ₀ ≤ rootFidelity (partialTraceA ρ) σBC := by rwa [rootFidelity_comm]
    have hsq_ge : 1 - δ₀ ≤ Real.sqrt (1 - δ₀) := by
      have h0 : 0 ≤ 1 - δ₀ := by linarith
      have h1' : (1 - δ₀) ^ 2 ≤ 1 - δ₀ := by nlinarith
      calc 1 - δ₀ = Real.sqrt ((1 - δ₀) ^ 2) := (Real.sqrt_sq h0).symm
        _ ≤ Real.sqrt (1 - δ₀) := Real.sqrt_le_sqrt h1'
    have hprod : (1 - δ₀) * (1 - δ₀) ≤ Real.sqrt (1 - δ₀) * rootFidelity (partialTraceA ρ) σBC :=
      mul_le_mul hsq_ge hcomm (by linarith) (Real.sqrt_nonneg _)
    have hquad : 1 - δ ≤ (1 - δ₀) * (1 - δ₀) := by
      dsimp only [δ₀, δ]; nlinarith [sq_nonneg (ε ^ 2 / (400 * D))]
    exact (hquad.trans hprod).trans h1
  have hcor := corollary_6_1_petz_l2_same_AB (isDensityMatrix_partialTraceC hρ) hρBC
    hσ_mix_d (marginalB_eq_partialTraceLeft_partialTraceC ρ) (marginalB_eq ρ) rfl hF_mix
  rw [petzRecoveryState_eq]
  have h8 : 8 * Real.sqrt δ = 2 * ε / (5 * Real.sqrt D) := by
    dsimp only [δ]
    rw [Real.sqrt_div (sq_nonneg ε), Real.sqrt_sq hε.le,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 400)]
    have h400 : Real.sqrt 400 = 20 := by
      rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h400]; ring
  rwa [h8] at hcor

end AdaptiveTestingHelpers

/-! ### Theorem 3 (`main-3`): Quantum Markov Chain Testing -/

section Theorem3

/-- **Theorem 3 (`main-3`, right-Petz upper bound)** (`main.tex` L366 & L1213–1240):
`O(d_A d_B³ d_C³ log(d_A d_B d_C / ε) / ε²)` copies suffice to test whether an unknown tripartite
quantum state `ρ` is a quantum Markov chain (`acceptProb ≥ 2/3`) or satisfies
`‖ρ - petzRecoveryState ρ‖₁ ≥ ε` (`acceptProb ≤ 1/3`). -/
theorem theorem_3_qmc_testing_upper_right :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A B C_sys : Type) [Fintype A] [Fintype B] [Fintype C_sys]
        [DecidableEq A] [DecidableEq B] [DecidableEq C_sys]
        [Nonempty A] [Nonempty B] [Nonempty C_sys]
        {ε : ℝ}, 0 < ε → ∀ {n : ℕ},
        let dA : ℝ := Fintype.card A
        let dB : ℝ := Fintype.card B
        let dC : ℝ := Fintype.card C_sys
        C * (dA * dB ^ 3 * dC ^ 3 * Real.log (dA * dB * dC / ε) / ε ^ 2) ≤ (n : ℝ) →
        ∃ M : CertificationProtocol (A × B × C_sys) n,
          (∀ {ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ}, IsQuantumMarkovChain ρ →
            (2 : ℝ) / 3 ≤ acceptProb M ρ) ∧
          (∀ {ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ}, IsDensityMatrix ρ →
            ε ≤ (ρ - petzRecoveryState ρ).traceNorm → acceptProb M ρ ≤ (1 : ℝ) / 3) := by
  refine ⟨1000000, by norm_num, ?_⟩
  intro A B C_sys _ _ _ _ _ _ _ _ _ ε hε n dA dB dC hn
  by_cases htriv : Fintype.card A = 1 ∨ Fintype.card C_sys = 1 ∨ 2 < ε
  · refine ⟨alwaysAcceptPOVM (A × B × C_sys) n, fun {ρ} hρ => ?_, fun {ρ} hρ hfar => ?_⟩
    · rw [acceptProb_alwaysAcceptPOVM n hρ.isDensity]; norm_num
    · exfalso
      have htn0 : (0 : Matrix (A × B × C_sys) (A × B × C_sys) ℂ).traceNorm = 0 := by
        unfold Matrix.traceNorm; simp
      rcases htriv with hA1 | hC1 | hε2
      · rw [← eq_petzRecoveryState_of_card_A_eq_one hA1 hρ, sub_self, htn0] at hfar
        linarith
      · rw [← eq_petzRecoveryState_of_card_C_eq_one hC1 hρ, sub_self, htn0] at hfar
        linarith
      · have hpetz_d := isDensityMatrix_petzRecoveryState hρ
        have htri : (ρ - petzRecoveryState ρ).traceNorm ≤
            ρ.traceNorm + (petzRecoveryState ρ).traceNorm := by
          rw [sub_eq_add_neg]
          exact (Matrix.traceNorm_add_le _ _).trans_eq (by rw [Matrix.traceNorm_neg])
        have h1 : ρ.traceNorm = 1 := by
          unfold Matrix.traceNorm
          rw [hρ.posSemidef.isHermitian.eq, CFC.sqrt_mul_self _ hρ.posSemidef.nonneg,
            hρ.trace_eq_one, Complex.one_re]
        have h2 : (petzRecoveryState ρ).traceNorm = 1 := by
          unfold Matrix.traceNorm
          rw [hpetz_d.posSemidef.isHermitian.eq, CFC.sqrt_mul_self _ hpetz_d.posSemidef.nonneg,
            hpetz_d.trace_eq_one, Complex.one_re]
        linarith
  · push Not at htriv
    rcases htriv with ⟨hA_ne1, hC_ne1, hε2⟩
    have hA2 : 2 ≤ Fintype.card A := by have := Fintype.card_pos (α := A); omega
    have hC2 : 2 ≤ Fintype.card C_sys := by have := Fintype.card_pos (α := C_sys); omega
    have hdA2 : (2 : ℝ) ≤ dA := by
      change (2 : ℝ) ≤ (Fintype.card A : ℝ); exact_mod_cast hA2
    have hdB1 : (1 : ℝ) ≤ dB := Nat.one_le_cast.mpr Fintype.card_pos
    have hdC2 : (2 : ℝ) ≤ dC := by
      change (2 : ℝ) ≤ (Fintype.card C_sys : ℝ); exact_mod_cast hC2
    set D : ℝ := dA * dB * dC
    have hD4 : (4 : ℝ) ≤ D := by
      have h1 : (2 : ℝ) ≤ dA * dB := by
        calc (2 : ℝ) = 2 * 1 := by norm_num
          _ ≤ dA * dB := mul_le_mul hdA2 hdB1 zero_le_one (by positivity)
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ (dA * dB) * dC := mul_le_mul h1 hdC2 (by norm_num) (by positivity)
    have hD_pos : 0 < D := by linarith
    have hx_ge2 : (2 : ℝ) ≤ D / ε := by rw [le_div_iff₀ hε]; nlinarith
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (D / ε) := by
      have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        have hlt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h := Real.log_le_log (Real.exp_pos _) (hexp.trans hx_ge2)
      rwa [Real.log_exp] at h
    set δ : ℝ := ε ^ 2 / (400 * D)
    set δ₀ : ℝ := δ / 2
    have hδ_pos : 0 < δ := by positivity
    have hδ₀_pos : 0 < δ₀ := by positivity
    have hδ₀_le : δ₀ ≤ 1 / 200 := by
      dsimp only [δ₀, δ]
      have h1 : ε ^ 2 ≤ 4 := by nlinarith
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    set dBC : ℕ := Fintype.card (B × C_sys)
    have hdBC_pos : 1 ≤ dBC := Fintype.card_pos
    have hdBC_r : (dBC : ℝ) = dB * dC := by simp [dBC, dB, dC]
    set n₁ : ℕ := Nat.ceil (100 * (dBC : ℝ) ^ 2 * Real.log ((dBC : ℝ) / δ₀) / δ₀)
    set n₂ : ℕ := Nat.ceil (7000 * D / ε ^ 2)
    have hlog_BC : Real.log ((dBC : ℝ) / δ₀) ≤ 12 * Real.log (D / ε) := by
      have hle : (dBC : ℝ) / δ₀ ≤ (D / ε) ^ 12 := by
        have h800 : (800 : ℝ) ≤ (D / ε) ^ 10 := by
          calc (800 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
            _ ≤ (D / ε) ^ 10 := pow_le_pow_left₀ (by norm_num) hx_ge2 10
        have hbc_le : dB * dC ≤ D := by
          have : 1 * (dB * dC) ≤ dA * (dB * dC) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith [show dA * (dB * dC) = D by dsimp only [D]; ring]
        have hval : (dBC : ℝ) / δ₀ = 800 * (dB * dC) * D / ε ^ 2 := by
          rw [hdBC_r]; dsimp only [δ₀, δ]; field_simp [hε.ne', hD_pos.ne']; ring
        rw [hval]
        calc 800 * (dB * dC) * D / ε ^ 2
            ≤ 800 * D * D / ε ^ 2 := by gcongr
          _ = 800 * (D / ε) ^ 2 := by ring
          _ ≤ (D / ε) ^ 10 * (D / ε) ^ 2 := mul_le_mul_of_nonneg_right h800 (by positivity)
          _ = (D / ε) ^ 12 := by ring
      have h := Real.log_le_log (by positivity) hle
      rwa [Real.log_pow] at h
    have hn1_lt : (n₁ : ℝ) < 960000 * (dA * dB ^ 3 * dC ^ 3 * Real.log (D / ε) / ε ^ 2) + 1 := by
      have hbc_ge1 : (1 : ℝ) ≤ (dBC : ℝ) := by rw [hdBC_r]; nlinarith
      have hbc_nn : 0 ≤ Real.log ((dBC : ℝ) / δ₀) := Real.log_nonneg (by
        rw [one_le_div hδ₀_pos]; linarith)
      have hceil := Nat.ceil_lt_add_one
        (a := 100 * (dBC : ℝ) ^ 2 * Real.log ((dBC : ℝ) / δ₀) / δ₀) (by positivity)
      have hb1 : 100 * (dBC : ℝ) ^ 2 * Real.log ((dBC : ℝ) / δ₀) / δ₀ ≤
          960000 * (dA * dB ^ 3 * dC ^ 3 * Real.log (D / ε) / ε ^ 2) := by
        have hnum : 100 * (dBC : ℝ) ^ 2 * Real.log ((dBC : ℝ) / δ₀) ≤
            100 * (dBC : ℝ) ^ 2 * (12 * Real.log (D / ε)) :=
          mul_le_mul_of_nonneg_left hlog_BC (by positivity)
        have hdiv := div_le_div_of_nonneg_right hnum hδ₀_pos.le
        calc 100 * (dBC : ℝ) ^ 2 * Real.log ((dBC : ℝ) / δ₀) / δ₀
            ≤ 100 * (dBC : ℝ) ^ 2 * (12 * Real.log (D / ε)) / δ₀ := hdiv
          _ = 960000 * (dA * dB ^ 3 * dC ^ 3 * Real.log (D / ε) / ε ^ 2) := by
              rw [hdBC_r]; dsimp only [δ₀, δ, D]; field_simp [hε.ne']; ring
      linarith
    have hn2_ge2 : 2 ≤ n₂ := by
      have h1 : (2 : ℝ) ≤ 7000 * D / ε ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hε)]
        have hεsq : ε ^ 2 ≤ 4 := by nlinarith
        linarith
      have h2 : (2 : ℝ) ≤ (n₂ : ℝ) := h1.trans (Nat.le_ceil _)
      exact_mod_cast h2
    have hn2_lt : (n₂ : ℝ) < 7000 * D / ε ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hsum_le : n₁ + (n₂ + n₂) ≤ n := by
      have hmain_ge1 : (1 : ℝ) ≤ dA * dB ^ 3 * dC ^ 3 * Real.log (D / ε) / ε ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hε)]
        have hB3 : (1 : ℝ) ≤ dB ^ 3 := by
          calc (1 : ℝ) = 1 ^ 3 := by norm_num
            _ ≤ dB ^ 3 := pow_le_pow_left₀ zero_le_one hdB1 3
        have hC3 : (8 : ℝ) ≤ dC ^ 3 := by
          calc (8 : ℝ) = 2 ^ 3 := by norm_num
            _ ≤ dC ^ 3 := pow_le_pow_left₀ (by norm_num) hdC2 3
        have hprod : (16 : ℝ) ≤ dA * dB ^ 3 * dC ^ 3 := by
          calc (16 : ℝ) = 2 * 1 * 8 := by norm_num
            _ ≤ dA * dB ^ 3 * dC ^ 3 := by gcongr
        have h4 : ε ^ 2 ≤ 4 := by nlinarith
        calc ε ^ 2 ≤ 4 := h4
          _ ≤ 16 * (1 / 2) := by norm_num
          _ ≤ (dA * dB ^ 3 * dC ^ 3) * Real.log (D / ε) :=
              mul_le_mul hprod hlog_ge (by norm_num) (by positivity)
      have hD_le : D / ε ^ 2 ≤ 2 * (dA * dB ^ 3 * dC ^ 3 * Real.log (D / ε) / ε ^ 2) := by
        have hB2 : (1 : ℝ) ≤ dB ^ 2 := by
          calc (1 : ℝ) = 1 ^ 2 := by norm_num
            _ ≤ dB ^ 2 := pow_le_pow_left₀ zero_le_one hdB1 2
        have hC2 : (1 : ℝ) ≤ dC ^ 2 := by
          calc (1 : ℝ) = 1 ^ 2 := by norm_num
            _ ≤ dC ^ 2 := pow_le_pow_left₀ zero_le_one (by linarith) 2
        have h1 : D ≤ dA * dB ^ 3 * dC ^ 3 := by
          dsimp only [D]
          calc dA * dB * dC = dA * dB * dC * 1 * 1 := by ring
            _ ≤ dA * dB * dC * dB ^ 2 * dC ^ 2 := by gcongr
            _ = dA * dB ^ 3 * dC ^ 3 := by ring
        calc D / ε ^ 2 = (D * 1) / ε ^ 2 := by ring
          _ ≤ (dA * dB ^ 3 * dC ^ 3 * (2 * Real.log (D / ε))) / ε ^ 2 := by
              gcongr; linarith
          _ = 2 * (dA * dB ^ 3 * dC ^ 3 * Real.log (D / ε) / ε ^ 2) := by ring
      have hlt : ((n₁ + (n₂ + n₂) : ℕ) : ℝ) < (n : ℝ) := by
        push_cast
        have h1 : (n₁ : ℝ) + ((n₂ : ℝ) + (n₂ : ℝ)) <
            960000 * (dA * dB ^ 3 * dC ^ 3 * Real.log (D / ε) / ε ^ 2) + 1 +
            2 * (7000 * D / ε ^ 2 + 1) := by linarith
        have h2 : 2 * (7000 * D / ε ^ 2 + 1) = 14000 * (D / ε ^ 2) + 2 := by ring
        linarith
      exact le_of_lt (Nat.cast_lt.mp hlt)
    obtain ⟨P₁, hP₁⟩ := hhj_prob_five_sixths hdBC_pos hδ₀_pos (Nat.le_ceil _)
    set α : ℝ := 2 * ε / (5 * Real.sqrt D)
    set β : ℝ := 3 * ε / (5 * Real.sqrt D)
    have hα_nn : 0 ≤ α := by positivity
    have hαβ : α < β := by
      dsimp only [α, β]
      exact div_lt_div_of_pos_right (by linarith) (by positivity)
    have hgap : (β ^ 2 - α ^ 2) / 2 = ε ^ 2 / (10 * D) := by
      dsimp only [α, β]
      have hsD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
      have hsD_ne : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
      field_simp [hsD_ne]
      rw [hsD]
      ring
    have hn2_ge : 7000 * D / ε ^ 2 ≤ (n₂ : ℝ) := Nat.le_ceil _
    have hn1_cond : 128 ≤ (1 / 6 : ℝ) * (n₂ : ℝ) ^ 2 * ((β ^ 2 - α ^ 2) / 2) ^ 2 := by
      rw [hgap]
      have hsq : (7000 * D / ε ^ 2) ^ 2 ≤ (n₂ : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hn2_ge 2
      have hcalc : (1 / 6 : ℝ) * (7000 * D / ε ^ 2) ^ 2 * (ε ^ 2 / (10 * D)) ^ 2 =
          490000 / 6 := by field_simp [hε.ne', hD_pos.ne']; ring
      have hle := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 1 / 6 by norm_num))
        (sq_nonneg (ε ^ 2 / (10 * D)))
      linarith
    have hn2_cond : 32 * β ^ 2 ≤ (1 / 6 : ℝ) * (n₂ : ℝ) * ((β ^ 2 - α ^ 2) / 2) ^ 2 := by
      rw [hgap]
      have hβ2 : β ^ 2 = 9 * ε ^ 2 / (25 * D) := by
        dsimp only [β]
        have hsD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
        have hsD_ne : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
        rw [div_pow, mul_pow, mul_pow, hsD]; ring
      rw [hβ2]
      have hcalc : (1 / 6 : ℝ) * (7000 * D / ε ^ 2) * (ε ^ 2 / (10 * D)) ^ 2 =
          (70 / 6) * (ε ^ 2 / D) := by field_simp [hε.ne', hD_pos.ne']; ring
      have hle := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn2_ge (show (0 : ℝ) ≤ 1 / 6 by norm_num))
        (sq_nonneg (ε ^ 2 / (10 * D)))
      have h32 : 32 * (9 * ε ^ 2 / (25 * D)) = (288 / 25) * (ε ^ 2 / D) := by ring
      have hpos_rat : 0 < ε ^ 2 / D := by positivity
      linarith
    obtain ⟨M_close, hclose_acc, hclose_rej⟩ :=
      closeness_upper_general (A × B × C_sys) hn2_ge2 hα_nn hαβ (by norm_num : (0 : ℝ) < 1 / 6)
        hn1_cond hn2_cond
    let _ := P₁.fintypeOutcome
    let eBC : B × C_sys ≃ Fin dBC := Fintype.equivFin (B × C_sys)
    let eA : A × B × C_sys ≃ (B × C_sys) × A := Equiv.prodComm A (B × C_sys)
    let M₁ : POVM P₁.Outcome (Fin n₁ → A × B × C_sys) :=
      marginalLiftPOVM eA (reindexCopiesPOVM eBC P₁.povm)
    let σBC_mix : P₁.Outcome → Matrix (B × C_sys) (B × C_sys) ℂ := fun a =>
      mixWithMaxMixed δ₀ (Matrix.reindex eBC.symm eBC.symm (P₁.estimate a))
    have hσBC_mix_d : ∀ a, IsDensityMatrix (σBC_mix a) := fun a =>
      isDensityMatrix_mixWithMaxMixed hδ₀_pos.le (by linarith)
        (isDensityMatrix_reindex eBC.symm (P₁.estimate_isDensity a))
    have hσB_mix_pd : ∀ a, (partialTraceRight (σBC_mix a)).PosDef := fun a =>
      posDef_partialTraceRight_mixWithMaxMixed hδ₀_pos (by linarith)
        (isDensityMatrix_reindex eBC.symm (P₁.estimate_isDensity a))
    let Φ : P₁.Outcome → QuantumChannel (A × B × C_sys) (A × B × C_sys) (C_sys × C_sys) :=
      fun a => petzFromBCChannel (A := A) (hσBC_mix_d a).posSemidef (hσB_mix_pd a)
    let M_base : CertificationProtocol (A × B × C_sys) (n₁ + (n₂ + n₂)) :=
      adaptiveTwoStagePOVM M₁ Φ M_close
    let M : CertificationProtocol (A × B × C_sys) n := padCertificationPOVM M_base hsum_le
    have hM1_prob : ∀ (ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ) (a : P₁.Outcome),
        M₁.densityProb (tensorPowerState n₁ ρ) a =
          P₁.povm.densityProb
            (tensorPowerState n₁ (Matrix.reindex eBC eBC (partialTraceA ρ))) a := by
      intro ρ a
      have hptA : partialTraceRight (Matrix.reindex eA eA ρ) = partialTraceA ρ := by
        ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
        simp [partialTraceA_eq, partialTraceLeft_apply, partialTraceRight_apply,
          Matrix.reindex_apply,
          eA]
      simp only [M₁, densityProb_marginalLiftPOVM, densityProb_reindexCopiesPOVM, hptA]
    have hgood_prob : ∀ {ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ}, IsDensityMatrix ρ →
        (5 : ℝ) / 6 ≤ ∑ a : P₁.Outcome,
          if 1 - δ₀ ≤ rootFidelity (Matrix.reindex eBC.symm eBC.symm (P₁.estimate a))
              (partialTraceA ρ) then M₁.densityProb (tensorPowerState n₁ ρ) a else 0 := by
      intro ρ hρ
      have hρBC : IsDensityMatrix (Matrix.reindex eBC eBC (partialTraceA ρ)) :=
        isDensityMatrix_reindex eBC (isDensityMatrix_partialTraceA hρ)
      have heq : ∀ σ : Matrix (Fin dBC) (Fin dBC) ℂ, IsDensityMatrix σ →
          rootFidelity (Matrix.reindex eBC.symm eBC.symm σ) (partialTraceA ρ) =
            rootFidelity σ (Matrix.reindex eBC eBC (partialTraceA ρ)) := fun σ hσ => by
        rw [← rootFidelity_reindex eBC.symm hσ.posSemidef hρBC.posSemidef]
        congr 1; ext x y; simp
      have h1 := hP₁ hρBC
      classical
      rw [TomographyProtocol.successProb_eq] at h1
      refine h1.trans_eq ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [hM1_prob ρ a, heq (P₁.estimate a) (P₁.estimate_isDensity a)]
      rfl
    have hgood_l2 : ∀ {ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ}, IsDensityMatrix ρ →
        ∀ a : P₁.Outcome,
          1 - δ₀ ≤ rootFidelity (Matrix.reindex eBC.symm eBC.symm (P₁.estimate a))
            (partialTraceA ρ) →
          hilbertSchmidtNorm (petzRecoveryState ρ - (Φ a).apply ρ) ≤ α := by
      intro ρ hρ a hFa
      have hΦa : (Φ a).apply ρ =
          petzTripartiteState (partialTraceC ρ) (σBC_mix a) (partialTraceRight (σBC_mix a)) :=
        petzFromBCChannel_apply (hσBC_mix_d a).posSemidef (hσB_mix_pd a) ρ
      rw [hΦa]
      exact petz_mix_l2_le hε hD_pos hε2 hD4 hρ
        (isDensityMatrix_reindex eBC.symm (P₁.estimate_isDensity a)) hFa
    refine ⟨M, ?_, ?_⟩
    · intro ρ hρ
      rw [acceptProb_padCertificationPOVM M_base hsum_le hρ.isDensity,
        acceptProb_adaptiveTwoStagePOVM M₁ Φ M_close hρ.isDensity]
      classical
      have hterm : ∀ a : P₁.Outcome,
          ((5 : ℝ) / 6) * (if 1 - δ₀ ≤ rootFidelity (Matrix.reindex eBC.symm eBC.symm
              (P₁.estimate a)) (partialTraceA ρ)
            then M₁.densityProb (tensorPowerState n₁ ρ) a else 0) ≤
          M₁.densityProb (tensorPowerState n₁ ρ) a *
            closenessAcceptProb M_close ρ ((Φ a).apply ρ) := fun a => by
        have hnn1 : 0 ≤ M₁.densityProb (tensorPowerState n₁ ρ) a :=
          POVM.densityProb_nonneg M₁ (isDensityMatrix_tensorPowerState n₁ hρ.isDensity).posSemidef a
        have hnn2 : 0 ≤ closenessAcceptProb M_close ρ ((Φ a).apply ρ) := by
          rw [closenessAcceptProb_eq]
          exact POVM.densityProb_nonneg M_close
            ((isDensityMatrix_tensorPowerState n₂ hρ.isDensity).posSemidef.kronecker
              (isDensityMatrix_tensorPowerState n₂
                ((Φ a).isDensityMatrix_apply hρ.isDensity)).posSemidef) true
        split_ifs with hgood
        · have hl2 : hilbertSchmidtNorm (ρ - (Φ a).apply ρ) ≤ α := by
            have h := hgood_l2 hρ.isDensity a hgood
            rwa [← hρ.eq_petzRecovery] at h
          have hc := hclose_acc hρ.isDensity ((Φ a).isDensityMatrix_apply hρ.isDensity) hl2
          have hc' : (5 : ℝ) / 6 ≤ closenessAcceptProb M_close ρ ((Φ a).apply ρ) := by
            linarith only [hc]
          simpa only [mul_comm (M₁.densityProb (tensorPowerState n₁ ρ) a)] using
            mul_le_mul_of_nonneg_right hc' hnn1
        · rw [mul_zero]
          exact mul_nonneg hnn1 hnn2
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun a _ => hterm a
      rw [← Finset.mul_sum] at hsum
      have hg := hgood_prob hρ.isDensity
      calc (2 : ℝ) / 3 ≤ ((5 : ℝ) / 6) * ((5 : ℝ) / 6) := by norm_num
        _ ≤ ((5 : ℝ) / 6) * _ := mul_le_mul_of_nonneg_left hg (by norm_num)
        _ ≤ _ := hsum
    · intro ρ hρ hfar
      rw [acceptProb_padCertificationPOVM M_base hsum_le hρ,
        acceptProb_adaptiveTwoStagePOVM M₁ Φ M_close hρ]
      classical
      have hcs : ε / Real.sqrt D ≤ hilbertSchmidtNorm (ρ - petzRecoveryState ρ) := by
        have h1 := traceNorm_le_sqrt_card_mul_hilbertSchmidtNorm (ρ - petzRecoveryState ρ)
        have hcard : (Fintype.card (A × B × C_sys) : ℝ) = D := by
          simp [D, dA, dB, dC, Fintype.card_prod, mul_assoc]
        rw [hcard] at h1
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hD_pos)]
        exact hfar.trans (h1.trans_eq (mul_comm _ _))
      have hsum1 : ∑ a : P₁.Outcome, M₁.densityProb (tensorPowerState n₁ ρ) a = 1 := by
        rw [POVM.sum_densityProb M₁ (tensorPowerState n₁ ρ),
          (isDensityMatrix_tensorPowerState n₁ hρ).trace_eq_one, Complex.one_re]
      have hterm : ∀ a : P₁.Outcome,
          M₁.densityProb (tensorPowerState n₁ ρ) a *
            closenessAcceptProb M_close ρ ((Φ a).apply ρ) ≤
          if 1 - δ₀ ≤ rootFidelity (Matrix.reindex eBC.symm eBC.symm (P₁.estimate a))
              (partialTraceA ρ)
          then M₁.densityProb (tensorPowerState n₁ ρ) a * ((1 : ℝ) / 6)
          else M₁.densityProb (tensorPowerState n₁ ρ) a := fun a => by
        have hnn1 : 0 ≤ M₁.densityProb (tensorPowerState n₁ ρ) a :=
          POVM.densityProb_nonneg M₁ (isDensityMatrix_tensorPowerState n₁ hρ).posSemidef a
        have hle1 : closenessAcceptProb M_close ρ ((Φ a).apply ρ) ≤ 1 := by
          rw [closenessAcceptProb_eq]
          have hpair : IsDensityMatrix (tensorPowerState n₂ ρ ⊗ₖ
              tensorPowerState n₂ ((Φ a).apply ρ)) :=
            ⟨(isDensityMatrix_tensorPowerState n₂ hρ).posSemidef.kronecker
              (isDensityMatrix_tensorPowerState n₂ ((Φ a).isDensityMatrix_apply hρ)).posSemidef,
              by rw [Matrix.trace_kronecker, (isDensityMatrix_tensorPowerState n₂ hρ).trace_eq_one,
                (isDensityMatrix_tensorPowerState n₂ ((Φ a).isDensityMatrix_apply hρ)).trace_eq_one,
                mul_one]⟩
          have hs := POVM.sum_densityProb M_close
            (tensorPowerState n₂ ρ ⊗ₖ tensorPowerState n₂ ((Φ a).apply ρ))
          have hnnf := POVM.densityProb_nonneg M_close hpair.posSemidef false
          rw [hpair.trace_eq_one, Complex.one_re, Fintype.sum_bool] at hs
          linarith only [hs, hnnf]
        split_ifs with hgood
        · have hl2_a := hgood_l2 hρ a hgood
          have htri := hilbertSchmidtNorm_sub_le ρ ((Φ a).apply ρ) (petzRecoveryState ρ)
          rw [hilbertSchmidtNorm_sub_comm ((Φ a).apply ρ) (petzRecoveryState ρ)] at htri
          have hβ_le : β ≤ hilbertSchmidtNorm (ρ - (Φ a).apply ρ) := by
            have hdiff : ε / Real.sqrt D - α = β := by dsimp only [α, β]; ring
            linarith only [hcs, hl2_a, htri, hdiff]
          have hr := hclose_rej hρ ((Φ a).isDensityMatrix_apply hρ) hβ_le
          exact mul_le_mul_of_nonneg_left hr hnn1
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 hnn1
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun a _ => hterm a
      set pGood : ℝ := ∑ a : P₁.Outcome,
        if 1 - δ₀ ≤ rootFidelity (Matrix.reindex eBC.symm eBC.symm (P₁.estimate a))
            (partialTraceA ρ)
        then M₁.densityProb (tensorPowerState n₁ ρ) a else 0
      have hsplit : ∑ a : P₁.Outcome,
          (if 1 - δ₀ ≤ rootFidelity (Matrix.reindex eBC.symm eBC.symm (P₁.estimate a))
              (partialTraceA ρ)
            then M₁.densityProb (tensorPowerState n₁ ρ) a * ((1 : ℝ) / 6)
            else M₁.densityProb (tensorPowerState n₁ ρ) a) =
          1 - ((5 : ℝ) / 6) * pGood := by
        have h1 : ∀ a : P₁.Outcome,
            (if 1 - δ₀ ≤ rootFidelity (Matrix.reindex eBC.symm eBC.symm (P₁.estimate a))
                (partialTraceA ρ)
              then M₁.densityProb (tensorPowerState n₁ ρ) a * ((1 : ℝ) / 6)
              else M₁.densityProb (tensorPowerState n₁ ρ) a) =
            M₁.densityProb (tensorPowerState n₁ ρ) a - ((5 : ℝ) / 6) *
              (if 1 - δ₀ ≤ rootFidelity (Matrix.reindex eBC.symm eBC.symm (P₁.estimate a))
                  (partialTraceA ρ)
                then M₁.densityProb (tensorPowerState n₁ ρ) a else 0) := fun a => by
          split_ifs <;> ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1]
        rfl
      have hcomb := hsum.trans_eq hsplit
      have hg : (5 : ℝ) / 6 ≤ pGood := hgood_prob hρ
      linarith only [hcomb, hg]

/-- **Theorem 3 (`main-3`, left-Petz upper bound)** (`main.tex` L366 & L1242–1245):
by swapping `A ↔ C` and using `isQuantumMarkovChain_eq_petzRecoveryStateLeft`,
`O(d_A³ d_B³ d_C log(d_A d_B d_C / ε) / ε²)` copies suffice to test whether an unknown tripartite
quantum state `ρ` is a quantum Markov chain (`acceptProb ≥ 2/3`) or satisfies
`‖ρ - petzRecoveryStateLeft ρ‖₁ ≥ ε` (`acceptProb ≤ 1/3`). -/
theorem theorem_3_qmc_testing_upper_left :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A B C_sys : Type) [Fintype A] [Fintype B] [Fintype C_sys]
        [DecidableEq A] [DecidableEq B] [DecidableEq C_sys]
        [Nonempty A] [Nonempty B] [Nonempty C_sys]
        {ε : ℝ}, 0 < ε → ∀ {n : ℕ},
        let dA : ℝ := Fintype.card A
        let dB : ℝ := Fintype.card B
        let dC : ℝ := Fintype.card C_sys
        C * (dA ^ 3 * dB ^ 3 * dC * Real.log (dA * dB * dC / ε) / ε ^ 2) ≤ (n : ℝ) →
        ∃ M : CertificationProtocol (A × B × C_sys) n,
          (∀ {ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ}, IsQuantumMarkovChain ρ →
            (2 : ℝ) / 3 ≤ acceptProb M ρ) ∧
          (∀ {ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ}, IsDensityMatrix ρ →
            ε ≤ (ρ - petzRecoveryStateLeft ρ).traceNorm → acceptProb M ρ ≤ (1 : ℝ) / 3) := by
  obtain ⟨C, hC, hR⟩ := theorem_3_qmc_testing_upper_right
  refine ⟨C, hC, ?_⟩
  intro A B C_sys _ _ _ _ _ _ _ _ _ ε hε n dA dB dC hn
  have hn' : C * (dC * dB ^ 3 * dA ^ 3 * Real.log (dC * dB * dA / ε) / ε ^ 2) ≤ (n : ℝ) := by
    have h1 : dC * dB ^ 3 * dA ^ 3 = dA ^ 3 * dB ^ 3 * dC := by ring
    have h2 : dC * dB * dA = dA * dB * dC := by ring
    rw [h1, h2]; exact hn
  obtain ⟨M', hcomp', hsound'⟩ := hR C_sys B A hε hn'
  let e := swapABC A B C_sys
  let M : CertificationProtocol (A × B × C_sys) n := reindexCopiesPOVM e M'
  have hprob : ∀ ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ,
      acceptProb M ρ = acceptProb M' (Matrix.reindex e e ρ) := fun ρ => by
    change (reindexCopiesPOVM e M').densityProb (tensorPowerState n ρ) true = _
    rw [densityProb_reindexCopiesPOVM]
    rfl
  refine ⟨M, fun {ρ} hρ => ?_, fun {ρ} hρ hfar => ?_⟩
  · rw [hprob]
    exact hcomp' (isQuantumMarkovChain_swapABC hρ)
  · rw [hprob]
    refine hsound' (isDensityMatrix_reindex e hρ) ?_
    have hsub : Matrix.reindex e e ρ - petzRecoveryState (Matrix.reindex e e ρ) =
        Matrix.reindex e e (ρ - petzRecoveryStateLeft ρ) := by
      rw [← reindex_swapABC_petzRecoveryStateLeft hρ]
      ext i j; simp [e]
    rw [hsub, traceNorm_reindex]
    exact hfar

/-- **Theorem 3 (`main-3`, combined `min` upper bound)** (`main.tex` L366–369 & L1213–1246):
`O(min(d_A d_B³ d_C³, d_A³ d_B³ d_C) log(d_A d_B d_C / ε) / ε²)` copies suffice to test whether
an unknown tripartite state `ρ` is a quantum Markov chain (`acceptProb ≥ 2/3`) or is `ε`-far in
trace norm from both its right and left Petz recovery states (`acceptProb ≤ 1/3`). -/
theorem theorem_3_qmc_testing_upper_min :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A B C_sys : Type) [Fintype A] [Fintype B] [Fintype C_sys]
        [DecidableEq A] [DecidableEq B] [DecidableEq C_sys]
        [Nonempty A] [Nonempty B] [Nonempty C_sys]
        {ε : ℝ}, 0 < ε → ∀ {n : ℕ},
        let dA : ℝ := Fintype.card A
        let dB : ℝ := Fintype.card B
        let dC : ℝ := Fintype.card C_sys
        C * (min (dA * dB ^ 3 * dC ^ 3) (dA ^ 3 * dB ^ 3 * dC) *
          Real.log (dA * dB * dC / ε) / ε ^ 2) ≤ (n : ℝ) →
        ∃ M : CertificationProtocol (A × B × C_sys) n,
          (∀ {ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ}, IsQuantumMarkovChain ρ →
            (2 : ℝ) / 3 ≤ acceptProb M ρ) ∧
          (∀ {ρ : Matrix (A × B × C_sys) (A × B × C_sys) ℂ}, IsDensityMatrix ρ →
            ε ≤ min (ρ - petzRecoveryState ρ).traceNorm (ρ - petzRecoveryStateLeft ρ).traceNorm →
            acceptProb M ρ ≤ (1 : ℝ) / 3) := by
  obtain ⟨C₁, hC₁, hR⟩ := theorem_3_qmc_testing_upper_right
  obtain ⟨C₂, hC₂, hL⟩ := theorem_3_qmc_testing_upper_left
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  intro A B C_sys _ _ _ _ _ _ _ _ _ ε hε n dA dB dC hn
  by_cases hle : dA * dB ^ 3 * dC ^ 3 ≤ dA ^ 3 * dB ^ 3 * dC
  · rw [min_eq_left hle] at hn
    have hn1 : C₁ * (dA * dB ^ 3 * dC ^ 3 * Real.log (dA * dB * dC / ε) / ε ^ 2) ≤ (n : ℝ) := by
      by_cases hlog : 0 ≤ Real.log (dA * dB * dC / ε)
      · have hnn : 0 ≤ dA * dB ^ 3 * dC ^ 3 * Real.log (dA * dB * dC / ε) / ε ^ 2 := by
          positivity
        exact (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hnn).trans hn
      · have hneg : dA * dB ^ 3 * dC ^ 3 * Real.log (dA * dB * dC / ε) / ε ^ 2 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hlog)) (sq_nonneg ε)
        exact (mul_nonpos_of_nonneg_of_nonpos hC₁.le hneg).trans (Nat.cast_nonneg n)
    obtain ⟨M, hcomp, hsound⟩ := hR A B C_sys hε hn1
    exact ⟨M, hcomp, fun hρ hfar => hsound hρ (le_trans hfar (min_le_left _ _))⟩
  · have hlt : dA ^ 3 * dB ^ 3 * dC ≤ dA * dB ^ 3 * dC ^ 3 := le_of_not_ge hle
    rw [min_eq_right hlt] at hn
    have hn2 : C₂ * (dA ^ 3 * dB ^ 3 * dC * Real.log (dA * dB * dC / ε) / ε ^ 2) ≤ (n : ℝ) := by
      by_cases hlog : 0 ≤ Real.log (dA * dB * dC / ε)
      · have hnn : 0 ≤ dA ^ 3 * dB ^ 3 * dC * Real.log (dA * dB * dC / ε) / ε ^ 2 := by
          positivity
        exact (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hnn).trans hn
      · have hneg : dA ^ 3 * dB ^ 3 * dC * Real.log (dA * dB * dC / ε) / ε ^ 2 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hlog)) (sq_nonneg ε)
        exact (mul_nonpos_of_nonneg_of_nonpos hC₂.le hneg).trans (Nat.cast_nonneg n)
    obtain ⟨M, hcomp, hsound⟩ := hL A B C_sys hε hn2
    exact ⟨M, hcomp, fun hρ hfar => hsound hρ (le_trans hfar (min_le_right _ _))⟩

end Theorem3

end

end Papers.arxiv_2209_02240
