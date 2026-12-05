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
import Mathlib.Analysis.Matrix.Spectrum
import Papers.arxiv_2209_02240.BuresDicke
import Papers.arxiv_2209_02240.UStatChebyshev

/-!
# Known-State Quantum Certification Upper Bounds (Lemma 2.4, Part 1)

This module proves the upper-bound half of **Lemma 2.4 (`BOW17`, `main.tex` L493)** unconditionally
under standard Lean axioms: for an arbitrary known `d`-dimensional density matrix `σ`, certifying
whether an unknown state `ρ` equals `σ` or satisfies `F(ρ, σ) < 1 - δ` (resp. `‖ρ - σ‖₁ > ε`)
with error probability `≤ η` requires at most `O(d / (η δ))` (resp. `O(d / (η ε²))`) copies.

## Main results

* `Papers.arxiv_2209_02240.combineCertificationPOVM`: tensor-product composition of two
  certification protocols with exact product acceptance probability.
* `Papers.arxiv_2209_02240.padCertificationPOVM`: padding a certification protocol from `m`
  copies to `n ≥ m` copies without changing acceptance probabilities.
* `Papers.arxiv_2209_02240.certification_upper_infidelity_general`: `O(d / (η δ))` certification
  protocol for arbitrary known `σ` and target error `η ∈ (0, 1]`.
* `Papers.arxiv_2209_02240.lemma_2_4_certification_upper_infidelity`: `O(d / δ)` upper bound
  at error `1/3`.
* `Papers.arxiv_2209_02240.lemma_2_4_certification_upper_trace`: `O(d / ε²)` upper bound at
  error `1/3`.
-/

namespace Papers.arxiv_2209_02240

open Matrix ComplexOrder Cslib.Quantum
open scoped MatrixOrder BigOperators Kronecker ComplexConjugate

public section

/-! ### Protocol combinators: tensor composition, padding, and unitary conjugation -/

section ProtocolCombinators

/-- Splitting equivalence `(Fin (n₁ + n₂) → ι) ≃ (Fin n₁ → ι) × (Fin n₂ → ι)`. -/
private def splitCopiesEquiv (ι : Type*) (n₁ n₂ : ℕ) :
    (Fin (n₁ + n₂) → ι) ≃ (Fin n₁ → ι) × (Fin n₂ → ι) where
  toFun x := (fun i => x (Fin.castAdd n₂ i), fun j => x (Fin.natAdd n₁ j))
  invFun p k := if h : k.1 < n₁ then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - n₁, by omega⟩
  left_inv x := by
    funext k
    by_cases h : k.1 < n₁
    · simp only [h, ↓reduceDIte]; congr 1
    · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by simp; omega)
  right_inv p := by
    ext i
    · simp [i.2]
    · have h : ¬ n₁ + i.1 < n₁ := by omega
      simp only [Fin.val_natAdd, h, ↓reduceDIte, Nat.add_sub_cancel_left]

private theorem reindex_tensorPowerState_add {ι : Type*} (n₁ n₂ : ℕ) (ρ : Matrix ι ι ℂ) :
    Matrix.reindex (splitCopiesEquiv ι n₁ n₂) (splitCopiesEquiv ι n₁ n₂)
      (tensorPowerState (n₁ + n₂) ρ) =
      tensorPowerState n₁ ρ ⊗ₖ tensorPowerState n₂ ρ := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, tensorPowerState_apply,
    kroneckerMap_apply, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [splitCopiesEquiv, i.2]
  · refine Finset.prod_congr rfl fun j _ => ?_
    have h : ¬ n₁ + j.1 < n₁ := by omega
    simp [splitCopiesEquiv, h]

/-- Acceptance probability lies in `[0, 1]` for every density matrix. -/
theorem acceptProb_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (M : CertificationProtocol ι n) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ acceptProb M ρ :=
  POVM.densityProb_nonneg M (isDensityMatrix_tensorPowerState n hρ).posSemidef true

/-- Acceptance probability is at most `1` for every density matrix. -/
theorem acceptProb_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (M : CertificationProtocol ι n) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    acceptProb M ρ ≤ 1 := by
  have hsum := M.sum_densityProb (tensorPowerState n ρ)
  rw [Fintype.sum_bool, (isDensityMatrix_tensorPowerState n hρ).trace_eq_one,
    Complex.one_re] at hsum
  have hfalse := POVM.densityProb_nonneg M (isDensityMatrix_tensorPowerState n hρ).posSemidef false
  change M.densityProb (tensorPowerState n ρ) true ≤ 1
  linarith

/-- Trivial certification protocol on `n` copies that always accepts. -/
noncomputable def alwaysAcceptPOVM (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    CertificationProtocol ι n where
  effect b := if b then 1 else 0
  posSemidef b := by cases b <;> simp [Matrix.PosSemidef.one, Matrix.PosSemidef.zero]
  sum_effect := by rw [Fintype.sum_bool]; simp

theorem acceptProb_alwaysAcceptPOVM {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    acceptProb (alwaysAcceptPOVM ι n) ρ = 1 := by
  change ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) * tensorPowerState n ρ).trace.re = 1
  rw [Matrix.one_mul, (isDensityMatrix_tensorPowerState n hρ).trace_eq_one, Complex.one_re]

/-- Tensor composition of two certification protocols on `n₁` and `n₂` copies: runs both
independently and accepts iff both accept. -/
noncomputable def combineCertificationPOVM {ι : Type*} [Fintype ι] [DecidableEq ι] {n₁ n₂ : ℕ}
    (M₁ : CertificationProtocol ι n₁) (M₂ : CertificationProtocol ι n₂) :
    CertificationProtocol ι (n₁ + n₂) :=
  let e := splitCopiesEquiv ι n₁ n₂
  let Etrue := Matrix.reindex e.symm e.symm (M₁.effect true ⊗ₖ M₂.effect true)
  { effect := fun b => if b then Etrue else 1 - Etrue
    posSemidef := fun b => by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 : (1 : Matrix (Fin (n₁ + n₂) → ι) (Fin (n₁ + n₂) → ι) ℂ) - Etrue =
            Matrix.reindex e.symm e.symm
              (M₁.effect false ⊗ₖ M₂.effect true +
                (1 : Matrix (Fin n₁ → ι) (Fin n₁ → ι) ℂ) ⊗ₖ M₂.effect false) := by
          have hM1 : M₁.effect true + M₁.effect false = 1 := by
            simpa [Fintype.sum_bool] using M₁.sum_effect
          have hM2 : M₂.effect true + M₂.effect false = 1 := by
            simpa [Fintype.sum_bool] using M₂.sum_effect
          have hid : (1 : Matrix ((Fin n₁ → ι) × (Fin n₂ → ι)) ((Fin n₁ → ι) × (Fin n₂ → ι)) ℂ) =
              M₁.effect true ⊗ₖ M₂.effect true + M₁.effect false ⊗ₖ M₂.effect true +
                (1 : Matrix (Fin n₁ → ι) (Fin n₁ → ι) ℂ) ⊗ₖ M₂.effect false := by
            rw [← Matrix.add_kronecker, hM1, ← Matrix.kronecker_add, hM2, Matrix.one_kronecker_one]
          ext x y
          simp only [Etrue, Matrix.sub_apply, Matrix.one_apply, Matrix.reindex_apply,
            Matrix.submatrix_apply, Equiv.symm_symm, Matrix.add_apply]
          have h1' := congrFun (congrFun hid (e x)) (e y)
          simp only [Matrix.one_apply, Matrix.add_apply] at h1'
          have hiff : (e x = e y) ↔ (x = y) := e.injective.eq_iff
          simp only [hiff] at h1'
          rw [h1']; ring
        rw [h1]
        have hpsd := ((M₁.posSemidef false).kronecker (M₂.posSemidef true)).add
          (Matrix.PosSemidef.one.kronecker (M₂.posSemidef false))
        exact hpsd.submatrix e
      · simp only [↓reduceIte]
        exact ((M₁.posSemidef true).kronecker (M₂.posSemidef true)).submatrix e
    sum_effect := by rw [Fintype.sum_bool]; simp }

/-- Acceptance probability of `combineCertificationPOVM M₁ M₂` on any density matrix `ρ` equals the
product `acceptProb M₁ ρ * acceptProb M₂ ρ`. -/
theorem acceptProb_combineCertificationPOVM {ι : Type*} [Fintype ι] [DecidableEq ι] {n₁ n₂ : ℕ}
    (M₁ : CertificationProtocol ι n₁) (M₂ : CertificationProtocol ι n₂)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    acceptProb (combineCertificationPOVM M₁ M₂) ρ = acceptProb M₁ ρ * acceptProb M₂ ρ := by
  let e := splitCopiesEquiv ι n₁ n₂
  have htr : ((combineCertificationPOVM M₁ M₂).effect true * tensorPowerState (n₁ + n₂) ρ).trace =
      (M₁.effect true * tensorPowerState n₁ ρ).trace *
        (M₂.effect true * tensorPowerState n₂ ρ).trace := by
    have hre : ((Matrix.reindex e.symm e.symm (M₁.effect true ⊗ₖ M₂.effect true)) *
          tensorPowerState (n₁ + n₂) ρ).trace =
        ((M₁.effect true ⊗ₖ M₂.effect true) *
          Matrix.reindex e e (tensorPowerState (n₁ + n₂) ρ)).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun y _ => by simp
    change ((Matrix.reindex e.symm e.symm (M₁.effect true ⊗ₖ M₂.effect true)) *
        tensorPowerState (n₁ + n₂) ρ).trace = _
    rw [hre, reindex_tensorPowerState_add, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  have him : ∀ {n : ℕ} (M : CertificationProtocol ι n),
      (M.effect true * tensorPowerState n ρ).trace.im = 0 := fun {n} M =>
    (Complex.nonneg_iff.mp ((M.posSemidef true).trace_mul_nonneg
      (isDensityMatrix_tensorPowerState n hρ).posSemidef)).2.symm
  change ((combineCertificationPOVM M₁ M₂).effect true * tensorPowerState (n₁ + n₂) ρ).trace.re = _
  rw [htr, Complex.mul_re, him M₁, him M₂, mul_zero, sub_zero]
  rfl

/-- Pad a certification protocol from `m` copies to `n ≥ m` copies by ignoring the remaining
`n - m` copies. -/
noncomputable def padCertificationPOVM {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ}
    (M : CertificationProtocol ι m) (hmn : m ≤ n) : CertificationProtocol ι n :=
  let M' := combineCertificationPOVM M (alwaysAcceptPOVM ι (n - m))
  let e : (Fin n → ι) ≃ (Fin (m + (n - m)) → ι) :=
    Equiv.arrowCongr (finCongr (Nat.add_sub_of_le hmn).symm) (Equiv.refl ι)
  { effect := fun b => Matrix.reindex e.symm e.symm (M'.effect b)
    posSemidef := fun b => (M'.posSemidef b).submatrix e
    sum_effect := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.one_apply]
      have h1 := congrFun (congrFun M'.sum_effect (e x)) (e y)
      simp only [Matrix.sum_apply, Matrix.one_apply] at h1
      rw [h1]; simp only [e.injective.eq_iff] }

theorem acceptProb_padCertificationPOVM {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ}
    (M : CertificationProtocol ι m) (hmn : m ≤ n) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    acceptProb (padCertificationPOVM M hmn) ρ = acceptProb M ρ := by
  let M' := combineCertificationPOVM M (alwaysAcceptPOVM ι (n - m))
  let e : (Fin n → ι) ≃ (Fin (m + (n - m)) → ι) :=
    Equiv.arrowCongr (finCongr (Nat.add_sub_of_le hmn).symm) (Equiv.refl ι)
  have hre_tp : Matrix.reindex e e (tensorPowerState n ρ) = tensorPowerState (m + (n - m)) ρ := by
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, tensorPowerState_apply]
    have heq := (finCongr (Nat.add_sub_of_le hmn).symm).prod_comp
      (fun i : Fin (m + (n - m)) => ρ (x i) (y i))
    rw [← heq]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [e]
  have htr : ((padCertificationPOVM M hmn).effect true * tensorPowerState n ρ).trace =
      (M'.effect true * tensorPowerState (m + (n - m)) ρ).trace := by
    rw [← hre_tp]
    change (Matrix.reindex e.symm e.symm (M'.effect true) * tensorPowerState n ρ).trace = _
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun y _ => by simp
  change ((padCertificationPOVM M hmn).effect true * tensorPowerState n ρ).trace.re = _
  rw [htr]
  change acceptProb M' ρ = acceptProb M ρ
  rw [acceptProb_combineCertificationPOVM M (alwaysAcceptPOVM ι (n - m)) hρ,
    acceptProb_alwaysAcceptPOVM (n - m) hρ, mul_one]

/-- Unitary conjugation of a certification protocol: applies `Uᴴ · U` to each copy before measuring
`M`. -/
noncomputable def unitaryConjCertificationPOVM {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (U : Matrix.unitaryGroup ι ℂ) (M : CertificationProtocol ι n) : CertificationProtocol ι n :=
  let Un := tensorPowerState n (U : Matrix ι ι ℂ)
  { effect := fun b => Un * M.effect b * Unᴴ
    posSemidef := fun b => (M.posSemidef b).mul_mul_conjTranspose_same Un
    sum_effect := by
      have hUUh : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp U.2
      have htp1 : tensorPowerState n (1 : Matrix ι ι ℂ) = 1 := by
        ext x y
        simp only [tensorPowerState_apply, Matrix.one_apply]
        by_cases h : x = y
        · subst h; simp
        · simp only [h, ↓reduceIte]
          obtain ⟨k, hk⟩ : ∃ k : Fin n, x k ≠ y k := by
            by_contra hall; push Not at hall; exact h (funext hall)
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, M.sum_effect, Matrix.mul_one,
        tensorPowerState_conjTranspose, tensorPowerState_mul, hUUh, htp1] }

theorem acceptProb_unitaryConjCertificationPOVM {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (U : Matrix.unitaryGroup ι ℂ) (M : CertificationProtocol ι n) (ρ : Matrix ι ι ℂ) :
    acceptProb (unitaryConjCertificationPOVM U M) ρ =
      acceptProb M ((U : Matrix ι ι ℂ)ᴴ * ρ * (U : Matrix ι ι ℂ)) := by
  set U₀ : Matrix ι ι ℂ := (U : Matrix ι ι ℂ)
  set Un := tensorPowerState n U₀
  change (Un * M.effect true * Unᴴ * tensorPowerState n ρ).trace.re =
    (M.effect true * tensorPowerState n (U₀ᴴ * ρ * U₀)).trace.re
  congr 1
  calc (Un * M.effect true * Unᴴ * tensorPowerState n ρ).trace
      = (Un * (M.effect true * (Unᴴ * tensorPowerState n ρ))).trace := by
        simp only [Matrix.mul_assoc]
    _ = (M.effect true * (Unᴴ * tensorPowerState n ρ) * Un).trace := Matrix.trace_mul_comm _ _
    _ = (M.effect true * (Unᴴ * tensorPowerState n ρ * Un)).trace := by simp only [Matrix.mul_assoc]
    _ = (M.effect true * tensorPowerState n (U₀ᴴ * ρ * U₀)).trace := by
        congr 1
        rw [tensorPowerState_conjTranspose, tensorPowerState_mul, tensorPowerState_mul]

end ProtocolCombinators

/-! ### Projection contraction and elementary Bures `χ²` inequality -/

section BuresChiSq

/-- Isometry invariance of `rootFidelity`: `F(V A Vᴴ, V B Vᴴ) = F(A, B)` whenever `Vᴴ V = 1`. -/
theorem rootFidelity_conj_isometry {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {V : Matrix β α ℂ} (hV : Vᴴ * V = 1)
    {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    rootFidelity (V * A * Vᴴ) (V * B * Vᴴ) = rootFidelity A B := by
  have hsqrt : ∀ {X : Matrix α α ℂ}, X.PosSemidef →
      CFC.sqrt (V * X * Vᴴ) = V * CFC.sqrt X * Vᴴ := fun {X} hX => by
    have hsX : (CFC.sqrt X).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)
    refine (CFC.sqrt_eq_iff (V * X * Vᴴ) (V * CFC.sqrt X * Vᴴ)
      (Matrix.nonneg_iff_posSemidef.mpr (hX.mul_mul_conjTranspose_same V))
      (Matrix.nonneg_iff_posSemidef.mpr (hsX.mul_mul_conjTranspose_same V))).mpr ?_
    calc (V * CFC.sqrt X * Vᴴ) * (V * CFC.sqrt X * Vᴴ)
        = V * (CFC.sqrt X * (Vᴴ * V) * CFC.sqrt X) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (CFC.sqrt X * CFC.sqrt X) * Vᴴ := by rw [hV, Matrix.mul_one]
      _ = V * X * Vᴴ := by rw [CFC.sqrt_mul_sqrt_self X hX.nonneg]
  unfold rootFidelity
  rw [hsqrt hA, hsqrt hB]
  have hprod : (V * CFC.sqrt A * Vᴴ) * (V * CFC.sqrt B * Vᴴ) =
      V * (CFC.sqrt A * CFC.sqrt B) * Vᴴ := by
    calc (V * CFC.sqrt A * Vᴴ) * (V * CFC.sqrt B * Vᴴ)
        = V * (CFC.sqrt A * (Vᴴ * V) * CFC.sqrt B) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (CFC.sqrt A * CFC.sqrt B) * Vᴴ := by rw [hV, Matrix.mul_one]
  rw [hprod, Matrix.traceNorm_isometry_conj hV]

/-- **Spectral projection contraction of fidelity**: if `σ = diag(q)` is diagonal PSD and `P` is a
diagonal coordinate projection `diag(1_{i ∈ S})`, then `F(P ρ P, P σ P) ≤ F(ρ, σ)`. -/
theorem rootFidelity_proj_le {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosSemidef) {q : Fin d → ℝ} (hq : ∀ i, 0 ≤ q i) (S : Finset (Fin d)) :
    let σ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => (q i : ℂ)
    let P : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => if i ∈ S then (1 : ℂ) else 0
    rootFidelity (P * ρ * P) (P * σ * P) ≤ rootFidelity ρ σ := by
  intro σ P
  have hPh : Pᴴ = P := by
    ext i j; simp only [P, conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; split_ifs <;> simp
    · simp [h, Ne.symm h]
  have hP2 : P * P = P := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> simp
  have hσ_psd : σ.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]; intro i; exact_mod_cast hq i
  have hdiag_sqrt : ∀ (f : Fin d → ℝ), (∀ i, 0 ≤ f i) →
      CFC.sqrt (Matrix.diagonal fun i => (f i : ℂ)) =
        Matrix.diagonal fun i => (Real.sqrt (f i) : ℂ) := by
    intro f hf
    refine (CFC.sqrt_eq_iff _ _
      (Matrix.nonneg_iff_posSemidef.mpr (by
        rw [Matrix.posSemidef_diagonal_iff]; intro i; exact_mod_cast hf i))
      (Matrix.nonneg_iff_posSemidef.mpr (by
        rw [Matrix.posSemidef_diagonal_iff]; intro i
        exact_mod_cast Real.sqrt_nonneg (f i)))).mpr ?_
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; exact_mod_cast Real.mul_self_sqrt (hf i)
  have hsσ : CFC.sqrt σ = Matrix.diagonal fun i => (Real.sqrt (q i) : ℂ) := hdiag_sqrt q hq
  have hPσP : P * σ * P = Matrix.diagonal fun i => ((if i ∈ S then q i else 0 : ℝ) : ℂ) := by
    simp only [P, σ, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; split_ifs <;> simp
  have hsPσP : CFC.sqrt (P * σ * P) = CFC.sqrt σ * P := by
    rw [hPσP, hdiag_sqrt _ (fun i => by by_cases hi : i ∈ S <;> simp [hi, hq i]), hsσ,
      Matrix.diagonal_mul_diagonal]
    congr 1; funext i; split_ifs <;> simp
  have hcomm_P : CFC.sqrt σ * P = P * CFC.sqrt σ := by
    rw [hsσ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; ring
  have hPρP_psd : (P * ρ * P).PosSemidef := by
    simpa only [hPh] using hρ.mul_mul_conjTranspose_same P
  -- Show (√(PρP) √(PσP))ᴴ (√(PρP) √(PσP)) = (√ρ √σ P)ᴴ (√ρ √σ P)
  have hsq_eq : (CFC.sqrt (P * ρ * P) * CFC.sqrt (P * σ * P))ᴴ *
        (CFC.sqrt (P * ρ * P) * CFC.sqrt (P * σ * P)) =
      (CFC.sqrt ρ * CFC.sqrt σ * P)ᴴ * (CFC.sqrt ρ * CFC.sqrt σ * P) := by
    have h1h : (CFC.sqrt (P * ρ * P))ᴴ = CFC.sqrt (P * ρ * P) :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
    have h2h : (CFC.sqrt (P * σ * P))ᴴ = CFC.sqrt (P * σ * P) :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
    have h3h : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
    have h4h : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, h1h, h2h, h3h, h4h, hPh]
    calc CFC.sqrt (P * σ * P) * CFC.sqrt (P * ρ * P) *
            (CFC.sqrt (P * ρ * P) * CFC.sqrt (P * σ * P))
        = CFC.sqrt (P * σ * P) * (CFC.sqrt (P * ρ * P) * CFC.sqrt (P * ρ * P)) *
            CFC.sqrt (P * σ * P) := by simp only [Matrix.mul_assoc]
      _ = CFC.sqrt (P * σ * P) * (P * ρ * P) * CFC.sqrt (P * σ * P) := by
            rw [CFC.sqrt_mul_sqrt_self _ hPρP_psd.nonneg]
      _ = (P * CFC.sqrt σ) * (P * ρ * P) * (CFC.sqrt σ * P) := by
            rw [hsPσP, hcomm_P]
      _ = P * CFC.sqrt σ * (P * P) * ρ * (P * P) * CFC.sqrt σ * P := by
            simp only [Matrix.mul_assoc, hP2]
      _ = P * (CFC.sqrt σ * P) * ρ * (P * CFC.sqrt σ) * P := by
            rw [hP2]; simp only [Matrix.mul_assoc]
      _ = P * (P * CFC.sqrt σ) * ρ * (CFC.sqrt σ * P) * P := by rw [hcomm_P]
      _ = (P * P) * CFC.sqrt σ * ρ * CFC.sqrt σ * (P * P) := by simp only [Matrix.mul_assoc]
      _ = P * CFC.sqrt σ * (CFC.sqrt ρ * CFC.sqrt ρ) * CFC.sqrt σ * P := by
            rw [hP2, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
      _ = P * (CFC.sqrt σ * CFC.sqrt ρ) * (CFC.sqrt ρ * CFC.sqrt σ * P) := by
            simp only [Matrix.mul_assoc]
  have htn_eq : rootFidelity (P * ρ * P) (P * σ * P) = (CFC.sqrt ρ * CFC.sqrt σ * P).traceNorm := by
    unfold rootFidelity Matrix.traceNorm
    rw [hsq_eq]
  rw [htn_eq]
  -- Write P = (1/2) • 1 + (1/2) • (2 • P - 1) where U = 2 • P - 1 is unitary
  let U : Matrix (Fin d) (Fin d) ℂ := (2 : ℂ) • P - 1
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have hUh : Uᴴ = U := by
      simp only [U, conjTranspose_sub, conjTranspose_smul, hPh, conjTranspose_one,
        Complex.star_def, Complex.conj_ofNat]
    change U * Uᴴ = 1
    rw [hUh]
    simp only [U, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hP2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hsplit : CFC.sqrt ρ * CFC.sqrt σ * P =
      ((1 / 2 : ℂ)) • (CFC.sqrt ρ * CFC.sqrt σ) +
      ((1 / 2 : ℂ)) • (CFC.sqrt ρ * CFC.sqrt σ * U) := by
    have hP_eq : P = ((1 / 2 : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) + ((1 / 2 : ℂ)) • U := by
      ext i j; simp only [U, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    conv_lhs => rw [hP_eq]
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
  have hnorm_half : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
    have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hU_inv := traceNorm_mul_unitary_right (CFC.sqrt ρ * CFC.sqrt σ) ⟨U, hU_mem⟩
  calc (CFC.sqrt ρ * CFC.sqrt σ * P).traceNorm
      = (((1 / 2 : ℂ)) • (CFC.sqrt ρ * CFC.sqrt σ) +
          ((1 / 2 : ℂ)) • (CFC.sqrt ρ * CFC.sqrt σ * U)).traceNorm := by rw [hsplit]
    _ ≤ (((1 / 2 : ℂ)) • (CFC.sqrt ρ * CFC.sqrt σ)).traceNorm +
          (((1 / 2 : ℂ)) • (CFC.sqrt ρ * CFC.sqrt σ * U)).traceNorm :=
        Matrix.traceNorm_add_le _ _
    _ = (1 / 2 : ℝ) * (CFC.sqrt ρ * CFC.sqrt σ).traceNorm +
          (1 / 2 : ℝ) * (CFC.sqrt ρ * CFC.sqrt σ * U).traceNorm := by
        rw [Matrix.traceNorm_smul, Matrix.traceNorm_smul, hnorm_half]
    _ = rootFidelity ρ σ := by
        change (1 / 2 : ℝ) * rootFidelity ρ σ +
          (1 / 2 : ℝ) * (CFC.sqrt ρ * CFC.sqrt σ * U).traceNorm = _
        rw [hU_inv]; unfold rootFidelity; ring

/-- **Elementary Bures `χ²` inequality** via the Fuchs–Caves operator
`G = B^{-1/2} √(B^{1/2} A B^{1/2}) B^{-1/2}`:
for any PSD `A` and strictly positive diagonal `B = diag(q)`,
`Tr(A) + Tr(B) - 2 F(A, B) ≤ ∑_{i,j} (2 / (q_i + q_j)) |A_{i,j} - B_{i,j}|²`. -/
theorem bures_chiSq_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℂ} (hA : A.PosSemidef) {q : κ → ℝ} (hq : ∀ i, 0 < q i) :
    let B : Matrix κ κ ℂ := Matrix.diagonal fun i => (q i : ℂ)
    A.trace.re + B.trace.re - 2 * rootFidelity A B ≤
      ∑ i : κ, ∑ j : κ, 2 * ‖A i j - B i j‖ ^ 2 / (q i + q j) := by
  intro B
  let Bhalf : Matrix κ κ ℂ := Matrix.diagonal fun i => (Real.sqrt (q i) : ℂ)
  let Binv : Matrix κ κ ℂ := Matrix.diagonal fun i => ((Real.sqrt (q i))⁻¹ : ℂ)
  have hBh_h : Bhalfᴴ = Bhalf := by
    ext i j; simp only [Bhalf, conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  have hBi_h : Binvᴴ = Binv := by
    ext i j; simp only [Binv, conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  have hBh_sq : Bhalf * Bhalf = B := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i
    exact_mod_cast Real.mul_self_sqrt (hq i).le
  have hBh_Bi : Bhalf * Binv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]
      have hne : (Real.sqrt (q i) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (hq i)).ne'
      exact mul_inv_cancel₀ hne
    · simp [h]
  have hBi_Bh : Binv * Bhalf = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]
      have hne : (Real.sqrt (q i) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (hq i)).ne'
      exact inv_mul_cancel₀ hne
    · simp [h]
  have hsB : CFC.sqrt B = Bhalf := by
    refine (CFC.sqrt_eq_iff B Bhalf
      (Matrix.nonneg_iff_posSemidef.mpr (by
        rw [Matrix.posSemidef_diagonal_iff]; intro i; exact_mod_cast (hq i).le))
      (Matrix.nonneg_iff_posSemidef.mpr (by
        rw [Matrix.posSemidef_diagonal_iff]; intro i
        exact_mod_cast Real.sqrt_nonneg (q i)))).mpr hBh_sq
  let M : Matrix κ κ ℂ := Bhalf * A * Bhalf
  have hM_psd : M.PosSemidef := by
    simpa only [M, hBh_h] using hA.mul_mul_conjTranspose_same Bhalf
  let R : Matrix κ κ ℂ := CFC.sqrt M
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hR_sq : R * R = M := CFC.sqrt_mul_sqrt_self M hM_psd.nonneg
  have hfid_eq : rootFidelity A B = R.trace.re := by
    unfold rootFidelity Matrix.traceNorm
    rw [hsB]
    have hprod : (CFC.sqrt A * Bhalf)ᴴ * (CFC.sqrt A * Bhalf) = M := by
      have hsAh : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
      rw [conjTranspose_mul, hBh_h, hsAh, Matrix.mul_assoc,
        ← Matrix.mul_assoc (CFC.sqrt A) (CFC.sqrt A), CFC.sqrt_mul_sqrt_self A hA.nonneg,
        ← Matrix.mul_assoc]
    rw [hprod]
  let G : Matrix κ κ ℂ := Binv * R * Binv
  have hG_psd : G.PosSemidef := by
    simpa only [G, hBi_h] using hR_psd.mul_mul_conjTranspose_same Binv
  have hB_psd : B.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]; intro i; exact_mod_cast (hq i).le
  have hGBG : G * B * G = A := by
    calc G * B * G
        = Binv * R * (Binv * Bhalf) * (Bhalf * Binv) * R * Binv := by
          simp only [G, ← hBh_sq, Matrix.mul_assoc]
      _ = Binv * (R * R) * Binv := by
          rw [hBi_Bh, hBh_Bi, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Binv * Bhalf) * A * (Bhalf * Binv) := by rw [hR_sq]; simp only [M, Matrix.mul_assoc]
      _ = A := by rw [hBi_Bh, hBh_Bi, Matrix.one_mul, Matrix.mul_one]
  have htr_GB : (G * B).trace = R.trace := by
    calc (G * B).trace
        = (Binv * R * (Binv * Bhalf) * Bhalf).trace := by
          simp only [G, ← hBh_sq, Matrix.mul_assoc]
      _ = (Binv * (R * Bhalf)).trace := by rw [hBi_Bh, Matrix.mul_one, Matrix.mul_assoc]
      _ = (R * Bhalf * Binv).trace := Matrix.trace_mul_comm _ _
      _ = (R * (Bhalf * Binv)).trace := by simp only [Matrix.mul_assoc]
      _ = R.trace := by rw [hBh_Bi, Matrix.mul_one]
  let Y : Matrix κ κ ℂ := G - 1
  have hYh : Yᴴ = Y := by
    simp only [Y, conjTranspose_sub, hG_psd.isHermitian.eq, conjTranspose_one]
  -- Exact identity: Tr(Y B Y) = Tr(A) + Tr(B) - 2 F(A, B)
  have hYBY_tr : (Y * B * Y).trace.re = A.trace.re + B.trace.re - 2 * rootFidelity A B := by
    have h1 : Y * B * Y = G * B * G - G * B - B * G + B := by
      simp only [Y, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [h1, hGBG, trace_add, trace_sub, trace_sub, Matrix.trace_mul_comm B G, htr_GB, hfid_eq]
    simp only [Complex.add_re, Complex.sub_re]
    ring
  have hYBY_nn : 0 ≤ (Y * B * Y).trace.re := by
    have hpsd : (Y * B * Y).PosSemidef := by
      simpa only [hYh] using hB_psd.mul_mul_conjTranspose_same Y
    exact (Complex.nonneg_iff.mp (by
      simpa [Matrix.mul_one] using hpsd.trace_mul_nonneg Matrix.PosSemidef.one)).1
  -- Operator inequality: Tr(Y (A - B)) - Tr(Y B Y) = Tr(Y G Y B) ≥ 0
  have hYAB_ge : (Y * B * Y).trace.re ≤ (Y * (A - B)).trace.re := by
    have hdiff : (Y * (A - B)).trace - (Y * B * Y).trace = (Y * G * Y * B).trace := by
      have hL : (Y * (A - B)).trace = (G * G * G * B).trace - (G * G * B).trace -
          (G * B).trace + B.trace := by
        rw [← hGBG]
        have hexp : Y * (G * B * G - B) = G * (G * B * G) - G * B - G * B * G + B := by
          simp only [Y, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul]; abel
        rw [hexp, trace_add, trace_sub, trace_sub]
        have hc1 : (G * (G * B * G)).trace = (G * G * G * B).trace := by
          calc (G * (G * B * G)).trace
              = ((G * G * B) * G).trace := by simp only [Matrix.mul_assoc]
            _ = (G * (G * G * B)).trace := Matrix.trace_mul_comm _ _
            _ = (G * G * G * B).trace := by simp only [Matrix.mul_assoc]
        have hc2 : (G * B * G).trace = (G * G * B).trace := by
          rw [Matrix.trace_mul_comm (G * B) G]; simp only [Matrix.mul_assoc]
        rw [hc1, hc2]; ring
      have hR : (Y * B * Y).trace = (G * G * B).trace - 2 * (G * B).trace + B.trace := by
        have hexp : Y * B * Y = G * B * G - G * B - B * G + B := by
          simp only [Y, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
        rw [hexp, trace_add, trace_sub, trace_sub, Matrix.trace_mul_comm B G,
          Matrix.trace_mul_comm (G * B) G]
        simp only [Matrix.mul_assoc]; ring
      have hYGY : Y * G * Y * B = G * G * G * B - (2 : ℂ) • (G * G * B) + G * B := by
        simp only [Y, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hL, hR, hYGY, trace_add, trace_sub, trace_smul, smul_eq_mul]
      ring
    have hYGY_psd : (Y * G * Y).PosSemidef := by
      simpa only [hYh] using hG_psd.mul_mul_conjTranspose_same Y
    have hnn : 0 ≤ (Y * G * Y * B).trace.re :=
      (Complex.nonneg_iff.mp (hYGY_psd.trace_mul_nonneg hB_psd)).1
    have hre := congrArg Complex.re hdiff
    simp only [Complex.sub_re] at hre
    linarith
  -- Entrywise Cauchy–Schwarz: (Re Tr(Y (A - B)))² ≤ Re Tr(Y B Y) * Q_Bures(A, B)
  have hYBY_sum : (Y * B * Y).trace.re =
      ∑ i : κ, ∑ j : κ, ((q i + q j) / 2) * ‖Y i j‖ ^ 2 := by
    have h1 : (Y * B * Y).trace.re = ∑ i : κ, ∑ j : κ, q j * ‖Y i j‖ ^ 2 := by
      have hcyc : (Y * B * Y).trace = (Yᴴ * Y * B).trace := by
        rw [hYh, Matrix.trace_mul_comm (Y * B) Y]; simp only [Matrix.mul_assoc]
      have hdiag_entry : ∀ j : κ, (Yᴴ * Y * B) j j =
          ∑ i : κ, (star (Y i j) * Y i j) * (q j : ℂ) := fun j => by
        rw [show Yᴴ * Y * B = Yᴴ * Y * Matrix.diagonal (fun i => (q i : ℂ)) from rfl,
          Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by simp only [conjTranspose_apply]
      rw [hcyc]
      simp only [Matrix.trace, Matrix.diag_apply, hdiag_entry, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re, mul_comm]
    have h2 : (Y * B * Y).trace.re = ∑ i : κ, ∑ j : κ, q i * ‖Y i j‖ ^ 2 := by
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hsym : ‖Y j i‖ = ‖Y i j‖ := by
        have heq := congrFun (congrFun hYh i) j
        simp only [conjTranspose_apply] at heq
        rw [← heq, norm_star]
      rw [hsym]
    have havg : (Y * B * Y).trace.re =
        ((∑ i : κ, ∑ j : κ, q i * ‖Y i j‖ ^ 2) + (∑ i : κ, ∑ j : κ, q j * ‖Y i j‖ ^ 2)) / 2 := by
      linarith
    rw [havg, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hCS : (Y * (A - B)).trace.re ^ 2 ≤
      (Y * B * Y).trace.re * ∑ i : κ, ∑ j : κ, 2 * ‖A i j - B i j‖ ^ 2 / (q i + q j) := by
    have hre_le : (Y * (A - B)).trace.re ≤
        ∑ p : κ × κ, (Real.sqrt ((q p.1 + q p.2) / 2) * ‖Y p.1 p.2‖) *
          (Real.sqrt (2 / (q p.1 + q p.2)) * ‖A p.1 p.2 - B p.1 p.2‖) := by
      rw [Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
        Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hqij : 0 < q i + q j := add_pos (hq i) (hq j)
      have hmul_sqrt : Real.sqrt ((q i + q j) / 2) * Real.sqrt (2 / (q i + q j)) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]
        have h1 : (q i + q j) / 2 * (2 / (q i + q j)) = 1 := by field_simp [hqij.ne']
        rw [h1, Real.sqrt_one]
      have hsym : ‖Y j i‖ = ‖Y i j‖ := by
        have heq := congrFun (congrFun hYh i) j
        simp only [conjTranspose_apply] at heq
        rw [← heq, norm_star]
      calc (Y j i * (A i j - B i j)).re
          ≤ ‖Y j i * (A i j - B i j)‖ := Complex.re_le_norm _
        _ = ‖Y i j‖ * ‖A i j - B i j‖ := by rw [norm_mul, hsym]
        _ = (Real.sqrt ((q i + q j) / 2) * ‖Y i j‖) *
              (Real.sqrt (2 / (q i + q j)) * ‖A i j - B i j‖) := by
            calc ‖Y i j‖ * ‖A i j - B i j‖
                = 1 * (‖Y i j‖ * ‖A i j - B i j‖) := (one_mul _).symm
              _ = (Real.sqrt ((q i + q j) / 2) * Real.sqrt (2 / (q i + q j))) *
                    (‖Y i j‖ * ‖A i j - B i j‖) := by rw [hmul_sqrt]
              _ = _ := by ring
    have hsq1 := pow_le_pow_left₀ (hYBY_nn.trans hYAB_ge) hre_le 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (κ × κ))
      (fun p => Real.sqrt ((q p.1 + q p.2) / 2) * ‖Y p.1 p.2‖)
      (fun p => Real.sqrt (2 / (q p.1 + q p.2)) * ‖A p.1 p.2 - B p.1 p.2‖)
    have hf1 : ∑ p : κ × κ, (Real.sqrt ((q p.1 + q p.2) / 2) * ‖Y p.1 p.2‖) ^ 2 =
        (Y * B * Y).trace.re := by
      rw [hYBY_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (by linarith [hq i, hq j])]
    have hf2 : ∑ p : κ × κ, (Real.sqrt (2 / (q p.1 + q p.2)) * ‖A p.1 p.2 - B p.1 p.2‖) ^ 2 =
        ∑ i : κ, ∑ j : κ, 2 * ‖A i j - B i j‖ ^ 2 / (q i + q j) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (div_nonneg (by norm_num) (add_pos (hq i) (hq j)).le)]; ring
    rw [hf1, hf2] at hcs
    exact hsq1.trans hcs
  rw [← hYBY_tr]
  have hQ_nn : 0 ≤ ∑ i : κ, ∑ j : κ, 2 * ‖A i j - B i j‖ ^ 2 / (q i + q j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (add_pos (hq i) (hq j)).le
  rcases eq_or_lt_of_le hYBY_nn with hzero | hpos
  · linarith
  · have h1 : (Y * B * Y).trace.re ^ 2 ≤
        (Y * B * Y).trace.re * ∑ i : κ, ∑ j : κ, 2 * ‖A i j - B i j‖ ^ 2 / (q i + q j) :=
      (pow_le_pow_left₀ hYBY_nn hYAB_ge 2).trans hCS
    nlinarith

end BuresChiSq

/-! ### Step 1: Tail-leakage test on `O(1 / (η δ))` copies -/

section TailTest

/-- Diagonal tail-frequency observable `(1 / n) ∑_a 1_{x_a ∉ S}` on `Fin n → Fin d`. -/
private noncomputable def tailFreqObs (d n : ℕ) (S : Finset (Fin d)) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  Matrix.diagonal fun x : Fin n → Fin d =>
    ((((Finset.univ.filter fun a : Fin n => x a ∉ S).card : ℝ) / (n : ℝ) : ℝ) : ℂ)

private theorem isHermitian_tailFreqObs (d n : ℕ) (S : Finset (Fin d)) :
    (tailFreqObs d n S).IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, tailFreqObs, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem tailFreqObs_mean_var {d n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin d))
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    let p : ℝ := ∑ i ∈ Sᶜ, (ρ i i).re
    (tailFreqObs d n S * tensorPowerState n ρ).trace.re = p ∧
    (tailFreqObs d n S * tailFreqObs d n S * tensorPowerState n ρ).trace.re - p ^ 2 ≤
      p / (n : ℝ) := by
  intro p
  have hdiag_im : ∀ i : Fin d, (ρ i i).im = 0 := fun i =>
    (Complex.nonneg_iff.mp (hρ.posSemidef.diag_nonneg (i := i))).2.symm
  have hdiag_nn : ∀ i : Fin d, 0 ≤ (ρ i i).re := fun i =>
    (Complex.nonneg_iff.mp (hρ.posSemidef.diag_nonneg (i := i))).1
  have hdiag_eq : ∀ i : Fin d, ρ i i = ((ρ i i).re : ℂ) := fun i =>
    Complex.ext (by simp) (by simp [hdiag_im i])
  have hprod_re : ∀ x : Fin n → Fin d,
      (tensorPowerState n ρ x x).re = ∏ a : Fin n, (ρ (x a) (x a)).re := fun x => by
    rw [tensorPowerState_apply]
    have h1 : ∏ a : Fin n, ρ (x a) (x a) = ((∏ a : Fin n, (ρ (x a) (x a)).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun a _ => hdiag_eq (x a)
    rw [h1, Complex.ofReal_re]
  have hsum_diag : ∑ i : Fin d, (ρ i i).re = 1 := by
    have h := congrArg Complex.re hρ.trace_eq_one
    simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using h
  have hp_nn : 0 ≤ p := Finset.sum_nonneg fun i _ => hdiag_nn i
  have hsingle : ∀ a : Fin n,
      ∑ x : Fin n → Fin d, (if x a ∉ S then (1 : ℝ) else 0) * ∏ k : Fin n, (ρ (x k) (x k)).re =
      p := fun a => by
    have hpt : ∀ x : Fin n → Fin d,
        (if x a ∉ S then (1 : ℝ) else 0) * ∏ k : Fin n, (ρ (x k) (x k)).re =
        ∏ k : Fin n, if k = a then (if x k ∉ S then (ρ (x k) (x k)).re else 0)
          else (ρ (x k) (x k)).re := fun x => by
      conv_lhs =>
        rw [← Finset.mul_prod_erase Finset.univ (fun k => (ρ (x k) (x k)).re) (Finset.mem_univ a)]
      conv_rhs =>
        rw [← Finset.mul_prod_erase Finset.univ
          (fun k => if k = a then (if x k ∉ S then (ρ (x k) (x k)).re else 0)
            else (ρ (x k) (x k)).re) (Finset.mem_univ a)]
      have hrest : ∏ k ∈ Finset.univ.erase a,
            (if k = a then (if x k ∉ S then (ρ (x k) (x k)).re else 0) else (ρ (x k) (x k)).re) =
          ∏ k ∈ Finset.univ.erase a, (ρ (x k) (x k)).re :=
        Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
      rw [hrest]; simp only [↓reduceIte]; split_ifs <;> ring
    simp_rw [hpt]
    rw [← Fintype.prod_sum (fun (k : Fin n) (i : Fin d) =>
      if k = a then (if i ∉ S then (ρ i i).re else 0) else (ρ i i).re)]
    rw [Finset.prod_eq_single a]
    · simp only [↓reduceIte, p, ← Finset.sum_filter]
      congr 1; ext i; simp
    · intro k _ hk; simp only [hk, ↓reduceIte]; exact hsum_diag
    · simp
  have hpair : ∀ a b : Fin n, a ≠ b →
      ∑ x : Fin n → Fin d,
        ((if x a ∉ S then (1 : ℝ) else 0) * (if x b ∉ S then (1 : ℝ) else 0)) *
          ∏ k : Fin n, (ρ (x k) (x k)).re = p ^ 2 := fun a b hab => by
    have hpt : ∀ x : Fin n → Fin d,
        ((if x a ∉ S then (1 : ℝ) else 0) * (if x b ∉ S then (1 : ℝ) else 0)) *
          ∏ k : Fin n, (ρ (x k) (x k)).re =
        ∏ k : Fin n, if k = a ∨ k = b then (if x k ∉ S then (ρ (x k) (x k)).re else 0)
          else (ρ (x k) (x k)).re := fun x => by
      conv_lhs =>
        rw [← Finset.mul_prod_erase Finset.univ (fun k => (ρ (x k) (x k)).re) (Finset.mem_univ a),
          ← Finset.mul_prod_erase (Finset.univ.erase a) (fun k => (ρ (x k) (x k)).re)
            (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
      conv_rhs =>
        rw [← Finset.mul_prod_erase Finset.univ
          (fun k => if k = a ∨ k = b then (if x k ∉ S then (ρ (x k) (x k)).re else 0)
            else (ρ (x k) (x k)).re) (Finset.mem_univ a),
          ← Finset.mul_prod_erase (Finset.univ.erase a)
            (fun k => if k = a ∨ k = b then (if x k ∉ S then (ρ (x k) (x k)).re else 0)
              else (ρ (x k) (x k)).re)
            (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
      have hrest : ∏ k ∈ (Finset.univ.erase a).erase b,
            (if k = a ∨ k = b then (if x k ∉ S then (ρ (x k) (x k)).re else 0)
              else (ρ (x k) (x k)).re) =
          ∏ k ∈ (Finset.univ.erase a).erase b, (ρ (x k) (x k)).re :=
        Finset.prod_congr rfl fun k hk => by
          have hkb := (Finset.mem_erase.mp hk).1
          have hka := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hka, hkb]
      rw [hrest]; simp only [true_or, or_true, ↓reduceIte]; split_ifs <;> ring
    simp_rw [hpt]
    rw [← Fintype.prod_sum (fun (k : Fin n) (i : Fin d) =>
      if k = a ∨ k = b then (if i ∉ S then (ρ i i).re else 0) else (ρ i i).re)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase (Finset.univ.erase a) _
        (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    have hrest : ∏ k ∈ (Finset.univ.erase a).erase b,
          ∑ i : Fin d, (if k = a ∨ k = b then (if i ∉ S then (ρ i i).re else 0)
            else (ρ i i).re) = 1 :=
      Finset.prod_eq_one fun k hk => by
        have hkb := (Finset.mem_erase.mp hk).1
        have hka := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp only [hka, hkb, or_self, ↓reduceIte]; exact hsum_diag
    have hsum_p : ∑ i : Fin d, (if i ∉ S then (ρ i i).re else 0) = p := by
      simp only [p, ← Finset.sum_filter]; congr 1; ext i; simp
    rw [hrest, mul_one]; simp only [true_or, or_true, ↓reduceIte, hsum_p, sq]
  have hcard_eq : ∀ x : Fin n → Fin d,
      ((Finset.univ.filter fun a : Fin n => x a ∉ S).card : ℝ) =
        ∑ a : Fin n, if x a ∉ S then (1 : ℝ) else 0 := fun x => by
    rw [Finset.card_filter]; simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · simp only [Matrix.trace, Matrix.diag_apply, tailFreqObs, Matrix.diagonal_mul, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hprod_re, hcard_eq]
    have hterm : ∀ x : Fin n → Fin d,
        (∑ a : Fin n, if x a ∉ S then (1 : ℝ) else 0) / (n : ℝ) *
          ∏ k : Fin n, (ρ (x k) (x k)).re =
        (n : ℝ)⁻¹ * ∑ a : Fin n,
          (if x a ∉ S then (1 : ℝ) else 0) * ∏ k : Fin n, (ρ (x k) (x k)).re := fun x => by
      rw [div_eq_inv_mul, mul_assoc, Finset.sum_mul]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hn_pos.ne' p
  · have hsq_tr : (tailFreqObs d n S * tailFreqObs d n S * tensorPowerState n ρ).trace.re =
        ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * p + ((n : ℝ) * ((n : ℝ) - 1)) * p ^ 2) := by
      have hsq_diag : tailFreqObs d n S * tailFreqObs d n S =
          Matrix.diagonal fun x : Fin n → Fin d =>
            ((((Finset.univ.filter fun a : Fin n => x a ∉ S).card : ℝ) / (n : ℝ)) ^ 2 : ℂ) := by
        rw [tailFreqObs, Matrix.diagonal_mul_diagonal]
        congr 1; funext x; push_cast; ring
      rw [hsq_diag]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum]
      have hre_term : ∀ x : Fin n → Fin d,
          (((((Finset.univ.filter fun a : Fin n => x a ∉ S).card : ℝ) / (n : ℝ)) ^ 2 : ℂ) *
            tensorPowerState n ρ x x).re =
          ((n : ℝ) ^ 2)⁻¹ * ((∑ a : Fin n, if x a ∉ S then (1 : ℝ) else 0) *
            (∑ b : Fin n, if x b ∉ S then (1 : ℝ) else 0)) *
            ∏ k : Fin n, (ρ (x k) (x k)).re := fun x => by
        have h1 : (((((Finset.univ.filter fun a : Fin n => x a ∉ S).card : ℝ) / (n : ℝ)) : ℂ) ^ 2) =
            ((((((Finset.univ.filter fun a : Fin n => x a ∉ S).card : ℝ) / (n : ℝ)) ^ 2 : ℝ)) : ℂ)
              :=
          by push_cast; rfl
        rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          hprod_re, hcard_eq, div_pow, sq (∑ a : Fin n, if x a ∉ S then (1 : ℝ) else 0)]
        ring
      simp_rw [hre_term, mul_assoc ((n : ℝ) ^ 2)⁻¹, ← Finset.mul_sum]
      congr 1
      have hsum_ab : ∑ x : Fin n → Fin d,
            ((∑ a : Fin n, if x a ∉ S then (1 : ℝ) else 0) *
              (∑ b : Fin n, if x b ∉ S then (1 : ℝ) else 0)) *
              ∏ k : Fin n, (ρ (x k) (x k)).re =
          ∑ a : Fin n, ∑ b : Fin n, ∑ x : Fin n → Fin d,
            ((if x a ∉ S then (1 : ℝ) else 0) * (if x b ∉ S then (1 : ℝ) else 0)) *
              ∏ k : Fin n, (ρ (x k) (x k)).re := by
        have hpt : ∀ x : Fin n → Fin d,
            ((∑ a : Fin n, if x a ∉ S then (1 : ℝ) else 0) *
              (∑ b : Fin n, if x b ∉ S then (1 : ℝ) else 0)) *
              ∏ k : Fin n, (ρ (x k) (x k)).re =
            ∑ a : Fin n, ∑ b : Fin n,
              ((if x a ∉ S then (1 : ℝ) else 0) * (if x b ∉ S then (1 : ℝ) else 0)) *
                ∏ k : Fin n, (ρ (x k) (x k)).re := fun x => by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        simp_rw [hpt]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      rw [hsum_ab]
      have hinner : ∀ a : Fin n,
          ∑ b : Fin n, ∑ x : Fin n → Fin d,
            ((if x a ∉ S then (1 : ℝ) else 0) * (if x b ∉ S then (1 : ℝ) else 0)) *
              ∏ k : Fin n, (ρ (x k) (x k)).re =
          p + ((n : ℝ) - 1) * p ^ 2 := fun a => by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
        have hdiag_t : ∑ x : Fin n → Fin d,
              ((if x a ∉ S then (1 : ℝ) else 0) * (if x a ∉ S then (1 : ℝ) else 0)) *
                ∏ k : Fin n, (ρ (x k) (x k)).re = p := by
          rw [← hsingle a]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
        have hoff_t : ∑ b ∈ Finset.univ.erase a, ∑ x : Fin n → Fin d,
              ((if x a ∉ S then (1 : ℝ) else 0) * (if x b ∉ S then (1 : ℝ) else 0)) *
                ∏ k : Fin n, (ρ (x k) (x k)).re = ((n : ℝ) - 1) * p ^ 2 := by
          rw [Finset.sum_congr rfl fun b hb => hpair a b (Finset.mem_erase.mp hb).1.symm,
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
        rw [hdiag_t, hoff_t]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsq_tr]
    have hrew : ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * p + (n : ℝ) * ((n : ℝ) - 1) * p ^ 2) - p ^ 2 =
        p / (n : ℝ) - p ^ 2 / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    rw [hrew]
    have : 0 ≤ p ^ 2 / (n : ℝ) := by positivity
    linarith

/-- Step 1 tail-leakage certification protocol on `n₁` copies. -/
theorem exists_tail_leakage_protocol {d n₁ : ℕ} (hn₁ : 1 ≤ n₁)
    {δ η : ℝ} (hδ : 0 < δ) (_hη : 0 < η) (hbound : 32 ≤ η * (n₁ : ℝ) * δ)
    (S : Finset (Fin d)) :
    ∃ M₁ : CertificationProtocol (Fin d) n₁,
      (∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ →
        ∑ i ∈ Sᶜ, (ρ i i).re ≤ δ / 20 → 1 - η / 2 ≤ acceptProb M₁ ρ) ∧
      (∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ →
        δ / 4 ≤ ∑ i ∈ Sᶜ, (ρ i i).re → acceptProb M₁ ρ ≤ η / 2) := by
  let M₁ : CertificationProtocol (Fin d) n₁ :=
    spectralThresholdPOVM (isHermitian_tailFreqObs d n₁ S) (δ / 8)
  refine ⟨M₁, ?_, ?_⟩
  · intro ρ hρ hsmall
    obtain ⟨hmean, hvar⟩ := tailFreqObs_mean_var hn₁ S hρ
    set p := ∑ i ∈ Sᶜ, (ρ i i).re
    have hlt : (tailFreqObs d n₁ S * tensorPowerState n₁ ρ).trace.re < δ / 8 := by
      rw [hmean]; linarith
    have hcheb := quantum_chebyshev_accept_ge (isHermitian_tailFreqObs d n₁ S)
      (isDensityMatrix_tensorPowerState n₁ hρ) hlt
    rw [hmean] at hcheb
    have hgap : 3 * δ / 40 ≤ δ / 8 - p := by linarith
    have hden : (3 * δ / 40) ^ 2 ≤ (δ / 8 - p) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgap 2
    have hnum_le : p / (n₁ : ℝ) ≤ (δ / 20) / (n₁ : ℝ) :=
      div_le_div_of_nonneg_right hsmall (Nat.cast_nonneg n₁)
    have hdiv_le : ((tailFreqObs d n₁ S * tailFreqObs d n₁ S * tensorPowerState n₁ ρ).trace.re -
          p ^ 2) / (δ / 8 - p) ^ 2 ≤ η / 2 := by
      calc ((tailFreqObs d n₁ S * tailFreqObs d n₁ S * tensorPowerState n₁ ρ).trace.re - p ^ 2) /
              (δ / 8 - p) ^ 2
          ≤ ((δ / 20) / (n₁ : ℝ)) / (3 * δ / 40) ^ 2 :=
            div_le_div₀ (by positivity) (hvar.trans hnum_le) (by positivity) hden
        _ = 80 / (9 * (n₁ : ℝ) * δ) := by
            have hn₁' : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hn₁', hδ.ne']; ring
        _ ≤ η / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
    change 1 - η / 2 ≤ M₁.densityProb (tensorPowerState n₁ ρ) true
    linarith
  · intro ρ hρ hlarge
    obtain ⟨hmean, hvar⟩ := tailFreqObs_mean_var hn₁ S hρ
    set p := ∑ i ∈ Sᶜ, (ρ i i).re
    have hlt : δ / 8 < (tailFreqObs d n₁ S * tensorPowerState n₁ ρ).trace.re := by
      rw [hmean]; linarith
    have hcheb := quantum_chebyshev_accept_le (isHermitian_tailFreqObs d n₁ S)
      (isDensityMatrix_tensorPowerState n₁ hρ) hlt
    rw [hmean] at hcheb
    have hp_pos : (0 : ℝ) < p := by linarith
    have hgap : p / 2 ≤ p - δ / 8 := by linarith
    have hden : (p / 2) ^ 2 ≤ (p - δ / 8) ^ 2 := pow_le_pow_left₀ (by positivity) hgap 2
    have hdiv_le : ((tailFreqObs d n₁ S * tailFreqObs d n₁ S * tensorPowerState n₁ ρ).trace.re -
          p ^ 2) / (p - δ / 8) ^ 2 ≤ η / 2 := by
      calc ((tailFreqObs d n₁ S * tailFreqObs d n₁ S * tensorPowerState n₁ ρ).trace.re - p ^ 2) /
              (p - δ / 8) ^ 2
          ≤ (p / (n₁ : ℝ)) / (p / 2) ^ 2 :=
            div_le_div₀ (by positivity) hvar (by positivity) hden
        _ = 4 / ((n₁ : ℝ) * p) := by
            have hn₁' : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hn₁', hp_pos.ne']; ring
        _ ≤ 4 / ((n₁ : ℝ) * (δ / 4)) := by
            refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            exact mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg n₁)
        _ = 16 / ((n₁ : ℝ) * δ) := by field_simp [hδ.ne']; ring
        _ ≤ η / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
    change M₁.densityProb (tensorPowerState n₁ ρ) true ≤ η / 2
    exact hcheb.trans hdiv_le

end TailTest


end

end Papers.arxiv_2209_02240
