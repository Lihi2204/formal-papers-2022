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
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Quantum Chebyshev Spectral Projection and 2-Copy U-Statistic Variance

This module supplies two general operational tools shared by `StateCloseness.lean` and
`StateCertification.lean` to prove Lemma 2.4 (`BOW17`):

* `Papers.arxiv_2209_02240.spectralThresholdPOVM`: the two-outcome spectral-projection POVM
  `{P_{≤ τ}, P_{> τ}}` of a Hermitian observable `H`, together with quantum Chebyshev tail bounds
  (`quantum_chebyshev_accept_ge` and `quantum_chebyshev_accept_le`).
* `Papers.arxiv_2209_02240.uStat`: the symmetric 2-copy U-statistic observable
  `Û = (1 / (n (n - 1))) ∑_{a ≠ b} H_{a,b}` on `(ℂ^γ)^{⊗ n}`, together with its exact expectation
  `Tr(Û ω^{⊗ n}) = Tr(H (ω ⊗ ω))` (`uStat_mean_eq`) and exact Hoeffding–quantum variance identity
  (`uStat_variance_eq`).
-/

namespace Papers.arxiv_2209_02240

open Matrix ComplexOrder Cslib.Quantum
open scoped MatrixOrder BigOperators Kronecker ComplexConjugate

public section

/-! ### Quantum Chebyshev inequality via spectral projection -/

section QuantumChebyshev

/-- Two-outcome spectral-projection POVM `{P_{≤ τ}, P_{> τ}}` of a Hermitian matrix `H` at
threshold `τ : ℝ`, returning `true` ("accept") for eigenvalues `≤ τ` and `false` for `> τ`. -/
noncomputable def spectralThresholdPOVM {κ : Type*} [Fintype κ] [DecidableEq κ]
    {H : Matrix κ κ ℂ} (hH : H.IsHermitian) (τ : ℝ) : POVM Bool κ :=
  let U : Matrix κ κ ℂ := (hH.eigenvectorUnitary : Matrix κ κ ℂ)
  let ev : κ → ℝ := hH.eigenvalues
  { effect := fun b =>
      U * Matrix.diagonal (fun i : κ => if (ev i ≤ τ) = b then (1 : ℂ) else 0) * Uᴴ
    posSemidef := fun b => by
      have hD : (Matrix.diagonal fun i : κ =>
          if (ev i ≤ τ) = b then (1 : ℂ) else 0).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro i; split_ifs <;> simp
      exact hD.mul_mul_conjTranspose_same U
    sum_effect := by
      have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
      rw [Fintype.sum_bool, ← Matrix.add_mul, ← Matrix.mul_add]
      have hD : (Matrix.diagonal fun i : κ => if (ev i ≤ τ) = true then (1 : ℂ) else 0) +
          (Matrix.diagonal fun i : κ => if (ev i ≤ τ) = false then (1 : ℂ) else 0) = 1 := by
        ext i j
        simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; by_cases h : ev i ≤ τ <;> simp [h]
        · simp [hij]
      rw [hD, Matrix.mul_one, hUUh] }

/-- Spectral moment expansion for a Hermitian matrix `H` and density matrix `ω`:
gives nonnegative weights `p i` with `∑ p i = 1` computing `acceptProb`, `mean`, and
`secondMoment`. -/
private theorem spectral_moment_expansion {κ : Type*} [Fintype κ] [DecidableEq κ]
    {H ω : Matrix κ κ ℂ} (hH : H.IsHermitian) (hω : IsDensityMatrix ω) (τ : ℝ) :
    ∃ p : κ → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (spectralThresholdPOVM hH τ).densityProb ω true =
        ∑ i, (if hH.eigenvalues i ≤ τ then p i else 0) ∧
      (H * ω).trace.re = ∑ i, hH.eigenvalues i * p i ∧
      (H * H * ω).trace.re = ∑ i, hH.eigenvalues i ^ 2 * p i := by
  let U : Matrix κ κ ℂ := (hH.eigenvectorUnitary : Matrix κ κ ℂ)
  have hUu : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hUu' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  let ω' : Matrix κ κ ℂ := Uᴴ * ω * U
  have hω'_d : IsDensityMatrix ω' := by
    refine ⟨?_, ?_⟩
    · have h1 : ω' = Uᴴ * ω * (Uᴴ)ᴴ := by rw [conjTranspose_conjTranspose]
      rw [h1]; exact hω.posSemidef.mul_mul_conjTranspose_same Uᴴ
    · rw [Matrix.trace_mul_cycle, hUu, Matrix.one_mul, hω.trace_eq_one]
  let p : κ → ℝ := fun i => (ω' i i).re
  have hp_nn : ∀ i, 0 ≤ p i := fun i => by
    have hdiag := hω'_d.posSemidef.diag_nonneg (i := i)
    exact (Complex.nonneg_iff.mp hdiag).1
  have hp_sum : ∑ i, p i = 1 := by
    have htr := congrArg Complex.re hω'_d.trace_eq_one
    simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum, p] using htr
  have hspec : H = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using hH.spectral_theorem
  have hspec_sq : H * H = U * Matrix.diagonal (fun i => ((hH.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hspec]
    calc (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) * Uᴴ := by rw [hUu', Matrix.mul_one]
      _ = U * Matrix.diagonal (fun i => ((hH.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; push_cast; ring
  have hdiag_tr : ∀ f : κ → ℝ,
      ((U * Matrix.diagonal (fun i => (f i : ℂ)) * Uᴴ) * ω).trace.re = ∑ i, f i * p i := by
    intro f
    have hcyc : ((U * Matrix.diagonal (fun i => (f i : ℂ)) * Uᴴ) * ω).trace =
        (Matrix.diagonal (fun i => (f i : ℂ)) * ω').trace := by
      calc ((U * Matrix.diagonal (fun i => (f i : ℂ)) * Uᴴ) * ω).trace
          = (U * (Matrix.diagonal (fun i => (f i : ℂ)) * (Uᴴ * ω))).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((Matrix.diagonal (fun i => (f i : ℂ)) * (Uᴴ * ω)) * U).trace :=
            Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal (fun i => (f i : ℂ)) * ω').trace := by
            simp only [ω', Matrix.mul_assoc]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_re, p]
  refine ⟨p, hp_nn, hp_sum, ?_, ?_, ?_⟩
  · change ((U * Matrix.diagonal (fun i =>
        if (hH.eigenvalues i ≤ τ) = true then (1 : ℂ) else 0) * Uᴴ) * ω).trace.re = _
    have hD : (fun i : κ => if (hH.eigenvalues i ≤ τ) = true then (1 : ℂ) else 0) =
        fun i => ((if hH.eigenvalues i ≤ τ then (1 : ℝ) else 0 : ℝ) : ℂ) := by
      funext i; by_cases h : hH.eigenvalues i ≤ τ <;> simp [h]
    rw [hD, hdiag_tr]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  · conv_lhs => rw [hspec]
    exact hdiag_tr hH.eigenvalues
  · conv_lhs => rw [hspec_sq]
    exact hdiag_tr (fun i => hH.eigenvalues i ^ 2)

/-- **Quantum Chebyshev lower-tail bound**: if `μ = Re Tr(H ω) < τ`, then measuring
`spectralThresholdPOVM hH τ` accepts (`≤ τ`) with probability at least
`1 - Var_ω(H) / (τ - μ)²`. -/
theorem quantum_chebyshev_accept_ge {κ : Type*} [Fintype κ] [DecidableEq κ]
    {H ω : Matrix κ κ ℂ} (hH : H.IsHermitian) (hω : IsDensityMatrix ω) {τ : ℝ}
    (hlt : (H * ω).trace.re < τ) :
    1 - ((H * H * ω).trace.re - (H * ω).trace.re ^ 2) / (τ - (H * ω).trace.re) ^ 2 ≤
      (spectralThresholdPOVM hH τ).densityProb ω true := by
  obtain ⟨p, hp_nn, hp_sum, hacc, hmean, hsq⟩ := spectral_moment_expansion hH hω τ
  set μ := (H * ω).trace.re
  have hvar : (H * H * ω).trace.re - μ ^ 2 = ∑ i, (hH.eigenvalues i - μ) ^ 2 * p i := by
    have hexp : ∑ i, (hH.eigenvalues i - μ) ^ 2 * p i =
        (∑ i, hH.eigenvalues i ^ 2 * p i) - 2 * μ * (∑ i, hH.eigenvalues i * p i) +
          μ ^ 2 * (∑ i, p i) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, ← hsq, ← hmean, hp_sum]; ring
  have hrej : 1 - (spectralThresholdPOVM hH τ).densityProb ω true =
      ∑ i, if τ < hH.eigenvalues i then p i else 0 := by
    rw [hacc, ← hp_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : hH.eigenvalues i ≤ τ
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  have hmarkov : (τ - μ) ^ 2 * ∑ i, (if τ < hH.eigenvalues i then p i else 0) ≤
      ∑ i, (hH.eigenvalues i - μ) ^ 2 * p i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hgt
    · have h1 : (τ - μ) ^ 2 ≤ (hH.eigenvalues i - μ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      exact mul_le_mul_of_nonneg_right h1 (hp_nn i)
    · rw [mul_zero]; exact mul_nonneg (sq_nonneg _) (hp_nn i)
  have hdiv : 1 - (spectralThresholdPOVM hH τ).densityProb ω true ≤
      ((H * H * ω).trace.re - μ ^ 2) / (τ - μ) ^ 2 := by
    rw [hrej, hvar, le_div_iff₀ (sq_pos_of_pos (by linarith)), mul_comm]
    exact hmarkov
  linarith

/-- **Quantum Chebyshev upper-tail bound**: if `τ < μ = Re Tr(H ω)`, then measuring
`spectralThresholdPOVM hH τ` falsely accepts (`≤ τ`) with probability at most
`Var_ω(H) / (μ - τ)²`. -/
theorem quantum_chebyshev_accept_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {H ω : Matrix κ κ ℂ} (hH : H.IsHermitian) (hω : IsDensityMatrix ω) {τ : ℝ}
    (hlt : τ < (H * ω).trace.re) :
    (spectralThresholdPOVM hH τ).densityProb ω true ≤
      ((H * H * ω).trace.re - (H * ω).trace.re ^ 2) / ((H * ω).trace.re - τ) ^ 2 := by
  obtain ⟨p, hp_nn, hp_sum, hacc, hmean, hsq⟩ := spectral_moment_expansion hH hω τ
  set μ := (H * ω).trace.re
  have hvar : (H * H * ω).trace.re - μ ^ 2 = ∑ i, (hH.eigenvalues i - μ) ^ 2 * p i := by
    have hexp : ∑ i, (hH.eigenvalues i - μ) ^ 2 * p i =
        (∑ i, hH.eigenvalues i ^ 2 * p i) - 2 * μ * (∑ i, hH.eigenvalues i * p i) +
          μ ^ 2 * (∑ i, p i) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, ← hsq, ← hmean, hp_sum]; ring
  have hmarkov : (μ - τ) ^ 2 * ∑ i, (if hH.eigenvalues i ≤ τ then p i else 0) ≤
      ∑ i, (hH.eigenvalues i - μ) ^ 2 * p i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hle
    · have h1 : (μ - τ) ^ 2 ≤ (μ - hH.eigenvalues i) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h2 : (μ - hH.eigenvalues i) ^ 2 = (hH.eigenvalues i - μ) ^ 2 := by ring
      rw [h2] at h1
      exact mul_le_mul_of_nonneg_right h1 (hp_nn i)
    · rw [mul_zero]; exact mul_nonneg (sq_nonneg _) (hp_nn i)
  rw [hacc, hvar, le_div_iff₀ (sq_pos_of_pos (by linarith)), mul_comm]
  exact hmarkov

end QuantumChebyshev

/-! ### General 2-copy symmetric U-statistic on `ω^{⊗ n}` -/

section UStat

/-- Embedding of a 2-copy operator `H : Matrix (γ × γ) (γ × γ) ℂ` onto distinct tensor legs
`a, b : Fin n` of `(ℂ^γ)^{⊗ n}`, acting as the identity on all other legs `k ∉ {a, b}`. -/
def embedTwoCopy {γ : Type*} [DecidableEq γ] (n : ℕ) (a b : Fin n)
    (H : Matrix (γ × γ) (γ × γ) ℂ) : Matrix (Fin n → γ) (Fin n → γ) ℂ :=
  Matrix.of fun x y =>
    if ∀ k : Fin n, k ≠ a → k ≠ b → x k = y k then H (x a, x b) (y a, y b) else 0

/-- Symmetric 2-copy U-statistic observable
`Û = (1 / (n (n - 1))) ∑_{a ≠ b} embedTwoCopy n a b H` on `(ℂ^γ)^{⊗ n}`. -/
noncomputable def uStat {γ : Type*} [DecidableEq γ] (n : ℕ)
    (H : Matrix (γ × γ) (γ × γ) ℂ) : Matrix (Fin n → γ) (Fin n → γ) ℂ :=
  ((((n : ℝ) * ((n : ℝ) - 1))⁻¹ : ℝ) : ℂ) •
    ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, embedTwoCopy n a b H

/-- One-copy conditional expectation `g_H(ω)_{x,y} = ∑_{u,v} H((x,u),(y,v)) ω_{v,u}` of a
2-copy observable `H` under state `ω`. -/
def uStatMarginal {γ : Type*} [Fintype γ] (H : Matrix (γ × γ) (γ × γ) ℂ)
    (ω : Matrix γ γ ℂ) : Matrix γ γ ℂ :=
  Matrix.of fun x y => ∑ u : γ, ∑ v : γ, H (x, u) (y, v) * ω v u

/-- Entry formula for `uStatMarginal`. -/
theorem uStatMarginal_apply {γ : Type*} [Fintype γ] (H : Matrix (γ × γ) (γ × γ) ℂ)
    (ω : Matrix γ γ ℂ) (x y : γ) :
    uStatMarginal H ω x y = ∑ u : γ, ∑ v : γ, H (x, u) (y, v) * ω v u := by rfl

/-- `embedTwoCopy n a b H` is Hermitian whenever `H` is Hermitian. -/
theorem isHermitian_embedTwoCopy {γ : Type*} [DecidableEq γ] (n : ℕ) (a b : Fin n)
    {H : Matrix (γ × γ) (γ × γ) ℂ} (hH : H.IsHermitian) :
    (embedTwoCopy n a b H).IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, embedTwoCopy, of_apply]
  have hiff : (∀ k : Fin n, k ≠ a → k ≠ b → y k = x k) ↔
      (∀ k : Fin n, k ≠ a → k ≠ b → x k = y k) :=
    ⟨fun h k ha hb => (h k ha hb).symm, fun h k ha hb => (h k ha hb).symm⟩
  by_cases h : ∀ k : Fin n, k ≠ a → k ≠ b → x k = y k
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    exact congrFun (congrFun hH.eq (x a, x b)) (y a, y b)
  · have h' : ¬ ∀ k : Fin n, k ≠ a → k ≠ b → y k = x k := fun hc => h (hiff.mp hc)
    simp [h, h']

/-- `uStat n H` is Hermitian whenever `H` is Hermitian. -/
theorem isHermitian_uStat {γ : Type*} [DecidableEq γ] (n : ℕ)
    {H : Matrix (γ × γ) (γ × γ) ℂ} (hH : H.IsHermitian) :
    (uStat n H).IsHermitian := by
  rw [uStat, Matrix.IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  congr 1
  simp only [conjTranspose_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    (isHermitian_embedTwoCopy n a b hH).eq

/-- `uStatMarginal H ω` is Hermitian when `H` and `ω` are Hermitian. -/
theorem isHermitian_uStatMarginal {γ : Type*} [Fintype γ]
    {H : Matrix (γ × γ) (γ × γ) ℂ} {ω : Matrix γ γ ℂ}
    (hH : H.IsHermitian) (hω : ω.IsHermitian) :
    (uStatMarginal H ω).IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, uStatMarginal, of_apply, star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have h1 : star (H (y, v) (x, u)) = H (x, u) (y, v) := congrFun (congrFun hH.eq (x, u)) (y, v)
  have h2 : star (ω u v) = ω v u := congrFun (congrFun hω.eq v) u
  rw [h1, h2]

/-- Trace of `uStatMarginal H ω * ω` equals `Tr(H (ω ⊗ₖ ω))`. -/
theorem trace_uStatMarginal_mul {γ : Type*} [Fintype γ]
    (H : Matrix (γ × γ) (γ × γ) ℂ) (ω : Matrix γ γ ℂ) :
    (uStatMarginal H ω * ω).trace = (H * (ω ⊗ₖ ω)).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, uStatMarginal, of_apply,
    kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun v _ => by ring

/-- Swap-symmetry of `embedTwoCopy n a b H` when `H` is invariant under exchanging its two slots. -/
private theorem embedTwoCopy_swap {γ : Type*} [DecidableEq γ] (n : ℕ) (a b : Fin n)
    {H : Matrix (γ × γ) (γ × γ) ℂ}
    (hsym : ∀ x₁ x₂ y₁ y₂, H (x₂, x₁) (y₂, y₁) = H (x₁, x₂) (y₁, y₂)) :
    embedTwoCopy n b a H = embedTwoCopy n a b H := by
  ext x y
  simp only [embedTwoCopy, of_apply]
  have hiff : (∀ k : Fin n, k ≠ b → k ≠ a → x k = y k) ↔
      (∀ k : Fin n, k ≠ a → k ≠ b → x k = y k) :=
    ⟨fun h k ha hb => h k hb ha, fun h k hb ha => h k ha hb⟩
  by_cases h : ∀ k : Fin n, k ≠ a → k ≠ b → x k = y k
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; exact hsym _ _ _ _
  · have h' : ¬ ∀ k : Fin n, k ≠ b → k ≠ a → x k = y k := fun hc => h (hiff.mp hc)
    simp [h, h']

/-- Composition of two `embedTwoCopy`s on the same distinct pair `(a, b)`. -/
private theorem embedTwoCopy_mul_same {γ : Type*} [Fintype γ] [DecidableEq γ]
    (n : ℕ) {a b : Fin n} (hab : a ≠ b) (H₁ H₂ : Matrix (γ × γ) (γ × γ) ℂ) :
    embedTwoCopy n a b H₁ * embedTwoCopy n a b H₂ = embedTwoCopy n a b (H₁ * H₂) := by
  ext x y
  simp only [Matrix.mul_apply, embedTwoCopy, of_apply]
  by_cases hxy : ∀ k : Fin n, k ≠ a → k ≠ b → x k = y k
  · rw [ite_eq_left hxy]
    let emb : γ × γ → (Fin n → γ) := fun ⟨u, v⟩ k =>
      if k = a then u else if k = b then v else x k
    have hinj : Function.Injective emb := by
      intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
      have ha := congrFun h a; have hb := congrFun h b
      simp only [emb, ↓reduceIte, hab.symm] at ha hb
      exact Prod.ext ha hb
    have hzero : ∀ z : Fin n → γ, z ∉ Finset.univ.image emb →
        (if ∀ k, k ≠ a → k ≠ b → x k = z k then H₁ (x a, x b) (z a, z b) else 0) *
        (if ∀ k, k ≠ a → k ≠ b → z k = y k then H₂ (z a, z b) (y a, y b) else 0) = 0 := by
      intro z hz
      by_cases hxz : ∀ k, k ≠ a → k ≠ b → x k = z k
      · exfalso; apply hz; refine Finset.mem_image.mpr ⟨(z a, z b), Finset.mem_univ _, ?_⟩
        funext k; by_cases hka : k = a
        · subst hka; simp [emb]
        · by_cases hkb : k = b
          · subst hkb; simp [emb, hka]
          · simp [emb, hka, hkb, hxz k hka hkb]
      · simp [hxz]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)) (fun z _ hz => hzero z hz),
      Finset.sum_image (fun _ _ _ _ h => hinj h)]
    refine Finset.sum_congr rfl fun ⟨u, v⟩ _ => ?_
    have h1 : ∀ k, k ≠ a → k ≠ b → x k = emb (u, v) k := fun k ha hb => by simp [emb, ha, hb]
    have h2 : ∀ k, k ≠ a → k ≠ b → emb (u, v) k = y k := fun k ha hb => by
      simp [emb, ha, hb, hxy k ha hb]
    rw [ite_eq_left h1, ite_eq_left h2]
    simp only [emb, ↓reduceIte, hab.symm]
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ k, k ≠ a → k ≠ b → x k = z k
    · have h2 : ¬ ∀ k, k ≠ a → k ≠ b → z k = y k := fun hc =>
        hxy fun k ha hb => (h1 k ha hb).trans (hc k ha hb)
      simp [h2]
    · simp [h1]

private lemma sum_prod_diag_eq_one {γ ι : Type*} [Fintype γ] [Fintype ι] [DecidableEq ι]
    {ω : Matrix γ γ ℂ} (hω : IsDensityMatrix ω) :
    (∑ r : ι → γ, ∏ i : ι, ω (r i) (r i)) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : ι) (c : γ) => ω c c)]
  exact Finset.prod_eq_one fun _ _ => hω.trace_eq_one

/-- Single-term trace: `Tr(embedTwoCopy n a b H * ω^{⊗ n}) = Tr(H (ω ⊗ₖ ω))` for `a ≠ b`. -/
private theorem trace_embedTwoCopy_mul_tensorPowerState {γ : Type*} [Fintype γ] [DecidableEq γ]
    (n : ℕ) {a b : Fin n} (hab : a ≠ b) (H : Matrix (γ × γ) (γ × γ) ℂ)
    {ω : Matrix γ γ ℂ} (hω : IsDensityMatrix ω) :
    (embedTwoCopy n a b H * tensorPowerState n ω).trace = (H * (ω ⊗ₖ ω)).trace := by
  let rest := (Finset.univ.erase a).erase b
  let e : (Fin n → γ) ≃ (γ × γ) × (rest → γ) :=
    { toFun := fun x => ((x a, x b), fun i => x i.1)
      invFun := fun ⟨⟨u, v⟩, r⟩ k =>
        if h1 : k = a then u else if h2 : k = b then v
        else r ⟨k, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩⟩
      left_inv := fun x => by
        funext k; by_cases h1 : k = a
        · subst h1; simp
        · by_cases h2 : k = b
          · subst h2; simp [h1]
          · simp [h1, h2]
      right_inv := fun ⟨⟨u, v⟩, r⟩ => by
        ext
        · simp
        · simp [hab.symm]
        · rename_i i
          have hib : i.1 ≠ b := (Finset.mem_erase.mp i.2).1
          have hia : i.1 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp i.2).2).1
          simp [hia, hib] }
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, embedTwoCopy, of_apply,
    tensorPowerState_apply]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ (p : γ × γ) (r : rest → γ),
      (∑ y : Fin n → γ,
        (if ∀ k, k ≠ a → k ≠ b → e.symm (p, r) k = y k then
            H (e.symm (p, r) a, e.symm (p, r) b) (y a, y b) else 0) *
        ∏ k : Fin n, ω (y k) (e.symm (p, r) k)) =
      (∑ q : γ × γ, H p q * (ω q.1 p.1 * ω q.2 p.2)) * ∏ i : rest, ω (r i) (r i) := by
    intro ⟨u, v⟩ r
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun ⟨u', v'⟩ _ => ?_
      have ha1 : e.symm ((u, v), r) a = u := by simp [e]
      have hb1 : e.symm ((u, v), r) b = v := by simp [e, hab.symm]
      have ha2 : e.symm ((u', v'), r) a = u' := by simp [e]
      have hb2 : e.symm ((u', v'), r) b = v' := by simp [e, hab.symm]
      have hrest_eq : ∀ k : Fin n, k ≠ a → k ≠ b → e.symm ((u, v), r) k = e.symm ((u', v'), r) k :=
        fun k ha hb => by simp [e, ha, hb]
      rw [ite_eq_left hrest_eq, ha1, hb1, ha2, hb2]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase (Finset.univ.erase a) _
          (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
        ha1, hb1, ha2, hb2]
      have hprod_rest : ∏ k ∈ (Finset.univ.erase a).erase b,
            ω (e.symm ((u', v'), r) k) (e.symm ((u, v), r) k) =
          ∏ i : rest, ω (r i) (r i) := by
        rw [← Finset.prod_coe_sort rest]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hib : i.1 ≠ b := (Finset.mem_erase.mp i.2).1
        have hia : i.1 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp i.2).2).1
        simp [e, hia, hib]
      rw [hprod_rest]; ring
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun q _ => ?_
      have hne : ¬ ∀ k, k ≠ a → k ≠ b → e.symm ((u, v), r) k = e.symm (q, r') k := by
        intro hall; apply hr'; funext i
        have hib : i.1 ≠ b := (Finset.mem_erase.mp i.2).1
        have hia : i.1 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp i.2).2).1
        have h1 := hall i.1 hia hib
        simpa [e, hia, hib] using h1.symm
      simp [hne]
    · simp
  have hsum_eq : (∑ p : γ × γ, ∑ r : rest → γ, ∑ y : Fin n → γ,
        (if ∀ k, k ≠ a → k ≠ b → e.symm (p, r) k = y k then
            H (e.symm (p, r) a, e.symm (p, r) b) (y a, y b) else 0) *
        ∏ k : Fin n, ω (y k) (e.symm (p, r) k)) =
      ∑ p : γ × γ, (∑ q : γ × γ, H p q * (ω q.1 p.1 * ω q.2 p.2)) *
        ∑ r : rest → γ, ∏ i : rest, ω (r i) (r i) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => hinner p r
  rw [hsum_eq]
  simp_rw [sum_prod_diag_eq_one hω, mul_one]
  rfl

/-- Disjoint-pairs trace: for pairwise distinct `a, b, c, d`,
`Tr(embedTwoCopy a b H * embedTwoCopy c d H * ω^{⊗ n}) = (Tr(H (ω ⊗ₖ ω)))²`. -/
private theorem trace_embedTwoCopy_mul_disjoint {γ : Type*} [Fintype γ] [DecidableEq γ]
    (n : ℕ) {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (H : Matrix (γ × γ) (γ × γ) ℂ) {ω : Matrix γ γ ℂ} (hω : IsDensityMatrix ω) :
    (embedTwoCopy n a b H * embedTwoCopy n c d H * tensorPowerState n ω).trace =
      (H * (ω ⊗ₖ ω)).trace ^ 2 := by
  have hprod : embedTwoCopy n a b H * embedTwoCopy n c d H =
      Matrix.of fun x y =>
        if ∀ k : Fin n, k ≠ a → k ≠ b → k ≠ c → k ≠ d → x k = y k then
          H (x a, x b) (y a, y b) * H (x c, x d) (y c, y d) else 0 := by
    ext x y
    simp only [Matrix.mul_apply, embedTwoCopy, of_apply]
    by_cases hxy : ∀ k : Fin n, k ≠ a → k ≠ b → k ≠ c → k ≠ d → x k = y k
    · rw [ite_eq_left hxy]
      let z0 : Fin n → γ := fun k => if k = a ∨ k = b then y k else x k
      rw [Finset.sum_eq_single z0]
      · have h1 : ∀ k, k ≠ a → k ≠ b → x k = z0 k := fun k ha hb => by simp [z0, ha, hb]
        have h2 : ∀ k, k ≠ c → k ≠ d → z0 k = y k := fun k hc hd => by
          by_cases hab' : k = a ∨ k = b
          · simp [z0, hab']
          · push Not at hab'
            simp [z0, hab'.1, hab'.2, hxy k hab'.1 hab'.2 hc hd]
        rw [ite_eq_left h1, ite_eq_left h2]
        simp only [z0, true_or, or_true, hac.symm, hbc.symm, had.symm, hbd.symm, or_self,
          ↓reduceIte]
      · intro z _ hz
        by_cases h1 : ∀ k, k ≠ a → k ≠ b → x k = z k
        · by_cases h2 : ∀ k, k ≠ c → k ≠ d → z k = y k
          · exfalso; apply hz; funext k
            by_cases hka : k = a
            · rw [hka]; simp only [z0, true_or, ↓reduceIte]; exact h2 a hac had
            · by_cases hkb : k = b
              · rw [hkb]; simp only [z0, or_true, ↓reduceIte]; exact h2 b hbc hbd
              · simp only [z0, hka, hkb, or_self, ↓reduceIte]; exact (h1 k hka hkb).symm
          · simp [h2]
        · simp [h1]
      · simp
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ k, k ≠ a → k ≠ b → x k = z k
      · have h2 : ¬ ∀ k, k ≠ c → k ≠ d → z k = y k := fun hc =>
          hxy fun k ha hb hc' hd' => (h1 k ha hb).trans (hc k hc' hd')
        simp [h2]
      · simp [h1]
  rw [hprod]
  let rest := (((Finset.univ.erase a).erase b).erase c).erase d
  let e : (Fin n → γ) ≃ ((γ × γ) × (γ × γ)) × (rest → γ) :=
    { toFun := fun x => (((x a, x b), (x c, x d)), fun i => x i.1)
      invFun := fun ⟨⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩, r⟩ k =>
        if h1 : k = a then u₁ else if h2 : k = b then v₁
        else if h3 : k = c then u₂ else if h4 : k = d then v₂
        else r ⟨k, Finset.mem_erase.mpr ⟨h4, Finset.mem_erase.mpr ⟨h3,
          Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩⟩⟩⟩
      left_inv := fun x => by
        funext k
        by_cases h1 : k = a
        · subst h1; simp
        · by_cases h2 : k = b
          · subst h2; simp [h1]
          · by_cases h3 : k = c
            · subst h3; simp [h1, h2]
            · by_cases h4 : k = d
              · subst h4; simp [h1, h2, h3]
              · simp [h1, h2, h3, h4]
      right_inv := fun ⟨⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩, r⟩ => by
        ext
        · simp
        · simp [hab.symm]
        · simp [hac.symm, hbc.symm]
        · simp [had.symm, hbd.symm, hcd.symm]
        · rename_i i
          have hd' : i.1 ≠ d := (Finset.mem_erase.mp i.2).1
          have hc' : i.1 ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp i.2).2).1
          have hb' : i.1 ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp
            (Finset.mem_erase.mp i.2).2).2).1
          have ha' : i.1 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp
            (Finset.mem_erase.mp (Finset.mem_erase.mp i.2).2).2).2).1
          simp [ha', hb', hc', hd'] }
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, of_apply, tensorPowerState_apply]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ (p : (γ × γ) × (γ × γ)) (r : rest → γ),
      (∑ y : Fin n → γ,
        (if ∀ k, k ≠ a → k ≠ b → k ≠ c → k ≠ d → e.symm (p, r) k = y k then
            H (e.symm (p, r) a, e.symm (p, r) b) (y a, y b) *
            H (e.symm (p, r) c, e.symm (p, r) d) (y c, y d) else 0) *
        ∏ k : Fin n, ω (y k) (e.symm (p, r) k)) =
      ((∑ q₁ : γ × γ, H p.1 q₁ * (ω q₁.1 p.1.1 * ω q₁.2 p.1.2)) *
       (∑ q₂ : γ × γ, H p.2 q₂ * (ω q₂.1 p.2.1 * ω q₂.2 p.2.2))) *
      ∏ i : rest, ω (r i) (r i) := by
    intro ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩ r
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r]
    · rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      have ha1 : e.symm (((u₁, v₁), (u₂, v₂)), r) a = u₁ := by simp [e]
      have hb1 : e.symm (((u₁, v₁), (u₂, v₂)), r) b = v₁ := by simp [e, hab.symm]
      have hc1 : e.symm (((u₁, v₁), (u₂, v₂)), r) c = u₂ := by simp [e, hac.symm, hbc.symm]
      have hd1 : e.symm (((u₁, v₁), (u₂, v₂)), r) d = v₂ := by
        simp [e, had.symm, hbd.symm, hcd.symm]
      have ha2 : e.symm ((q₁, q₂), r) a = q₁.1 := by simp [e]
      have hb2 : e.symm ((q₁, q₂), r) b = q₁.2 := by simp [e, hab.symm]
      have hc2 : e.symm ((q₁, q₂), r) c = q₂.1 := by simp [e, hac.symm, hbc.symm]
      have hd2 : e.symm ((q₁, q₂), r) d = q₂.2 := by simp [e, had.symm, hbd.symm, hcd.symm]
      have hreq : ∀ k, k ≠ a → k ≠ b → k ≠ c → k ≠ d →
          e.symm (((u₁, v₁), (u₂, v₂)), r) k = e.symm ((q₁, q₂), r) k :=
        fun k ha hb hc hd => by simp [e, ha, hb, hc, hd]
      rw [ite_eq_left hreq, ha1, hb1, hc1, hd1, ha2, hb2, hc2, hd2]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase (Finset.univ.erase a) _
          (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
        ← Finset.mul_prod_erase ((Finset.univ.erase a).erase b) _
          (Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩),
        ← Finset.mul_prod_erase (((Finset.univ.erase a).erase b).erase c) _
          (Finset.mem_erase.mpr ⟨hcd.symm, Finset.mem_erase.mpr ⟨hbd.symm,
            Finset.mem_erase.mpr ⟨had.symm, Finset.mem_univ d⟩⟩⟩),
        ha1, hb1, hc1, hd1, ha2, hb2, hc2, hd2]
      have hpr : ∏ k ∈ (((Finset.univ.erase a).erase b).erase c).erase d,
            ω (e.symm ((q₁, q₂), r) k) (e.symm (((u₁, v₁), (u₂, v₂)), r) k) =
          ∏ i : rest, ω (r i) (r i) := by
        rw [← Finset.prod_coe_sort rest]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hd' : i.1 ≠ d := (Finset.mem_erase.mp i.2).1
        have hc' : i.1 ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp i.2).2).1
        have hb' : i.1 ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp i.2).2).2).1
        have ha' : i.1 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp i.2).2).2).2).1
        simp [e, ha', hb', hc', hd']
      rw [hpr]; ring
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun q _ => ?_
      have hne : ¬ ∀ k, k ≠ a → k ≠ b → k ≠ c → k ≠ d →
          e.symm (((u₁, v₁), (u₂, v₂)), r) k = e.symm (q, r') k := by
        intro hall; apply hr'; funext i
        have hd' : i.1 ≠ d := (Finset.mem_erase.mp i.2).1
        have hc' : i.1 ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp i.2).2).1
        have hb' : i.1 ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp i.2).2).2).1
        have ha' : i.1 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp i.2).2).2).2).1
        have h1 := hall i.1 ha' hb' hc' hd'
        simpa [e, ha', hb', hc', hd'] using h1.symm
      simp [hne]
    · simp
  have hsum_eq : (∑ p : (γ × γ) × (γ × γ), ∑ r : rest → γ, ∑ y : Fin n → γ,
        (if ∀ k, k ≠ a → k ≠ b → k ≠ c → k ≠ d → e.symm (p, r) k = y k then
            H (e.symm (p, r) a, e.symm (p, r) b) (y a, y b) *
            H (e.symm (p, r) c, e.symm (p, r) d) (y c, y d) else 0) *
        ∏ k : Fin n, ω (y k) (e.symm (p, r) k)) =
      ∑ p : (γ × γ) × (γ × γ),
        ((∑ q₁ : γ × γ, H p.1 q₁ * (ω q₁.1 p.1.1 * ω q₁.2 p.1.2)) *
         (∑ q₂ : γ × γ, H p.2 q₂ * (ω q₂.1 p.2.1 * ω q₂.2 p.2.2))) *
        ∑ r : rest → γ, ∏ i : rest, ω (r i) (r i) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => hinner p r
  rw [hsum_eq]
  simp_rw [sum_prod_diag_eq_one hω, mul_one, Fintype.sum_prod_type, ← Finset.mul_sum,
    ← Finset.sum_mul, sq]
  rfl

/-- Single-overlap trace: for pairwise distinct `a, b, d`,
`Tr(embedTwoCopy a b H * embedTwoCopy a d H * ω^{⊗ n}) = Tr(g_H(ω)² ω)`. -/
private theorem trace_embedTwoCopy_mul_overlap_one {γ : Type*} [Fintype γ] [DecidableEq γ]
    (n : ℕ) {a b d : Fin n} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (H : Matrix (γ × γ) (γ × γ) ℂ) {ω : Matrix γ γ ℂ} (hω : IsDensityMatrix ω) :
    (embedTwoCopy n a b H * embedTwoCopy n a d H * tensorPowerState n ω).trace =
      (uStatMarginal H ω * uStatMarginal H ω * ω).trace := by
  have hprod : embedTwoCopy n a b H * embedTwoCopy n a d H =
      Matrix.of fun x y =>
        if ∀ k : Fin n, k ≠ a → k ≠ b → k ≠ d → x k = y k then
          ∑ z_a : γ, H (x a, x b) (z_a, y b) * H (z_a, x d) (y a, y d) else 0 := by
    ext x y
    simp only [Matrix.mul_apply, embedTwoCopy, of_apply]
    by_cases hxy : ∀ k : Fin n, k ≠ a → k ≠ b → k ≠ d → x k = y k
    · rw [ite_eq_left hxy]
      let emb : γ → (Fin n → γ) := fun u k =>
        if k = a then u else if k = b then y b else x k
      have hinj : Function.Injective emb := fun u₁ u₂ h => by
        have ha := congrFun h a; simpa [emb] using ha
      have hzero : ∀ z : Fin n → γ, z ∉ Finset.univ.image emb →
          (if ∀ k, k ≠ a → k ≠ b → x k = z k then H (x a, x b) (z a, z b) else 0) *
          (if ∀ k, k ≠ a → k ≠ d → z k = y k then H (z a, z d) (y a, y d) else 0) = 0 := by
        intro z hz
        by_cases h1 : ∀ k, k ≠ a → k ≠ b → x k = z k
        · by_cases h2 : ∀ k, k ≠ a → k ≠ d → z k = y k
          · exfalso; apply hz; refine Finset.mem_image.mpr ⟨z a, Finset.mem_univ _, ?_⟩
            funext k; by_cases hka : k = a
            · rw [hka]; simp [emb]
            · by_cases hkb : k = b
              · rw [hkb]; simp only [emb, hab.symm, ↓reduceIte]; exact (h2 b hab.symm hbd).symm
              · simp [emb, hka, hkb, h1 k hka hkb]
          · simp [h2]
        · simp [h1]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))
        (fun z _ hz => hzero z hz), Finset.sum_image (fun _ _ _ _ h => hinj h)]
      refine Finset.sum_congr rfl fun u _ => ?_
      have h1 : ∀ k, k ≠ a → k ≠ b → x k = emb u k := fun k ha hb => by simp [emb, ha, hb]
      have h2 : ∀ k, k ≠ a → k ≠ d → emb u k = y k := fun k ha hd => by
        by_cases hkb : k = b
        · rw [hkb]; simp [emb, hab.symm]
        · simp [emb, ha, hkb, hxy k ha hkb hd]
      rw [ite_eq_left h1, ite_eq_left h2]
      simp only [emb, ↓reduceIte, hab.symm, had.symm, hbd.symm]
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ k, k ≠ a → k ≠ b → x k = z k
      · have h2 : ¬ ∀ k, k ≠ a → k ≠ d → z k = y k := fun hc =>
          hxy fun k ha hb hd => (h1 k ha hb).trans (hc k ha hd)
        simp [h2]
      · simp [h1]
  rw [hprod]
  let rest := ((Finset.univ.erase a).erase b).erase d
  let e : (Fin n → γ) ≃ (γ × γ × γ) × (rest → γ) :=
    { toFun := fun x => ((x a, x b, x d), fun i => x i.1)
      invFun := fun ⟨⟨u, v, w⟩, r⟩ k =>
        if h1 : k = a then u else if h2 : k = b then v else if h3 : k = d then w
        else r ⟨k, Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2,
          Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩⟩⟩
      left_inv := fun x => by
        funext k; by_cases h1 : k = a
        · subst h1; simp
        · by_cases h2 : k = b
          · subst h2; simp [h1]
          · by_cases h3 : k = d
            · subst h3; simp [h1, h2]
            · simp [h1, h2, h3]
      right_inv := fun ⟨⟨u, v, w⟩, r⟩ => by
        ext
        · simp
        · simp [hab.symm]
        · simp [had.symm, hbd.symm]
        · rename_i i
          have hd' : i.1 ≠ d := (Finset.mem_erase.mp i.2).1
          have hb' : i.1 ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp i.2).2).1
          have ha' : i.1 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp
            (Finset.mem_erase.mp i.2).2).2).1
          simp [ha', hb', hd'] }
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, of_apply, tensorPowerState_apply]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ (p : γ × γ × γ) (r : rest → γ),
      (∑ y : Fin n → γ,
        (if ∀ k, k ≠ a → k ≠ b → k ≠ d → e.symm (p, r) k = y k then
            ∑ z_a : γ, H (e.symm (p, r) a, e.symm (p, r) b) (z_a, y b) *
              H (z_a, e.symm (p, r) d) (y a, y d) else 0) *
        ∏ k : Fin n, ω (y k) (e.symm (p, r) k)) =
      (∑ q : γ × γ × γ, (∑ z_a : γ, H (p.1, p.2.1) (z_a, q.2.1) * H (z_a, p.2.2) (q.1, q.2.2)) *
        (ω q.1 p.1 * ω q.2.1 p.2.1 * ω q.2.2 p.2.2)) * ∏ i : rest, ω (r i) (r i) := by
    intro ⟨u, v, w⟩ r
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ⟨u', v', w'⟩ _ => ?_
      have ha1 : e.symm ((u, v, w), r) a = u := by simp [e]
      have hb1 : e.symm ((u, v, w), r) b = v := by simp [e, hab.symm]
      have hd1 : e.symm ((u, v, w), r) d = w := by simp [e, had.symm, hbd.symm]
      have ha2 : e.symm ((u', v', w'), r) a = u' := by simp [e]
      have hb2 : e.symm ((u', v', w'), r) b = v' := by simp [e, hab.symm]
      have hd2 : e.symm ((u', v', w'), r) d = w' := by simp [e, had.symm, hbd.symm]
      have hreq : ∀ k, k ≠ a → k ≠ b → k ≠ d →
          e.symm ((u, v, w), r) k = e.symm ((u', v', w'), r) k :=
        fun k ha hb hd => by simp [e, ha, hb, hd]
      rw [ite_eq_left hreq, ha1, hb1, hd1, ha2, hb2, hd2]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase (Finset.univ.erase a) _
          (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
        ← Finset.mul_prod_erase ((Finset.univ.erase a).erase b) _
          (Finset.mem_erase.mpr ⟨hbd.symm, Finset.mem_erase.mpr ⟨had.symm, Finset.mem_univ d⟩⟩),
        ha1, hb1, hd1, ha2, hb2, hd2]
      have hpr : ∏ k ∈ ((Finset.univ.erase a).erase b).erase d,
            ω (e.symm ((u', v', w'), r) k) (e.symm ((u, v, w), r) k) =
          ∏ i : rest, ω (r i) (r i) := by
        rw [← Finset.prod_coe_sort rest]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hd' : i.1 ≠ d := (Finset.mem_erase.mp i.2).1
        have hb' : i.1 ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp i.2).2).1
        have ha' : i.1 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp i.2).2).2).1
        simp [e, ha', hb', hd']
      rw [hpr]; ring
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun q _ => ?_
      have hne : ¬ ∀ k, k ≠ a → k ≠ b → k ≠ d →
          e.symm ((u, v, w), r) k = e.symm (q, r') k := by
        intro hall; apply hr'; funext i
        have hd' : i.1 ≠ d := (Finset.mem_erase.mp i.2).1
        have hb' : i.1 ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp i.2).2).1
        have ha' : i.1 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp i.2).2).2).1
        have h1 := hall i.1 ha' hb' hd'
        simpa [e, ha', hb', hd'] using h1.symm
      simp [hne]
    · simp
  have hsum_eq : (∑ p : γ × γ × γ, ∑ r : rest → γ, ∑ y : Fin n → γ,
        (if ∀ k, k ≠ a → k ≠ b → k ≠ d → e.symm (p, r) k = y k then
            ∑ z_a : γ, H (e.symm (p, r) a, e.symm (p, r) b) (z_a, y b) *
              H (z_a, e.symm (p, r) d) (y a, y d) else 0) *
        ∏ k : Fin n, ω (y k) (e.symm (p, r) k)) =
      ∑ p : γ × γ × γ,
        (∑ q : γ × γ × γ, (∑ z_a : γ, H (p.1, p.2.1) (z_a, q.2.1) * H (z_a, p.2.2) (q.1, q.2.2)) *
          (ω q.1 p.1 * ω q.2.1 p.2.1 * ω q.2.2 p.2.2)) *
        ∑ r : rest → γ, ∏ i : rest, ω (r i) (r i) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => hinner p r
  rw [hsum_eq]
  simp_rw [sum_prod_diag_eq_one hω, mul_one, Fintype.sum_prod_type]
  -- Reorder sums to match Tr(uStatMarginal H ω * uStatMarginal H ω * ω)
  have hrhs : (∑ i : γ, ∑ j : γ,
        (∑ j_1 : γ, uStatMarginal H ω i j_1 * uStatMarginal H ω j_1 j) * ω j i) =
      ∑ x_a : γ, ∑ y_a : γ, ∑ z_a : γ,
        (∑ x_b : γ, ∑ y_b : γ, H (x_a, x_b) (z_a, y_b) * ω y_b x_b) *
        (∑ x_d : γ, ∑ y_d : γ, H (z_a, x_d) (y_a, y_d) * ω y_d x_d) * ω y_a x_a := by
    simp only [uStatMarginal, of_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
  rw [hrhs]
  refine Finset.sum_congr rfl fun x_a _ => ?_
  -- Swap sums on LHS to match ∑ y_a, ∑ z_a, ...
  calc ∑ x_b : γ, ∑ x_d : γ, ∑ y_a : γ, ∑ y_b : γ, ∑ y_d : γ,
          (∑ z_a : γ, H (x_a, x_b) (z_a, y_b) * H (z_a, x_d) (y_a, y_d)) *
            (ω y_a x_a * ω y_b x_b * ω y_d x_d)
      = ∑ y_a : γ, ∑ x_b : γ, ∑ x_d : γ, ∑ y_b : γ, ∑ y_d : γ, ∑ z_a : γ,
          (H (x_a, x_b) (z_a, y_b) * ω y_b x_b) * (H (z_a, x_d) (y_a, y_d) * ω y_d x_d) *
            ω y_a x_a := by
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext x_d
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y_a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x_b _ => Finset.sum_congr rfl fun x_d _ =>
          Finset.sum_congr rfl fun y_b _ => Finset.sum_congr rfl fun y_d _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun z_a _ => by ring
    _ = ∑ y_a : γ, ∑ z_a : γ,
          (∑ x_b : γ, ∑ y_b : γ, H (x_a, x_b) (z_a, y_b) * ω y_b x_b) *
          (∑ x_d : γ, ∑ y_d : γ, H (z_a, x_d) (y_a, y_d) * ω y_d x_d) * ω y_a x_a := by
        refine Finset.sum_congr rfl fun y_a _ => ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        -- Commute z_a to the outermost position and align (x_b, y_b, x_d, y_d)
        conv_rhs =>
          rw [Finset.sum_comm]
          arg 2; ext x_b; rw [Finset.sum_comm]
          arg 2; ext y_b; rw [Finset.sum_comm]
          arg 2; ext x_d; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x_b _ => ?_
        rw [Finset.sum_comm]

/-- **Exact expectation of a 2-copy U-statistic**:
for `2 ≤ n` and any density matrix `ω`, `Re Tr(uStat n H * ω^{⊗ n}) = Re Tr(H (ω ⊗ₖ ω))`. -/
theorem uStat_mean_eq {γ : Type*} [Fintype γ] [DecidableEq γ]
    {n : ℕ} (hn : 2 ≤ n) (H : Matrix (γ × γ) (γ × γ) ℂ)
    {ω : Matrix γ γ ℂ} (hω : IsDensityMatrix ω) :
    (uStat n H * tensorPowerState n ω).trace.re = (H * (ω ⊗ₖ ω)).trace.re := by
  have htr : (uStat n H * tensorPowerState n ω).trace = (H * (ω ⊗ₖ ω)).trace := by
    simp only [uStat, Matrix.smul_mul, Finset.sum_mul, trace_smul, trace_sum, smul_eq_mul]
    have hinner : ∀ a : Fin n,
        ∑ b ∈ Finset.univ.erase a, (embedTwoCopy n a b H * tensorPowerState n ω).trace =
          (((n - 1 : ℕ) : ℂ)) * (H * (ω ⊗ₖ ω)).trace := fun a => by
      rw [Finset.sum_congr rfl fun b hb =>
        trace_embedTwoCopy_mul_tensorPowerState n (Finset.mem_erase.mp hb).1.symm H hω,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc]
    have hn_ne : ((n : ℝ) * ((n : ℝ) - 1)) ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hcoeff : ((((n : ℝ) * ((n : ℝ) - 1))⁻¹ : ℝ) : ℂ) * (n : ℂ) * (((n - 1 : ℕ) : ℂ)) =
      1 := by
      rw [mul_assoc, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hc : (n : ℂ) * ((n : ℂ) - 1) = (((n : ℝ) * ((n : ℝ) - 1) : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, ← Complex.ofReal_mul, inv_mul_cancel₀ hn_ne, Complex.ofReal_one]
    rw [hcoeff, one_mul]
  rw [htr]

/-- **Exact quantum Hoeffding variance identity for a 2-copy symmetric U-statistic**:
for `2 ≤ n`, Hermitian swap-symmetric `H`, and density matrix `ω`,
`Var_ω(uStat n H) =
  (2 / (n (n - 1))) (Tr(H² (ω ⊗ ω)) - μ²) + (4 (n - 2) / (n (n - 1))) (Tr(g_H(ω)² ω) - μ²)`. -/
theorem uStat_variance_eq {γ : Type*} [Fintype γ] [DecidableEq γ]
    {n : ℕ} (hn : 2 ≤ n) {H : Matrix (γ × γ) (γ × γ) ℂ} (hH : H.IsHermitian)
    (hsym : ∀ x₁ x₂ y₁ y₂, H (x₂, x₁) (y₂, y₁) = H (x₁, x₂) (y₁, y₂))
    {ω : Matrix γ γ ℂ} (hω : IsDensityMatrix ω) :
    let μ := (H * (ω ⊗ₖ ω)).trace.re
    (uStat n H * uStat n H * tensorPowerState n ω).trace.re - μ ^ 2 =
      (2 / ((n : ℝ) * ((n : ℝ) - 1))) * ((H * H * (ω ⊗ₖ ω)).trace.re - μ ^ 2) +
      (4 * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) *
        ((uStatMarginal H ω * uStatMarginal H ω * ω).trace.re - μ ^ 2) := by
  intro μ
  -- Evaluate the double sum over ordered distinct pairs (a, b) and (c, d)
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2
  have hP_card : P.card = n * (n - 1) := by
    have hbij : P = Finset.univ.biUnion fun a : Fin n =>
        (Finset.univ.erase a).map ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨a, b⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_biUnion,
        Finset.mem_map, Finset.mem_erase]
      exact ⟨fun h => ⟨a, b, h.symm, rfl⟩,
        by rintro ⟨_, _, h1, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact h1.symm⟩
    rw [hbij, Finset.card_biUnion]
    · simp only [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.sum_const, smul_eq_mul]
    · intro a₁ _ a₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2
      rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  have hsum_P : ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, embedTwoCopy n a b H =
      ∑ p ∈ P, embedTwoCopy n p.1 p.2 H := by
    have hbij : P = Finset.univ.biUnion fun a : Fin n =>
        (Finset.univ.erase a).map ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨a, b⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_biUnion,
        Finset.mem_map, Finset.mem_erase]
      exact ⟨fun h => ⟨a, b, h.symm, rfl⟩,
        by rintro ⟨_, _, h1, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact h1.symm⟩
    rw [hbij, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_map]; rfl
    · intro a₁ _ a₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2
      rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  -- For fixed p = (a, b) ∈ P, split q = (c, d) ∈ P by overlap size ∈ {2, 1, 0}
  have hrow_tr : ∀ p ∈ P,
      ∑ q ∈ P, (embedTwoCopy n p.1 p.2 H * embedTwoCopy n q.1 q.2 H * tensorPowerState n ω).trace =
        (2 : ℂ) * (H * H * (ω ⊗ₖ ω)).trace +
        (4 * (((n - 2 : ℕ) : ℂ))) * (uStatMarginal H ω * uStatMarginal H ω * ω).trace +
        ((((n - 2 : ℕ) : ℂ)) * (((n - 3 : ℕ) : ℂ))) * (H * (ω ⊗ₖ ω)).trace ^ 2 := by
    intro ⟨a, b⟩ hp
    have hab : a ≠ b := (Finset.mem_filter.mp hp).2
    let Q2 := P.filter fun q => (q.1 = a ∧ q.2 = b) ∨ (q.1 = b ∧ q.2 = a)
    let Q1 := P.filter fun q =>
      (q.1 = a ∧ q.2 ≠ b) ∨ (q.1 = b ∧ q.2 ≠ a) ∨ (q.2 = a ∧ q.1 ≠ b) ∨ (q.2 = b ∧ q.1 ≠ a)
    let Q0 := P.filter fun q => q.1 ≠ a ∧ q.1 ≠ b ∧ q.2 ≠ a ∧ q.2 ≠ b
    have hQ2_val : ∀ q ∈ Q2,
        (embedTwoCopy n a b H * embedTwoCopy n q.1 q.2 H * tensorPowerState n ω).trace =
          (H * H * (ω ⊗ₖ ω)).trace := by
      intro ⟨c, d⟩ hq
      rcases (Finset.mem_filter.mp hq).2 with ⟨hc, hd⟩ | ⟨hc, hd⟩
      · dsimp only at hc hd
        rw [hc, hd, embedTwoCopy_mul_same n hab, trace_embedTwoCopy_mul_tensorPowerState n hab _ hω]
      · dsimp only at hc hd
        rw [hc, hd, embedTwoCopy_swap n a b hsym, embedTwoCopy_mul_same n hab,
          trace_embedTwoCopy_mul_tensorPowerState n hab _ hω]
    have hQ1_val : ∀ q ∈ Q1,
        (embedTwoCopy n a b H * embedTwoCopy n q.1 q.2 H * tensorPowerState n ω).trace =
          (uStatMarginal H ω * uStatMarginal H ω * ω).trace := by
      intro ⟨c, d⟩ hq
      have hcd : c ≠ d := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      rcases (Finset.mem_filter.mp hq).2 with ⟨hc, hdb⟩ | ⟨hc, hda⟩ | ⟨hd, hcb⟩ | ⟨hd, hca⟩
      · dsimp only at hc hdb
        rw [hc] at hcd ⊢
        exact trace_embedTwoCopy_mul_overlap_one n hab hcd (Ne.symm hdb) H hω
      · dsimp only at hc hda
        rw [hc] at hcd ⊢
        rw [embedTwoCopy_swap n b a hsym]
        exact trace_embedTwoCopy_mul_overlap_one n hab.symm hcd (Ne.symm hda) H hω
      · dsimp only at hd hcb
        rw [hd] at hcd ⊢
        rw [embedTwoCopy_swap n a c hsym]
        exact trace_embedTwoCopy_mul_overlap_one n hab hcd.symm (Ne.symm hcb) H hω
      · dsimp only at hd hca
        rw [hd] at hcd ⊢
        rw [embedTwoCopy_swap n b a hsym, embedTwoCopy_swap n b c hsym]
        exact trace_embedTwoCopy_mul_overlap_one n hab.symm hcd.symm (Ne.symm hca) H hω
    have hQ0_val : ∀ q ∈ Q0,
        (embedTwoCopy n a b H * embedTwoCopy n q.1 q.2 H * tensorPowerState n ω).trace =
          (H * (ω ⊗ₖ ω)).trace ^ 2 := by
      intro ⟨c, d⟩ hq
      have hcd : c ≠ d := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      rcases (Finset.mem_filter.mp hq).2 with ⟨h1, h2, h3, h4⟩
      exact trace_embedTwoCopy_mul_disjoint n hab hcd h1.symm h3.symm h2.symm h4.symm H hω
    -- Partition P = Q2 ∪ Q1 ∪ Q0 and compute cardinalities
    have hd21 : Disjoint Q2 Q1 := Finset.disjoint_filter.mpr fun ⟨c, d⟩ _ h1 h2 => by
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp_all
    have hd20 : Disjoint Q2 Q0 := Finset.disjoint_filter.mpr fun ⟨c, d⟩ _ h1 h2 => by
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
    have hd10 : Disjoint Q1 Q0 := Finset.disjoint_filter.mpr fun ⟨c, d⟩ _ h1 h2 => by
      rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp_all
    have hP_union : P = Q2 ∪ Q1 ∪ Q0 := by
      ext ⟨c, d⟩
      simp only [Q2, Q1, Q0, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hP_m
        have hcd : c ≠ d := (Finset.mem_filter.mp hP_m).2
        by_cases hca : c = a
        · subst hca; by_cases hdb : d = b
          · exact Or.inl (Or.inl ⟨hP_m, Or.inl ⟨rfl, hdb⟩⟩)
          · exact Or.inl (Or.inr ⟨hP_m, Or.inl ⟨rfl, hdb⟩⟩)
        · by_cases hcb : c = b
          · subst hcb; by_cases hda : d = a
            · exact Or.inl (Or.inl ⟨hP_m, Or.inr ⟨rfl, hda⟩⟩)
            · exact Or.inl (Or.inr ⟨hP_m, Or.inr (Or.inl ⟨rfl, hda⟩)⟩)
          · by_cases hda : d = a
            · exact Or.inl (Or.inr ⟨hP_m, Or.inr (Or.inr (Or.inl ⟨hda, hcb⟩))⟩)
            · by_cases hdb : d = b
              · exact Or.inl (Or.inr ⟨hP_m, Or.inr (Or.inr (Or.inr ⟨hdb, hca⟩))⟩)
              · exact Or.inr ⟨hP_m, hca, hcb, hda, hdb⟩
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hQ2_card : Q2.card = 2 := by
      have hEq : Q2 = {(a, b), (b, a)} := by
        ext ⟨c, d⟩; simp only [Q2, P, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [hEq, Finset.card_pair (fun h => hab (Prod.mk.inj h).1)]
    let R : Finset (Fin n) := (Finset.univ.erase a).erase b
    have hR_card : R.card = n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      omega
    have hQ1_card : Q1.card = 4 * (n - 2) := by
      let S1 := R.image fun d => (a, d)
      let S2 := R.image fun d => (b, d)
      let S3 := R.image fun c => (c, a)
      let S4 := R.image fun c => (c, b)
      have hEq : Q1 = S1 ∪ S2 ∪ S3 ∪ S4 := by
        ext ⟨c, d⟩
        simp only [Q1, P, S1, S2, S3, S4, R, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true, Finset.mem_union, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
        constructor
        · rintro ⟨hcd, h⟩
          rcases h with ⟨hc, hdb⟩ | ⟨hc, hda⟩ | ⟨hd, hcb⟩ | ⟨hd, hca⟩
          · subst hc; exact Or.inl (Or.inl (Or.inl ⟨d, ⟨hdb, hcd.symm⟩, rfl, rfl⟩))
          · subst hc; exact Or.inl (Or.inl (Or.inr ⟨d, ⟨hcd.symm, hda⟩, rfl, rfl⟩))
          · subst hd; exact Or.inl (Or.inr ⟨c, ⟨hcb, hcd⟩, rfl, rfl⟩)
          · subst hd; exact Or.inr ⟨c, ⟨hcd, hca⟩, rfl, rfl⟩
        · rintro (((⟨x, ⟨hxb, hxa⟩, rfl, rfl⟩ | ⟨x, ⟨hxb, hxa⟩, rfl, rfl⟩) |
            ⟨x, ⟨hxb, hxa⟩, rfl, rfl⟩) | ⟨x, ⟨hxb, hxa⟩, rfl, rfl⟩)
          · exact ⟨hxa.symm, Or.inl ⟨rfl, hxb⟩⟩
          · exact ⟨hxb.symm, Or.inr (Or.inl ⟨rfl, hxa⟩)⟩
          · exact ⟨hxa, Or.inr (Or.inr (Or.inl ⟨rfl, hxb⟩))⟩
          · exact ⟨hxb, Or.inr (Or.inr (Or.inr ⟨rfl, hxa⟩))⟩
      have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun p h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; exact hab (Prod.mk.inj h).1.symm
      have hd12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun p h12 h3 => by
        rcases Finset.mem_image.mp h3 with ⟨x, hx, rfl⟩
        have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
        have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        rcases Finset.mem_union.mp h12 with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩; exact hxa (Prod.mk.inj h).1.symm
        · rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; exact hxb (Prod.mk.inj h).1.symm
      have hd123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := Finset.disjoint_left.mpr fun p h123 h4 => by
        rcases Finset.mem_image.mp h4 with ⟨x, hx, rfl⟩
        have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
        have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        rcases Finset.mem_union.mp h123 with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩; exact hxa (Prod.mk.inj h).1.symm
          · rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; exact hxb (Prod.mk.inj h).1.symm
        · rcases Finset.mem_image.mp h3 with ⟨_, _, h⟩; exact hab (Prod.mk.inj h).2
      rw [hEq, Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3,
        Finset.card_union_of_disjoint hd12,
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hR_card]
      omega
    have hQ0_card : Q0.card = (n - 2) * (n - 3) := by
      have hEq : Q0 = R.biUnion fun c =>
          (R.erase c).map ⟨fun d => (c, d), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        ext ⟨c, d⟩
        simp only [Q0, P, R, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
          Finset.mem_biUnion, Finset.mem_map, Finset.mem_erase]
        constructor
        · rintro ⟨hcd, hca, hcb, hda, hdb⟩
          exact ⟨c, ⟨hcb, hca⟩, d, ⟨hcd.symm, hdb, hda⟩, rfl⟩
        · rintro ⟨c', ⟨hcb, hca⟩, d', ⟨hdc, hdb, hda⟩, h⟩
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact ⟨hdc.symm, hca, hcb, hda, hdb⟩
      rw [hEq, Finset.card_biUnion]
      · have hterm : ∀ c ∈ R,
            ((R.erase c).map ⟨fun d => (c, d), fun _ _ h => (Prod.mk.inj h).2⟩).card = n - 3 :=
          fun c hc => by
            rw [Finset.card_map, Finset.card_erase_of_mem hc, hR_card]; omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hR_card]
      · intro c₁ _ c₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
        intro p h1 h2
        rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩
        exact hne (Prod.mk.inj h).1.symm
    conv_lhs => rw [hP_union]
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd20, hd10⟩),
      Finset.sum_union hd21,
      Finset.sum_congr rfl hQ2_val, Finset.sum_const, hQ2_card, nsmul_eq_mul,
      Finset.sum_congr rfl hQ1_val, Finset.sum_const, hQ1_card, nsmul_eq_mul,
      Finset.sum_congr rfl hQ0_val, Finset.sum_const, hQ0_card, nsmul_eq_mul]
    push_cast; ring
  have htr_sq : (uStat n H * uStat n H * tensorPowerState n ω).trace =
      ((((n : ℝ) * ((n : ℝ) - 1))⁻¹ : ℝ) : ℂ) *
        ((2 : ℂ) * (H * H * (ω ⊗ₖ ω)).trace +
         (4 * (((n - 2 : ℕ) : ℂ))) * (uStatMarginal H ω * uStatMarginal H ω * ω).trace +
         ((((n - 2 : ℕ) : ℂ)) * (((n - 3 : ℕ) : ℂ))) * (H * (ω ⊗ₖ ω)).trace ^ 2) := by
    simp only [uStat, hsum_P, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul,
      Finset.mul_sum, trace_smul, trace_sum, smul_eq_mul]
    have hsum_eq : (∑ p ∈ P, ∑ q ∈ P,
          (embedTwoCopy n p.1 p.2 H * embedTwoCopy n q.1 q.2 H * tensorPowerState n ω).trace) =
        ((n * (n - 1) : ℕ) : ℂ) *
          ((2 : ℂ) * (H * H * (ω ⊗ₖ ω)).trace +
           (4 * (((n - 2 : ℕ) : ℂ))) * (uStatMarginal H ω * uStatMarginal H ω * ω).trace +
           ((((n - 2 : ℕ) : ℂ)) * (((n - 3 : ℕ) : ℂ))) * (H * (ω ⊗ₖ ω)).trace ^ 2) := by
      rw [Finset.sum_congr rfl hrow_tr, Finset.sum_const, hP_card, nsmul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [hsum_eq, ← mul_assoc, ← mul_assoc]
    have hn_ne : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hcancel : ((((n : ℝ) * ((n : ℝ) - 1))⁻¹ : ℝ) : ℂ) *
        ((((n : ℝ) * ((n : ℝ) - 1))⁻¹ : ℝ) : ℂ) * ((n * (n - 1) : ℕ) : ℂ) =
        ((((n : ℝ) * ((n : ℝ) - 1))⁻¹ : ℝ) : ℂ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hc : (n : ℂ) * ((n : ℂ) - 1) = (((n : ℝ) * ((n : ℝ) - 1) : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hn_ne, Complex.ofReal_one, mul_one]
    rw [hcancel]
  -- Since H and ω ⊗ₖ ω are Hermitian, Tr(H (ω ⊗ₖ ω)) is real, so Re(Tr(H (ω⊗ω))²) = μ²
  have hreal_μ : (H * (ω ⊗ₖ ω)).trace = (μ : ℂ) := by
    have hω2H : (ω ⊗ₖ ω).IsHermitian := (hω.posSemidef.kronecker hω.posSemidef).isHermitian
    have hstar : star (H * (ω ⊗ₖ ω)).trace = (H * (ω ⊗ₖ ω)).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, hH.eq, hω2H.eq, Matrix.trace_mul_comm]
    exact Complex.ext rfl (by
      have him := congrArg Complex.im hstar
      simp only [Complex.star_def, Complex.conj_im] at him
      simp only [Complex.ofReal_im]; linarith)
  have hre_sq : (uStat n H * uStat n H * tensorPowerState n ω).trace.re =
      ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
        (2 * (H * H * (ω ⊗ₖ ω)).trace.re +
         4 * ((n - 2 : ℕ) : ℝ) * (uStatMarginal H ω * uStatMarginal H ω * ω).trace.re +
         ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) * μ ^ 2) := by
    have hre := congrArg Complex.re htr_sq
    rw [hreal_μ] at hre
    have hc0 : (2 : ℂ) = ((2 : ℝ) : ℂ) := rfl
    have hc1 : (4 * (((n - 2 : ℕ) : ℂ))) = ((4 * ((n - 2 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    have hc2 : (((n - 2 : ℕ) : ℂ) * ((n - 3 : ℕ) : ℂ)) =
        ((((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    have hc3 : ((μ : ℂ) ^ 2) = ((μ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hc0, hc1, hc2, hc3] at hre
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hre
    exact hre
  rw [hre_sq]
  have hprod_eq : (((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)) =
      ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
    rcases eq_or_lt_of_le hn with rfl | h3
    · norm_num
    · rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 3 ≤ n)]; norm_num
  have hcast2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub hn]; norm_num
  rw [hprod_eq, hcast2]
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hnm1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hn0, hnm1]
  ring

/-- Shift-invariance upper bound on the linear variance term: for any `c : ℝ`,
`Re Tr(g_H(ω)² ω) - μ² ≤ Re Tr((g_H(ω) - c I)² ω)`. -/
theorem uStat_marginal_shift_var_le {γ : Type*} [Fintype γ] [DecidableEq γ]
    {H : Matrix (γ × γ) (γ × γ) ℂ} (hH : H.IsHermitian)
    {ω : Matrix γ γ ℂ} (hω : IsDensityMatrix ω) (c : ℝ) :
    (uStatMarginal H ω * uStatMarginal H ω * ω).trace.re - (H * (ω ⊗ₖ ω)).trace.re ^ 2 ≤
      ((uStatMarginal H ω - (c : ℂ) • (1 : Matrix γ γ ℂ)) *
        (uStatMarginal H ω - (c : ℂ) • (1 : Matrix γ γ ℂ)) * ω).trace.re := by
  set G := uStatMarginal H ω
  set μ := (H * (ω ⊗ₖ ω)).trace.re
  have htrG : (G * ω).trace.re = μ := by rw [trace_uStatMarginal_mul]
  have hexp : ((G - (c : ℂ) • (1 : Matrix γ γ ℂ)) *
        (G - (c : ℂ) • (1 : Matrix γ γ ℂ)) * ω).trace.re =
      (G * G * ω).trace.re - 2 * c * μ + c ^ 2 := by
    have hmul : (G - (c : ℂ) • (1 : Matrix γ γ ℂ)) * (G - (c : ℂ) • (1 : Matrix γ γ ℂ)) * ω =
        G * G * ω - ((2 * c : ℝ) : ℂ) • (G * ω) + ((c ^ 2 : ℝ) : ℂ) • ω := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hmul, trace_add, trace_sub, trace_smul, trace_smul, hω.trace_eq_one]
    simp only [Complex.add_re, Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, mul_one, htrG]
  rw [hexp]
  have _ := hH
  nlinarith [sq_nonneg (c - μ)]

end UStat

end

end Papers.arxiv_2209_02240
