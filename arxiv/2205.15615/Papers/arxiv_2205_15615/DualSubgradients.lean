module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixiang Ren, Xianxin Song, Yuan Fang, Ling
   Qiu, Jie Xu, "Fundamental CRB-Rate Tradeoff in Multi-antenna Multicast Channel with ISAC",
   arXiv:2205.15615 (v1), https://arxiv.org/abs/2205.15615. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2205_15615.LagrangeDuality
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Dual Function Evaluation, Trace-Inverse Diagonal Bound, and Dual Subgradients

This module establishes the trace-inverse diagonal lower bound for positive-definite matrices,
closed-form evaluation of the dual objective `dualFun`, and subgradients of the reduced dual
objective and minimum-eigenvalue constraint under standard Lean axioms.

## Main declarations

* `appendix_lemma_trace_inv_diag`: diagonal reciprocal lower bound `∑ (Re Bᵢᵢ)⁻¹ ≤ Re tr(B⁻¹)`
  for positive-definite `B` with equality characterization.
* `hermTraceInner_unitary_diag_trace_inv_lowerBound`,
  `MulticastISACChannel.dualFun_eq_of_lam1_zero`,
  `MulticastISACChannel.lagrangian_eq_dualFun_iff_of_lam1_zero`,
  `MulticastISACChannel.dualFun_eq_of_lam1_pos`,
  `MulticastISACChannel.dualFun_attained_iff_of_posDef`,
  `MulticastISACChannel.dualFun_tendsto_of_lam1_pos`,
  `MulticastISACChannel.not_attained_dualFun_of_not_posDef`: dual function evaluation in both
  `λ₁ = 0` and `λ₁ > 0` regimes, including rank-deficient `A(λ₂, μ)`.
* `dualSubgradPairing`, `MulticastISACChannel.expandMu`, `MulticastISACChannel.negDualReduced`,
  `MulticastISACChannel.dualObjSubgrad`, `MulticastISACChannel.subgradient_negDualFun_of_posDef`,
  `MulticastISACChannel.subgradient_negDualFun_of_lam1_zero_face`,
  `MulticastISACChannel.subgradient_nonneg_constraints`, `MulticastISACChannel.dualMatrixMinEig`,
  `MulticastISACChannel.dualMatrix_posSemidef_iff_minEig_nonneg`,
  `MulticastISACChannel.dualMatrix_posSemidef_iff_minEigVec_nonneg`,
  `MulticastISACChannel.exists_unit_eigenvector_minEig`,
  `MulticastISACChannel.lemma2_subgradient_dualMatrix`,
  `MulticastISACChannel.lemma2_subgradient_of_eigenvector`: reduced dual multiplier
  parameterization, `TauCeti.subdifferential` formulas for the reduced dual objective and linear
  constraints, and minimum-eigenvalue subgradients.

## Source correspondence

Corresponds to Sections III-B.1, III-B.2, and Appendix A of Zixiang Ren, Xianxin Song, Yuan Fang,
Ling Qiu, and Jie Xu, *Fundamental CRB-Rate Tradeoff in Multi-antenna Multicast Channel with ISAC*
(`arXiv:2205.15615v1`):
* Appendix A Lemma: `appendix_lemma_trace_inv_diag` (stated with
  `B ≻ 0` so that `B⁻¹` and the diagonal reciprocals `1 / b(i, i)` are well-defined where the
  source writes `B ⪰ 0`).
* Lemma 1: `MulticastISACChannel.dualFun_eq_of_lam1_zero`,
  `MulticastISACChannel.lagrangian_eq_dualFun_iff_of_lam1_zero`,
  `MulticastISACChannel.dualFun_eq_of_lam1_pos`,
  `MulticastISACChannel.dualFun_attained_iff_of_posDef`,
  `MulticastISACChannel.dualFun_tendsto_of_lam1_pos`,
  `MulticastISACChannel.not_attained_dualFun_of_not_posDef`.
* Section III-B.2 dual subgradients and Lemma 2 for `(D1.1)`:
  `MulticastISACChannel.dualObjSubgrad`,
  `MulticastISACChannel.subgradient_negDualFun_of_posDef`,
  `MulticastISACChannel.subgradient_negDualFun_of_lam1_zero_face`,
  `MulticastISACChannel.subgradient_nonneg_constraints`,
  `MulticastISACChannel.dualMatrix_posSemidef_iff_minEig_nonneg`,
  `MulticastISACChannel.dualMatrix_posSemidef_iff_minEigVec_nonneg`,
  `MulticastISACChannel.lemma2_subgradient_dualMatrix`,
  `MulticastISACChannel.lemma2_subgradient_of_eigenvector` (with eigenvector dimension `N_t` where
  Lemma 2 prints `ℂ^{N × 1}` and explicit unit-norm normalization `star v ⬝ᵥ v = 1` needed for the
  `-1` entry).

## Formalization Notes

* **Section III-B.2 dual subgradient at `λ₁ = 0`**: Section III-B.2 asserts a single subgradient
  formula across all `(λ₁, λ₂, {μ_k}) ∈ D`. When `λ₁ = 0` and `A(λ₂, μ) ≠ 0`, `-g` has empty
  `TauCeti.subdifferential` across the full dual cone (`errata_sec3b2_subgradient_lam1_zero` in
  `Simulations.lean`); restricted to the face `λ₁' = 0`, any PSD `S_x*` with `A S_x* = 0` is a
  valid face subgradient (`MulticastISACChannel.subgradient_negDualFun_of_lam1_zero_face`), and for
  `λ₁ > 0` with `A(λ₂, μ) ≻ 0` the full subgradient holds
  (`MulticastISACChannel.subgradient_negDualFun_of_posDef`).
-/

@[expose] public section

namespace Papers.arxiv_2205_15615

open Matrix Filter
open scoped ComplexOrder MatrixOrder Topology

private theorem unitary_mul_star_sub {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 := by
  simpa only [Unitary.coe_star] using Unitary.coe_mul_star_self U

private theorem unitary_star_mul_sub {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := by
  simpa only [Unitary.coe_star] using Unitary.coe_star_mul_self U

/-! ### 1. Trace-Inverse Diagonal Bound and Dual Function Evaluation -/

/-- For any positive-definite complex matrix `B`, `∑ i, (Re (B i i))⁻¹ ≤ Re (tr (B⁻¹))`, with
equality if and only if `B` is diagonal. -/
theorem appendix_lemma_trace_inv_diag {M : ℕ} {B : Matrix (Fin M) (Fin M) ℂ}
    (hB : B.PosDef) :
    ∑ i : Fin M, (B i i).re⁻¹ ≤ (B⁻¹).trace.re ∧
      (∑ i : Fin M, (B i i).re⁻¹ = (B⁻¹).trace.re ↔ B.IsDiag) :=
  ⟨hB.sum_inv_diag_le_trace_inv, hB.sum_inv_diag_eq_trace_inv_iff⟩

/-- Variational lower bound `2 √λ ∑ √dᵢ ≤ ⟨U diag(d) Uᴴ, S⟩ + λ Re(tr(S⁻¹))` for any unitary
`U`, nonnegative diagonal entries `d`, positive definite `S`, and `λ > 0`, with strict inequality
whenever some eigenvalue vanishes. -/
theorem hermTraceInner_unitary_diag_trace_inv_lowerBound {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {d : n → ℝ} (hd : ∀ i, 0 ≤ d i)
    {S : Matrix n n ℂ} (hS : S.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    let A : Matrix n n ℂ :=
      (U : Matrix n n ℂ) * diagonal (fun i ↦ (d i : ℂ)) * star (U : Matrix n n ℂ)
    2 * Real.sqrt lam * ∑ i : n, Real.sqrt (d i) ≤
        Matrix.hermTraceInner A S + lam * (S⁻¹).trace.re ∧
      ((∃ i₀ : n, d i₀ = 0) →
        2 * Real.sqrt lam * ∑ i : n, Real.sqrt (d i) <
          Matrix.hermTraceInner A S + lam * (S⁻¹).trace.re) := by
  intro A
  let Um : Matrix n n ℂ := U
  let T : Matrix n n ℂ := star Um * S * Um
  have hU : IsUnit Um := Unitary.isUnit_coe
  have hT : T.PosDef := (Matrix.IsUnit.posDef_star_left_conjugate_iff hU).mpr hS
  have hAS : Matrix.hermTraceInner A S = ∑ i : n, d i * (T i i).re := by
    have hcyc : (A * S).trace = (diagonal (fun i ↦ (d i : ℂ)) * T).trace := by
      calc
        ((Um * diagonal (fun i ↦ (d i : ℂ)) * star Um) * S).trace
          = (Um * (diagonal (fun i ↦ (d i : ℂ)) * (star Um * S))).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((diagonal (fun i ↦ (d i : ℂ)) * (star Um * S)) * Um).trace :=
            trace_mul_comm _ _
        _ = (diagonal (fun i ↦ (d i : ℂ)) * T).trace := by
            dsimp only [T]; simp only [Matrix.mul_assoc]
    rw [Matrix.hermTraceInner_def, hcyc, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.diag_apply, diagonal_mul]
  have hT_inv : T⁻¹ = star Um * S⁻¹ * Um := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [T]
    calc
      (star Um * S * Um) * (star Um * S⁻¹ * Um)
        = star Um * S * (Um * star Um) * S⁻¹ * Um := by simp only [Matrix.mul_assoc]
      _ = star Um * (S * S⁻¹) * Um := by
          dsimp only [Um]
          rw [unitary_mul_star_sub, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          dsimp only [Um]
          rw [Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det S).mp hS.isUnit), Matrix.mul_one,
            unitary_star_mul_sub]
  have hSinv : (S⁻¹).trace.re = ∑ i : n, (T⁻¹ i i).re := by
    have hcyc : (star Um * S⁻¹ * Um).trace = (S⁻¹).trace := by
      calc
        (star Um * S⁻¹ * Um).trace = (star Um * (S⁻¹ * Um)).trace := by
            simp only [Matrix.mul_assoc]
        _ = (S⁻¹ * Um * star Um).trace := trace_mul_comm _ _
        _ = (S⁻¹ * (Um * star Um)).trace := by simp only [Matrix.mul_assoc]
        _ = (S⁻¹).trace := by
            dsimp only [Um]
            rw [unitary_mul_star_sub, Matrix.mul_one]
    rw [← hcyc, ← hT_inv, Matrix.trace, Complex.re_sum]
    rfl
  have hterm_le (i : n) :
      2 * Real.sqrt lam * Real.sqrt (d i) ≤ d i * (T i i).re + lam * (T⁻¹ i i).re := by
    have ht_pos : 0 < (T i i).re := (RCLike.pos_iff.mp hT.diag_pos).1
    have hinv_ge := mul_le_mul_of_nonneg_left (hT.inv_diag_ge_inv i) hlam.le
    simp only [RCLike.re_to_complex] at hinv_ge
    have ha_nn : 0 ≤ d i := hd i
    have ham : 2 * Real.sqrt lam * Real.sqrt (d i) ≤
        d i * (T i i).re + lam * (T i i).re⁻¹ := by
      have hsq : 0 ≤ (Real.sqrt (d i) * Real.sqrt (T i i).re -
          Real.sqrt lam / Real.sqrt (T i i).re) ^ 2 := sq_nonneg _
      have ht0 : Real.sqrt (T i i).re ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
      have h1 : (Real.sqrt (d i) * Real.sqrt (T i i).re) ^ 2 = d i * (T i i).re := by
        rw [mul_pow, Real.sq_sqrt ha_nn, Real.sq_sqrt ht_pos.le]
      have h2 : (Real.sqrt lam / Real.sqrt (T i i).re) ^ 2 = lam * (T i i).re⁻¹ := by
        rw [div_pow, Real.sq_sqrt hlam.le, Real.sq_sqrt ht_pos.le, div_eq_mul_inv]
      have h3 : 2 * (Real.sqrt (d i) * Real.sqrt (T i i).re) *
            (Real.sqrt lam / Real.sqrt (T i i).re) =
          2 * Real.sqrt lam * Real.sqrt (d i) := by
        rw [mul_assoc, mul_assoc, mul_div_cancel₀ _ ht0]
        ring
      rw [sub_sq, h1, h2, h3] at hsq
      linarith
    linarith
  have hsum_le :
      2 * Real.sqrt lam * ∑ i : n, Real.sqrt (d i) ≤
        Matrix.hermTraceInner A S + lam * (S⁻¹).trace.re := by
    rw [hAS, hSinv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hterm_le i
  refine ⟨hsum_le, ?_⟩
  rintro ⟨i₀, hi₀⟩
  have hstrict_i₀ :
      2 * Real.sqrt lam * Real.sqrt (d i₀) < d i₀ * (T i₀ i₀).re + lam * (T⁻¹ i₀ i₀).re := by
    have ht_inv_pos : 0 < (T⁻¹ i₀ i₀).re := (RCLike.pos_iff.mp hT.inv.diag_pos).1
    rw [hi₀, Real.sqrt_zero, mul_zero, zero_mul, zero_add]
    exact mul_pos hlam ht_inv_pos
  rw [hAS, hSinv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum (fun i _ ↦ hterm_le i) ⟨i₀, Finset.mem_univ i₀, hstrict_i₀⟩

private theorem spectralTraceInv_lowerBound_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A S : Matrix n n ℂ} (hA : A.PosSemidef) (hS : S.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    2 * Real.sqrt lam * ∑ i : n, Real.sqrt (hA.1.eigenvalues i) ≤
        Matrix.hermTraceInner A S + lam * (S⁻¹).trace.re ∧
      (¬ A.PosDef →
        2 * Real.sqrt lam * ∑ i : n, Real.sqrt (hA.1.eigenvalues i) <
          Matrix.hermTraceInner A S + lam * (S⁻¹).trace.re) := by
  have hspec : A = (hA.1.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i ↦ (hA.1.eigenvalues i : ℂ)) *
      star (hA.1.eigenvectorUnitary : Matrix n n ℂ) := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.1.spectral_theorem
  have hmain := hermTraceInner_unitary_diag_trace_inv_lowerBound
    hA.1.eigenvectorUnitary hA.eigenvalues_nonneg hS hlam
  dsimp only at hmain
  rw [← hspec] at hmain
  refine ⟨hmain.1, fun hnotpd ↦ hmain.2 ?_⟩
  by_contra! hall
  apply hnotpd
  rw [hA.1.posDef_iff_eigenvalues_pos]
  exact fun i ↦ lt_of_le_of_ne (hA.eigenvalues_nonneg i) (hall i).symm

namespace MulticastISACChannel

/-- When `λ₁ = 0`, `∑ μ = 1`, and `A(λ₂, μ) ⪰ 0`, the dual function equals `-λ₂ P`. -/
theorem dualFun_eq_of_lam1_zero (ch : MulticastISACChannel)
    (Γbar lam2 : ℝ) {mu : Fin ch.numUsers → ℝ}
    (hsum : ∑ k : Fin ch.numUsers, mu k = 1) (hA : (ch.dualMatrix lam2 mu).PosSemidef) :
    ch.dualFun Γbar 0 lam2 mu = -lam2 * ch.power := by
  rw [dualFun_def]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    let C : ℝ := |Matrix.hermTraceInner (ch.dualMatrix lam2 mu) 1| + 1
    let eps : ℝ := δ / C
    have hC_pos : 0 < C := by positivity
    have heps_pos : 0 < eps := div_pos hδ hC_pos
    let Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ := eps • 1
    have hSx_pd : Sx.PosDef := Matrix.PosDef.one.smul heps_pos
    have hbdd := (ch.bddBelow_lagrangian_iff Γbar 0 lam2 le_rfl mu).mpr ⟨hsum, hA⟩
    have hle : ch.dualFun Γbar 0 lam2 mu ≤ ch.lagrangian Γbar Sx 0 0 lam2 mu :=
      csInf_le hbdd ⟨(Sx, 0), ⟨hSx_pd, Set.mem_univ _⟩, rfl⟩
    rw [dualFun_def] at hle
    have hlag : ch.lagrangian Γbar Sx 0 0 lam2 mu =
        eps * Matrix.hermTraceInner (ch.dualMatrix lam2 mu) 1 - lam2 * ch.power := by
      rw [lagrangian_def, hsum, sub_self, mul_zero, zero_add, zero_mul, add_zero, zero_mul,
        sub_zero]
      dsimp only [Sx]
      rw [Matrix.hermTraceInner_smul_right]
    have htr_lt : eps * Matrix.hermTraceInner (ch.dualMatrix lam2 mu) 1 < δ := by
      calc
        eps * Matrix.hermTraceInner (ch.dualMatrix lam2 mu) 1
            ≤ eps * |Matrix.hermTraceInner (ch.dualMatrix lam2 mu) 1| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) heps_pos.le
        _ < eps * C := by
              refine mul_lt_mul_of_pos_left ?_ heps_pos
              dsimp only [C]; linarith
        _ = δ := div_mul_cancel₀ _ hC_pos.ne'
    linarith
  · refine le_csInf ⟨ch.lagrangian Γbar 1 0 0 lam2 mu,
      ⟨(1, 0), ⟨Matrix.PosDef.one, Set.mem_univ _⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨Sx, t⟩, ⟨hSx, _⟩, rfl⟩
    dsimp only
    rw [lagrangian_def, hsum, sub_self, mul_zero, zero_add, zero_mul, add_zero, zero_mul,
      sub_zero]
    have hnn := hA.hermTraceInner_nonneg hSx.posSemidef
    linarith

/-- When `∑ μ = 1` and `A(λ₂, μ) ⪰ 0`, a positive semidefinite matrix `Sx` attains the `λ₁ = 0`
dual minimum value if and only if `A(λ₂, μ) * Sx = 0`. -/
theorem lagrangian_eq_dualFun_iff_of_lam1_zero (ch : MulticastISACChannel)
    (Γbar lam2 : ℝ) {mu : Fin ch.numUsers → ℝ}
    (hsum : ∑ k : Fin ch.numUsers, mu k = 1) (hA : (ch.dualMatrix lam2 mu).PosSemidef)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : Sx.PosSemidef) (t : ℝ) :
    ch.lagrangian Γbar Sx t 0 lam2 mu = ch.dualFun Γbar 0 lam2 mu ↔
      ch.dualMatrix lam2 mu * Sx = 0 := by
  rw [ch.dualFun_eq_of_lam1_zero Γbar lam2 hsum hA, lagrangian_def, hsum, sub_self, mul_zero,
    zero_add, zero_mul, add_zero, zero_mul, sub_zero]
  rw [← hA.hermTraceInner_eq_zero_iff_mul_eq_zero hSx]
  constructor <;> intro h <;> linarith

private noncomputable def dualApproxCov {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (lam1 eps : ℝ) : Matrix n n ℂ :=
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let d : n → ℝ := fun i ↦
    if 0 < hA.eigenvalues i then Real.sqrt lam1 / Real.sqrt (hA.eigenvalues i) else eps⁻¹
  U * diagonal (fun i ↦ (d i : ℂ)) * star U

private lemma dualApproxCov_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {lam1 eps : ℝ} (hlam1 : 0 < lam1) (heps : 0 < eps) :
    (dualApproxCov A hA lam1 eps).PosDef := by
  refine posDef_unitary_conj_diagonal hA.eigenvectorUnitary fun i ↦ ?_
  split_ifs with ha
  · exact div_pos (Real.sqrt_pos.mpr hlam1) (Real.sqrt_pos.mpr ha)
  · exact inv_pos.mpr heps

private lemma dualApproxCov_obj {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hA_psd : A.PosSemidef) {lam1 eps : ℝ} (hlam1 : 0 < lam1) (heps : 0 < eps) :
    Matrix.hermTraceInner A (dualApproxCov A hA lam1 eps) +
        lam1 * ((dualApproxCov A hA lam1 eps)⁻¹).trace.re =
      2 * Real.sqrt lam1 * ∑ i : n, Real.sqrt (hA.eigenvalues i) +
        ((Finset.univ.filter fun i : n ↦ hA.eigenvalues i = 0).card : ℝ) * (lam1 * eps) := by
  let d : n → ℝ := fun i ↦
    if 0 < hA.eigenvalues i then Real.sqrt lam1 / Real.sqrt (hA.eigenvalues i) else eps⁻¹
  have hd_pos : ∀ i, 0 < d i := fun i ↦ by
    dsimp only [d]
    split_ifs with ha
    · exact div_pos (Real.sqrt_pos.mpr hlam1) (Real.sqrt_pos.mpr ha)
    · exact inv_pos.mpr heps
  have htrA : Matrix.hermTraceInner A (dualApproxCov A hA lam1 eps) =
      ∑ i : n, hA.eigenvalues i * d i :=
    hermTraceInner_hermitian_mul_diag hA d
  have hinv : ((dualApproxCov A hA lam1 eps)⁻¹).trace.re = ∑ i : n, (d i)⁻¹ :=
    trace_inv_unitary_conj_diagonal hA.eigenvectorUnitary hd_pos
  rw [htrA, hinv, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hterm (i : n) :
      hA.eigenvalues i * d i + lam1 * (d i)⁻¹ =
        2 * Real.sqrt lam1 * Real.sqrt (hA.eigenvalues i) +
          if hA.eigenvalues i = 0 then lam1 * eps else 0 := by
    by_cases ha : 0 < hA.eigenvalues i
    · have hne : hA.eigenvalues i ≠ 0 := ha.ne'
      have hsq : Real.sqrt (hA.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
      have hs1 : Real.sqrt lam1 ≠ 0 := (Real.sqrt_pos.mpr hlam1).ne'
      simp only [d, ha, ↓reduceIte, hne]
      calc
        hA.eigenvalues i * (Real.sqrt lam1 / Real.sqrt (hA.eigenvalues i)) +
            lam1 * (Real.sqrt lam1 / Real.sqrt (hA.eigenvalues i))⁻¹
          = (Real.sqrt (hA.eigenvalues i) * Real.sqrt (hA.eigenvalues i)) *
              (Real.sqrt lam1 / Real.sqrt (hA.eigenvalues i)) +
            (Real.sqrt lam1 * Real.sqrt lam1) *
              (Real.sqrt (hA.eigenvalues i) / Real.sqrt lam1) := by
            rw [Real.mul_self_sqrt ha.le, Real.mul_self_sqrt hlam1.le, inv_div]
        _ = 2 * Real.sqrt lam1 * Real.sqrt (hA.eigenvalues i) + 0 := by
            field_simp; ring
    · have ha0 : hA.eigenvalues i = 0 :=
        le_antisymm (not_lt.mp ha) (hA_psd.eigenvalues_nonneg i)
      simp only [d, ha, ↓reduceIte]
      simp only [ha0, ↓reduceIte, Real.sqrt_zero, zero_mul, mul_zero, zero_add, inv_inv]
  calc
    ∑ i : n, (hA.eigenvalues i * d i + lam1 * (d i)⁻¹)
      = ∑ i : n, (2 * Real.sqrt lam1 * Real.sqrt (hA.eigenvalues i) +
          if hA.eigenvalues i = 0 then lam1 * eps else 0) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = 2 * Real.sqrt lam1 * ∑ i : n, Real.sqrt (hA.eigenvalues i) +
          ((Finset.univ.filter fun i : n ↦ hA.eigenvalues i = 0).card : ℝ) * (lam1 * eps) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Closed-form value of `dualFun` for any `λ₁ > 0`, `∑ μ = 1`, and `A(λ₂, μ) ⪰ 0`, including
rank-deficient `A`. -/
theorem dualFun_eq_of_lam1_pos (ch : MulticastISACChannel)
    (Γbar : ℝ) {lam1 lam2 : ℝ} {mu : Fin ch.numUsers → ℝ}
    (hsum : ∑ k : Fin ch.numUsers, mu k = 1) (hA : (ch.dualMatrix lam2 mu).PosSemidef)
    (hlam1 : 0 < lam1) :
    ch.dualFun Γbar lam1 lam2 mu =
      2 * Real.sqrt lam1 * ∑ i : Fin ch.nt, Real.sqrt (hA.1.eigenvalues i) -
        lam1 * ch.crbTraceBound Γbar - lam2 * ch.power := by
  let target : ℝ :=
    2 * Real.sqrt lam1 * ∑ i : Fin ch.nt, Real.sqrt (hA.1.eigenvalues i) -
      lam1 * ch.crbTraceBound Γbar - lam2 * ch.power
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    let c₀ : ℝ :=
      ((Finset.univ.filter fun i : Fin ch.nt ↦ hA.1.eigenvalues i = 0).card : ℝ) * lam1
    have hc₀_nn : 0 ≤ c₀ := by positivity
    let eps : ℝ := δ / (c₀ + 1)
    have heps_pos : 0 < eps := div_pos hδ (by linarith)
    let Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ := dualApproxCov _ hA.1 lam1 eps
    have hSx_pd : Sx.PosDef := dualApproxCov_posDef hA.1 hlam1 heps_pos
    have hle := ch.dualFun_le_lagrangian Γbar hsum hA hlam1.le hSx_pd 0
    have hlag : ch.lagrangian Γbar Sx 0 lam1 lam2 mu = target + c₀ * eps := by
      rw [lagrangian_def, hsum, sub_self, mul_zero, zero_add]
      have hobj := dualApproxCov_obj hA.1 hA hlam1 heps_pos
      dsimp only [Sx] at hobj ⊢
      dsimp only [target, c₀]
      linarith
    have heps_lt : c₀ * eps < δ := by
      dsimp only [eps]
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  · rw [dualFun_def]
    refine le_csInf ⟨ch.lagrangian Γbar 1 0 lam1 lam2 mu,
      ⟨(1, 0), ⟨Matrix.PosDef.one, Set.mem_univ _⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨Sx, t⟩, ⟨hSx, _⟩, rfl⟩
    dsimp only
    rw [lagrangian_def, hsum, sub_self, mul_zero, zero_add]
    have hlb := (spectralTraceInv_lowerBound_posSemidef hA hSx hlam1).1
    linarith

/-- When `λ₁ > 0`, `∑ μ = 1`, and `A(λ₂, μ) ≻ 0`, a positive-definite `Sx` attains `dualFun`
if and only if `Sx = √λ₁ · A⁻¹/²`. -/
theorem dualFun_attained_iff_of_posDef (ch : MulticastISACChannel)
    (Γbar : ℝ) {lam1 lam2 : ℝ} {mu : Fin ch.numUsers → ℝ}
    (hsum : ∑ k : Fin ch.numUsers, mu k = 1) (hA : (ch.dualMatrix lam2 mu).PosDef)
    (hlam1 : 0 < lam1) {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : Sx.PosDef) (t : ℝ) :
    ch.lagrangian Γbar Sx t lam1 lam2 mu = ch.dualFun Γbar lam1 lam2 mu ↔
      Sx = Real.sqrt lam1 • hA.1.invSqrt := by
  rw [ch.dualFun_eq_of_lam1_pos Γbar hsum hA.posSemidef hlam1, lagrangian_def, hsum,
    sub_self, mul_zero, zero_add]
  have hiff := hA.spectralTraceInv_eq_iff hSx hlam1
  simp only [RCLike.re_to_complex, Matrix.hermTraceInner_def] at hiff ⊢
  constructor
  · intro heq
    exact hiff.mp (by linarith)
  · intro hS
    have h1 := hiff.mpr hS
    linarith

/-- For `λ₁ > 0`, `∑ μ = 1`, and `A(λ₂, μ) ⪰ 0`, the positive-definite spectral regularization
`Sx(ε)` satisfies `L(Sx(ε), 0, λ₁, λ₂, μ) → g(λ₁, λ₂, μ)` as `ε → 0⁺`. -/
theorem dualFun_tendsto_of_lam1_pos (ch : MulticastISACChannel)
    (Γbar : ℝ) {lam1 lam2 : ℝ} {mu : Fin ch.numUsers → ℝ}
    (hsum : ∑ k : Fin ch.numUsers, mu k = 1) (hA : (ch.dualMatrix lam2 mu).PosSemidef)
    (hlam1 : 0 < lam1) :
    let U : Matrix (Fin ch.nt) (Fin ch.nt) ℂ := hA.1.eigenvectorUnitary
    let α : Fin ch.nt → ℝ := hA.1.eigenvalues
    let SxApprox : ℝ → Matrix (Fin ch.nt) (Fin ch.nt) ℂ := fun ε ↦
      Real.sqrt lam1 • (U * diagonal (fun i ↦
        ((if 0 < α i then (Real.sqrt (α i))⁻¹ else (Real.sqrt lam1)⁻¹ * ε⁻¹ : ℝ) : ℂ)) *
        star U)
    (∀ ε : ℝ, 0 < ε → (SxApprox ε).PosDef) ∧
      Filter.Tendsto (fun ε ↦ ch.lagrangian Γbar (SxApprox ε) 0 lam1 lam2 mu)
        (𝓝[>] 0) (𝓝 (ch.dualFun Γbar lam1 lam2 mu)) := by
  intro U α SxApprox
  have hEq : ∀ {ε : ℝ}, 0 < ε → SxApprox ε = dualApproxCov _ hA.1 lam1 ε := fun {ε} heps ↦ by
    dsimp only [SxApprox, dualApproxCov, U, α]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 1; congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, diagonal_apply_eq, Complex.real_smul, ← Complex.ofReal_mul]
      congr 1
      split_ifs with ha
      · rw [div_eq_mul_inv]
      · have hs : Real.sqrt lam1 ≠ 0 := (Real.sqrt_pos.mpr hlam1).ne'
        field_simp [hs, heps.ne']
    · simp [hij]
  refine ⟨fun ε heps ↦ ?_, ?_⟩
  · rw [hEq heps]
    exact dualApproxCov_posDef hA.1 hlam1 heps
  · rw [ch.dualFun_eq_of_lam1_pos Γbar hsum hA hlam1]
    let c₀ : ℝ :=
      ((Finset.univ.filter fun i : Fin ch.nt ↦ hA.1.eigenvalues i = 0).card : ℝ) * lam1
    have h_ev :
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          ch.lagrangian Γbar (SxApprox ε) 0 lam1 lam2 mu =
            (2 * Real.sqrt lam1 * ∑ i : Fin ch.nt, Real.sqrt (hA.1.eigenvalues i) -
              lam1 * ch.crbTraceBound Γbar - lam2 * ch.power) + c₀ * ε := by
      filter_upwards [self_mem_nhdsWithin] with ε (heps : 0 < ε)
      rw [hEq heps, lagrangian_def, hsum, sub_self, mul_zero, zero_add,
        dualApproxCov_obj hA.1 hA hlam1 heps]
      dsimp only [c₀]
      ring
    rw [Filter.tendsto_congr' h_ev]
    have hlim : Filter.Tendsto
        (fun ε : ℝ ↦
          (2 * Real.sqrt lam1 * ∑ i : Fin ch.nt, Real.sqrt (hA.1.eigenvalues i) -
            lam1 * ch.crbTraceBound Γbar - lam2 * ch.power) + c₀ * ε)
        (𝓝 (0 : ℝ))
        (𝓝 ((2 * Real.sqrt lam1 * ∑ i : Fin ch.nt, Real.sqrt (hA.1.eigenvalues i) -
          lam1 * ch.crbTraceBound Γbar - lam2 * ch.power) + c₀ * (0 : ℝ))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
    rw [mul_zero, add_zero] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds

/-- When `λ₁ > 0`, `∑ μ = 1`, and `A(λ₂, μ) ⪰ 0` is not positive definite, no positive-definite
`Sx` attains `dualFun`. -/
theorem not_attained_dualFun_of_not_posDef (ch : MulticastISACChannel)
    (Γbar : ℝ) {lam1 lam2 : ℝ} {mu : Fin ch.numUsers → ℝ}
    (hsum : ∑ k : Fin ch.numUsers, mu k = 1) (hA : (ch.dualMatrix lam2 mu).PosSemidef)
    (hnot : ¬ (ch.dualMatrix lam2 mu).PosDef) (hlam1 : 0 < lam1)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : Sx.PosDef) (t : ℝ) :
    ch.dualFun Γbar lam1 lam2 mu < ch.lagrangian Γbar Sx t lam1 lam2 mu := by
  rw [ch.dualFun_eq_of_lam1_pos Γbar hsum hA hlam1, lagrangian_def, hsum, sub_self,
    mul_zero, zero_add]
  have hlt := (spectralTraceInv_lowerBound_posSemidef hA hSx hlam1).2 hnot
  linarith

end MulticastISACChannel

/-! ### 2. Reduced Dual Subgradients and Minimum-Eigenvalue Subgradient -/

/-- Standard Euclidean pairing on `(Fin m → ℝ) × ℝ × ℝ` used for dual problem subgradients. -/
noncomputable def dualSubgradPairing (m : ℕ) :
    ((Fin m → ℝ) × ℝ × ℝ) →ₗ[ℝ] ((Fin m → ℝ) × ℝ × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun x y ↦ (∑ j : Fin m, x.1 j * y.1 j) + x.2.1 * y.2.1 + x.2.2 * y.2.2)
    (fun x₁ x₂ y ↦ by
      simp only [Prod.fst_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, Prod.snd_add]
      ring)
    (fun r x y ↦ by
      simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
        Prod.smul_snd]
      ring)
    (fun x y₁ y₂ ↦ by
      simp only [Prod.fst_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, Prod.snd_add]
      ring)
    (fun r x y ↦ by
      simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Prod.smul_snd]
      have hsum : ∑ j : Fin m, x.1 j * (r * y.1 j) = r * ∑ j : Fin m, x.1 j * y.1 j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hsum]
      ring)

theorem dualSubgradPairing_apply (m : ℕ) (x y : (Fin m → ℝ) × ℝ × ℝ) :
    dualSubgradPairing m x y = (∑ j : Fin m, x.1 j * y.1 j) + x.2.1 * y.2.1 + x.2.2 * y.2.2 :=
  rfl

namespace MulticastISACChannel

/-- Expanded dual multiplier vector `μ = [μ_0, ..., μ_{K-2}, 1 - ∑_{j < K-1} μ_j]` obtained by
eliminating the simplex equality `∑ μ_k = 1`. -/
def expandMu (ch : MulticastISACChannel) (muRed : Fin (ch.numUsers - 1) → ℝ) :
    Fin ch.numUsers → ℝ :=
  fun k ↦ if h : k.1 < ch.numUsers - 1 then muRed ⟨k.1, h⟩
    else 1 - ∑ j : Fin (ch.numUsers - 1), muRed j

theorem expandMu_def (ch : MulticastISACChannel) (muRed : Fin (ch.numUsers - 1) → ℝ) :
    ch.expandMu muRed =
      fun k ↦ if h : k.1 < ch.numUsers - 1 then muRed ⟨k.1, h⟩
        else 1 - ∑ j : Fin (ch.numUsers - 1), muRed j :=
  rfl

theorem expandMu_castSucc (ch : MulticastISACChannel) (muRed : Fin (ch.numUsers - 1) → ℝ)
    (j : Fin (ch.numUsers - 1)) :
    ch.expandMu muRed ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ = muRed j := by
  rw [expandMu_def]
  simp [j.2]

theorem expandMu_last (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (muRed : Fin (ch.numUsers - 1) → ℝ) :
    ch.expandMu muRed ⟨ch.numUsers - 1, Nat.sub_lt hK zero_lt_one⟩ =
      1 - ∑ j : Fin (ch.numUsers - 1), muRed j := by
  rw [expandMu_def]
  simp

private theorem sum_erase_last_eq {K : ℕ} (hK : 0 < K) (g : Fin K → ℝ) :
    ∑ k ∈ Finset.univ.erase ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩, g k =
      ∑ j : Fin (K - 1), g ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ := by
  by_cases hK1 : K = 1
  · subst hK1
    have hL : ∑ k ∈ Finset.univ.erase ⟨1 - 1, Nat.sub_lt hK zero_lt_one⟩, g k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        exfalso
        exact (Finset.mem_erase.mp hk).1 (Fin.ext (by omega))
    have hR : ∑ j : Fin (1 - 1), g ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Fin.elim0 j
    exact hL.trans hR.symm
  · have hK2 : 1 < K := lt_of_le_of_ne hK (Ne.symm hK1)
    refine Finset.sum_nbij'
      (fun k ↦ ⟨min k.1 (K - 2), by omega⟩)
      (fun j ↦ ⟨j.1, by omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (Nat.ne_of_lt j.2), Finset.mem_univ _⟩)
      ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_erase] at hk
      ext
      dsimp only
      have hk_lt : k.1 < K := k.isLt
      have hk_ne : k.1 ≠ K - 1 := fun heq ↦ hk.1 (Fin.ext heq)
      omega
    · intro j _
      ext
      dsimp only
      have hj_lt : j.1 < K - 1 := j.2
      omega
    · intro k hk
      rw [Finset.mem_erase] at hk
      have hk_lt : k.1 < K := k.isLt
      have hk_ne : k.1 ≠ K - 1 := fun heq ↦ hk.1 (Fin.ext heq)
      congr 1
      ext
      dsimp only
      omega

theorem sum_expandMu (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (muRed : Fin (ch.numUsers - 1) → ℝ) :
    ∑ k : Fin ch.numUsers, ch.expandMu muRed k = 1 := by
  let kLast : Fin ch.numUsers := ⟨ch.numUsers - 1, Nat.sub_lt hK zero_lt_one⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kLast), expandMu_last ch hK,
    sum_erase_last_eq hK]
  have hinit :
      ∑ j : Fin (ch.numUsers - 1),
          ch.expandMu muRed ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ =
        ∑ j : Fin (ch.numUsers - 1), muRed j :=
    Finset.sum_congr rfl fun j _ ↦ ch.expandMu_castSucc muRed j
  rw [hinit]
  ring

theorem hermTraceInner_sum_expandMu_diff (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (muRed muRed' : Fin (ch.numUsers - 1) → ℝ) (M : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :
    ∑ k : Fin ch.numUsers, (ch.expandMu muRed' k - ch.expandMu muRed k) *
        Matrix.hermTraceInner (Matrix.vecMulVec (ch.h k) (star (ch.h k))) M =
      ∑ j : Fin (ch.numUsers - 1), (muRed' j - muRed j) *
        Matrix.hermTraceInner
          (Matrix.vecMulVec (ch.h ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩)
            (star (ch.h ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩)) -
           Matrix.vecMulVec (ch.h ⟨ch.numUsers - 1, Nat.sub_lt hK zero_lt_one⟩)
            (star (ch.h ⟨ch.numUsers - 1, Nat.sub_lt hK zero_lt_one⟩))) M := by
  let kLast : Fin ch.numUsers := ⟨ch.numUsers - 1, Nat.sub_lt hK zero_lt_one⟩
  let f : Fin ch.numUsers → ℝ := fun k ↦
    Matrix.hermTraceInner (Matrix.vecMulVec (ch.h k) (star (ch.h k))) M
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kLast)]
  have hsum_init :
      ∑ k ∈ Finset.univ.erase kLast,
          (ch.expandMu muRed' k - ch.expandMu muRed k) * f k =
        ∑ j : Fin (ch.numUsers - 1),
          (muRed' j - muRed j) * f ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ := by
    rw [sum_erase_last_eq hK]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ch.expandMu_castSucc, ch.expandMu_castSucc]
  rw [hsum_init, expandMu_last ch hK, expandMu_last ch hK]
  have hlast_eq :
      (1 - ∑ j : Fin (ch.numUsers - 1), muRed' j -
          (1 - ∑ j : Fin (ch.numUsers - 1), muRed j)) * f kLast =
        -(∑ j : Fin (ch.numUsers - 1), (muRed' j - muRed j) * f kLast) := by
    have hdiff :
        1 - ∑ j : Fin (ch.numUsers - 1), muRed' j -
            (1 - ∑ j : Fin (ch.numUsers - 1), muRed j) =
          -(∑ j : Fin (ch.numUsers - 1), (muRed' j - muRed j)) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [hdiff, neg_mul, Finset.sum_mul]
  rw [hlast_eq, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [f, kLast]
  rw [Matrix.hermTraceInner_sub_left]
  ring

/-- Extended-real negative dual function `-g` on `(μ_red, λ₁, λ₂)` restricted to its convex cone
domain `λ₁ ≥ 0 ∧ A(λ₂, μ) ⪰ 0`. -/
noncomputable def negDualReduced (ch : MulticastISACChannel)
    (Γbar : ℝ) (z : (Fin (ch.numUsers - 1) → ℝ) × ℝ × ℝ) : EReal := by
  classical
  exact if 0 ≤ z.2.1 ∧ (ch.dualMatrix z.2.2 (ch.expandMu z.1)).PosSemidef then
    ((-ch.dualFun Γbar z.2.1 z.2.2 (ch.expandMu z.1) : ℝ) : EReal)
  else ⊤

theorem negDualReduced_def (ch : MulticastISACChannel) (Γbar : ℝ)
    (z : (Fin (ch.numUsers - 1) → ℝ) × ℝ × ℝ)
    [Decidable (0 ≤ z.2.1 ∧ (ch.dualMatrix z.2.2 (ch.expandMu z.1)).PosSemidef)] :
    ch.negDualReduced Γbar z =
      if 0 ≤ z.2.1 ∧ (ch.dualMatrix z.2.2 (ch.expandMu z.1)).PosSemidef then
        ((-ch.dualFun Γbar z.2.1 z.2.2 (ch.expandMu z.1) : ℝ) : EReal)
      else ⊤ := by
  rw [negDualReduced]
  congr 1

/-- Subgradient vector `[tr((H_0 - H_{K-1}) S_x), ..., tr((H_{K-2} - H_{K-1}) S_x),`
`Γ - tr(S_x⁻¹), P - tr(S_x)]` of the convex negative dual function `-g`. -/
noncomputable def dualObjSubgrad (ch : MulticastISACChannel) (hK : 0 < ch.numUsers) (Γbar : ℝ)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) : (Fin (ch.numUsers - 1) → ℝ) × ℝ × ℝ :=
  let kLast : Fin ch.numUsers := ⟨ch.numUsers - 1, Nat.sub_lt hK zero_lt_one⟩
  (fun j ↦
    Matrix.hermTraceInner
      (Matrix.vecMulVec (ch.h ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩)
          (star (ch.h ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩)) -
        Matrix.vecMulVec (ch.h kLast) (star (ch.h kLast))) Sx,
    ch.crbTraceBound Γbar - (Sx⁻¹).trace.re, ch.power - ch.powerTrace Sx)

theorem dualObjSubgrad_def (ch : MulticastISACChannel) (hK : 0 < ch.numUsers) (Γbar : ℝ)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :
    ch.dualObjSubgrad hK Γbar Sx =
      (fun j ↦
        Matrix.hermTraceInner
          (Matrix.vecMulVec (ch.h ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩)
              (star (ch.h ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩)) -
            Matrix.vecMulVec (ch.h ⟨ch.numUsers - 1, Nat.sub_lt hK zero_lt_one⟩)
              (star (ch.h ⟨ch.numUsers - 1, Nat.sub_lt hK zero_lt_one⟩))) Sx,
        ch.crbTraceBound Γbar - (Sx⁻¹).trace.re, ch.power - ch.powerTrace Sx) :=
  rfl

private theorem lagrangian_sub_eq_pairing (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (Γbar : ℝ) (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ)
    (z z' : (Fin (ch.numUsers - 1) → ℝ) × ℝ × ℝ) :
    -ch.lagrangian Γbar Sx 0 z'.2.1 z'.2.2 (ch.expandMu z'.1) =
      -ch.lagrangian Γbar Sx 0 z.2.1 z.2.2 (ch.expandMu z.1) +
        dualSubgradPairing (ch.numUsers - 1) (z' - z) (ch.dualObjSubgrad hK Γbar Sx) := by
  have hL (x : (Fin (ch.numUsers - 1) → ℝ) × ℝ × ℝ) :
      -ch.lagrangian Γbar Sx 0 x.2.1 x.2.2 (ch.expandMu x.1) =
        ∑ k : Fin ch.numUsers, ch.expandMu x.1 k *
            Matrix.hermTraceInner (Matrix.vecMulVec (ch.h k) (star (ch.h k))) Sx +
          x.2.1 * (ch.crbTraceBound Γbar - (Sx⁻¹).trace.re) +
          x.2.2 * (ch.power - ch.powerTrace Sx) := by
    rw [lagrangian_def, ch.sum_expandMu hK, sub_self, mul_zero, zero_add,
      ch.hermTraceInner_dualMatrix]
    have hsum :
        ∑ k : Fin ch.numUsers, ch.expandMu x.1 k * ch.channelQuad Sx k =
          ∑ k : Fin ch.numUsers, ch.expandMu x.1 k *
            Matrix.hermTraceInner (Matrix.vecMulVec (ch.h k) (star (ch.h k))) Sx := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.hermTraceInner_comm, Matrix.hermTraceInner_def,
        ch.channelQuad_eq_trace_mul_vecMulVec]
    rw [hsum]
    ring
  rw [hL z', hL z, dualSubgradPairing_apply, dualObjSubgrad_def]
  simp only [Prod.fst_sub, Pi.sub_apply, Prod.snd_sub]
  have hdiff := ch.hermTraceInner_sum_expandMu_diff hK z.1 z'.1 Sx
  simp only [sub_mul, Finset.sum_sub_distrib] at hdiff ⊢
  linarith

/-- Whenever `λ₁ > 0` and `A(λ₂, μ) ≻ 0`, the unique minimizer `Sx* = √λ₁ · A⁻¹/²` yields a
`TauCeti.subdifferential` element of `negDualReduced`. -/
theorem subgradient_negDualFun_of_posDef (ch : MulticastISACChannel)
    (hK : 0 < ch.numUsers) (Γbar : ℝ)
    {muRed : Fin (ch.numUsers - 1) → ℝ} {lam1 lam2 : ℝ} (hlam1 : 0 < lam1)
    (hA : (ch.dualMatrix lam2 (ch.expandMu muRed)).PosDef) :
    let SxStar := Real.sqrt lam1 • hA.1.invSqrt
    ch.dualObjSubgrad hK Γbar SxStar ∈
      TauCeti.subdifferential (dualSubgradPairing (ch.numUsers - 1))
        (ch.negDualReduced Γbar) (muRed, lam1, lam2) := by
  classical
  intro SxStar
  let Ω : Set ((Fin (ch.numUsers - 1) → ℝ) × ℝ × ℝ) :=
    {z | 0 ≤ z.2.1 ∧ (ch.dualMatrix z.2.2 (ch.expandMu z.1)).PosSemidef}
  have hfun :
      ch.negDualReduced Γbar =
        fun z ↦ if z ∈ Ω then ((-ch.dualFun Γbar z.2.1 z.2.2 (ch.expandMu z.1) : ℝ) : EReal)
          else ⊤ := by
    ext z
    exact ch.negDualReduced_def Γbar z
  have hz : (muRed, lam1, lam2) ∈ Ω := ⟨hlam1.le, hA.posSemidef⟩
  rw [hfun, TauCeti.mem_subdifferential_ite_iff (dualSubgradPairing (ch.numUsers - 1)) hz]
  intro z' hz'
  have hSxStar_pd : SxStar.PosDef := hA.invSqrt_posDef.smul (Real.sqrt_pos.mpr hlam1)
  have hAtt :=
    (ch.dualFun_attained_iff_of_posDef Γbar (ch.sum_expandMu hK muRed) hA hlam1 hSxStar_pd 0).mpr
      rfl
  have hle' := ch.dualFun_le_lagrangian Γbar (ch.sum_expandMu hK z'.1) hz'.2 hz'.1
    hSxStar_pd 0
  have hpair := ch.lagrangian_sub_eq_pairing hK Γbar SxStar (muRed, lam1, lam2) z'
  linarith

/-- Boundary face subgradient at `λ₁ = 0`: restricted to `λ₁' = 0` and `A(λ₂', μ') ⪰ 0`, any
positive semidefinite `Sx*` in the nullspace of `A(λ₂, μ)` satisfies the `(μ_red, λ₂)`
subgradient inequality for `-g(0, λ₂, μ)`. -/
theorem subgradient_negDualFun_of_lam1_zero_face (ch : MulticastISACChannel)
    (hK : 0 < ch.numUsers) (Γbar : ℝ)
    {muRed : Fin (ch.numUsers - 1) → ℝ} {lam2 : ℝ}
    (hA : (ch.dualMatrix lam2 (ch.expandMu muRed)).PosSemidef)
    {SxStar : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : SxStar.PosSemidef)
    (hNull : ch.dualMatrix lam2 (ch.expandMu muRed) * SxStar = 0)
    {muRed' : Fin (ch.numUsers - 1) → ℝ} {lam2' : ℝ}
    (hA' : (ch.dualMatrix lam2' (ch.expandMu muRed')).PosSemidef) :
    -ch.dualFun Γbar 0 lam2 (ch.expandMu muRed) +
        dualSubgradPairing (ch.numUsers - 1)
          ((muRed', 0, lam2') - (muRed, 0, lam2)) (ch.dualObjSubgrad hK Γbar SxStar) ≤
      -ch.dualFun Γbar 0 lam2' (ch.expandMu muRed') := by
  have hAtt : ch.lagrangian Γbar SxStar 0 0 lam2 (ch.expandMu muRed) =
      ch.dualFun Γbar 0 lam2 (ch.expandMu muRed) :=
    (ch.lagrangian_eq_dualFun_iff_of_lam1_zero Γbar lam2 (ch.sum_expandMu hK muRed) hA
      hSx 0).mpr hNull
  have hle' : ch.dualFun Γbar 0 lam2' (ch.expandMu muRed') ≤
      ch.lagrangian Γbar SxStar 0 0 lam2' (ch.expandMu muRed') := by
    rw [ch.dualFun_eq_of_lam1_zero Γbar lam2' (ch.sum_expandMu hK muRed') hA',
      lagrangian_def, ch.sum_expandMu hK, sub_self, mul_zero, zero_add, zero_mul, add_zero,
      zero_mul, sub_zero]
    have hnn := hA'.hermTraceInner_nonneg hSx
    linarith
  have hpair := ch.lagrangian_sub_eq_pairing hK Γbar SxStar (muRed, 0, lam2) (muRed', 0, lam2')
  linarith

/-- Subgradients of the reduced dual nonnegativity and simplex constraints `-μ_j ≤ 0`, `-λ₁ ≤ 0`,
`-λ₂ ≤ 0`, and `∑_{j=0}^{K-2} μ_j - 1 ≤ 0`. -/
theorem subgradient_nonneg_constraints (ch : MulticastISACChannel)
    (z : (Fin (ch.numUsers - 1) → ℝ) × ℝ × ℝ) :
    (∀ j : Fin (ch.numUsers - 1),
      (-Pi.single j (1 : ℝ), (0 : ℝ), (0 : ℝ)) ∈
        TauCeti.subdifferential (dualSubgradPairing (ch.numUsers - 1))
          (fun x ↦ ((-x.1 j : ℝ) : EReal)) z) ∧
      ((0, -1, 0) ∈
        TauCeti.subdifferential (dualSubgradPairing (ch.numUsers - 1))
          (fun x ↦ ((-x.2.1 : ℝ) : EReal)) z) ∧
      ((0, 0, -1) ∈
        TauCeti.subdifferential (dualSubgradPairing (ch.numUsers - 1))
          (fun x ↦ ((-x.2.2 : ℝ) : EReal)) z) ∧
      (((fun _ ↦ 1), 0, 0) ∈
        TauCeti.subdifferential (dualSubgradPairing (ch.numUsers - 1))
          (fun x ↦ (((∑ j : Fin (ch.numUsers - 1), x.1 j) - 1 : ℝ) : EReal)) z) := by
  refine ⟨fun j ↦ ?_, ?_, ?_, ?_⟩
  · rw [TauCeti.mem_subdifferential_coe_iff]
    intro x'
    rw [dualSubgradPairing_apply]
    simp only [Prod.fst_sub, Pi.sub_apply, Pi.neg_apply, Pi.single_apply, mul_neg, mul_ite,
      mul_one, mul_zero, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Prod.snd_sub, add_zero]
    linarith
  · rw [TauCeti.mem_subdifferential_coe_iff]
    intro x'
    rw [dualSubgradPairing_apply]
    simp only [Prod.fst_sub, Pi.sub_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      zero_add, Prod.snd_sub, mul_neg, mul_one, add_zero]
    linarith
  · rw [TauCeti.mem_subdifferential_coe_iff]
    intro x'
    rw [dualSubgradPairing_apply]
    simp only [Prod.fst_sub, Pi.sub_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      zero_add, Prod.snd_sub, mul_neg, mul_one]
    linarith
  · rw [TauCeti.mem_subdifferential_coe_iff]
    intro x'
    rw [dualSubgradPairing_apply]
    simp only [Prod.fst_sub, Pi.sub_apply, mul_one, Prod.snd_sub, mul_zero, add_zero,
      Finset.sum_sub_distrib]
    linarith

/-- Minimum eigenvalue `λ_min(A(λ₂, μ))` of the Hermitian dual matrix `A(λ₂, μ)`. -/
noncomputable def dualMatrixMinEig (ch : MulticastISACChannel) (hNt : 0 < ch.nt)
    (lam2 : ℝ) (mu : Fin ch.numUsers → ℝ) : ℝ :=
  Finset.inf' Finset.univ ⟨⟨0, hNt⟩, Finset.mem_univ _⟩
    (ch.dualMatrix_isHermitian lam2 mu).eigenvalues

theorem dualMatrixMinEig_def (ch : MulticastISACChannel) (hNt : 0 < ch.nt)
    (lam2 : ℝ) (mu : Fin ch.numUsers → ℝ) :
    ch.dualMatrixMinEig hNt lam2 mu =
      Finset.inf' Finset.univ ⟨⟨0, hNt⟩, Finset.mem_univ _⟩
        (ch.dualMatrix_isHermitian lam2 mu).eigenvalues :=
  rfl

theorem dualMatrix_posSemidef_iff_minEig_nonneg (ch : MulticastISACChannel) (hNt : 0 < ch.nt)
    (lam2 : ℝ) (mu : Fin ch.numUsers → ℝ) :
    (ch.dualMatrix lam2 mu).PosSemidef ↔ 0 ≤ ch.dualMatrixMinEig hNt lam2 mu := by
  rw [(ch.dualMatrix_isHermitian lam2 mu).posSemidef_iff_eigenvalues_nonneg, dualMatrixMinEig_def,
    Finset.le_inf'_iff ⟨⟨0, hNt⟩, Finset.mem_univ _⟩]
  exact ⟨fun h i _ ↦ h i, fun h i ↦ h i (Finset.mem_univ i)⟩

/-- For any unit eigenvector `v` of `A(λ₂, μ)` attaining `dualMatrixMinEig`, positive
semidefiniteness of `A(λ₂, μ)` is equivalent to `0 ≤ Re (v^H A(λ₂, μ) v)`. -/
theorem dualMatrix_posSemidef_iff_minEigVec_nonneg (ch : MulticastISACChannel) (hNt : 0 < ch.nt)
    (lam2 : ℝ) (mu : Fin ch.numUsers → ℝ) {v : Fin ch.nt → ℂ} (hv : star v ⬝ᵥ v = 1)
    (hv_eig : ch.dualMatrix lam2 mu *ᵥ v = (ch.dualMatrixMinEig hNt lam2 mu : ℂ) • v) :
    (ch.dualMatrix lam2 mu).PosSemidef ↔
      0 ≤ (star v ⬝ᵥ (ch.dualMatrix lam2 mu *ᵥ v)).re := by
  have hv_re :
      (star v ⬝ᵥ (ch.dualMatrix lam2 mu *ᵥ v)).re = ch.dualMatrixMinEig hNt lam2 mu := by
    rw [hv_eig, dotProduct_smul, hv, smul_eq_mul, mul_one, Complex.ofReal_re]
  rw [hv_re, ch.dualMatrix_posSemidef_iff_minEig_nonneg hNt lam2 mu]

theorem dualMatrixMinEig_le_re_dotProduct (ch : MulticastISACChannel) (hNt : 0 < ch.nt)
    (lam2 : ℝ) (mu : Fin ch.numUsers → ℝ) {v : Fin ch.nt → ℂ} (hv : star v ⬝ᵥ v = 1) :
    ch.dualMatrixMinEig hNt lam2 mu ≤ (star v ⬝ᵥ (ch.dualMatrix lam2 mu *ᵥ v)).re := by
  have hA := ch.dualMatrix_isHermitian lam2 mu
  let U : Matrix (Fin ch.nt) (Fin ch.nt) ℂ := hA.eigenvectorUnitary
  let w : Fin ch.nt → ℂ := star U *ᵥ v
  have hspec : ch.dualMatrix lam2 mu =
      U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hw : star v ⬝ᵥ (ch.dualMatrix lam2 mu *ᵥ v) =
      ∑ i : Fin ch.nt, ((hA.eigenvalues i * Complex.normSq (w i) : ℝ) : ℂ) := by
    have hvu : star v ᵥ* U = star w := by
      simp [w, star_mulVec, ← star_eq_conjTranspose]
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hvu]
    simp only [dotProduct, mulVec_diagonal, Function.comp_apply, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change star (w i) * ((hA.eigenvalues i : ℂ) * w i) = _
    rw [mul_comm (star (w i)), mul_assoc, Complex.star_def, Complex.mul_conj]
  have hw_norm : ∑ i : Fin ch.nt, Complex.normSq (w i) = 1 := by
    have hvec : star w ⬝ᵥ w = star v ⬝ᵥ v := by
      calc
        star w ⬝ᵥ w = (star v ᵥ* U) ⬝ᵥ (star U *ᵥ v) := by
            simp [w, star_mulVec, ← star_eq_conjTranspose]
        _ = (star v ᵥ* (U * star U)) ⬝ᵥ v := by rw [dotProduct_mulVec, vecMul_vecMul]
        _ = star v ⬝ᵥ v := by
            have hU : U * star U = 1 := unitary_mul_star_sub hA.eigenvectorUnitary
            rw [hU, vecMul_one]
    rw [hv] at hvec
    have hre := congrArg Complex.re hvec
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.one_re] at hre
    simp_rw [mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.ofReal_re] at hre
    exact hre
  rw [hw, Complex.re_sum]
  calc
    ch.dualMatrixMinEig hNt lam2 mu
        = ch.dualMatrixMinEig hNt lam2 mu * ∑ i : Fin ch.nt, Complex.normSq (w i) := by
          rw [hw_norm, mul_one]
    _ = ∑ i : Fin ch.nt, ch.dualMatrixMinEig hNt lam2 mu * Complex.normSq (w i) :=
          Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin ch.nt, ((hA.eigenvalues i * Complex.normSq (w i) : ℝ) : ℂ).re := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Complex.ofReal_re]
          exact mul_le_mul_of_nonneg_right
            (Finset.inf'_le hA.eigenvalues (Finset.mem_univ i)) (Complex.normSq_nonneg _)

/-- Existence of a unit eigenvector `v` attaining the smallest eigenvalue `ch.dualMatrixMinEig`. -/
theorem exists_unit_eigenvector_minEig (ch : MulticastISACChannel) (hNt : 0 < ch.nt)
    (lam2 : ℝ) (mu : Fin ch.numUsers → ℝ) :
    ∃ v : Fin ch.nt → ℂ,
      star v ⬝ᵥ v = 1 ∧
      ch.dualMatrix lam2 mu *ᵥ v = (ch.dualMatrixMinEig hNt lam2 mu : ℂ) • v ∧
      (star v ⬝ᵥ (ch.dualMatrix lam2 mu *ᵥ v)).re = ch.dualMatrixMinEig hNt lam2 mu := by
  have hA := ch.dualMatrix_isHermitian lam2 mu
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hNt⟩, Finset.mem_univ _⟩ hA.eigenvalues
  let U : Matrix (Fin ch.nt) (Fin ch.nt) ℂ := hA.eigenvectorUnitary
  let e : Fin ch.nt → ℂ := Pi.single i₀ 1
  let v : Fin ch.nt → ℂ := U *ᵥ e
  have hv_norm : star v ⬝ᵥ v = 1 := by
    calc
      star (U *ᵥ e) ⬝ᵥ (U *ᵥ e) = (star e ᵥ* star U) ⬝ᵥ (U *ᵥ e) := by
          rw [star_mulVec, ← star_eq_conjTranspose]
      _ = (star e ᵥ* (star U * U)) ⬝ᵥ e := by rw [dotProduct_mulVec, vecMul_vecMul]
      _ = star e ⬝ᵥ e := by
          dsimp only [U]
          rw [unitary_star_mul_sub, vecMul_one]
      _ = 1 := by
          dsimp only [e]
          rw [dotProduct, Finset.sum_eq_single i₀]
          · simp
          · intro b _ hb
            simp [Pi.single_eq_of_ne hb]
          · intro hmem
            exact absurd (Finset.mem_univ i₀) hmem
  have hspec : ch.dualMatrix lam2 mu =
      U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hv_eig : ch.dualMatrix lam2 mu *ᵥ v = (ch.dualMatrixMinEig hNt lam2 mu : ℂ) • v := by
    rw [hspec]
    calc
      (U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U) *ᵥ (U *ᵥ e)
        = U *ᵥ (diagonal (RCLike.ofReal ∘ hA.eigenvalues) *ᵥ ((star U * U) *ᵥ e)) := by
          simp only [← mulVec_mulVec]
      _ = U *ᵥ (diagonal (RCLike.ofReal ∘ hA.eigenvalues) *ᵥ e) := by
          dsimp only [U]
          rw [unitary_star_mul_sub, one_mulVec]
      _ = U *ᵥ ((ch.dualMatrixMinEig hNt lam2 mu : ℂ) • e) := by
          congr 1
          ext j
          by_cases hj : j = i₀
          · subst hj; simp [e, ← hi₀, dualMatrixMinEig_def]
          · simp [e, hj]
      _ = (ch.dualMatrixMinEig hNt lam2 mu : ℂ) • v := by rw [mulVec_smul]
  have hv_re : (star v ⬝ᵥ (ch.dualMatrix lam2 mu *ᵥ v)).re =
      ch.dualMatrixMinEig hNt lam2 mu := by
    rw [hv_eig, dotProduct_smul, hv_norm, smul_eq_mul, mul_one, Complex.ofReal_re]
  exact ⟨v, hv_norm, hv_eig, hv_re⟩

/-- For any unit vector `v` whose Rayleigh quotient attains `ch.dualMatrixMinEig`,
`[v^H (H_0 - H_{K-1}) v, ..., v^H (H_{K-2} - H_{K-1}) v, 0, -1]` lies in `TauCeti.subdifferential`
of `z ↦ -λ_min(A(z.2.2, expandMu z.1))`. -/
theorem lemma2_subgradient_dualMatrix (ch : MulticastISACChannel) (hNt : 0 < ch.nt)
    (hK : 0 < ch.numUsers)
    {muRed : Fin (ch.numUsers - 1) → ℝ} (lam1 lam2 : ℝ)
    {v : Fin ch.nt → ℂ} (hv : star v ⬝ᵥ v = 1)
    (hv_min : (star v ⬝ᵥ (ch.dualMatrix lam2 (ch.expandMu muRed) *ᵥ v)).re =
      ch.dualMatrixMinEig hNt lam2 (ch.expandMu muRed)) :
    let kLast : Fin ch.numUsers := ⟨ch.numUsers - 1, Nat.sub_lt hK zero_lt_one⟩
    let sg : (Fin (ch.numUsers - 1) → ℝ) × ℝ × ℝ :=
      (fun j ↦
        (star v ⬝ᵥ ((Matrix.vecMulVec (ch.h ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩)
            (star (ch.h ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩)) -
          Matrix.vecMulVec (ch.h kLast) (star (ch.h kLast))) *ᵥ v)).re,
        0, -1)
    sg ∈ TauCeti.subdifferential (dualSubgradPairing (ch.numUsers - 1))
      (fun z ↦ ((-ch.dualMatrixMinEig hNt z.2.2 (ch.expandMu z.1) : ℝ) : EReal))
      (muRed, lam1, lam2) := by
  intro kLast sg
  rw [TauCeti.mem_subdifferential_coe_iff]
  rintro ⟨muRed', lam1', lam2'⟩
  have hdiff_mu := ch.hermTraceInner_sum_expandMu_diff hK muRed muRed' (Matrix.vecMulVec v (star v))
  have htr_re : ∀ M : Matrix (Fin ch.nt) (Fin ch.nt) ℂ,
      Matrix.hermTraceInner M (Matrix.vecMulVec v (star v)) = (star v ⬝ᵥ (M *ᵥ v)).re := by
    intro M
    rw [Matrix.hermTraceInner_def]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [htr_re] at hdiff_mu
  have hnorm_re : (star v ⬝ᵥ v).re = 1 := by rw [hv, Complex.one_re]
  have hq :
      -(star v ⬝ᵥ (ch.dualMatrix lam2' (ch.expandMu muRed') *ᵥ v)).re =
        -(star v ⬝ᵥ (ch.dualMatrix lam2 (ch.expandMu muRed) *ᵥ v)).re +
          dualSubgradPairing (ch.numUsers - 1) ((muRed', lam1', lam2') - (muRed, lam1, lam2))
            sg := by
    rw [dualSubgradPairing_apply]
    simp only [Prod.fst_sub, Pi.sub_apply, Prod.snd_sub, sg, mul_zero, add_zero]
    rw [re_dotProduct_dualMatrix, re_dotProduct_dualMatrix, hnorm_re]
    have hq_norm (k : Fin ch.numUsers) :
        Complex.normSq (star (ch.h k) ⬝ᵥ v) =
          (star v ⬝ᵥ (Matrix.vecMulVec (ch.h k) (star (ch.h k)) *ᵥ v)).re := by
      rw [dotProduct_vecMulVec_mulVec_self, ← star_dotProduct_comm_self (ch.h k) v,
        mul_comm (star (star (ch.h k) ⬝ᵥ v)), Complex.star_def, Complex.mul_conj,
        Complex.ofReal_re]
    simp_rw [hq_norm, sub_mul, Finset.sum_sub_distrib] at hdiff_mu ⊢
    dsimp only [kLast]
    linarith
  have hmin' := ch.dualMatrixMinEig_le_re_dotProduct hNt lam2' (ch.expandMu muRed') hv
  linarith

/-- For any unit eigenvector `v` of `A(λ₂, μ)` associated with its smallest eigenvalue
`ch.dualMatrixMinEig`, `[v^H (H_0 - H_{K-1}) v, ..., v^H (H_{K-2} - H_{K-1}) v, 0, -1]` lies in
`TauCeti.subdifferential` of `z ↦ -λ_min(A(z.2.2, expandMu z.1))`. -/
theorem lemma2_subgradient_of_eigenvector (ch : MulticastISACChannel) (hNt : 0 < ch.nt)
    (hK : 0 < ch.numUsers)
    {muRed : Fin (ch.numUsers - 1) → ℝ} (lam1 lam2 : ℝ)
    {v : Fin ch.nt → ℂ} (hv : star v ⬝ᵥ v = 1)
    (hv_eig : ch.dualMatrix lam2 (ch.expandMu muRed) *ᵥ v =
      (ch.dualMatrixMinEig hNt lam2 (ch.expandMu muRed) : ℂ) • v) :
    let kLast : Fin ch.numUsers := ⟨ch.numUsers - 1, Nat.sub_lt hK zero_lt_one⟩
    let sg : (Fin (ch.numUsers - 1) → ℝ) × ℝ × ℝ :=
      (fun j ↦
        (star v ⬝ᵥ ((Matrix.vecMulVec (ch.h ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩)
            (star (ch.h ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩)) -
          Matrix.vecMulVec (ch.h kLast) (star (ch.h kLast))) *ᵥ v)).re,
        0, -1)
    sg ∈ TauCeti.subdifferential (dualSubgradPairing (ch.numUsers - 1))
      (fun z ↦ ((-ch.dualMatrixMinEig hNt z.2.2 (ch.expandMu z.1) : ℝ) : EReal))
      (muRed, lam1, lam2) := by
  refine ch.lemma2_subgradient_dualMatrix hNt hK lam1 lam2 hv ?_
  rw [hv_eig, dotProduct_smul, hv, smul_eq_mul, mul_one, Complex.ofReal_re]

end MulticastISACChannel

end Papers.arxiv_2205_15615
