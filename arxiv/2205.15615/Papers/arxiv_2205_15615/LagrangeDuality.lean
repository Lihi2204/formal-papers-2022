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

public import Papers.arxiv_2205_15615.TradeoffRegion

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Lagrange Duality and Strong Duality for Epigraph Multicast ISAC

This module formalizes the dual matrix, Lagrangian, dual feasibility, weak duality, Slater strong
duality, and complementary slackness for the epigraph CRB-constrained multicast rate maximization
problem under standard Lean axioms.

## Main declarations

* `MulticastISACChannel.dualMatrix`, `MulticastISACChannel.dualMatrix_isHermitian`,
  `MulticastISACChannel.hermTraceInner_dualMatrix`,
  `MulticastISACChannel.re_dotProduct_dualMatrix`: dual matrix `A(λ₂, μ)`, its Hermitian symmetry,
  Frobenius trace identity, and quadratic form.
* `MulticastISACChannel.lagrangian`, `MulticastISACChannel.lagrangian_eq_primal_plus_slack`,
  `MulticastISACChannel.IsDualFeasible`, `MulticastISACChannel.bddBelow_lagrangian_iff`,
  `MulticastISACChannel.not_bddBelow_lagrangian_of_lam1_neg`, `MulticastISACChannel.dualFun`,
  `MulticastISACChannel.weak_duality_p11_d11`: Lagrangian, dual feasibility, boundedness
  characterization, dual function, and weak duality.
* `MulticastISACChannel.exists_d11Optimal`, `MulticastISACChannel.strong_duality_p11_d11`,
  `MulticastISACChannel.complementary_slackness_p11_d11`: strong duality and dual attainment via
  geometric Hahn--Banach separation under Slater's condition `ch.crbMin < Γbar`, together with KKT
  complementary slackness.

## Source correspondence

Corresponds to Section III-B up to `(D1.1)` and strong duality in Zixiang Ren, Xianxin Song, Yuan
Fang, Ling Qiu, and Jie Xu, *Fundamental CRB-Rate Tradeoff in Multi-antenna Multicast Channel with
ISAC* (`arXiv:2205.15615v1`):
* Lagrangian `(16)`, dual problem `(D1.1)`, and boundedness
  conditions: `MulticastISACChannel.lagrangian`, `MulticastISACChannel.IsDualFeasible`,
  `MulticastISACChannel.bddBelow_lagrangian_iff`, `MulticastISACChannel.dualFun`.
* Slater strong duality and KKT complementary slackness:
  `MulticastISACChannel.exists_d11Optimal`, `MulticastISACChannel.strong_duality_p11_d11`,
  `MulticastISACChannel.complementary_slackness_p11_d11`.

## Formalization Notes

None in the declarations of this module.
-/

@[expose] public section

namespace Papers.arxiv_2205_15615

open Matrix Filter
open scoped ComplexOrder MatrixOrder Topology

/-! ### 1. Unitary Eigenbasis and Rank-One Helpers -/

private theorem unitary_mul_star' {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 := by
  simpa only [Unitary.coe_star] using Unitary.coe_mul_star_self U

private theorem unitary_star_mul' {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := by
  simpa only [Unitary.coe_star] using Unitary.coe_star_mul_self U

theorem dotProduct_vecMulVec_mulVec_self {n : ℕ} (u h v : Fin n → ℂ) :
    star u ⬝ᵥ (Matrix.vecMulVec h (star h) *ᵥ v) = (star u ⬝ᵥ h) * (star h ⬝ᵥ v) := by
  simp only [dotProduct, mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem star_dotProduct_comm_self {n : ℕ} (u v : Fin n → ℂ) :
    star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
  simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem hermTraceInner_hermitian_mul_diag {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (d : n → ℝ) :
    let U : Matrix n n ℂ := hA.eigenvectorUnitary
    let S : Matrix n n ℂ := U * diagonal (fun i ↦ (d i : ℂ)) * star U
    Matrix.hermTraceInner A S = ∑ i : n, hA.eigenvalues i * d i := by
  intro U S
  have hspec : A = U * diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  have hAS : A * S = U * diagonal (fun i ↦ ((hA.eigenvalues i * d i : ℝ) : ℂ)) * star U := by
    dsimp only [S]
    conv_lhs => rw [hspec]
    calc
      (U * diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * star U) *
          (U * diagonal (fun i ↦ (d i : ℂ)) * star U)
        = U * diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * (star U * U) *
            diagonal (fun i ↦ (d i : ℂ)) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * diagonal (fun i ↦ (d i : ℂ))) *
            star U := by
          dsimp only [U]
          rw [unitary_star_mul', Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ ((hA.eigenvalues i * d i : ℝ) : ℂ)) * star U := by
          rw [diagonal_mul_diagonal]
          congr 2; ext i; push_cast; rfl
  have htr : (A * S).trace = ∑ i : n, ((hA.eigenvalues i * d i : ℝ) : ℂ) := by
    rw [hAS]
    calc
      (U * diagonal (fun i ↦ ((hA.eigenvalues i * d i : ℝ) : ℂ)) * star U).trace
        = (U * (diagonal (fun i ↦ ((hA.eigenvalues i * d i : ℝ) : ℂ)) * star U)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (diagonal (fun i ↦ ((hA.eigenvalues i * d i : ℝ) : ℂ)) * star U * U).trace :=
          trace_mul_comm _ _
      _ = (diagonal (fun i ↦ ((hA.eigenvalues i * d i : ℝ) : ℂ)) * (star U * U)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (diagonal (fun i ↦ ((hA.eigenvalues i * d i : ℝ) : ℂ))).trace := by
          dsimp only [U]
          rw [unitary_star_mul', Matrix.mul_one]
      _ = ∑ i : n, ((hA.eigenvalues i * d i : ℝ) : ℂ) := trace_diagonal _
  rw [Matrix.hermTraceInner_def, htr, Complex.re_sum]
  simp

theorem posDef_unitary_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    ((U : Matrix n n ℂ) * diagonal (fun i ↦ (d i : ℂ)) * star (U : Matrix n n ℂ)).PosDef := by
  have hU : IsUnit (U : Matrix n n ℂ) := Unitary.isUnit_coe
  rw [Matrix.IsUnit.posDef_star_right_conjugate_iff hU, posDef_diagonal_iff]
  exact fun i ↦ RCLike.ofReal_pos.mpr (hd i)

theorem trace_inv_unitary_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {d : n → ℝ} (hd : ∀ i, 0 < d i) :
    (((U : Matrix n n ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
        star (U : Matrix n n ℂ))⁻¹).trace.re = ∑ i : n, (d i)⁻¹ := by
  let Um : Matrix n n ℂ := U
  have hinv :
      (Um * diagonal (fun i ↦ (d i : ℂ)) * star Um)⁻¹ =
        Um * diagonal (fun i ↦ ((d i)⁻¹ : ℂ)) * star Um := by
    refine Matrix.inv_eq_right_inv ?_
    have hdiag :
        diagonal (fun i : n ↦ (d i : ℂ) * ((d i)⁻¹ : ℂ)) = (1 : Matrix n n ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq, one_apply_eq]
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ (hd i).ne',
          Complex.ofReal_one]
      · simp [hij]
    calc
      (Um * diagonal (fun i ↦ (d i : ℂ)) * star Um) *
          (Um * diagonal (fun i ↦ ((d i)⁻¹ : ℂ)) * star Um)
        = Um * diagonal (fun i ↦ (d i : ℂ)) * (star Um * Um) *
            diagonal (fun i ↦ ((d i)⁻¹ : ℂ)) * star Um := by
          simp only [Matrix.mul_assoc]
      _ = Um * (diagonal (fun i ↦ (d i : ℂ)) * diagonal (fun i ↦ ((d i)⁻¹ : ℂ))) *
            star Um := by
          dsimp only [Um]
          rw [unitary_star_mul', Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          dsimp only [Um]
          rw [diagonal_mul_diagonal, hdiag, Matrix.mul_one, unitary_mul_star']
  rw [hinv]
  have htr : (Um * diagonal (fun i ↦ ((d i)⁻¹ : ℂ)) * star Um).trace =
      ∑ i : n, ((d i)⁻¹ : ℂ) := by
    calc
      (Um * diagonal (fun i ↦ ((d i)⁻¹ : ℂ)) * star Um).trace
        = (Um * (diagonal (fun i ↦ ((d i)⁻¹ : ℂ)) * star Um)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (diagonal (fun i ↦ ((d i)⁻¹ : ℂ)) * star Um * Um).trace := trace_mul_comm _ _
      _ = (diagonal (fun i ↦ ((d i)⁻¹ : ℂ)) * (star Um * Um)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (diagonal (fun i ↦ ((d i)⁻¹ : ℂ))).trace := by
          dsimp only [Um]
          rw [unitary_star_mul', Matrix.mul_one]
      _ = ∑ i : n, ((d i)⁻¹ : ℂ) := trace_diagonal _
  rw [htr, Complex.re_sum]
  simp

/-! ### 2. Dual Matrix, Lagrangian, and Dual Feasibility -/

namespace MulticastISACChannel

/-- Dual matrix `A(λ₂, μ) = λ₂ I - ∑ k, μ_k h_k h_k^H` associated with the power and user-SNR
multipliers. -/
noncomputable def dualMatrix (ch : MulticastISACChannel) (lam2 : ℝ)
    (mu : Fin ch.numUsers → ℝ) : Matrix (Fin ch.nt) (Fin ch.nt) ℂ :=
  lam2 • (1 : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) -
    ∑ k : Fin ch.numUsers, mu k • Matrix.vecMulVec (ch.h k) (star (ch.h k))

theorem dualMatrix_def (ch : MulticastISACChannel) (lam2 : ℝ) (mu : Fin ch.numUsers → ℝ) :
    ch.dualMatrix lam2 mu =
      lam2 • (1 : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) -
        ∑ k : Fin ch.numUsers, mu k • Matrix.vecMulVec (ch.h k) (star (ch.h k)) :=
  rfl

private theorem isHermitian_vecMulVec_self {n : Type*} (v : n → ℂ) :
    (Matrix.vecMulVec v (star v)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    star_mul', star_star, mul_comm]

private theorem isHermitian_real_smul {n : Type*} (c : ℝ) {M : Matrix n n ℂ}
    (hM : M.IsHermitian) : (c • M).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  congr 1
  exact congrFun (congrFun hM i) j

theorem dualMatrix_isHermitian (ch : MulticastISACChannel) (lam2 : ℝ)
    (mu : Fin ch.numUsers → ℝ) : (ch.dualMatrix lam2 mu).IsHermitian := by
  rw [dualMatrix_def]
  refine (isHermitian_real_smul lam2 Matrix.isHermitian_one).sub ?_
  exact Finset.sum_induction _ (fun M : Matrix (Fin ch.nt) (Fin ch.nt) ℂ ↦ M.IsHermitian)
    (fun _ _ h1 h2 ↦ h1.add h2) Matrix.isHermitian_zero fun k _ ↦
      isHermitian_real_smul (mu k) (isHermitian_vecMulVec_self (ch.h k))

theorem hermTraceInner_dualMatrix (ch : MulticastISACChannel) (lam2 : ℝ)
    (mu : Fin ch.numUsers → ℝ) (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :
    Matrix.hermTraceInner (ch.dualMatrix lam2 mu) Sx =
      lam2 * ch.powerTrace Sx - ∑ k : Fin ch.numUsers, mu k * ch.channelQuad Sx k := by
  rw [dualMatrix_def, Matrix.hermTraceInner_sub_left, Matrix.hermTraceInner_smul_left,
    Matrix.hermTraceInner_sum_left]
  congr 1
  · rw [Matrix.hermTraceInner_def, Matrix.one_mul, MulticastISACChannel.powerTrace_def]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.hermTraceInner_smul_left, Matrix.hermTraceInner_comm,
      Matrix.hermTraceInner_def, ← ch.channelQuad_eq_trace_mul_vecMulVec Sx k]

theorem re_dotProduct_dualMatrix (ch : MulticastISACChannel) (lam2 : ℝ)
    (mu : Fin ch.numUsers → ℝ) (v : Fin ch.nt → ℂ) :
    (star v ⬝ᵥ (ch.dualMatrix lam2 mu *ᵥ v)).re =
      lam2 * (star v ⬝ᵥ v).re -
        ∑ k : Fin ch.numUsers, mu k * Complex.normSq (star (ch.h k) ⬝ᵥ v) := by
  rw [dualMatrix_def, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    Matrix.one_mulVec, Complex.real_smul, Complex.sub_re, Complex.re_ofReal_mul]
  congr 1
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, dotProduct_vecMulVec_mulVec_self,
    ← star_dotProduct_comm_self (ch.h k) v, mul_comm (star (star (ch.h k) ⬝ᵥ v)),
    Complex.star_def, Complex.mul_conj, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.ofReal_re]

/-- Lagrangian for the epigraph trace-inverse multicast problem with CRB bound `Γbar`, covariance
`Sx`, auxiliary threshold `t`, and dual variables `(lam1, lam2, mu)`. -/
noncomputable def lagrangian (ch : MulticastISACChannel) (Γbar : ℝ)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (t lam1 lam2 : ℝ)
    (mu : Fin ch.numUsers → ℝ) : ℝ :=
  t * (∑ k : Fin ch.numUsers, mu k - 1) + Matrix.hermTraceInner (ch.dualMatrix lam2 mu) Sx +
    lam1 * (Sx⁻¹).trace.re - lam1 * ch.crbTraceBound Γbar - lam2 * ch.power

theorem lagrangian_def (ch : MulticastISACChannel) (Γbar : ℝ)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (t lam1 lam2 : ℝ)
    (mu : Fin ch.numUsers → ℝ) :
    ch.lagrangian Γbar Sx t lam1 lam2 mu =
      t * (∑ k : Fin ch.numUsers, mu k - 1) + Matrix.hermTraceInner (ch.dualMatrix lam2 mu) Sx +
        lam1 * (Sx⁻¹).trace.re - lam1 * ch.crbTraceBound Γbar - lam2 * ch.power :=
  rfl

theorem lagrangian_eq_primal_plus_slack (ch : MulticastISACChannel) (Γbar : ℝ)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (t lam1 lam2 : ℝ)
    (mu : Fin ch.numUsers → ℝ) :
    ch.lagrangian Γbar Sx t lam1 lam2 mu =
      -t + (∑ k : Fin ch.numUsers, mu k * (t - ch.channelQuad Sx k)) +
        lam1 * ((Sx⁻¹).trace.re - ch.crbTraceBound Γbar) +
        lam2 * (ch.powerTrace Sx - ch.power) := by
  rw [lagrangian_def, ch.hermTraceInner_dualMatrix]
  have hsum :
      ∑ k : Fin ch.numUsers, mu k * (t - ch.channelQuad Sx k) =
        t * ∑ k : Fin ch.numUsers, mu k - ∑ k : Fin ch.numUsers, mu k * ch.channelQuad Sx k := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [mul_comm t]
  rw [hsum]
  ring

/-- Dual feasibility predicate on multipliers `(lam1, lam2, mu)`. -/
def IsDualFeasible (ch : MulticastISACChannel) (lam1 lam2 : ℝ)
    (mu : Fin ch.numUsers → ℝ) : Prop :=
  ∑ k : Fin ch.numUsers, mu k = 1 ∧ (ch.dualMatrix lam2 mu).PosSemidef ∧
    0 ≤ lam1 ∧ 0 ≤ lam2 ∧ ∀ k : Fin ch.numUsers, 0 ≤ mu k

theorem isDualFeasible_def (ch : MulticastISACChannel) (lam1 lam2 : ℝ)
    (mu : Fin ch.numUsers → ℝ) :
    ch.IsDualFeasible lam1 lam2 mu =
      (∑ k : Fin ch.numUsers, mu k = 1 ∧ (ch.dualMatrix lam2 mu).PosSemidef ∧
        0 ≤ lam1 ∧ 0 ≤ lam2 ∧ ∀ k : Fin ch.numUsers, 0 ≤ mu k) :=
  rfl

@[simp, grind =]
theorem isDualFeasible_iff (ch : MulticastISACChannel) (lam1 lam2 : ℝ)
    (mu : Fin ch.numUsers → ℝ) :
    ch.IsDualFeasible lam1 lam2 mu ↔
      ∑ k : Fin ch.numUsers, mu k = 1 ∧ (ch.dualMatrix lam2 mu).PosSemidef ∧
        0 ≤ lam1 ∧ 0 ≤ lam2 ∧ ∀ k : Fin ch.numUsers, 0 ≤ mu k :=
  Iff.rfl

theorem bddBelow_lagrangian_iff (ch : MulticastISACChannel)
    (Γbar lam1 lam2 : ℝ) (hlam1 : 0 ≤ lam1) (mu : Fin ch.numUsers → ℝ) :
    BddBelow
        ((fun p : Matrix (Fin ch.nt) (Fin ch.nt) ℂ × ℝ ↦
          ch.lagrangian Γbar p.1 p.2 lam1 lam2 mu) '' ({Sx | Sx.PosDef} ×ˢ Set.univ)) ↔
      ∑ k : Fin ch.numUsers, mu k = 1 ∧ (ch.dualMatrix lam2 mu).PosSemidef := by
  constructor
  · rintro ⟨L, hL⟩
    have hsum : ∑ k : Fin ch.numUsers, mu k = 1 := by
      by_contra hne
      let C : ℝ := Matrix.hermTraceInner (ch.dualMatrix lam2 mu) 1 +
        lam1 * ((1 : Matrix (Fin ch.nt) (Fin ch.nt) ℂ)⁻¹).trace.re -
        lam1 * ch.crbTraceBound Γbar - lam2 * ch.power
      let t : ℝ := (L - 1 - C) / (∑ k : Fin ch.numUsers, mu k - 1)
      have hge := hL ⟨(1, t), ⟨Matrix.PosDef.one, Set.mem_univ _⟩, rfl⟩
      dsimp only at hge
      have hlag : ch.lagrangian Γbar 1 t lam1 lam2 mu = L - 1 := by
        rw [lagrangian_def]
        have hd : ∑ k : Fin ch.numUsers, mu k - 1 ≠ 0 := sub_ne_zero.mpr hne
        dsimp only [t, C]
        rw [div_mul_cancel₀ _ hd]
        ring
      linarith
    refine ⟨hsum, ?_⟩
    have hA_herm := ch.dualMatrix_isHermitian lam2 mu
    rw [hA_herm.posSemidef_iff_eigenvalues_nonneg]
    intro i₀
    by_contra! hneg
    let U := hA_herm.eigenvectorUnitary
    let d : ℝ → Fin ch.nt → ℝ := fun R i ↦ if i = i₀ then R else 1
    let constSum : ℝ := ∑ i ∈ Finset.univ.erase i₀, hA_herm.eigenvalues i
    let R : ℝ :=
      max 1 ((L - 1 - constSum - lam1 * (ch.nt : ℝ) +
        lam1 * ch.crbTraceBound Γbar + lam2 * ch.power) / hA_herm.eigenvalues i₀)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hd_pos : ∀ i, 0 < d R i := fun i ↦ by
      dsimp only [d]; split_ifs <;> linarith
    let Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ :=
      (U : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) * diagonal (fun i ↦ (d R i : ℂ)) *
        star (U : Matrix (Fin ch.nt) (Fin ch.nt) ℂ)
    have hSx_pd : Sx.PosDef := posDef_unitary_conj_diagonal U hd_pos
    have hge := hL ⟨(Sx, 0), ⟨hSx_pd, Set.mem_univ _⟩, rfl⟩
    dsimp only at hge
    have htr_A : Matrix.hermTraceInner (ch.dualMatrix lam2 mu) Sx =
        hA_herm.eigenvalues i₀ * R + constSum := by
      rw [hermTraceInner_hermitian_mul_diag hA_herm (d R)]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      congr 1
      · simp [d]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [d, (Finset.mem_erase.mp hi).1]
    have htr_inv : (Sx⁻¹).trace.re ≤ (ch.nt : ℝ) := by
      rw [trace_inv_unitary_conj_diagonal U hd_pos]
      have hterm : ∀ i : Fin ch.nt, (d R i)⁻¹ ≤ 1 := fun i ↦ by
        dsimp only [d]
        split_ifs
        · exact inv_le_one_of_one_le₀ hR1
        · simp
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    have hlam_inv : lam1 * (Sx⁻¹).trace.re ≤ lam1 * (ch.nt : ℝ) :=
      mul_le_mul_of_nonneg_left htr_inv hlam1
    have hR_le :
        hA_herm.eigenvalues i₀ * R ≤
          L - 1 - constSum - lam1 * (ch.nt : ℝ) +
            lam1 * ch.crbTraceBound Γbar + lam2 * ch.power := by
      have hdiv :
          (L - 1 - constSum - lam1 * (ch.nt : ℝ) +
            lam1 * ch.crbTraceBound Γbar + lam2 * ch.power) / hA_herm.eigenvalues i₀ ≤ R :=
        le_max_right _ _
      have := mul_le_mul_of_nonpos_left hdiv hneg.le
      rwa [mul_div_cancel₀ _ hneg.ne] at this
    rw [lagrangian_def, zero_mul, zero_add, htr_A] at hge
    linarith
  · rintro ⟨hsum, hA⟩
    refine ⟨-lam1 * ch.crbTraceBound Γbar - lam2 * ch.power, ?_⟩
    rintro _ ⟨⟨Sx, t⟩, ⟨hSx, _⟩, rfl⟩
    dsimp only
    rw [lagrangian_def, hsum, sub_self, mul_zero, zero_add]
    have h1 : 0 ≤ Matrix.hermTraceInner (ch.dualMatrix lam2 mu) Sx :=
      hA.hermTraceInner_nonneg hSx.posSemidef
    have hinv_nn : 0 ≤ (Sx⁻¹).trace.re :=
      (Complex.nonneg_iff.mp hSx.inv.posSemidef.trace_nonneg).1
    have h2 : 0 ≤ lam1 * (Sx⁻¹).trace.re := mul_nonneg hlam1 hinv_nn
    linarith

theorem not_bddBelow_lagrangian_of_lam1_neg (ch : MulticastISACChannel) (hNt : 0 < ch.nt)
    (Γbar lam1 lam2 : ℝ) (hlam1 : lam1 < 0) (mu : Fin ch.numUsers → ℝ) :
    ¬ BddBelow
      ((fun p : Matrix (Fin ch.nt) (Fin ch.nt) ℂ × ℝ ↦
        ch.lagrangian Γbar p.1 p.2 lam1 lam2 mu) '' ({Sx | Sx.PosDef} ×ˢ Set.univ)) := by
  rintro ⟨L, hL⟩
  let C : ℝ := |Matrix.hermTraceInner (ch.dualMatrix lam2 mu) 1| -
    lam1 * ch.crbTraceBound Γbar - lam2 * ch.power
  let M : ℝ := max 1 ((L - 1 - C) / (lam1 * (ch.nt : ℝ)))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  let eps : ℝ := M⁻¹
  have heps_pos : 0 < eps := inv_pos.mpr hM_pos
  have heps_le : eps ≤ 1 := inv_le_one_of_one_le₀ hM1
  let Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ := eps • 1
  have hSx_pd : Sx.PosDef := Matrix.PosDef.one.smul heps_pos
  have hge := hL ⟨(Sx, 0), ⟨hSx_pd, Set.mem_univ _⟩, rfl⟩
  dsimp only at hge
  have hinv : Sx⁻¹ = M • (1 : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [Sx, eps]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hM_pos.ne',
      one_smul]
  have htr_inv : (Sx⁻¹).trace.re = M * (ch.nt : ℝ) := by
    rw [hinv, trace_smul, trace_one, Fintype.card_fin, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.natCast_re]
  have htr_A : Matrix.hermTraceInner (ch.dualMatrix lam2 mu) Sx ≤
      |Matrix.hermTraceInner (ch.dualMatrix lam2 mu) 1| := by
    dsimp only [Sx]
    rw [Matrix.hermTraceInner_smul_right]
    exact le_trans (le_abs_self _) (by
      rw [abs_mul, abs_of_pos heps_pos]
      exact mul_le_of_le_one_left (abs_nonneg _) heps_le)
  have hnt_pos : (0 : ℝ) < ch.nt := Nat.cast_pos.mpr hNt
  have hcoef_neg : lam1 * (ch.nt : ℝ) < 0 := mul_neg_of_neg_of_pos hlam1 hnt_pos
  have hM_ge : (L - 1 - C) / (lam1 * (ch.nt : ℝ)) ≤ M := le_max_right _ _
  have hprod_le : lam1 * (M * (ch.nt : ℝ)) ≤ L - 1 - C := by
    have hmul := mul_le_mul_of_nonpos_right hM_ge hcoef_neg.le
    rw [div_mul_cancel₀ _ hcoef_neg.ne] at hmul
    linarith
  rw [lagrangian_def, zero_mul, zero_add, htr_inv] at hge
  dsimp only [C] at hprod_le
  linarith

/-- Dual function `g(λ₁, λ₂, μ) = inf_{S_x ≻ 0, t ∈ ℝ} L(S_x, t, λ₁, λ₂, μ)` over positive
definite covariances and real thresholds. -/
noncomputable def dualFun (ch : MulticastISACChannel) (Γbar lam1 lam2 : ℝ)
    (mu : Fin ch.numUsers → ℝ) : ℝ :=
  sInf
    ((fun p : Matrix (Fin ch.nt) (Fin ch.nt) ℂ × ℝ ↦
      ch.lagrangian Γbar p.1 p.2 lam1 lam2 mu) '' ({Sx | Sx.PosDef} ×ˢ Set.univ))

theorem dualFun_def (ch : MulticastISACChannel) (Γbar lam1 lam2 : ℝ)
    (mu : Fin ch.numUsers → ℝ) :
    ch.dualFun Γbar lam1 lam2 mu =
      sInf
        ((fun p : Matrix (Fin ch.nt) (Fin ch.nt) ℂ × ℝ ↦
          ch.lagrangian Γbar p.1 p.2 lam1 lam2 mu) '' ({Sx | Sx.PosDef} ×ˢ Set.univ)) :=
  rfl

theorem dualFun_le_lagrangian (ch : MulticastISACChannel)
    (Γbar : ℝ) {lam1 lam2 : ℝ} {mu : Fin ch.numUsers → ℝ}
    (hsum : ∑ k : Fin ch.numUsers, mu k = 1) (hA : (ch.dualMatrix lam2 mu).PosSemidef)
    (hlam1 : 0 ≤ lam1) {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : Sx.PosDef) (t : ℝ) :
    ch.dualFun Γbar lam1 lam2 mu ≤ ch.lagrangian Γbar Sx t lam1 lam2 mu := by
  have hbdd := (ch.bddBelow_lagrangian_iff Γbar lam1 lam2 hlam1 mu).mpr ⟨hsum, hA⟩
  exact csInf_le hbdd ⟨(Sx, t), ⟨hSx, Set.mem_univ _⟩, rfl⟩

/-- Weak duality between primal-feasible epigraph pairs and dual-feasible multipliers:
`g(λ₁, λ₂, μ) ≤ -t`. -/
theorem weak_duality_p11_d11 (ch : MulticastISACChannel)
    {Γbar : ℝ} {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} {t : ℝ}
    {lam1 lam2 : ℝ} {mu : Fin ch.numUsers → ℝ}
    (hP11 : ch.IsP11Feasible Γbar Sx t) (hD11 : ch.IsDualFeasible lam1 lam2 mu) :
    ch.dualFun Γbar lam1 lam2 mu ≤ -t := by
  rw [isP11Feasible_iff] at hP11
  rw [isDualFeasible_iff] at hD11
  refine le_trans (ch.dualFun_le_lagrangian Γbar hD11.1 hD11.2.1 hD11.2.2.1 hP11.1 t) ?_
  rw [lagrangian_eq_primal_plus_slack]
  have h1 : ∑ k : Fin ch.numUsers, mu k * (t - ch.channelQuad Sx k) ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hD11.2.2.2.2 k) (sub_nonpos.mpr (hP11.2.1 k))
  have h2 : lam1 * ((Sx⁻¹).trace.re - ch.crbTraceBound Γbar) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hD11.2.2.1 (sub_nonpos.mpr hP11.2.2.1)
  have h3 : lam2 * (ch.powerTrace Sx - ch.power) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hD11.2.2.2.1 (sub_nonpos.mpr hP11.2.2.2)
  linarith

/-! ### 3. Slater Strong Duality and Complementary Slackness -/

private theorem nonneg_of_ray_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ₗ[ℝ] ℝ) {base v : E} {c : ℝ}
    (h : ∀ M : ℝ, 0 < M → c < f (base + M • v)) : 0 ≤ f v := by
  by_contra! hneg
  let M : ℝ := max 1 ((f base - c + 1) / (-f v))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_ge : (f base - c + 1) / (-f v) ≤ M := le_max_right _ _
  have hlt := h M hM_pos
  rw [map_add, map_smul, smul_eq_mul] at hlt
  have hmul : M * (-f v) ≥ f base - c + 1 := by
    have hpos : 0 < -f v := neg_pos.mpr hneg
    exact (div_le_iff₀ hpos).mp hM_ge
  linarith

private theorem posDef_convex_comb_duality {n : Type*}
    {B₁ B₂ : Matrix n n ℂ} (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a • B₁ + b • B₂).PosDef := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_smul, zero_add]
    exact hB₂.smul (by linarith)
  · exact (hB₁.smul ha_pos).add_posSemidef (hB₂.posSemidef.smul hb)

/-- Attainment of an optimal dual solution `(λ₁⋆, λ₂⋆, μ⋆)` and zero duality gap under Slater's
condition `ch.crbMin < Γbar`. -/
theorem exists_d11Optimal (ch : MulticastISACChannel) (hWell : ch.IsWellPosed)
    {Γbar : ℝ} (hΓ : ch.crbMin < Γbar)
    {SxStar : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} {tStar : ℝ}
    (hFeas : ch.IsP11Feasible Γbar SxStar tStar)
    (hOpt : ∀ Sx t, ch.IsP11Feasible Γbar Sx t → -tStar ≤ -t) :
    ∃ (lam1Star lam2Star : ℝ) (muStar : Fin ch.numUsers → ℝ),
      ch.IsDualFeasible lam1Star lam2Star muStar ∧
      ch.dualFun Γbar lam1Star lam2Star muStar = -tStar ∧
      (∀ lam1 lam2 mu, ch.IsDualFeasible lam1 lam2 mu →
        ch.dualFun Γbar lam1 lam2 mu ≤ ch.dualFun Γbar lam1Star lam2Star muStar) := by
  let Sopen : Set (ℝ × (Fin ch.numUsers → ℝ) × ℝ × ℝ) :=
    ⋃ (Sx : {S : Matrix (Fin ch.nt) (Fin ch.nt) ℂ // S.PosDef}) (t : ℝ),
      (Set.Ioi (-t)) ×ˢ
        (Set.univ.pi fun k ↦ Set.Ioi (t - ch.channelQuad Sx.1 k)) ×ˢ
        (Set.Ioi ((Sx.1⁻¹).trace.re - ch.crbTraceBound Γbar)) ×ˢ
        (Set.Ioi (ch.powerTrace Sx.1 - ch.power))
  have hS_open : IsOpen Sopen := by
    refine isOpen_iUnion fun Sx ↦ isOpen_iUnion fun t ↦ ?_
    refine isOpen_Ioi.prod ((isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi).prod
      (isOpen_Ioi.prod isOpen_Ioi))
  have hmem_Sopen :
      ∀ {u : ℝ × (Fin ch.numUsers → ℝ) × ℝ × ℝ}, u ∈ Sopen ↔
        ∃ (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (t : ℝ),
          Sx.PosDef ∧ -t < u.1 ∧
            (∀ k : Fin ch.numUsers, t - ch.channelQuad Sx k < u.2.1 k) ∧
            (Sx⁻¹).trace.re - ch.crbTraceBound Γbar < u.2.2.1 ∧
            ch.powerTrace Sx - ch.power < u.2.2.2 := by
    intro u
    simp only [Sopen, Set.mem_iUnion, Set.mem_prod, Set.mem_Ioi, Set.mem_pi, Set.mem_univ,
      forall_true_left, Subtype.exists]
    constructor
    · rintro ⟨Sx, hSx, t, hu0, huk, huc, hup⟩
      exact ⟨Sx, t, hSx, hu0, huk, huc, hup⟩
    · rintro ⟨Sx, t, hSx, hu0, huk, huc, hup⟩
      exact ⟨Sx, hSx, t, hu0, huk, huc, hup⟩
  have hS_convex : Convex ℝ Sopen := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    rw [hmem_Sopen] at hu₁ hu₂ ⊢
    obtain ⟨Sx₁, t₁, hSx₁, hu10, hu1k, hu1c, hu1p⟩ := hu₁
    obtain ⟨Sx₂, t₂, hSx₂, hu20, hu2k, hu2c, hu2p⟩ := hu₂
    have hcomb_lt : ∀ x₁ y₁ x₂ y₂ : ℝ, x₁ < y₁ → x₂ < y₂ →
        a * x₁ + b * x₂ < a * y₁ + b * y₂ := fun x₁ y₁ x₂ y₂ hx₁ hx₂ ↦ by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hx₂
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx₁ ha_pos)
          (mul_le_mul_of_nonneg_left hx₂.le hb)
    refine ⟨a • Sx₁ + b • Sx₂, a * t₁ + b * t₂,
      posDef_convex_comb_duality hSx₁ hSx₂ ha hb hab, ?_, fun k ↦ ?_, ?_, ?_⟩
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      have h := hcomb_lt (-t₁) u₁.1 (-t₂) u₂.1 hu10 hu20
      linarith
    · simp only [Prod.smul_snd, Prod.smul_fst, Prod.snd_add, Prod.fst_add, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, channelQuad_add, channelQuad_smul]
      have h := hcomb_lt (t₁ - ch.channelQuad Sx₁ k) (u₁.2.1 k)
        (t₂ - ch.channelQuad Sx₂ k) (u₂.2.1 k) (hu1k k) (hu2k k)
      linarith
    · simp only [Prod.smul_snd, Prod.smul_fst, Prod.snd_add, Prod.fst_add, smul_eq_mul]
      have hinv := hSx₁.trace_inv_convex_comb_le hSx₂ ha hb hab
      simp only [RCLike.re_to_complex] at hinv
      have h := hcomb_lt ((Sx₁⁻¹).trace.re - ch.crbTraceBound Γbar) u₁.2.2.1
        ((Sx₂⁻¹).trace.re - ch.crbTraceBound Γbar) u₂.2.2.1 hu1c hu2c
      have hbound : ch.crbTraceBound Γbar = (a + b) * ch.crbTraceBound Γbar := by rw [hab, one_mul]
      linarith
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, powerTrace_add, powerTrace_smul]
      have h := hcomb_lt (ch.powerTrace Sx₁ - ch.power) u₁.2.2.2
        (ch.powerTrace Sx₂ - ch.power) u₂.2.2.2 hu1p hu2p
      have hP : ch.power = (a + b) * ch.power := by rw [hab, one_mul]
      linarith
  have hx_not_mem : ((-tStar, 0, 0, 0) : ℝ × (Fin ch.numUsers → ℝ) × ℝ × ℝ) ∉ Sopen := by
    rw [hmem_Sopen]
    rintro ⟨Sx, t, hSx, ht, hk, hc, hp⟩
    have hFeas' : ch.IsP11Feasible Γbar Sx t := by
      refine ⟨hSx, fun k ↦ ?_, ?_, ?_⟩
      · have := hk k; dsimp only [Pi.zero_apply] at this; linarith
      · dsimp only at hc; linarith
      · dsimp only at hp; linarith
    have hle := hOpt Sx t hFeas'
    dsimp only at ht
    linarith
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hS_convex hS_open hx_not_mem
  let e0 : ℝ × (Fin ch.numUsers → ℝ) × ℝ × ℝ := (1, 0, 0, 0)
  let ek : Fin ch.numUsers → ℝ × (Fin ch.numUsers → ℝ) × ℝ × ℝ :=
    fun k ↦ (0, Pi.single k 1, 0, 0)
  let e1 : ℝ × (Fin ch.numUsers → ℝ) × ℝ × ℝ := (0, 0, 1, 0)
  let e2 : ℝ × (Fin ch.numUsers → ℝ) × ℝ × ℝ := (0, 0, 0, 1)
  have hdecomp : ∀ u : ℝ × (Fin ch.numUsers → ℝ) × ℝ × ℝ,
      u = u.1 • e0 + (∑ k : Fin ch.numUsers, u.2.1 k • ek k) +
        u.2.2.1 • e1 + u.2.2.2 • e2 := by
    intro ⟨u0, uk, u1, u2⟩
    have h_ind : ∀ s : Finset (Fin ch.numUsers),
        (∑ k ∈ s, uk k • ek k) = (0, fun j ↦ if j ∈ s then uk j else 0, 0, 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl rfl))
          ext j; simp
      | @insert k s hk ih =>
          rw [Finset.sum_insert hk, ih]
          refine Prod.ext (by simp [ek]) (Prod.ext ?_ (Prod.ext (by simp [ek]) (by simp [ek])))
          ext j
          simp only [ek, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, Pi.single_apply, Finset.mem_insert]
          by_cases hjk : j = k
          · subst hjk; simp [hk]
          · simp [hjk]
    have hsum_ek : (∑ k : Fin ch.numUsers, uk k • ek k) = (0, uk, 0, 0) := by
      rw [h_ind Finset.univ]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl rfl))
      ext j; simp
    rw [hsum_ek]
    refine Prod.ext (by simp [e0, e1, e2]) (Prod.ext ?_ (Prod.ext (by simp [e0, e1, e2])
      (by simp [e0, e1, e2])))
    ext j; simp [e0, e1, e2]
  have hf_expand : ∀ u : ℝ × (Fin ch.numUsers → ℝ) × ℝ × ℝ,
      f u = u.1 * f e0 + (∑ k : Fin ch.numUsers, u.2.1 k * f (ek k)) +
        u.2.2.1 * f e1 + u.2.2.2 * f e2 := by
    intro u
    conv_lhs => rw [hdecomp u]
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
  let SxI : Matrix (Fin ch.nt) (Fin ch.nt) ℂ := 1
  have hSxI : SxI.PosDef := Matrix.PosDef.one
  let base : ℝ × (Fin ch.numUsers → ℝ) × ℝ × ℝ :=
    (1, fun k ↦ 1 - ch.channelQuad SxI k, (SxI⁻¹).trace.re - ch.crbTraceBound Γbar + 1,
      ch.powerTrace SxI - ch.power + 1)
  have hray : ∀ v : ℝ × (Fin ch.numUsers → ℝ) × ℝ × ℝ,
      (∀ M : ℝ, 0 < M → base + M • v ∈ Sopen) → 0 ≤ f v := fun v hv ↦
    nonneg_of_ray_mem f.toLinearMap fun M hM ↦ hf (base + M • v) (hv M hM)
  have hf0_nn : 0 ≤ f e0 := by
    refine hray e0 fun M hM ↦ hmem_Sopen.mpr ?_
    refine ⟨SxI, 0, hSxI, ?_, fun k ↦ ?_, ?_, ?_⟩
    · dsimp only [base, e0]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one]
      linarith
    · dsimp only [base, e0]
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, add_zero]
      linarith
    · dsimp only [base, e0]
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
        mul_zero, add_zero]
      linarith
    · dsimp only [base, e0]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
      linarith
  have hfk_nn : ∀ k : Fin ch.numUsers, 0 ≤ f (ek k) := fun k ↦ by
    refine hray (ek k) fun M hM ↦ hmem_Sopen.mpr ?_
    refine ⟨SxI, 0, hSxI, ?_, fun j ↦ ?_, ?_, ?_⟩
    · dsimp only [base, ek]
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero]
      linarith
    · dsimp only [base, ek]
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> linarith
    · dsimp only [base, ek]
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
        mul_zero, add_zero]
      linarith
    · dsimp only [base, ek]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
      linarith
  have hf1_nn : 0 ≤ f e1 := by
    refine hray e1 fun M hM ↦ hmem_Sopen.mpr ?_
    refine ⟨SxI, 0, hSxI, ?_, fun k ↦ ?_, ?_, ?_⟩
    · dsimp only [base, e1]
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero]
      linarith
    · dsimp only [base, e1]
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, add_zero]
      linarith
    · dsimp only [base, e1]
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_one]
      linarith
    · dsimp only [base, e1]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
      linarith
  have hf2_nn : 0 ≤ f e2 := by
    refine hray e2 fun M hM ↦ hmem_Sopen.mpr ?_
    refine ⟨SxI, 0, hSxI, ?_, fun k ↦ ?_, ?_, ?_⟩
    · dsimp only [base, e2]
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero]
      linarith
    · dsimp only [base, e2]
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, add_zero]
      linarith
    · dsimp only [base, e2]
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
        mul_zero, add_zero]
      linarith
    · dsimp only [base, e2]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
      linarith
  obtain ⟨Sx₀, t₀, hSx₀_pd, hSx₀_k, hSx₀_c, hSx₀_p⟩ := ch.exists_p11Slater hWell hΓ
  have hSlater_mem : ((-t₀ + 1, 0, 0, 0) : ℝ × (Fin ch.numUsers → ℝ) × ℝ × ℝ) ∈ Sopen := by
    rw [hmem_Sopen]
    refine ⟨Sx₀, t₀, hSx₀_pd, by dsimp; linarith, fun k ↦ ?_, ?_, ?_⟩
    · dsimp only [Pi.zero_apply]; linarith [hSx₀_k k]
    · dsimp only; linarith
    · dsimp only; linarith
  have hSlater_lt := hf (-t₀ + 1, 0, 0, 0) hSlater_mem
  rw [hf_expand (-tStar, 0, 0, 0), hf_expand (-t₀ + 1, 0, 0, 0)] at hSlater_lt
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hSlater_lt
  have hf0_pos : 0 < f e0 := by
    refine lt_of_le_of_ne hf0_nn fun heq ↦ ?_
    rw [← heq] at hSlater_lt
    linarith
  let muStar : Fin ch.numUsers → ℝ := fun k ↦ f (ek k) / f e0
  let lam1Star : ℝ := f e1 / f e0
  let lam2Star : ℝ := f e2 / f e0
  have hle_lag : ∀ (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (t : ℝ), Sx.PosDef →
      -tStar ≤ ch.lagrangian Γbar Sx t lam1Star lam2Star muStar := by
    intro Sx t hSx
    let pt : ℝ × (Fin ch.numUsers → ℝ) × ℝ × ℝ :=
      (-t, fun k ↦ t - ch.channelQuad Sx k,
        (Sx⁻¹).trace.re - ch.crbTraceBound Γbar, ch.powerTrace Sx - ch.power)
    have hpt_le : f (-tStar, 0, 0, 0) ≤ f pt := by
      refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
      let ones : ℝ × (Fin ch.numUsers → ℝ) × ℝ × ℝ := (1, fun _ ↦ 1, 1, 1)
      have h_ones_nn : 0 ≤ f ones := by
        rw [hf_expand]
        dsimp only [ones]
        simpa only [one_mul] using add_nonneg (add_nonneg (add_nonneg hf0_nn
          (Finset.sum_nonneg fun k _ ↦ hfk_nn k)) hf1_nn) hf2_nn
      let ε : ℝ := δ / (f ones + 1)
      have hε_pos : 0 < ε := div_pos hδ (by linarith)
      have hmem : pt + ε • ones ∈ Sopen := by
        rw [hmem_Sopen]
        refine ⟨Sx, t, hSx, ?_, fun k ↦ ?_, ?_, ?_⟩
        · dsimp only [pt, ones]
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one]
          linarith
        · dsimp only [pt, ones]
          simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, mul_one]
          linarith
        · dsimp only [pt, ones]
          simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_one]
          linarith
        · dsimp only [pt, ones]
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
          linarith
      have hlt := hf (pt + ε • ones) hmem
      rw [map_add, map_smul, smul_eq_mul] at hlt
      have heps_le : ε * f ones < δ := by
        dsimp only [ε]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    rw [hf_expand (-tStar, 0, 0, 0), hf_expand pt] at hpt_le
    dsimp only [pt] at hpt_le
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hpt_le
    have hdiv := div_le_div_of_nonneg_right hpt_le hf0_pos.le
    have hlhs : (-tStar * f e0) / f e0 = -tStar := mul_div_cancel_right₀ _ hf0_pos.ne'
    have hrhs :
        (-t * f e0 + (∑ k : Fin ch.numUsers, (t - ch.channelQuad Sx k) * f (ek k)) +
            ((Sx⁻¹).trace.re - ch.crbTraceBound Γbar) * f e1 +
            (ch.powerTrace Sx - ch.power) * f e2) / f e0 =
          ch.lagrangian Γbar Sx t lam1Star lam2Star muStar := by
      rw [lagrangian_eq_primal_plus_slack]
      simp only [lam1Star, lam2Star, muStar, add_div, Finset.sum_div]
      rw [mul_div_cancel_right₀ _ hf0_pos.ne']
      congr 1
      · congr 1
        · congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        · ring
      · ring
    rwa [hlhs, hrhs] at hdiv
  have hbdd_star :
      BddBelow
        ((fun p : Matrix (Fin ch.nt) (Fin ch.nt) ℂ × ℝ ↦
          ch.lagrangian Γbar p.1 p.2 lam1Star lam2Star muStar) ''
            ({Sx | Sx.PosDef} ×ˢ Set.univ)) := by
    refine ⟨-tStar, ?_⟩
    rintro _ ⟨⟨Sx, t⟩, ⟨hSx, _⟩, rfl⟩
    exact hle_lag Sx t hSx
  have hlam1_nn : 0 ≤ lam1Star := div_nonneg hf1_nn hf0_pos.le
  have hlam2_nn : 0 ≤ lam2Star := div_nonneg hf2_nn hf0_pos.le
  have hmu_nn : ∀ k, 0 ≤ muStar k := fun k ↦ div_nonneg (hfk_nn k) hf0_pos.le
  obtain ⟨hsum_eq, hA_psd⟩ :=
    (ch.bddBelow_lagrangian_iff Γbar lam1Star lam2Star hlam1_nn muStar).mp hbdd_star
  have hD11 : ch.IsDualFeasible lam1Star lam2Star muStar :=
    ⟨hsum_eq, hA_psd, hlam1_nn, hlam2_nn, hmu_nn⟩
  have hge_dual : -tStar ≤ ch.dualFun Γbar lam1Star lam2Star muStar := by
    rw [dualFun_def]
    refine le_csInf ⟨ch.lagrangian Γbar 1 0 lam1Star lam2Star muStar,
      ⟨(1, 0), ⟨Matrix.PosDef.one, Set.mem_univ _⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨Sx, t⟩, ⟨hSx, _⟩, rfl⟩
    exact hle_lag Sx t hSx
  have hle_dual : ch.dualFun Γbar lam1Star lam2Star muStar ≤ -tStar :=
    ch.weak_duality_p11_d11 hFeas hD11
  have heq_dual : ch.dualFun Γbar lam1Star lam2Star muStar = -tStar :=
    le_antisymm hle_dual hge_dual
  refine ⟨lam1Star, lam2Star, muStar, hD11, heq_dual, fun lam1 lam2 mu hD ↦ ?_⟩
  rw [heq_dual]
  exact ch.weak_duality_p11_d11 hFeas hD

/-- Strong duality between the dual supremum and primal epigraph infimum under Slater's condition
`ch.crbMin < Γbar`. -/
theorem strong_duality_p11_d11 (ch : MulticastISACChannel) (hWell : ch.IsWellPosed)
    {Γbar : ℝ} (hΓ : ch.crbMin < Γbar) :
    sSup
        ((fun p : ℝ × ℝ × (Fin ch.numUsers → ℝ) ↦ ch.dualFun Γbar p.1 p.2.1 p.2.2) ''
          {p | ch.IsDualFeasible p.1 p.2.1 p.2.2}) =
      sInf
        ((fun p : Matrix (Fin ch.nt) (Fin ch.nt) ℂ × ℝ ↦ -p.2) ''
          {p | ch.IsP11Feasible Γbar p.1 p.2}) := by
  obtain ⟨SxStar, tStar, hP11, hOpt⟩ := ch.exists_p11Optimal hWell hΓ.le
  obtain ⟨lam1Star, lam2Star, muStar, hD11, hEq, _⟩ :=
    ch.exists_d11Optimal hWell hΓ hP11 hOpt
  have hSup :
      sSup
          ((fun p : ℝ × ℝ × (Fin ch.numUsers → ℝ) ↦ ch.dualFun Γbar p.1 p.2.1 p.2.2) ''
            {p | ch.IsDualFeasible p.1 p.2.1 p.2.2}) = -tStar := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨ch.dualFun Γbar lam1Star lam2Star muStar,
        ⟨(lam1Star, lam2Star, muStar), hD11, rfl⟩⟩ ?_
      rintro _ ⟨⟨lam1, lam2, mu⟩, hD, rfl⟩
      exact ch.weak_duality_p11_d11 hP11 hD
    · rw [← hEq]
      refine le_csSup ⟨-tStar, ?_⟩ ⟨(lam1Star, lam2Star, muStar), hD11, rfl⟩
      rintro _ ⟨⟨lam1, lam2, mu⟩, hD, rfl⟩
      exact ch.weak_duality_p11_d11 hP11 hD
  have hInf :
      sInf
          ((fun p : Matrix (Fin ch.nt) (Fin ch.nt) ℂ × ℝ ↦ -p.2) ''
            {p | ch.IsP11Feasible Γbar p.1 p.2}) = -tStar := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨-tStar, by rintro _ ⟨⟨Sx, t⟩, hFeas, rfl⟩; exact hOpt Sx t hFeas⟩
        ⟨(SxStar, tStar), hP11, rfl⟩
    · refine le_csInf ⟨-tStar, ⟨(SxStar, tStar), hP11, rfl⟩⟩ ?_
      rintro _ ⟨⟨Sx, t⟩, hFeas, rfl⟩
      exact hOpt Sx t hFeas
  rw [hSup, hInf]

/-- KKT complementary slackness for any zero-gap primal-dual feasible pair. -/
theorem complementary_slackness_p11_d11 (ch : MulticastISACChannel)
    {Γbar : ℝ} {SxStar : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} {tStar lam1Star lam2Star : ℝ}
    {muStar : Fin ch.numUsers → ℝ}
    (hP11 : ch.IsP11Feasible Γbar SxStar tStar)
    (hD11 : ch.IsDualFeasible lam1Star lam2Star muStar)
    (hEq : ch.dualFun Γbar lam1Star lam2Star muStar = -tStar) :
    ch.lagrangian Γbar SxStar tStar lam1Star lam2Star muStar = -tStar ∧
      (∀ k : Fin ch.numUsers, muStar k * (tStar - ch.channelQuad SxStar k) = 0) ∧
      lam1Star * ((SxStar⁻¹).trace.re - ch.crbTraceBound Γbar) = 0 ∧
      lam2Star * (ch.powerTrace SxStar - ch.power) = 0 := by
  rw [isP11Feasible_iff] at hP11
  rw [isDualFeasible_iff] at hD11
  have hge : -tStar ≤ ch.lagrangian Γbar SxStar tStar lam1Star lam2Star muStar := by
    rw [← hEq]
    exact ch.dualFun_le_lagrangian Γbar hD11.1 hD11.2.1 hD11.2.2.1 hP11.1 tStar
  have hs1 : ∑ k : Fin ch.numUsers, muStar k * (tStar - ch.channelQuad SxStar k) ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hD11.2.2.2.2 k) (sub_nonpos.mpr (hP11.2.1 k))
  have hs2 : lam1Star * ((SxStar⁻¹).trace.re - ch.crbTraceBound Γbar) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hD11.2.2.1 (sub_nonpos.mpr hP11.2.2.1)
  have hs3 : lam2Star * (ch.powerTrace SxStar - ch.power) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hD11.2.2.2.1 (sub_nonpos.mpr hP11.2.2.2)
  rw [lagrangian_eq_primal_plus_slack] at hge
  have h_sum_zero :
      ∑ k : Fin ch.numUsers, muStar k * (tStar - ch.channelQuad SxStar k) = 0 := by
    linarith
  have h_lam1_zero : lam1Star * ((SxStar⁻¹).trace.re - ch.crbTraceBound Γbar) = 0 := by
    linarith
  have h_lam2_zero : lam2Star * (ch.powerTrace SxStar - ch.power) = 0 := by
    linarith
  have h_each_zero :
      ∀ k : Fin ch.numUsers, muStar k * (tStar - ch.channelQuad SxStar k) = 0 := by
    intro k
    have h_neg_sum :
        ∑ j : Fin ch.numUsers, -(muStar j * (tStar - ch.channelQuad SxStar j)) = 0 := by
      rw [Finset.sum_neg_distrib, h_sum_zero, neg_zero]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hD11.2.2.2.2 j)
        (sub_nonpos.mpr (hP11.2.1 j)))] at h_neg_sum
    exact neg_eq_zero.mp (h_neg_sum k (Finset.mem_univ k))
  refine ⟨?_, h_each_zero, h_lam1_zero, h_lam2_zero⟩
  rw [lagrangian_eq_primal_plus_slack, h_sum_zero, h_lam1_zero, h_lam2_zero]
  ring

end MulticastISACChannel

end Papers.arxiv_2205_15615
