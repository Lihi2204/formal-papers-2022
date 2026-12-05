/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asil Koc, Tho Le-Ngoc, "Nature-Inspired
   Intelligent {\alpha}-Fair Hybrid Precoding in Multiuser Massive Multiple-Input
   Multiple-Output Systems", arXiv:2207.08588 (v1), https://arxiv.org/abs/2207.08588. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08588.SystemModel
public import Papers.arxiv_2207_08588.PrecoderCalculus
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Optimal Digital Baseband Precoder Structure and Normalized Parameterization

Formalization of Section IV.B (`\eqref{eq_obj_2_BB}`, Proposition 1 `\eqref{eq_BB_vector}`, and
the normalized search-agent parameterization `\eqref{eq_search_agent}`–`\eqref{eq_obj_3_BB}`) of
Asil Koc and Tho Le-Ngoc, *Nature-Inspired Intelligent $\alpha$-Fair Hybrid Precoding in Multiuser
Massive Multiple-Input Multiple-Output Systems* (`arXiv:2207.08588v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2207_08588.gramChannelMatrix_posSemidef`,
  `Papers.arxiv_2207_08588.kktDualMatrix_posDef`,
  `Papers.arxiv_2207_08588.kktDualMatrix_isUnit`,
  `Papers.arxiv_2207_08588.kktResolventDir`,
  `Papers.arxiv_2207_08588.kktResolventDir_ne_zero`:
  positive semidefiniteness of `A_k`, positive definiteness and invertibility of the KKT dual
  matrix `I + ∑ u, (β_u / σ^2) A_u`, and nonvanishing of the regularized resolvent direction.
- `Papers.arxiv_2207_08588.optBBVec`,
  `Papers.arxiv_2207_08588.norm_sq_optBBVec`,
  `Papers.arxiv_2207_08588.sum_norm_sq_optBBVec`:
  closed-form Proposition 1 baseband precoder vector `\eqref{eq_BB_vector}` and power identities.
- `Papers.arxiv_2207_08588.sinr_pos_of_hpAlphaFairObj_ne_bot_of_one_le`,
  `Papers.arxiv_2207_08588.sinr_pos_of_isMaxOn_of_lt_one`,
  `Papers.arxiv_2207_08588.sinr_pos_of_isMaxOn_of_pos`:
  automatic strict SINR positivity for global `\alpha`-fair maximizers when `\alpha > 0`.
- `Papers.arxiv_2207_08588.proposition_one_up_to_phase`,
  `Papers.arxiv_2207_08588.proposition_one_global_exact`:
  Proposition 1 (`\eqref{eq_BB_vector}`) up to per-user unit phase for local maximizers and exact
  zero-phase realization for a phase-aligned global maximizer.
- `Papers.arxiv_2207_08588.bbNormSq_eq_of_isMaxOn_hpAlphaFairObj`,
  `Papers.arxiv_2207_08588.isMinPower_of_isMax_hpAlphaFairObj`:
  SINR-target power-minimization reduction `\eqref{eq_obj_2_BB}` for global maximizers.
- `Papers.arxiv_2207_08588.normScalar`,
  `Papers.arxiv_2207_08588.IsFeasibleAgent`,
  `Papers.arxiv_2207_08588.paramBBVec`,
  `Papers.arxiv_2207_08588.bbNormSq_paramBBVec_eq`,
  `Papers.arxiv_2207_08588.exists_feasibleAgent_realizing_optBBVec`,
  `Papers.arxiv_2207_08588.exists_isMaxOn_feasibleAgent_of_isMaxOn_ball`:
  normalized `2K`-parameter search-agent representation (`\eqref{eq_search_agent}`–
  `\eqref{eq_obj_3_BB}`) and equivalence with the ball-constrained digital BB problem.

## Source correspondence

- `\eqref{eq_obj_2_BB}` (`L743–776`): `bbNormSq_eq_of_isMaxOn_hpAlphaFairObj`,
  `isMinPower_of_isMax_hpAlphaFairObj`.
- Proposition 1 `\eqref{eq_BB_vector}` (`L778–808`): `kktDualMatrix_posDef`,
  `kktDualMatrix_isUnit`, `kktResolventDir`, `optBBVec`, `proposition_one_up_to_phase`,
  `proposition_one_global_exact`.
- `\eqref{eq_search_agent}`–`\eqref{eq_obj_3_BB}` (`L813–935`): `normScalar`, `IsFeasibleAgent`,
  `paramBBVec`, `bbNormSq_paramBBVec_eq`, `exists_feasibleAgent_realizing_optBBVec`,
  `exists_isMaxOn_feasibleAgent_of_isMaxOn_ball`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_08588

open Complex Filter Matrix Optimization Topology
open scoped ComplexOrder InnerProductSpace

/-! ### Positivity and invertibility of the KKT dual matrix -/

section DualMatrix

/-- Each rank-1 effective channel Gram matrix `A_k = Fᴴ h_k* h_kᵀ F` is positive
semidefinite. -/
theorem gramChannelMatrix_posSemidef {M N_RF : ℕ}
    (F : Matrix (Fin M) (Fin N_RF) ℂ) (hk : Fin M → ℂ) :
    (gramChannelMatrix F hk).PosSemidef := by
  rw [gramChannelMatrix_def]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- For `0 < σSq` and `∀ u, 0 ≤ β u`, the regularized dual matrix
`kktDualMatrix h F σSq β = I + ∑ u, (β u / σSq) A_u` is positive definite. -/
theorem kktDualMatrix_posDef {M N_RF K : ℕ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) {β : Fin K → ℝ} (hβ : ∀ u : Fin K, 0 ≤ β u) :
    (kktDualMatrix h F σSq β).PosDef := by
  rw [kktDualMatrix_def]
  refine Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_sum Finset.univ fun u _ ↦ ?_)
  exact (gramChannelMatrix_posSemidef F (h u)).smul
    (Complex.zero_le_real.2 (div_nonneg (hβ u) hσ.le))

/-- For `0 < σSq` and `∀ u, 0 ≤ β u`, `kktDualMatrix h F σSq β` is invertible (`IsUnit`). -/
theorem kktDualMatrix_isUnit {M N_RF K : ℕ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) {β : Fin K → ℝ} (hβ : ∀ u : Fin K, 0 ≤ β u) :
    IsUnit (kktDualMatrix h F σSq β) :=
  (kktDualMatrix_posDef h F hσ hβ).isUnit

/-- Dual resolvent beamforming vector `(I + ∑ u, (β u / σSq) A_u)⁻¹ *ᵥ h̃_k` in
`EuclideanSpace ℂ (Fin N_RF)`. -/
noncomputable def kktResolventDir {M N_RF K : ℕ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (σSq : ℝ) (β : Fin K → ℝ) (k : Fin K) : EuclideanSpace ℂ (Fin N_RF) :=
  WithLp.toLp 2 ((kktDualMatrix h F σSq β)⁻¹ *ᵥ WithLp.ofLp (effectiveChannelVec F (h k)))

/-- Definitional unfolding of `kktResolventDir`. -/
theorem kktResolventDir_def {M N_RF K : ℕ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (σSq : ℝ) (β : Fin K → ℝ) (k : Fin K) :
    kktResolventDir h F σSq β k =
      WithLp.toLp 2
        ((kktDualMatrix h F σSq β)⁻¹ *ᵥ WithLp.ofLp (effectiveChannelVec F (h k))) := by
  rw [kktResolventDir]

private lemma matrix_mulVec_nonsing_inv_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A) (v : Fin n → ℂ) :
    A *ᵥ (A⁻¹ *ᵥ v) = v := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]

private lemma matrix_nonsing_inv_mulVec_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A) (v : Fin n → ℂ) :
    A⁻¹ *ᵥ (A *ᵥ v) = v := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]

/-- Applying `kktDualMatrix h F σSq β` to `kktResolventDir h F σSq β k` recovers the
effective channel vector `effectiveChannelVec F (h k)`. -/
theorem kktDualMatrix_mulVec_kktResolventDir {M N_RF K : ℕ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) {β : Fin K → ℝ} (hβ : ∀ u : Fin K, 0 ≤ β u) (k : Fin K) :
    kktDualMatrix h F σSq β *ᵥ WithLp.ofLp (kktResolventDir h F σSq β k) =
      WithLp.ofLp (effectiveChannelVec F (h k)) := by
  rw [kktResolventDir_def]
  exact matrix_mulVec_nonsing_inv_eq (kktDualMatrix_isUnit h F hσ hβ) _

/-- When `0 < σSq`, `∀ u, 0 ≤ β u`, and `effectiveChannelVec F (h k) ≠ 0`, the resolvent
direction `kktResolventDir h F σSq β k` is nonzero. -/
theorem kktResolventDir_ne_zero {M N_RF K : ℕ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) {β : Fin K → ℝ} (hβ : ∀ u : Fin K, 0 ≤ β u) {k : Fin K}
    (hk : effectiveChannelVec F (h k) ≠ 0) :
    kktResolventDir h F σSq β k ≠ 0 := by
  intro h0
  have hmul := kktDualMatrix_mulVec_kktResolventDir h F hσ hβ k
  rw [h0, WithLp.ofLp_zero, Matrix.mulVec_zero] at hmul
  exact hk (WithLp.ofLp_injective 2 hmul.symm)

/-- When `0 < σSq`, `∀ u, 0 ≤ β u`, and `effectiveChannelVec F (h k) ≠ 0`, the norm of
`kktResolventDir h F σSq β k` is strictly positive. -/
theorem norm_kktResolventDir_pos {M N_RF K : ℕ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) {β : Fin K → ℝ} (hβ : ∀ u : Fin K, 0 ≤ β u) {k : Fin K}
    (hk : effectiveChannelVec F (h k) ≠ 0) :
    0 < ‖kktResolventDir h F σSq β k‖ :=
  norm_pos_iff.2 (kktResolventDir_ne_zero h F hσ hβ hk)

end DualMatrix

/-! ### Closed-form digital BB precoder vector -/

section ClosedFormBB

/-- Closed-form Proposition 1 digital BB precoder vector `\eqref{eq_BB_vector}` for UE `k`:
`√(p k)` times the unit-normalized resolvent direction `(I + ∑ u, (β u / σ^2) A_u)⁻¹ Fᴴ h_k*`.
-/
noncomputable def optBBVec {M N_RF K : ℕ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (σSq : ℝ) (p β : Fin K → ℝ) (k : Fin K) : EuclideanSpace ℂ (Fin N_RF) :=
  (Real.sqrt (p k) : ℂ) •
    ((‖kktResolventDir h F σSq β k‖ : ℂ)⁻¹ • kktResolventDir h F σSq β k)

/-- Definitional unfolding of `optBBVec`. -/
theorem optBBVec_def {M N_RF K : ℕ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (σSq : ℝ) (p β : Fin K → ℝ) (k : Fin K) :
    optBBVec h F σSq p β k =
      (Real.sqrt (p k) : ℂ) •
        ((‖kktResolventDir h F σSq β k‖ : ℂ)⁻¹ • kktResolventDir h F σSq β k) := by
  rw [optBBVec]

/-- If `p k ≤ 0` (in particular `p k = 0`), then `optBBVec h F σSq p β k = 0`. -/
theorem optBBVec_eq_zero_of_nonpos {M N_RF K : ℕ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (σSq : ℝ) (p β : Fin K → ℝ) {k : Fin K} (hp : p k ≤ 0) :
    optBBVec h F σSq p β k = 0 := by
  rw [optBBVec_def, Real.sqrt_eq_zero_of_nonpos hp, Complex.ofReal_zero, zero_smul]

/-- For `0 < σSq`, `∀ u, 0 ≤ β u`, `0 ≤ p k`, and `effectiveChannelVec F (h k) ≠ 0`, the
squared norm of `optBBVec h F σSq p β k` equals `p k`. -/
theorem norm_sq_optBBVec {M N_RF K : ℕ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) {p β : Fin K → ℝ} (hβ : ∀ u : Fin K, 0 ≤ β u) {k : Fin K}
    (hp : 0 ≤ p k) (hk : effectiveChannelVec F (h k) ≠ 0) :
    ‖optBBVec h F σSq p β k‖ ^ 2 = p k := by
  have hd_pos : 0 < ‖kktResolventDir h F σSq β k‖ :=
    norm_kktResolventDir_pos h F hσ hβ hk
  rw [optBBVec_def, norm_smul, norm_smul, Complex.norm_real, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hd_pos.le,
    inv_mul_cancel₀ hd_pos.ne', mul_one, Real.sq_sqrt hp]

/-- Total squared Frobenius norm of `optBBVec h F σSq p β` equals `∑ k, p k` when all user
powers are nonnegative and every effective channel vector is nonzero. -/
theorem sum_norm_sq_optBBVec {M N_RF K : ℕ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) {p β : Fin K → ℝ} (hp : ∀ k : Fin K, 0 ≤ p k)
    (hβ : ∀ u : Fin K, 0 ≤ β u) (hchan : ∀ k : Fin K, effectiveChannelVec F (h k) ≠ 0) :
    ∑ k : Fin K, ‖optBBVec h F σSq p β k‖ ^ 2 = ∑ k : Fin K, p k :=
  Finset.sum_congr rfl fun k _ ↦ norm_sq_optBBVec h F hσ hβ (hp k) (hchan k)

/-- `bbNormSq (optBBVec h F σSq p β) = ∑ k, p k` under nonnegativity of `p`, `β`, `0 < σSq`,
and nonvanishing effective channels. -/
theorem bbNormSq_optBBVec {M N_RF K : ℕ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) {p β : Fin K → ℝ} (hp : ∀ k : Fin K, 0 ≤ p k)
    (hβ : ∀ u : Fin K, 0 ≤ β u) (hchan : ∀ k : Fin K, effectiveChannelVec F (h k) ≠ 0) :
    bbNormSq (optBBVec h F σSq p β) = ∑ k : Fin K, p k := by
  rw [bbNormSq_def]
  exact sum_norm_sq_optBBVec h F hσ hp hβ hchan

end ClosedFormBB

/-! ### Automatic SINR positivity for α > 0 -/

section AutomaticSINRPos

/-- For `1 ≤ α`, finiteness `hpAlphaFairObj α h F B σSq ≠ ⊥` immediately forces every UE rate
to be strictly positive. -/
theorem ueRate_pos_of_hpAlphaFairObj_ne_bot_of_one_le {M N_RF K : ℕ} {α : ℝ}
    (hα : 1 ≤ α) (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (B : Fin K → EuclideanSpace ℂ (Fin N_RF)) (σSq : ℝ)
    (hne : hpAlphaFairObj α h F B σSq ≠ ⊥) :
    ∀ k : Fin K, 0 < ueRate h F B σSq k := by
  intro k
  rw [hpAlphaFairObj_def, alphaFairnessObj_ne_bot_iff] at hne
  rcases alphaUtility_ne_bot_iff.1 (hne k) with hpos | ⟨_, hlt⟩
  · exact hpos
  · exact False.elim ((not_lt.2 hα) hlt)

/-- For `1 ≤ α` and `0 ≤ σSq`, finiteness `hpAlphaFairObj α h F B σSq ≠ ⊥` implies strict
positivity of every UE's SINR. -/
theorem sinr_pos_of_hpAlphaFairObj_ne_bot_of_one_le {M N_RF K : ℕ} {α σSq : ℝ}
    (hσ : 0 ≤ σSq) (hα : 1 ≤ α) (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (B : Fin K → EuclideanSpace ℂ (Fin N_RF)) (hne : hpAlphaFairObj α h F B σSq ≠ ⊥) :
    ∀ k : Fin K, 0 < sinr h F B σSq k := by
  intro k
  have hr := ueRate_pos_of_hpAlphaFairObj_ne_bot_of_one_le hα h F B σSq hne k
  rw [ueRate_def, Real.logb] at hr
  have hlog : 0 < Real.log (1 + sinr h F B σSq k) :=
    (div_pos_iff_of_pos_right (Real.log_pos one_lt_two)).1 hr
  have h1s : 0 < 1 + sinr h F B σSq k := by linarith [sinr_nonneg h F B hσ k]
  linarith [(Real.log_pos_iff h1s.le).1 hlog]

private lemma norm_add_sq_of_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (h : ⟪x, y⟫_ℂ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have hyx : ⟪y, x⟫_ℂ = 0 := by rw [← inner_conj_symm, h, map_zero]
  have hin : ⟪x + y, x + y⟫_ℂ = ⟪x, x⟫_ℂ + ⟪y, y⟫_ℂ := by
    rw [inner_add_left, inner_add_right, inner_add_right, h, hyx]
    simp
  have hre := congrArg Complex.re hin
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    Complex.add_re] at hre
  simpa [← Complex.ofReal_pow] using hre

private lemma le_logb_two_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ≤ Real.logb 2 (1 + x) := by
  have hconc : ConcaveOn ℝ (Set.Ioi 0) Real.log := strictConcaveOn_log_Ioi.concaveOn
  have hline := hconc.2 (zero_lt_one : (1 : ℝ) ∈ Set.Ioi 0) (zero_lt_two : (2 : ℝ) ∈ Set.Ioi 0)
    (sub_nonneg.2 hx1) hx0 (sub_add_cancel 1 x)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hline
  rw [show (1 - x) * 1 + x * 2 = 1 + x by ring] at hline
  rwa [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]

private lemma mvt_diff_of_hasDerivAt {f f' : ℝ → ℝ}
    (hf : ∀ c : ℝ, 0 < c → HasDerivAt f (f' c) c) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ ξ : ℝ, min x y ≤ ξ ∧ ξ ≤ max x y ∧ f x - f y = f' ξ * (x - y) := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun t ht ↦ (hf t (lt_of_lt_of_le hx ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hf t (lt_trans hx ht.1))
    have hdiff : f y - f x = f' ξ * (y - x) :=
      (div_eq_iff (sub_pos.2 hlt).ne').1 hslope.symm
    exact ⟨ξ, by simp [hlt.le, hξ.1.le], by simp [hlt.le, hξ.2.le], by linarith⟩
  · exact ⟨x, by simp, by simp, by simp⟩
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt
      (fun t ht ↦ (hf t (lt_of_lt_of_le hy ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hf t (lt_trans hy ht.1))
    have hdiff : f x - f y = f' ξ * (x - y) :=
      (div_eq_iff (sub_pos.2 hgt).ne').1 hslope.symm
    exact ⟨ξ, by simp [hgt.le, hξ.1.le], by simp [hgt.le, hξ.2.le], hdiff⟩

private lemma phi_quadratic_lower_bound {α s0 : ℝ} (hα0 : 0 < α) (hs0 : 0 < s0) :
    ∃ L ≥ 0, let φ : ℝ → ℝ := fun s ↦ alphaUtilityReal α (Real.logb 2 (1 + s))
      let φ' : ℝ := (Real.logb 2 (1 + s0)) ^ (-α) / (Real.log 2 * (1 + s0))
      0 ≤ φ' ∧ ∀ s : ℝ, s0 / 2 ≤ s → φ s - φ s0 ≥ φ' * (s - s0) - L * (s - s0) ^ 2 := by
  let φ : ℝ → ℝ := fun s ↦ alphaUtilityReal α (Real.logb 2 (1 + s))
  let dPhi : ℝ → ℝ := fun s ↦ (Real.logb 2 (1 + s)) ^ (-α) * (Real.log 2 * (1 + s))⁻¹
  let r0 : ℝ := Real.logb 2 (1 + s0 / 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hr0_pos : 0 < r0 := Real.logb_pos one_lt_two (by linarith)
  have hr_s0_pos : 0 < Real.logb 2 (1 + s0) := Real.logb_pos one_lt_two (by linarith)
  have hderiv : ∀ s : ℝ, 0 < s → HasDerivAt φ (dPhi s) s := fun s hs ↦ by
    have hs1 : 1 + s ≠ 0 := by linarith
    have hr : HasDerivAt (fun t : ℝ ↦ Real.logb 2 (1 + t)) (Real.log 2 * (1 + s))⁻¹ s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + s)⁻¹ s := by
        simpa using ((hasDerivAt_id s).const_add 1).log hs1
      have hfun : (fun t : ℝ ↦ Real.logb 2 (1 + t)) =
          fun t ↦ Real.log (1 + t) * (Real.log 2)⁻¹ := by
        ext t; rw [Real.logb, div_eq_mul_inv]
      rw [hfun]
      refine (h1.mul_const (Real.log 2)⁻¹).congr_deriv ?_
      field_simp [hlog2.ne', hs1]
    have hr_pos : 0 < Real.logb 2 (1 + s) := Real.logb_pos one_lt_two (by linarith)
    have hout := hasDerivAt_alphaUtilityReal α hr_pos
    dsimp [φ, dPhi]
    exact hout.comp s hr
  let L : ℝ := α * r0 ^ (-α - 1) * (Real.log 2)⁻¹ * (Real.log 2)⁻¹ +
    (Real.logb 2 (1 + s0)) ^ (-α) * (Real.log 2)⁻¹
  have hr0_pow : 0 ≤ r0 ^ (-α - 1) := Real.rpow_nonneg hr0_pos.le _
  have hrs0_pow : 0 ≤ (Real.logb 2 (1 + s0)) ^ (-α) := Real.rpow_nonneg hr_s0_pos.le _
  have hL_nn : 0 ≤ L := by dsimp [L]; positivity
  have hφ'_nn : 0 ≤ (Real.logb 2 (1 + s0)) ^ (-α) / (Real.log 2 * (1 + s0)) := by
    positivity
  refine ⟨L, hL_nn, hφ'_nn, fun s hs ↦ ?_⟩
  have hderiv_diff : ∀ ξ : ℝ, s0 / 2 ≤ ξ → |dPhi ξ - dPhi s0| ≤ L * |ξ - s0| := fun ξ hξ ↦ by
    have hξ0 : 0 ≤ ξ := by linarith
    have hr_le : ∀ t : ℝ, s0 / 2 ≤ t → r0 ≤ Real.logb 2 (1 + t) := fun t ht ↦ by
      dsimp [r0]; rw [Real.logb, Real.logb]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by linarith) (by linarith)) hlog2.le
    have hrξ_pos : 0 < Real.logb 2 (1 + ξ) := lt_of_lt_of_le hr0_pos (hr_le ξ hξ)
    have hrs0_pos : 0 < Real.logb 2 (1 + s0) := lt_of_lt_of_le hr0_pos (hr_le s0 (by linarith))
    obtain ⟨η, hη_lo, _, hpow_eq⟩ := mvt_diff_of_hasDerivAt
      (f := fun t : ℝ ↦ t ^ (-α)) (f' := fun t ↦ -α * t ^ (-α - 1))
      (fun c hc ↦ Real.hasDerivAt_rpow_const (Or.inl hc.ne')) hrξ_pos hrs0_pos
    obtain ⟨ζ, hζ_lo, _, hlog_eq⟩ := mvt_diff_of_hasDerivAt
      (f := fun t : ℝ ↦ Real.log t) (f' := fun t ↦ t⁻¹)
      (fun c hc ↦ Real.hasDerivAt_log hc.ne')
      (by linarith : (0 : ℝ) < 1 + ξ) (by linarith : (0 : ℝ) < 1 + s0)
    have hη_ge : r0 ≤ η := le_trans (le_min (hr_le ξ hξ) (hr_le s0 (by linarith))) hη_lo
    have hζ_ge : 1 ≤ ζ := le_trans (le_min (by linarith) (by linarith)) hζ_lo
    have hlog_diff : |Real.logb 2 (1 + ξ) - Real.logb 2 (1 + s0)| ≤
        (Real.log 2)⁻¹ * |ξ - s0| := by
      rw [Real.logb, Real.logb, ← sub_div, hlog_eq, abs_div, abs_mul, abs_of_pos hlog2,
        abs_of_pos (inv_pos.2 (lt_of_lt_of_le zero_lt_one hζ_ge)), div_eq_inv_mul]
      have hsub : (1 + ξ) - (1 + s0) = ξ - s0 := by ring
      rw [hsub]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _)
        (inv_le_one_of_one_le₀ hζ_ge)) (inv_nonneg.2 hlog2.le)
    have hf1 : |(Real.logb 2 (1 + ξ)) ^ (-α) - (Real.logb 2 (1 + s0)) ^ (-α)| ≤
        α * r0 ^ (-α - 1) * (Real.log 2)⁻¹ * |ξ - s0| := by
      rw [hpow_eq, abs_mul, abs_mul, abs_neg, abs_of_pos hα0,
        abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hr0_pos hη_ge) _)]
      have hpow_le := Real.rpow_le_rpow_of_nonpos hr0_pos hη_ge (by linarith : -α - 1 ≤ 0)
      calc α * η ^ (-α - 1) * |Real.logb 2 (1 + ξ) - Real.logb 2 (1 + s0)|
          ≤ α * r0 ^ (-α - 1) * ((Real.log 2)⁻¹ * |ξ - s0|) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hα0.le) hlog_diff (abs_nonneg _)
              (by positivity)
        _ = α * r0 ^ (-α - 1) * (Real.log 2)⁻¹ * |ξ - s0| := by ring
    have hf2_bd : |(Real.log 2 * (1 + ξ))⁻¹| ≤ (Real.log 2)⁻¹ := by
      rw [abs_of_nonneg (inv_nonneg.2 (by positivity))]
      exact inv_anti₀ hlog2 (le_mul_of_one_le_right hlog2.le (by linarith))
    have hf2_diff : |(Real.log 2 * (1 + ξ))⁻¹ - (Real.log 2 * (1 + s0))⁻¹| ≤
        (Real.log 2)⁻¹ * |ξ - s0| := by
      have hid : (Real.log 2 * (1 + ξ))⁻¹ - (Real.log 2 * (1 + s0))⁻¹ =
          (Real.log 2)⁻¹ * ((s0 - ξ) / ((1 + ξ) * (1 + s0))) := by
        field_simp [hlog2.ne', (by linarith : 1 + ξ ≠ 0), (by linarith : 1 + s0 ≠ 0)]
        ring
      rw [hid, abs_mul, abs_of_pos (inv_pos.2 hlog2), abs_div, abs_sub_comm]
      have hden : 1 ≤ |(1 + ξ) * (1 + s0)| := by rw [abs_of_pos (by positivity)]; nlinarith
      exact mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) hden) (inv_nonneg.2 hlog2.le)
    have hsplit : dPhi ξ - dPhi s0 =
        ((Real.logb 2 (1 + ξ)) ^ (-α) - (Real.logb 2 (1 + s0)) ^ (-α)) *
          (Real.log 2 * (1 + ξ))⁻¹ +
          (Real.logb 2 (1 + s0)) ^ (-α) *
            ((Real.log 2 * (1 + ξ))⁻¹ - (Real.log 2 * (1 + s0))⁻¹) := by
      dsimp [dPhi]; ring
    calc |dPhi ξ - dPhi s0|
        ≤ |(Real.logb 2 (1 + ξ)) ^ (-α) - (Real.logb 2 (1 + s0)) ^ (-α)| *
            |(Real.log 2 * (1 + ξ))⁻¹| +
          |(Real.logb 2 (1 + s0)) ^ (-α)| *
            |(Real.log 2 * (1 + ξ))⁻¹ - (Real.log 2 * (1 + s0))⁻¹| := by
          rw [hsplit, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (α * r0 ^ (-α - 1) * (Real.log 2)⁻¹ * |ξ - s0|) * (Real.log 2)⁻¹ +
          (Real.logb 2 (1 + s0)) ^ (-α) * ((Real.log 2)⁻¹ * |ξ - s0|) := by
          refine add_le_add (mul_le_mul hf1 hf2_bd (abs_nonneg _) (by positivity)) ?_
          rw [abs_of_pos (Real.rpow_pos_of_pos hrs0_pos _)]
          exact mul_le_mul_of_nonneg_left hf2_diff (Real.rpow_pos_of_pos hrs0_pos _).le
      _ = L * |ξ - s0| := by dsimp [L]; ring
  obtain ⟨ξ, hξ_lo, hξ_hi, hphi_eq⟩ := mvt_diff_of_hasDerivAt hderiv (by linarith) hs0
  have hξ_mem : s0 / 2 ≤ ξ := le_trans (le_min hs (by linarith)) hξ_lo
  have hξ_dist : |ξ - s0| ≤ |s - s0| := by
    rw [abs_le]
    rcases le_total s s0 with hle | hle
    · have hmin : min s s0 = s := min_eq_left hle
      have hmax : max s s0 = s0 := max_eq_right hle
      rw [hmin] at hξ_lo; rw [hmax] at hξ_hi
      rw [abs_of_nonpos (sub_nonpos.2 hle)]
      constructor <;> linarith
    · have hmin : min s s0 = s0 := min_eq_right hle
      have hmax : max s s0 = s := max_eq_left hle
      rw [hmin] at hξ_lo; rw [hmax] at hξ_hi
      rw [abs_of_nonneg (sub_nonneg.2 hle)]
      constructor <;> linarith
  have hbound : |φ s - φ s0 - dPhi s0 * (s - s0)| ≤ L * (s - s0) ^ 2 := by
    rw [hphi_eq, ← sub_mul, abs_mul]
    calc |dPhi ξ - dPhi s0| * |s - s0|
        ≤ (L * |ξ - s0|) * |s - s0| :=
          mul_le_mul_of_nonneg_right (hderiv_diff ξ hξ_mem) (abs_nonneg _)
      _ ≤ (L * |s - s0|) * |s - s0| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_dist hL_nn) (abs_nonneg _)
      _ = L * (s - s0) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  have hdiv_eq : (Real.logb 2 (1 + s0)) ^ (-α) / (Real.log 2 * (1 + s0)) = dPhi s0 := by
    dsimp [dPhi]; rw [div_eq_mul_inv]
  rw [hdiv_eq]
  linarith [(abs_le.1 hbound).1]

private lemma sinr_perturbation_symm_eventually {M N_RF K : ℕ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    {σSq P_T : ℝ} (hσ : 0 < σSq) (hP : 0 < P_T)
    (BStar : Fin K → EuclideanSpace ℂ (Fin N_RF))
    (k u : Fin K) (huk : u ≠ k) (e_k : EuclideanSpace ℂ (Fin N_RF))
    (hsu : 0 < sinr h F BStar σSq u) :
    let B : ℝ → Fin K → EuclideanSpace ℂ (Fin N_RF) := fun t j ↦
      (Real.sqrt (1 - t ^ 2 / P_T) : ℂ) • BStar j + if j = k then (t : ℂ) • e_k else 0
    ∃ C_lip C_sym : ℝ, 0 ≤ C_lip ∧ 0 ≤ C_sym ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
      sinr h F BStar σSq u / 2 ≤ sinr h F (B t) σSq u ∧
      |sinr h F (B t) σSq u - sinr h F BStar σSq u| ≤ C_lip * |t| ∧
      |sinr h F (B t) σSq u + sinr h F (B (-t)) σSq u - 2 * sinr h F BStar σSq u| ≤
        C_sym * t ^ 2 := by
  intro B
  let hEff := effectiveChannelVec F (h u)
  let A_u : ℝ := ‖⟪hEff, BStar u⟫_ℂ‖ ^ 2
  let D0 : ℝ := sinrDenom h F BStar σSq u
  let z : ℂ := ⟪hEff, BStar k⟫_ℂ
  let w : ℂ := ⟪hEff, e_k⟫_ℂ
  let a_u : ℝ := 2 * Complex.re (star z * w)
  let b_u : ℝ := ‖w‖ ^ 2 - (D0 - σSq) / P_T
  let c : ℝ → ℝ := fun t ↦ Real.sqrt (1 - t ^ 2 / P_T)
  let D_aux : ℝ → ℝ := fun t ↦ D0 + t * c t * a_u + t ^ 2 * b_u
  have hD0_pos : 0 < D0 := sinrDenom_pos h F BStar hσ u
  have hc_cont : ContinuousAt c 0 := by
    have hsub : ContinuousAt (fun t : ℝ ↦ 1 - t ^ 2 / P_T) 0 :=
      continuousAt_const.sub ((continuousAt_id.pow 2).div_const P_T)
    exact hsub.sqrt
  have hc0 : c 0 = 1 := by simp [c]
  have hD_cont : ContinuousAt D_aux 0 :=
    (continuousAt_const.add ((continuousAt_id.mul hc_cont).mul continuousAt_const)).add
      ((continuousAt_id.pow 2).mul continuousAt_const)
  have hneg0 : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -t) (𝓝 (0 : ℝ)) (𝓝 (-(0 : ℝ))) := continuous_neg.tendsto 0
    rwa [neg_zero] at h1
  have hD_nt_cont : ContinuousAt (fun t ↦ D_aux (-t)) 0 := by
    change Tendsto (fun t : ℝ ↦ D_aux (-t)) (𝓝 0) (𝓝 (D_aux (-0)))
    rw [neg_zero]
    exact hD_cont.tendsto.comp hneg0
  have hD_aux0 : D_aux 0 = D0 := by simp [D_aux]
  have hDenom_eq : ∀ t : ℝ, t ^ 2 ≤ P_T →
      sinrDenom h F (B t) σSq u = D_aux t := fun t ht ↦ by
    have h1_nn : 0 ≤ 1 - t ^ 2 / P_T := sub_nonneg.2 ((div_le_one hP).2 ht)
    have hc2 : c t ^ 2 = 1 - t ^ 2 / P_T := Real.sq_sqrt h1_nn
    have hk_mem : k ∈ Finset.univ.erase u := Finset.mem_erase.2 ⟨huk.symm, Finset.mem_univ k⟩
    have hterm_ne : ∀ j ∈ (Finset.univ.erase u).erase k,
        ‖⟪hEff, B t j⟫_ℂ‖ ^ 2 = (1 - t ^ 2 / P_T) * ‖⟪hEff, BStar j⟫_ℂ‖ ^ 2 := fun j hj ↦ by
      have hjk : j ≠ k := (Finset.mem_erase.1 hj).1
      simp only [B, hjk, ↓reduceIte, add_zero, hEff, inner_smul_right, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt h1_nn]
    have hterm_k : ‖⟪hEff, B t k⟫_ℂ‖ ^ 2 =
        (1 - t ^ 2 / P_T) * ‖z‖ ^ 2 + t * c t * a_u + t ^ 2 * ‖w‖ ^ 2 := by
      have hin : ⟪hEff, B t k⟫_ℂ = (c t : ℂ) * z + (t : ℂ) * w := by
        simp only [B, ↓reduceIte, inner_add_right, inner_smul_right, c, z, w, hEff]
      rw [hin, ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
      have hnorm1 : Complex.normSq ((c t : ℂ) * z) = (1 - t ^ 2 / P_T) * ‖z‖ ^ 2 := by
        rw [Complex.normSq_mul, Complex.normSq_ofReal, ← sq, hc2, Complex.normSq_eq_norm_sq]
      have hnorm2 : Complex.normSq ((t : ℂ) * w) = t ^ 2 * ‖w‖ ^ 2 := by
        rw [Complex.normSq_mul, Complex.normSq_ofReal, ← sq, Complex.normSq_eq_norm_sq]
      have hcross : 2 * ((c t : ℂ) * z * (starRingEnd ℂ) ((t : ℂ) * w)).re = t * c t * a_u := by
        rw [map_mul, Complex.conj_ofReal, mul_comm (t : ℂ) ((starRingEnd ℂ) w)]
        have h1 : (c t : ℂ) * z * ((starRingEnd ℂ) w * (t : ℂ)) =
            ((c t * t : ℝ) : ℂ) * (z * (starRingEnd ℂ) w) := by
          push_cast; ring
        have hre : (z * (starRingEnd ℂ) w).re = (star z * w).re := by
          rw [← Complex.star_def, ← Complex.conj_re (z * star w), ← Complex.star_def, star_mul,
            star_star, mul_comm]
        rw [h1, Complex.re_ofReal_mul, hre]
        dsimp [a_u]; ring
      rw [hnorm1, hnorm2, hcross]; ring
    rw [sinrDenom_def, ← Finset.add_sum_erase _ _ hk_mem, Finset.sum_congr rfl hterm_ne, hterm_k,
      ← Finset.mul_sum]
    have hsum_er : ∑ j ∈ (Finset.univ.erase u).erase k, ‖⟪hEff, BStar j⟫_ℂ‖ ^ 2 =
        (D0 - σSq) - ‖z‖ ^ 2 := by
      have hsub := Finset.add_sum_erase (Finset.univ.erase u)
        (fun j ↦ ‖⟪hEff, BStar j⟫_ℂ‖ ^ 2) hk_mem
      have hD0' : D0 = (∑ j ∈ Finset.univ.erase u, ‖⟪hEff, BStar j⟫_ℂ‖ ^ 2) + σSq :=
        sinrDenom_def h F BStar σSq u
      dsimp [z]; linarith
    rw [hsum_er]; dsimp [D_aux, b_u]; ring
  have hNum_eq : ∀ t : ℝ, t ^ 2 ≤ P_T →
      ‖⟪hEff, B t u⟫_ℂ‖ ^ 2 = (1 - t ^ 2 / P_T) * A_u := fun t ht ↦ by
    have h1_nn : 0 ≤ 1 - t ^ 2 / P_T := sub_nonneg.2 ((div_le_one hP).2 ht)
    simp only [B, huk, ↓reduceIte, add_zero, hEff, inner_smul_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt h1_nn, A_u]
  let g1 : ℝ → ℝ := fun t ↦ A_u * (-(c t * a_u) - t * (b_u + D0 / P_T)) / (D_aux t * D0)
  let g2 : ℝ → ℝ := fun t ↦ A_u * (-2 * D0 * b_u - 2 * t ^ 2 * b_u ^ 2 +
    2 * c t ^ 2 * a_u ^ 2 - (2 / P_T) * D0 * (D0 + t ^ 2 * b_u)) / (D_aux t * D_aux (-t) * D0)
  have hg1_cont : ContinuousAt g1 0 :=
    (continuousAt_const.mul ((hc_cont.mul continuousAt_const).neg.sub
      (continuousAt_id.mul continuousAt_const))).div (hD_cont.mul continuousAt_const)
      (by simp [hD_aux0, hD0_pos.ne'])
  have hg2_cont : ContinuousAt g2 0 := by
    have hnum : ContinuousAt (fun t : ℝ ↦ A_u * (-2 * D0 * b_u - 2 * t ^ 2 * b_u ^ 2 +
        2 * c t ^ 2 * a_u ^ 2 - (2 / P_T) * D0 * (D0 + t ^ 2 * b_u))) 0 :=
      continuousAt_const.mul ((((continuousAt_const.sub ((continuousAt_const.mul
        (continuousAt_id.pow 2)).mul continuousAt_const)).add ((continuousAt_const.mul
        (hc_cont.pow 2)).mul continuousAt_const)).sub (continuousAt_const.mul
        (continuousAt_const.add ((continuousAt_id.pow 2).mul continuousAt_const)))))
    exact hnum.div ((hD_cont.mul hD_nt_cont).mul continuousAt_const)
      (by simp [hD_aux0, hD0_pos.ne'])
  let C_lip : ℝ := |g1 0| + 1
  let C_sym : ℝ := |g2 0| + 1
  refine ⟨C_lip, C_sym, by positivity, by positivity, ?_⟩
  have hev_sq : ∀ᶠ t in 𝓝 (0 : ℝ), t ^ 2 ≤ P_T := by
    have hlt : ∀ᶠ t in 𝓝 (0 : ℝ), t ^ 2 < P_T :=
      (continuousAt_id.pow 2).eventually_lt continuousAt_const (by simpa using hP)
    exact hlt.mono fun _ ht ↦ ht.le
  have hev_g1 : ∀ᶠ t in 𝓝 (0 : ℝ), |g1 t| ≤ C_lip :=
    (hg1_cont.norm.eventually_lt continuousAt_const (lt_add_one ‖g1 0‖)).mono fun _ ht ↦ ht.le
  have hev_g2 : ∀ᶠ t in 𝓝 (0 : ℝ), |g2 t| ≤ C_sym :=
    (hg2_cont.norm.eventually_lt continuousAt_const (lt_add_one ‖g2 0‖)).mono fun _ ht ↦ ht.le
  have hev_D_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < D_aux t :=
    continuousAt_const.eventually_lt hD_cont (by simpa [hD_aux0] using hD0_pos)
  have hev_Dnt_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < D_aux (-t) :=
    continuousAt_const.eventually_lt hD_nt_cont (by simpa [hD_aux0] using hD0_pos)
  have hS0 : sinr h F BStar σSq u = A_u / D0 := sinr_eq_div_sinrDenom h F BStar σSq u
  have hev_half : ∀ᶠ t in 𝓝 (0 : ℝ), sinr h F BStar σSq u / 2 ≤ sinr h F (B t) σSq u := by
    have hev_t : ∀ᶠ t in 𝓝 (0 : ℝ), C_lip * |t| ≤ sinr h F BStar σSq u / 2 := by
      have hcont : ContinuousAt (fun t : ℝ ↦ C_lip * |t|) 0 :=
        continuousAt_const.mul continuousAt_id.abs
      exact (hcont.eventually_lt continuousAt_const (by simpa using half_pos hsu)).mono
        fun _ h ↦ h.le
    filter_upwards [hev_sq, hev_D_pos, hev_g1, hev_t] with t ht_sq hDt hg1t hlip_half
    have hdiff : sinr h F (B t) σSq u - sinr h F BStar σSq u = t * g1 t := by
      rw [sinr_eq_div_sinrDenom, hS0, hNum_eq t ht_sq, hDenom_eq t ht_sq]
      dsimp [g1]
      field_simp [hDt.ne', hD0_pos.ne']
      dsimp [D_aux]
      ring
    have habs : |sinr h F (B t) σSq u - sinr h F BStar σSq u| ≤ C_lip * |t| := by
      rw [hdiff, abs_mul, mul_comm C_lip |t|]
      exact mul_le_mul_of_nonneg_left hg1t (abs_nonneg t)
    linarith [(abs_le.1 habs).1]
  filter_upwards [hev_sq, hev_D_pos, hev_Dnt_pos, hev_g1, hev_g2, hev_half] with
    t ht_sq hDt hDnt hg1t hg2t hhalf
  refine ⟨hhalf, ?_, ?_⟩
  · have hdiff : sinr h F (B t) σSq u - sinr h F BStar σSq u = t * g1 t := by
      rw [sinr_eq_div_sinrDenom, hS0, hNum_eq t ht_sq, hDenom_eq t ht_sq]
      dsimp [g1]; field_simp [hDt.ne', hD0_pos.ne']; dsimp [D_aux]; ring
    rw [hdiff, abs_mul, mul_comm C_lip |t|]
    exact mul_le_mul_of_nonneg_left hg1t (abs_nonneg t)
  · have hnt_sq : (-t) ^ 2 ≤ P_T := by simpa using ht_sq
    have hcnt : c (-t) = c t := by simp [c]
    have hD2 : sinrDenom h F (B (-t)) σSq u = D_aux (-t) := hDenom_eq (-t) hnt_sq
    have hD2' : D_aux (-t) = D0 - t * c t * a_u + t ^ 2 * b_u := by
      dsimp [D_aux]; rw [hcnt, neg_mul, neg_sq]; ring
    have hcomb : sinr h F (B t) σSq u + sinr h F (B (-t)) σSq u - 2 * sinr h F BStar σSq u =
        t ^ 2 * g2 t := by
      rw [sinr_eq_div_sinrDenom, sinr_eq_div_sinrDenom, hS0,
        hNum_eq t ht_sq, hNum_eq (-t) hnt_sq, hDenom_eq t ht_sq, hD2, neg_sq]
      dsimp [g2]
      field_simp [hDt.ne', hDnt.ne', hD0_pos.ne']
      rw [hD2']
      dsimp [D_aux]
      ring
    rw [hcomb, abs_mul, abs_of_nonneg (sq_nonneg t), mul_comm C_sym (t ^ 2)]
    exact mul_le_mul_of_nonneg_left hg2t (sq_nonneg t)

/-- For `0 < α < 1`, every global maximizer of `hpAlphaFairObj α h F · σSq` on the power ball
`{B | bbNormSq B ≤ P_T}` automatically achieves strictly positive SINR for every user when
every effective channel vector is nonzero. -/
theorem sinr_pos_of_isMaxOn_of_lt_one {M N_RF K : ℕ} {α P_T σSq : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hP : 0 < P_T) (hσ : 0 < σSq)
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (hchan : ∀ k : Fin K, effectiveChannelVec F (h k) ≠ 0)
    {BStar : Fin K → EuclideanSpace ℂ (Fin N_RF)} (hB : bbNormSq BStar ≤ P_T)
    (hmax : IsMaxOn (fun B' ↦ hpAlphaFairObj α h F B' σSq) {B | bbNormSq B ≤ P_T} BStar) :
    ∀ k : Fin K, 0 < sinr h F BStar σSq k := by
  by_contra hnot
  push Not at hnot
  obtain ⟨k, hk_le⟩ := hnot
  have hk0 : sinr h F BStar σSq k = 0 := le_antisymm hk_le (sinr_nonneg h F BStar hσ.le k)
  have hinner0 : ⟪effectiveChannelVec F (h k), BStar k⟫_ℂ = 0 := by
    have hk0' := hk0
    rw [sinr_eq_div_sinrDenom, div_eq_zero_iff] at hk0'
    rcases hk0' with hsq | hD
    · exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)
    · exact absurd hD (sinrDenom_pos h F BStar hσ k).ne'
  let hk_vec := effectiveChannelVec F (h k)
  have hk_norm_pos : 0 < ‖hk_vec‖ := norm_pos_iff.2 (hchan k)
  let e_k : EuclideanSpace ℂ (Fin N_RF) := ((‖hk_vec‖ : ℂ)⁻¹) • hk_vec
  have he_norm : ‖e_k‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hk_norm_pos.le,
      inv_mul_cancel₀ hk_norm_pos.ne']
  have he_inner_hk : ⟪hk_vec, e_k⟫_ℂ = ((‖hk_vec‖ : ℝ) : ℂ) := by
    dsimp [e_k]
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    have hk_ne : (‖hk_vec‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk_norm_pos.ne'
    field_simp [hk_ne]
    rfl
  have he_orth_B : ⟪BStar k, e_k⟫_ℂ = 0 := by
    dsimp [e_k]
    have hrev : ⟪BStar k, hk_vec⟫_ℂ = 0 := by rw [← inner_conj_symm, hinner0, map_zero]
    rw [inner_smul_right, hrev, mul_zero]
  let B : ℝ → Fin K → EuclideanSpace ℂ (Fin N_RF) := fun t j ↦
    (Real.sqrt (1 - t ^ 2 / P_T) : ℂ) • BStar j + if j = k then (t : ℂ) • e_k else 0
  have hB_norm : ∀ t : ℝ, t ^ 2 ≤ P_T → bbNormSq (B t) ≤ P_T := fun t ht ↦ by
    have h1_nn : 0 ≤ 1 - t ^ 2 / P_T := sub_nonneg.2 ((div_le_one hP).2 ht)
    have hc2 : (Real.sqrt (1 - t ^ 2 / P_T)) ^ 2 = 1 - t ^ 2 / P_T := Real.sq_sqrt h1_nn
    rw [bbNormSq_def]
    have hterm : ∀ j : Fin K, ‖B t j‖ ^ 2 =
        (1 - t ^ 2 / P_T) * ‖BStar j‖ ^ 2 + if j = k then t ^ 2 else 0 := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk
        have horth : ⟪(Real.sqrt (1 - t ^ 2 / P_T) : ℂ) • BStar j, (t : ℂ) • e_k⟫_ℂ = 0 := by
          rw [inner_smul_left, inner_smul_right, he_orth_B, mul_zero, mul_zero]
        have hsum_sq :
            ‖B t j‖ ^ 2 =
              ‖(Real.sqrt (1 - t ^ 2 / P_T) : ℂ) • BStar j‖ ^ 2 + ‖(t : ℂ) • e_k‖ ^ 2 := by
          simpa [B] using norm_add_sq_of_inner_eq_zero horth
        rw [hsum_sq, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs, he_norm, mul_one, mul_pow,
          hc2, sq_abs]
        simp
      · simp only [B, hjk, ↓reduceIte, add_zero, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, hc2]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← bbNormSq_def]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    calc (1 - t ^ 2 / P_T) * bbNormSq BStar + t ^ 2
        ≤ (1 - t ^ 2 / P_T) * P_T + t ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hB h1_nn) le_rfl
      _ = P_T := by field_simp [hP.ne']; ring
  let Dk0 := sinrDenom h F BStar σSq k
  have hDk0_pos : 0 < Dk0 := sinrDenom_pos h F BStar hσ k
  let c_k : ℝ := ‖hk_vec‖ ^ 2 / Dk0
  have hck_pos : 0 < c_k := div_pos (sq_pos_of_pos hk_norm_pos) hDk0_pos
  let C_gain : ℝ := c_k ^ (1 - α) / (1 - α)
  have hC_gain_pos : 0 < C_gain := div_pos (Real.rpow_pos_of_pos hck_pos _) (by linarith)
  have hk_gain_abs : ∀ t : ℝ, 0 < |t| → t ^ 2 ≤ P_T → c_k * t ^ 2 ≤ 1 →
      C_gain * |t| ^ (2 * (1 - α)) ≤
        alphaUtilityReal α (ueRate h F (B t) σSq k) -
          alphaUtilityReal α (ueRate h F BStar σSq k) := fun t ht_pos ht_sq ht_small ↦ by
    have hrStar0 : ueRate h F BStar σSq k = 0 := by
      rw [ueRate_def, hk0, add_zero, Real.logb_one]
    rw [hrStar0, alphaUtilityReal_zero_of_lt_one hα1, sub_zero]
    have hD_le : sinrDenom h F (B t) σSq k ≤ Dk0 := by
      dsimp [Dk0]
      rw [sinrDenom_def, sinrDenom_def]
      refine add_le_add (Finset.sum_le_sum fun j hj ↦ ?_) le_rfl
      have hjk : j ≠ k := (Finset.mem_erase.1 hj).1
      have h1_nn : 0 ≤ 1 - t ^ 2 / P_T := sub_nonneg.2 ((div_le_one hP).2 ht_sq)
      have h1_le : 1 - t ^ 2 / P_T ≤ 1 := sub_le_self _ (div_nonneg (sq_nonneg t) hP.le)
      simp only [B, hjk, ↓reduceIte, add_zero, inner_smul_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt h1_nn]
      exact mul_le_of_le_one_left (sq_nonneg _) h1_le
    have hnum_eq : ‖⟪hk_vec, B t k⟫_ℂ‖ ^ 2 = ‖hk_vec‖ ^ 2 * t ^ 2 := by
      have hin : ⟪hk_vec, B t k⟫_ℂ = ((t * ‖hk_vec‖ : ℝ) : ℂ) := by
        simp only [B, ↓reduceIte, inner_add_right, inner_smul_right, hk_vec, hinner0, mul_zero,
          zero_add, he_inner_hk, Complex.ofReal_mul]
      rw [hin, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    have hsinr_ge : c_k * t ^ 2 ≤ sinr h F (B t) σSq k := by
      rw [sinr_eq_div_sinrDenom]
      change c_k * t ^ 2 ≤ ‖⟪hk_vec, B t k⟫_ℂ‖ ^ 2 / sinrDenom h F (B t) σSq k
      rw [hnum_eq]
      calc c_k * t ^ 2 = ‖hk_vec‖ ^ 2 * t ^ 2 / Dk0 := by dsimp [c_k]; ring
        _ ≤ ‖hk_vec‖ ^ 2 * t ^ 2 / sinrDenom h F (B t) σSq k :=
            div_le_div_of_nonneg_left (by positivity) (sinrDenom_pos h F (B t) hσ k) hD_le
    have hrate_ge : c_k * t ^ 2 ≤ ueRate h F (B t) σSq k := by
      rw [ueRate_def]
      calc c_k * t ^ 2 ≤ Real.logb 2 (1 + c_k * t ^ 2) :=
            le_logb_two_one_add (by positivity) ht_small
        _ ≤ Real.logb 2 (1 + sinr h F (B t) σSq k) := by
            rw [Real.logb, Real.logb]
            exact div_le_div_of_nonneg_right
              (Real.log_le_log (by positivity) (by linarith)) (Real.log_pos one_lt_two).le
    rw [alphaUtilityReal_ne_one hα1.ne]
    have hpow_le : (c_k * |t| ^ 2) ^ (1 - α) ≤ (ueRate h F (B t) σSq k) ^ (1 - α) := by
      rw [sq_abs]
      exact Real.rpow_le_rpow (by positivity) hrate_ge (by linarith)
    rw [Real.mul_rpow hck_pos.le (sq_nonneg _), ← Real.rpow_natCast |t| 2,
      ← Real.rpow_mul ht_pos.le] at hpow_le
    simp only [Nat.cast_ofNat] at hpow_le
    dsimp [C_gain]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hpow_le (sub_pos.2 hα1).le
  have hother : ∀ u ∈ Finset.univ.erase k, ∃ Cu ≥ 0, ∀ᶠ t in 𝓝 (0 : ℝ),
      -Cu * t ^ 2 ≤
        alphaUtilityReal α (ueRate h F (B t) σSq u) +
          alphaUtilityReal α (ueRate h F (B (-t)) σSq u) -
          2 * alphaUtilityReal α (ueRate h F BStar σSq u) := fun u hu ↦ by
    have huk : u ≠ k := (Finset.mem_erase.1 hu).1
    rcases eq_or_lt_of_le (sinr_nonneg h F BStar hσ.le u) with hsu0 | hsu_pos
    · refine ⟨0, le_rfl, Eventually.of_forall fun t ↦ ?_⟩
      have hr0 : ueRate h F BStar σSq u = 0 := by rw [ueRate_def, ← hsu0, add_zero, Real.logb_one]
      rw [hr0, alphaUtilityReal_zero_of_lt_one hα1, mul_zero, sub_zero, neg_zero, zero_mul]
      have hu_nn : ∀ t' : ℝ, 0 ≤ alphaUtilityReal α (ueRate h F (B t') σSq u) := fun t' ↦ by
        rw [alphaUtilityReal_ne_one hα1.ne]
        exact div_nonneg (Real.rpow_nonneg (ueRate_nonneg h F (B t') hσ.le u) _) (by linarith)
      exact add_nonneg (hu_nn t) (hu_nn (-t))
    · obtain ⟨C_lip, C_sym, _, _, hev_S⟩ :=
        sinr_perturbation_symm_eventually h F hσ hP BStar k u huk e_k hsu_pos
      obtain ⟨Lu, hLu_nn, hφ'_nn, hφ_bd⟩ := phi_quadratic_lower_bound hα0 hsu_pos
      let φ' : ℝ := (Real.logb 2 (1 + sinr h F BStar σSq u)) ^ (-α) /
        (Real.log 2 * (1 + sinr h F BStar σSq u))
      let Cu : ℝ := φ' * C_sym + 2 * Lu * C_lip ^ 2
      refine ⟨Cu, by positivity, ?_⟩
      have hneg0 : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ -t) (𝓝 (0 : ℝ)) (𝓝 (-(0 : ℝ))) := continuous_neg.tendsto 0
        rwa [neg_zero] at h1
      filter_upwards [hev_S, hneg0.eventually hev_S] with t hbt hbnt
      simp only [neg_neg] at hbnt
      have hphi_eq : ∀ B' : Fin K → EuclideanSpace ℂ (Fin N_RF),
          alphaUtilityReal α (ueRate h F B' σSq u) =
            alphaUtilityReal α (Real.logb 2 (1 + sinr h F B' σSq u)) := fun B' ↦ by
        rw [ueRate_def]
      rw [hphi_eq (B t), hphi_eq (B (-t)), hphi_eq BStar]
      have ht_lo := hφ_bd (sinr h F (B t) σSq u) hbt.1
      have hnt_lo := hφ_bd (sinr h F (B (-t)) σSq u) hbnt.1
      have hsq1 : (sinr h F (B t) σSq u - sinr h F BStar σSq u) ^ 2 ≤ C_lip ^ 2 * t ^ 2 := by
        rw [← sq_abs (sinr h F (B t) σSq u - sinr h F BStar σSq u), ← sq_abs t, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hbt.2.1 2
      have hsq2 : (sinr h F (B (-t)) σSq u - sinr h F BStar σSq u) ^ 2 ≤
          C_lip ^ 2 * t ^ 2 := by
        have hle2 := hbnt.2.1
        rw [abs_neg] at hle2
        rw [← sq_abs (sinr h F (B (-t)) σSq u - sinr h F BStar σSq u), ← sq_abs t, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hle2 2
      have hsym_lo : -(C_sym * t ^ 2) ≤
          sinr h F (B t) σSq u + sinr h F (B (-t)) σSq u - 2 * sinr h F BStar σSq u :=
        (abs_le.1 hbt.2.2).1
      have hsum_lin := mul_le_mul_of_nonneg_left hsym_lo hφ'_nn
      have hq1 := mul_le_mul_of_nonneg_left hsq1 hLu_nn
      have hq2 := mul_le_mul_of_nonneg_left hsq2 hLu_nn
      dsimp [Cu]; linarith
  have hother' : ∀ u : Fin K, ∃ Cu ≥ 0, ∀ᶠ t in 𝓝 (0 : ℝ),
      u ∈ Finset.univ.erase k →
      -Cu * t ^ 2 ≤
        alphaUtilityReal α (ueRate h F (B t) σSq u) +
          alphaUtilityReal α (ueRate h F (B (-t)) σSq u) -
          2 * alphaUtilityReal α (ueRate h F BStar σSq u) := fun u ↦ by
    by_cases hu : u ∈ Finset.univ.erase k
    · obtain ⟨Cu, hCu, hev⟩ := hother u hu
      exact ⟨Cu, hCu, hev.mono fun _ ht _ ↦ ht⟩
    · exact ⟨0, le_rfl, Eventually.of_forall fun _ hmem ↦ False.elim (hu hmem)⟩
  choose Cu hCu_nn hCu_ev using hother'
  let C_loss : ℝ := ∑ u ∈ Finset.univ.erase k, Cu u
  have hC_loss_nn : 0 ≤ C_loss := Finset.sum_nonneg fun u _ ↦ hCu_nn u
  have hev_all_u : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u ∈ Finset.univ.erase k,
      -Cu u * t ^ 2 ≤
        alphaUtilityReal α (ueRate h F (B t) σSq u) +
          alphaUtilityReal α (ueRate h F (B (-t)) σSq u) -
          2 * alphaUtilityReal α (ueRate h F BStar σSq u) :=
    (Filter.eventually_all.2 hCu_ev).mono fun t ht u hu ↦ ht u hu
  have hev_sq_P : ∀ᶠ t in 𝓝 (0 : ℝ), t ^ 2 ≤ P_T :=
    ((continuousAt_id.pow 2).eventually_lt continuousAt_const (by simpa using hP)).mono
      fun _ h ↦ h.le
  have hev_ck : ∀ᶠ t in 𝓝 (0 : ℝ), c_k * t ^ 2 ≤ 1 :=
    ((continuousAt_const.mul (continuousAt_id.pow 2)).eventually_lt continuousAt_const
      (by simp)).mono fun _ h ↦ h.le
  have hev_loss : ∀ᶠ t in 𝓝[>] (0 : ℝ), C_loss * t ^ (2 * α) < C_gain := by
    have htend : Tendsto (fun t : ℝ ↦ C_loss * t ^ (2 * α)) (𝓝 0) (𝓝 0) := by
      have hrpow : Tendsto (fun t : ℝ ↦ t ^ (2 * α)) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow (by positivity : 2 * α ≠ 0)] using
          (Real.continuousAt_rpow_const 0 (2 * α) (Or.inr (by positivity))).tendsto
      simpa using tendsto_const_nhds.mul hrpow
    exact (htend.mono_left nhdsWithin_le_nhds).eventually_lt tendsto_const_nhds hC_gain_pos
  have hev_gt : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht_pos, htu, ht_P, ht_ck, ht_loss⟩ :=
    (hev_gt.and ((hev_all_u.filter_mono nhdsWithin_le_nhds).and
      ((hev_sq_P.filter_mono nhdsWithin_le_nhds).and
        ((hev_ck.filter_mono nhdsWithin_le_nhds).and hev_loss)))).exists
  have hmax_obj : ∀ t' : ℝ, t' ^ 2 ≤ P_T →
      alphaFairRealObj α h F σSq (B t') ≤ alphaFairRealObj α h F σSq BStar := fun t' ht' ↦ by
    have hobj := hmax (hB_norm t' ht')
    change hpAlphaFairObj α h F (B t') σSq ≤ hpAlphaFairObj α h F BStar σSq at hobj
    rw [hpAlphaFairObj_def, hpAlphaFairObj_def,
      alphaFairnessObj_eq_coe_sum_of_nonneg_of_lt_one hα1 (ueRate_nonneg h F (B t') hσ.le),
      alphaFairnessObj_eq_coe_sum_of_nonneg_of_lt_one hα1 (ueRate_nonneg h F BStar hσ.le),
      EReal.coe_le_coe_iff] at hobj
    rw [alphaFairRealObj_def, alphaFairRealObj_def]
    exact hobj
  have hsum_nonpos :
      ∑ u : Fin K, (alphaUtilityReal α (ueRate h F (B t) σSq u) +
        alphaUtilityReal α (ueRate h F (B (-t)) σSq u) -
        2 * alphaUtilityReal α (ueRate h F BStar σSq u)) ≤ 0 := by
    have ht1 := hmax_obj t ht_P
    have ht2 := hmax_obj (-t) (by simpa using ht_P)
    rw [alphaFairRealObj_def, alphaFairRealObj_def] at ht1 ht2
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hk_sum : 2 * C_gain * t ^ (2 * (1 - α)) ≤
      alphaUtilityReal α (ueRate h F (B t) σSq k) +
        alphaUtilityReal α (ueRate h F (B (-t)) σSq k) -
        2 * alphaUtilityReal α (ueRate h F BStar σSq k) := by
    have h1 := hk_gain_abs t (by simpa [abs_of_pos ht_pos]) ht_P ht_ck
    have h2 := hk_gain_abs (-t) (by simpa [abs_of_pos ht_pos])
      (by simpa using ht_P) (by simpa using ht_ck)
    rw [abs_of_pos ht_pos] at h1
    rw [abs_neg, abs_of_pos ht_pos] at h2
    linarith
  have hother_sum : -(C_loss * t ^ 2) ≤
      ∑ u ∈ Finset.univ.erase k,
        (alphaUtilityReal α (ueRate h F (B t) σSq u) +
          alphaUtilityReal α (ueRate h F (B (-t)) σSq u) -
          2 * alphaUtilityReal α (ueRate h F BStar σSq u)) := by
    have hsum_eq : -(C_loss * t ^ 2) = ∑ u ∈ Finset.univ.erase k, -Cu u * t ^ 2 := by
      dsimp [C_loss]
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, neg_mul]
    rw [hsum_eq]
    exact Finset.sum_le_sum fun u hu ↦ htu u hu
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)] at hsum_nonpos
  have hfinal_ineq : 2 * C_gain * t ^ (2 * (1 - α)) ≤ C_loss * t ^ 2 := by linarith
  have hsplit_pow : t ^ 2 = t ^ (2 * (1 - α)) * t ^ (2 * α) := by
    rw [← Real.rpow_add ht_pos, show 2 * (1 - α) + 2 * α = ((2 : ℕ) : ℝ) by ring,
      Real.rpow_natCast]
  have hcancel : 2 * C_gain ≤ C_loss * t ^ (2 * α) := by
    rw [hsplit_pow] at hfinal_ineq
    exact le_of_mul_le_mul_right (by linarith) (Real.rpow_pos_of_pos ht_pos _)
  linarith

/-- Combined automatic SINR positivity for all `α > 0`: any global maximizer of
`hpAlphaFairObj α h F · σSq` on `{B | bbNormSq B ≤ P_T}` with finite objective value and
all effective channels nonzero has strictly positive SINR for every UE. -/
theorem sinr_pos_of_isMaxOn_of_pos {M N_RF K : ℕ} {α P_T σSq : ℝ}
    (hα : 0 < α) (hP : 0 < P_T) (hσ : 0 < σSq)
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (hchan : ∀ k : Fin K, effectiveChannelVec F (h k) ≠ 0)
    {BStar : Fin K → EuclideanSpace ℂ (Fin N_RF)} (hB : bbNormSq BStar ≤ P_T)
    (hne : hpAlphaFairObj α h F BStar σSq ≠ ⊥)
    (hmax : IsMaxOn (fun B' ↦ hpAlphaFairObj α h F B' σSq) {B | bbNormSq B ≤ P_T} BStar) :
    ∀ k : Fin K, 0 < sinr h F BStar σSq k := by
  rcases lt_or_ge α 1 with hα1 | hα1
  · exact sinr_pos_of_isMaxOn_of_lt_one hα hα1 hP hσ h F hchan hB hmax
  · exact sinr_pos_of_hpAlphaFairObj_ne_bot_of_one_le hσ.le hα1 h F BStar hne

end AutomaticSINRPos

/-! ### Proposition 1: optimal digital BB precoder representation -/

section PropositionOne

/-- **Proposition 1 (`\eqref{eq_BB_vector}`, up to per-user phase)**: every local maximizer
`BStar` of `hpAlphaFairObj α h F · σSq` on `{B | bbNormSq B ≤ P_T}` with
`α = 0 ∨ ∀ k, 0 < sinr h F BStar σSq k` and at least one nonzero effective channel equals
`θ k • optBBVec h F σSq p β k` for nonnegative power weights `p`, dual weights `β` summing to
`P_T`, and unit-modulus phase factors `‖θ k‖ = 1`. -/
theorem proposition_one_up_to_phase {M N_RF K : ℕ} {α σSq P_T : ℝ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (hσ : 0 < σSq) (hP : 0 < P_T)
    {BStar : Fin K → EuclideanSpace ℂ (Fin N_RF)} (hB : bbNormSq BStar ≤ P_T)
    (hpos : α = 0 ∨ ∀ k : Fin K, 0 < sinr h F BStar σSq k)
    (hchan : ∃ k : Fin K, effectiveChannelVec F (h k) ≠ 0)
    (hmax : IsLocalMaxOn (fun B' ↦ hpAlphaFairObj α h F B' σSq)
      {B | bbNormSq B ≤ P_T} BStar) :
    ∃ (p β : Fin K → ℝ) (θ : Fin K → ℂ),
      (∀ k : Fin K, 0 ≤ p k) ∧ (∀ k : Fin K, 0 ≤ β k) ∧
      (∑ k : Fin K, p k = P_T) ∧ (∑ k : Fin K, β k = P_T) ∧
      (∀ k : Fin K, p k = ‖BStar k‖ ^ 2) ∧ (∀ k : Fin K, ‖θ k‖ = 1) ∧
      (∀ k : Fin K, BStar k = θ k • optBBVec h F σSq p β k) := by
  obtain ⟨lam, _, hnorm, hβ_nn, hβ_sum, hrank⟩ :=
    alphaFair_hp_ball_localMax_kkt h F hσ hP hB hpos hchan hmax
  let β : Fin K → ℝ := fun u ↦ σSq * kktInterfWeight h F BStar σSq α u / lam
  let p : Fin K → ℝ := fun k ↦ ‖BStar k‖ ^ 2
  have hA_unit : IsUnit (kktDualMatrix h F σSq β) := kktDualMatrix_isUnit h F hσ hβ_nn
  have hB_dir : ∀ k : Fin K, BStar k =
      ((((kktSignalWeight h F BStar σSq α k + kktInterfWeight h F BStar σSq α k) / lam : ℝ) :
        ℂ) * ⟪effectiveChannelVec F (h k), BStar k⟫_ℂ) •
        kktResolventDir h F σSq β k := fun k ↦ by
    have hinv := congrArg (fun v ↦ (kktDualMatrix h F σSq β)⁻¹ *ᵥ v) (hrank k).2
    rw [matrix_nonsing_inv_mulVec_eq hA_unit, Matrix.mulVec_smul] at hinv
    exact WithLp.ofLp_injective 2 (by simpa [kktResolventDir_def] using hinv)
  let c : Fin K → ℂ := fun k ↦
    (((kktSignalWeight h F BStar σSq α k + kktInterfWeight h F BStar σSq α k) / lam : ℝ) : ℂ) *
      ⟪effectiveChannelVec F (h k), BStar k⟫_ℂ
  let θ : Fin K → ℂ := fun k ↦ if c k = 0 then 1 else c k / (‖c k‖ : ℂ)
  refine ⟨p, β, θ, fun k ↦ sq_nonneg _, hβ_nn, ?_, hβ_sum, fun _ ↦ rfl, fun k ↦ ?_, fun k ↦ ?_⟩
  · simpa [p, bbNormSq_def] using hnorm
  · dsimp [θ]
    by_cases hck : c k = 0
    · simp [hck]
    · simp [hck, Complex.norm_real]
  · by_cases hck : c k = 0
    · have hB0 : BStar k = 0 := by rw [hB_dir k]; change c k • _ = 0; rw [hck, zero_smul]
      have hp0 : p k = 0 := by simp [p, hB0]
      rw [hB0, optBBVec_eq_zero_of_nonpos h F σSq p β hp0.le, smul_zero]
    · have hhk_ne : effectiveChannelVec F (h k) ≠ 0 := by
        intro h0; apply hck; simp [c, h0]
      have hd_pos : 0 < ‖kktResolventDir h F σSq β k‖ :=
        norm_kktResolventDir_pos h F hσ hβ_nn hhk_ne
      have hB_eq : BStar k = c k • kktResolventDir h F σSq β k := hB_dir k
      have hsqrt_p : Real.sqrt (p k) = ‖c k‖ * ‖kktResolventDir h F σSq β k‖ := by
        dsimp [p]
        rw [Real.sqrt_sq (norm_nonneg _), hB_eq, norm_smul]
      have hθk : θ k = c k / (‖c k‖ : ℂ) := by simp [θ, hck]
      rw [hB_eq, hθk, optBBVec_def, hsqrt_p, smul_smul, smul_smul]
      congr 1
      have hnc : (‖c k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hck)
      have hnd : (‖kktResolventDir h F σSq β k‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 hd_pos.ne'
      push_cast
      field_simp [hnc, hnd]

/-- **Proposition 1 (`\eqref{eq_BB_vector}`, exact zero-phase global maximizer)**: for any
global maximizer `BStar` of `hpAlphaFairObj α h F · σSq` on `{B | bbNormSq B ≤ P_T}` (with
`K > 0`, `0 < P_T`, `0 < σSq`, `0 ≤ α`, all `h̃_k ≠ 0`, and `hpAlphaFairObj ≠ ⊥`), rotating each
user beamformer `BStar k` to align `⟪h̃_k, BAligned k⟫_ℂ ∈ ℝ_{≥ 0}` produces a global maximizer
`BAligned` with identical SINRs, rates, objective value, and user powers that literally equals
`optBBVec h F σSq p β` with no phase factor. -/
theorem proposition_one_global_exact {M N_RF K : ℕ} [NeZero K] {α σSq P_T : ℝ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (hσ : 0 < σSq) (hP : 0 < P_T) (hα : 0 ≤ α)
    (hchan : ∀ k : Fin K, effectiveChannelVec F (h k) ≠ 0)
    {BStar : Fin K → EuclideanSpace ℂ (Fin N_RF)} (hB : bbNormSq BStar ≤ P_T)
    (hne : hpAlphaFairObj α h F BStar σSq ≠ ⊥)
    (hmax : IsMaxOn (fun B' ↦ hpAlphaFairObj α h F B' σSq) {B | bbNormSq B ≤ P_T} BStar) :
    ∃ (BAligned : Fin K → EuclideanSpace ℂ (Fin N_RF)) (p β : Fin K → ℝ),
      bbNormSq BAligned ≤ P_T ∧
      IsMaxOn (fun B' ↦ hpAlphaFairObj α h F B' σSq) {B | bbNormSq B ≤ P_T} BAligned ∧
      (∀ k : Fin K, sinr h F BAligned σSq k = sinr h F BStar σSq k) ∧
      (∀ k : Fin K, ueRate h F BAligned σSq k = ueRate h F BStar σSq k) ∧
      hpAlphaFairObj α h F BAligned σSq = hpAlphaFairObj α h F BStar σSq ∧
      (∀ k : Fin K, ‖BAligned k‖ ^ 2 = ‖BStar k‖ ^ 2) ∧
      (∀ k : Fin K, 0 ≤ p k) ∧ (∀ k : Fin K, 0 ≤ β k) ∧
      (∑ k : Fin K, p k = P_T) ∧ (∑ k : Fin K, β k = P_T) ∧
      (∀ k : Fin K, BAligned k = optBBVec h F σSq p β k) := by
  let z : Fin K → ℂ := fun k ↦ ⟪effectiveChannelVec F (h k), BStar k⟫_ℂ
  let u : Fin K → ℂ := fun k ↦ if z k = 0 then 1 else star (z k) / (‖z k‖ : ℂ)
  have hu_norm : ∀ k : Fin K, ‖u k‖ = 1 := fun k ↦ by
    dsimp [u]
    by_cases hzk : z k = 0
    · simp [hzk]
    · simp [hzk, Complex.norm_real]
  let BAligned : Fin K → EuclideanSpace ℂ (Fin N_RF) := fun k ↦ u k • BStar k
  have hnorm_al : ∀ k : Fin K, ‖BAligned k‖ ^ 2 = ‖BStar k‖ ^ 2 := fun k ↦ by
    dsimp [BAligned]
    rw [norm_smul, hu_norm k, one_mul]
  have hB_al : bbNormSq BAligned ≤ P_T := by
    have hbb : bbNormSq BAligned = bbNormSq BStar := by
      rw [bbNormSq_def, bbNormSq_def]
      exact Finset.sum_congr rfl fun k _ ↦ hnorm_al k
    exact hbb ▸ hB
  have hsinr_al : ∀ k : Fin K, sinr h F BAligned σSq k = sinr h F BStar σSq k := fun k ↦ by
    simp only [sinr_eq_norm_inner_sq]
    have hin : ∀ j : Fin K,
        ‖⟪effectiveChannelVec F (h k), BAligned j⟫_ℂ‖ ^ 2 =
          ‖⟪effectiveChannelVec F (h k), BStar j⟫_ℂ‖ ^ 2 := fun j ↦ by
      dsimp [BAligned]
      rw [inner_smul_right, norm_mul, hu_norm j, one_mul]
    rw [hin k]
    congr 1
    rw [Finset.sum_congr rfl fun j _ ↦ hin j]
  have hrate_al : ∀ k : Fin K, ueRate h F BAligned σSq k = ueRate h F BStar σSq k := fun k ↦ by
    rw [ueRate_def, ueRate_def, hsinr_al k]
  have hobj_al : hpAlphaFairObj α h F BAligned σSq = hpAlphaFairObj α h F BStar σSq := by
    rw [hpAlphaFairObj_def, hpAlphaFairObj_def, alphaFairnessObj_def, alphaFairnessObj_def]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hrate_al k]
  have hmax_al :
      IsMaxOn (fun B' ↦ hpAlphaFairObj α h F B' σSq) {B | bbNormSq B ≤ P_T} BAligned := by
    intro B' hB'
    change hpAlphaFairObj α h F B' σSq ≤ hpAlphaFairObj α h F BAligned σSq
    rw [hobj_al]
    exact hmax hB'
  have hne_al : hpAlphaFairObj α h F BAligned σSq ≠ ⊥ := hobj_al ▸ hne
  have hpos_al : α = 0 ∨ ∀ k : Fin K, 0 < sinr h F BAligned σSq k := by
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · exact Or.inl rfl
    · exact Or.inr (sinr_pos_of_isMaxOn_of_pos hα_pos hP hσ h F hchan hB_al hne_al hmax_al)
  have hchan_ex : ∃ k : Fin K, effectiveChannelVec F (h k) ≠ 0 := ⟨0, hchan 0⟩
  obtain ⟨lam, _, hnorm_eq, hβ_nn, hβ_sum, hrank⟩ :=
    alphaFair_hp_ball_localMax_kkt h F hσ hP hB_al hpos_al hchan_ex hmax_al.isLocalMaxOn
  let β : Fin K → ℝ := fun u ↦ σSq * kktInterfWeight h F BAligned σSq α u / lam
  let p : Fin K → ℝ := fun k ↦ ‖BAligned k‖ ^ 2
  have hA_unit : IsUnit (kktDualMatrix h F σSq β) := kktDualMatrix_isUnit h F hσ hβ_nn
  have hinner_real : ∀ k : Fin K,
      ⟪effectiveChannelVec F (h k), BAligned k⟫_ℂ = ((‖z k‖ : ℝ) : ℂ) := fun k ↦ by
    dsimp [BAligned, u]
    rw [inner_smul_right]
    change u k * z k = ((‖z k‖ : ℝ) : ℂ)
    dsimp [u]
    by_cases hzk : z k = 0
    · simp [hzk]
    · have hne_z : (‖z k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hzk)
      rw [ite_eq_right hzk, div_mul_eq_mul_div,
        ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
      field_simp [hne_z]
  refine ⟨BAligned, p, β, hB_al, hmax_al, hsinr_al, hrate_al, hobj_al, hnorm_al,
    fun k ↦ sq_nonneg _, hβ_nn, ?_, hβ_sum, fun k ↦ ?_⟩
  · simpa [p, bbNormSq_def] using hnorm_eq
  · have hc_pos := (hrank k).1
    have hinv := congrArg (fun v ↦ (kktDualMatrix h F σSq β)⁻¹ *ᵥ v) (hrank k).2
    rw [matrix_nonsing_inv_mulVec_eq hA_unit, hinner_real k, Matrix.mulVec_smul] at hinv
    let s : ℝ := ((kktSignalWeight h F BAligned σSq α k +
      kktInterfWeight h F BAligned σSq α k) / lam) * ‖z k‖
    have hs_nn : 0 ≤ s := mul_nonneg hc_pos.le (norm_nonneg _)
    have hB_smul : BAligned k = (s : ℂ) • kktResolventDir h F σSq β k := by
      refine WithLp.ofLp_injective 2 ?_
      simpa [kktResolventDir_def, s, Complex.ofReal_mul] using hinv
    have hd_pos : 0 < ‖kktResolventDir h F σSq β k‖ :=
      norm_kktResolventDir_pos h F hσ hβ_nn (hchan k)
    have hs_eq : s = Real.sqrt (p k) / ‖kktResolventDir h F σSq β k‖ := by
      have hsqrt : Real.sqrt (p k) = ‖BAligned k‖ := Real.sqrt_sq (norm_nonneg _)
      have hnorm_s : ‖BAligned k‖ = s * ‖kktResolventDir h F σSq β k‖ := by
        rw [hB_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_nn]
      rw [hsqrt, hnorm_s]
      exact (mul_div_cancel_right₀ s hd_pos.ne').symm
    rw [hB_smul, hs_eq, optBBVec_def, smul_smul]
    congr 1
    rw [Complex.ofReal_div, div_eq_mul_inv]

end PropositionOne

/-! ### SINR-target power-minimization reduction -/

section PowerMinimization

private lemma alphaUtilityReal_lt_alphaUtilityReal_of_pos (α : ℝ) {x y : ℝ}
    (hx : 0 < x) (hxy : x < y) :
    alphaUtilityReal α x < alphaUtilityReal α y := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · rw [alphaUtilityReal_ne_one hlt.ne, alphaUtilityReal_ne_one hlt.ne]
    exact div_lt_div_of_pos_right (Real.rpow_lt_rpow hx.le hxy (sub_pos.2 hlt)) (sub_pos.2 hlt)
  · rw [alphaUtilityReal_one, alphaUtilityReal_one]
    exact Real.log_lt_log hx hxy
  · rw [alphaUtilityReal_ne_one hgt.ne', alphaUtilityReal_ne_one hgt.ne']
    exact div_lt_div_of_neg_of_lt (sub_neg.2 hgt)
      (Real.rpow_lt_rpow_of_neg hx hxy (sub_neg.2 hgt))

private lemma alphaUtility_lt_of_ne_bot_of_lt {α x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hne : alphaUtility α x ≠ ⊥) :
    alphaUtility α x < alphaUtility α y := by
  have hy : 0 < y := lt_of_le_of_lt hx hxy
  rw [alphaUtility_of_pos hy]
  rcases alphaUtility_ne_bot_iff.1 hne with hx_pos | ⟨rfl, hα⟩
  · rw [alphaUtility_of_pos hx_pos, EReal.coe_lt_coe_iff]
    exact alphaUtilityReal_lt_alphaUtilityReal_of_pos α hx_pos hxy
  · rw [alphaUtility_zero_of_lt_one hα, ← EReal.coe_zero, EReal.coe_lt_coe_iff,
      alphaUtilityReal_ne_one hα.ne]
    exact div_pos (Real.rpow_pos_of_pos hy (1 - α)) (sub_pos.2 hα)

private lemma alphaUtility_le_of_ne_bot_of_le {α x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hne : alphaUtility α x ≠ ⊥) :
    alphaUtility α x ≤ alphaUtility α y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · exact (alphaUtility_lt_of_ne_bot_of_lt hx hlt hne).le

private lemma hpAlphaFairObj_lt_of_sinr_le_and_lt {M N_RF K : ℕ} {α σSq : ℝ}
    (hσ : 0 ≤ σSq) (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    {B₀ B₁ : Fin K → EuclideanSpace ℂ (Fin N_RF)}
    (hne : hpAlphaFairObj α h F B₀ σSq ≠ ⊥)
    (hle : ∀ k : Fin K, sinr h F B₀ σSq k ≤ sinr h F B₁ σSq k)
    (hlt : ∃ k : Fin K, sinr h F B₀ σSq k < sinr h F B₁ σSq k) :
    hpAlphaFairObj α h F B₀ σSq < hpAlphaFairObj α h F B₁ σSq := by
  rw [hpAlphaFairObj_def, alphaFairnessObj_ne_bot_iff] at hne
  have hrate_le : ∀ k : Fin K, ueRate h F B₀ σSq k ≤ ueRate h F B₁ σSq k := fun k ↦ by
    rw [ueRate_def, ueRate_def, Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by linarith [sinr_nonneg h F B₀ hσ k]) (by linarith [hle k]))
      (Real.log_pos one_lt_two).le
  obtain ⟨k₀, hk₀⟩ := hlt
  have hrate_lt : ueRate h F B₀ σSq k₀ < ueRate h F B₁ σSq k₀ := by
    rw [ueRate_def, ueRate_def, Real.logb, Real.logb]
    exact div_lt_div_of_pos_right
      (Real.log_lt_log (by linarith [sinr_nonneg h F B₀ hσ k₀]) (by linarith))
      (Real.log_pos one_lt_two)
  have hu_le : ∀ k : Fin K,
      alphaUtility α (ueRate h F B₀ σSq k) ≤ alphaUtility α (ueRate h F B₁ σSq k) := fun k ↦
    alphaUtility_le_of_ne_bot_of_le (ueRate_nonneg h F B₀ hσ k) (hrate_le k) (hne k)
  have hu_lt : alphaUtility α (ueRate h F B₀ σSq k₀) <
      alphaUtility α (ueRate h F B₁ σSq k₀) :=
    alphaUtility_lt_of_ne_bot_of_lt (ueRate_nonneg h F B₀ hσ k₀) hrate_lt (hne k₀)
  have hfin0 : ∀ k : Fin K,
      ((alphaUtility α (ueRate h F B₀ σSq k)).toReal : EReal) =
        alphaUtility α (ueRate h F B₀ σSq k) := fun k ↦
    EReal.coe_toReal (alphaUtility_ne_top _ _) (hne k)
  have hne1 : ∀ k : Fin K, alphaUtility α (ueRate h F B₁ σSq k) ≠ ⊥ := fun k hbot ↦ by
    exact hne k (le_bot_iff.1 (hbot ▸ hu_le k))
  have hfin1 : ∀ k : Fin K,
      ((alphaUtility α (ueRate h F B₁ σSq k)).toReal : EReal) =
        alphaUtility α (ueRate h F B₁ σSq k) := fun k ↦
    EReal.coe_toReal (alphaUtility_ne_top _ _) (hne1 k)
  rw [hpAlphaFairObj_def, hpAlphaFairObj_def, alphaFairnessObj_def, alphaFairnessObj_def]
  have hsum0 : ∑ k : Fin K, alphaUtility α (ueRate h F B₀ σSq k) =
      ((∑ k : Fin K, (alphaUtility α (ueRate h F B₀ σSq k)).toReal : ℝ) : EReal) := by
    rw [EReal.coe_finsetSum]
    exact Finset.sum_congr rfl fun k _ ↦ (hfin0 k).symm
  have hsum1 : ∑ k : Fin K, alphaUtility α (ueRate h F B₁ σSq k) =
      ((∑ k : Fin K, (alphaUtility α (ueRate h F B₁ σSq k)).toReal : ℝ) : EReal) := by
    rw [EReal.coe_finsetSum]
    exact Finset.sum_congr rfl fun k _ ↦ (hfin1 k).symm
  rw [hsum0, hsum1, EReal.coe_lt_coe_iff]
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · exact EReal.coe_le_coe_iff.1 (by simpa [hfin0 k, hfin1 k] using hu_le k)
  · exact EReal.coe_lt_coe_iff.1 (by simpa [hfin0 k₀, hfin1 k₀] using hu_lt)

private lemma exists_better_of_sinr_le_of_bbNormSq_lt {M N_RF K : ℕ} {α σSq P_T : ℝ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (hσ : 0 < σSq) (hP : 0 < P_T)
    (hchan : ∃ k : Fin K, effectiveChannelVec F (h k) ≠ 0)
    {B₀ B₁ : Fin K → EuclideanSpace ℂ (Fin N_RF)}
    (hne : hpAlphaFairObj α h F B₀ σSq ≠ ⊥)
    (hB₁ : bbNormSq B₁ < P_T)
    (hle : ∀ k : Fin K, sinr h F B₀ σSq k ≤ sinr h F B₁ σSq k) :
    ∃ B₂ : Fin K → EuclideanSpace ℂ (Fin N_RF),
      bbNormSq B₂ ≤ P_T ∧ hpAlphaFairObj α h F B₀ σSq < hpAlphaFairObj α h F B₂ σSq := by
  by_cases hpos : ∃ k₀ : Fin K, 0 < sinr h F B₁ σSq k₀
  · obtain ⟨k₀, hk₀⟩ := hpos
    have hnum_pos : 0 < ‖⟪effectiveChannelVec F (h k₀), B₁ k₀⟫_ℂ‖ ^ 2 := by
      rw [sinr_eq_div_sinrDenom] at hk₀
      exact (div_pos_iff_of_pos_right (sinrDenom_pos h F B₁ hσ k₀)).1 hk₀
    have hB₁_pos : 0 < bbNormSq B₁ := by
      refine bbNormSq_pos_iff.2 fun h0 ↦ ?_
      simp [h0] at hnum_pos
    let c : ℝ := Real.sqrt (P_T / bbNormSq B₁)
    have hc2 : c ^ 2 = P_T / bbNormSq B₁ := Real.sq_sqrt (div_pos hP hB₁_pos).le
    have h1_lt_c2 : 1 < c ^ 2 := by rw [hc2]; exact (one_lt_div hB₁_pos).2 hB₁
    let B₂ : Fin K → EuclideanSpace ℂ (Fin N_RF) := c • B₁
    have hB₂ : bbNormSq B₂ ≤ P_T := by
      dsimp [B₂]
      rw [bbNormSq_smul, hc2, div_mul_cancel₀ _ hB₁_pos.ne']
    have hnum_eq : ∀ k : Fin K, ‖⟪effectiveChannelVec F (h k), B₂ k⟫_ℂ‖ ^ 2 =
        c ^ 2 * ‖⟪effectiveChannelVec F (h k), B₁ k⟫_ℂ‖ ^ 2 := fun k ↦ by
      simp [B₂, Pi.smul_apply, ← Complex.coe_smul, inner_smul_right, Complex.norm_real, mul_pow]
    have hden_eq : ∀ k : Fin K, sinrDenom h F B₂ σSq k =
        c ^ 2 * (∑ j ∈ Finset.univ.erase k, ‖⟪effectiveChannelVec F (h k), B₁ j⟫_ℂ‖ ^ 2) +
          σSq := fun k ↦ by
      rw [sinrDenom_def, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [B₂, Pi.smul_apply, ← Complex.coe_smul, inner_smul_right, Complex.norm_real, mul_pow]
    have hsinr_le : ∀ k : Fin K, sinr h F B₁ σSq k ≤ sinr h F B₂ σSq k := fun k ↦ by
      rw [sinr_eq_div_sinrDenom, sinr_eq_div_sinrDenom, hnum_eq k, hden_eq k]
      let N := ‖⟪effectiveChannelVec F (h k), B₁ k⟫_ℂ‖ ^ 2
      let I := ∑ j ∈ Finset.univ.erase k, ‖⟪effectiveChannelVec F (h k), B₁ j⟫_ℂ‖ ^ 2
      have hD₁ : 0 < I + σSq := by simpa [I, sinrDenom_def] using sinrDenom_pos h F B₁ hσ k
      have hD₂ : 0 < c ^ 2 * I + σSq := by positivity
      rw [sinrDenom_def]
      change N / (I + σSq) ≤ c ^ 2 * N / (c ^ 2 * I + σSq)
      rw [div_le_div_iff₀ hD₁ hD₂]
      have hgap : 0 ≤ (c ^ 2 - 1) * σSq * N :=
        mul_nonneg (mul_nonneg (sub_pos.2 h1_lt_c2).le hσ.le) (sq_nonneg _)
      have hid :
          c ^ 2 * N * (I + σSq) - N * (c ^ 2 * I + σSq) = (c ^ 2 - 1) * σSq * N := by ring
      linarith
    have hsinr_lt : sinr h F B₁ σSq k₀ < sinr h F B₂ σSq k₀ := by
      rw [sinr_eq_div_sinrDenom, sinr_eq_div_sinrDenom, hnum_eq k₀, hden_eq k₀]
      let N := ‖⟪effectiveChannelVec F (h k₀), B₁ k₀⟫_ℂ‖ ^ 2
      let I := ∑ j ∈ Finset.univ.erase k₀, ‖⟪effectiveChannelVec F (h k₀), B₁ j⟫_ℂ‖ ^ 2
      have hD₁ : 0 < I + σSq := by simpa [I, sinrDenom_def] using sinrDenom_pos h F B₁ hσ k₀
      have hD₂ : 0 < c ^ 2 * I + σSq := by positivity
      rw [sinrDenom_def]
      change N / (I + σSq) < c ^ 2 * N / (c ^ 2 * I + σSq)
      rw [div_lt_div_iff₀ hD₁ hD₂]
      have hgap : 0 < (c ^ 2 - 1) * σSq * N :=
        mul_pos (mul_pos (sub_pos.2 h1_lt_c2) hσ) hnum_pos
      have hid :
          c ^ 2 * N * (I + σSq) - N * (c ^ 2 * I + σSq) = (c ^ 2 - 1) * σSq * N := by ring
      linarith
    exact ⟨B₂, hB₂, hpAlphaFairObj_lt_of_sinr_le_and_lt hσ.le h F hne
      (fun k ↦ le_trans (hle k) (hsinr_le k)) ⟨k₀, lt_of_le_of_lt (hle k₀) hsinr_lt⟩⟩
  · push Not at hpos
    have hsinr0 : ∀ k : Fin K, sinr h F B₀ σSq k = 0 := fun k ↦
      le_antisymm (le_trans (hle k) (hpos k)) (sinr_nonneg h F B₀ hσ.le k)
    obtain ⟨k₀, hk₀⟩ := hchan
    have hk_norm_pos : 0 < ‖effectiveChannelVec F (h k₀)‖ := norm_pos_iff.2 hk₀
    let B₂ : Fin K → EuclideanSpace ℂ (Fin N_RF) :=
      Pi.single k₀ (((Real.sqrt P_T / ‖effectiveChannelVec F (h k₀)‖ : ℝ) : ℂ) •
        effectiveChannelVec F (h k₀))
    have hB₂ : bbNormSq B₂ ≤ P_T := by
      dsimp [B₂]
      rw [bbNormSq_single, norm_smul,
        Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hk_norm_pos.le),
        mul_pow, div_pow, Real.sq_sqrt hP.le, div_mul_cancel₀ _ (pow_pos hk_norm_pos 2).ne']
    have hsinr_pos : 0 < sinr h F B₂ σSq k₀ := by
      rw [sinr_eq_div_sinrDenom]
      refine div_pos (sq_pos_of_pos ?_) (sinrDenom_pos h F B₂ hσ k₀)
      dsimp [B₂]
      rw [Pi.single_eq_same, ← Complex.coe_smul, inner_smul_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hk_norm_pos.le)]
      exact mul_pos (div_pos (Real.sqrt_pos.2 hP) hk_norm_pos)
        (norm_pos_iff.2 (inner_self_ne_zero.2 hk₀))
    exact ⟨B₂, hB₂, hpAlphaFairObj_lt_of_sinr_le_and_lt hσ.le h F hne
      (fun k ↦ by rw [hsinr0 k]; exact sinr_nonneg h F B₂ hσ.le k)
      ⟨k₀, by rw [hsinr0 k₀]; exact hsinr_pos⟩⟩

/-- Any global maximizer `BStar` of `hpAlphaFairObj α h F · σSq` on `{B | bbNormSq B ≤ P_T}`
with at least one nonzero effective channel and finite objective value saturates the power
budget `bbNormSq BStar = P_T`. -/
theorem bbNormSq_eq_of_isMaxOn_hpAlphaFairObj {M N_RF K : ℕ} {α σSq P_T : ℝ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (hσ : 0 < σSq) (hP : 0 < P_T)
    (hchan : ∃ k : Fin K, effectiveChannelVec F (h k) ≠ 0)
    {BStar : Fin K → EuclideanSpace ℂ (Fin N_RF)} (hB : bbNormSq BStar ≤ P_T)
    (hne : hpAlphaFairObj α h F BStar σSq ≠ ⊥)
    (hmax : IsMaxOn (fun B' ↦ hpAlphaFairObj α h F B' σSq) {B | bbNormSq B ≤ P_T} BStar) :
    bbNormSq BStar = P_T := by
  rcases eq_or_lt_of_le hB with heq | hlt
  · exact heq
  · obtain ⟨B₂, hB₂, hlt_obj⟩ :=
      exists_better_of_sinr_le_of_bbNormSq_lt h F hσ hP hchan hne hlt fun _ ↦ le_rfl
    exact absurd hlt_obj (not_lt.2 (hmax hB₂))

/-- **SINR-target power-minimization reduction (`\eqref{eq_obj_2_BB}`)**: any global maximizer
`BStar` of `hpAlphaFairObj α h F · σSq` over `{B | bbNormSq B ≤ P_T}` is feasible for
`IsFeasibleBB h F σSq P_T (fun k ↦ sinr h F BStar σSq k) BStar` and minimizes total transmit
power `bbNormSq B` among all digital precoders achieving at least `sinr h F BStar σSq`. -/
theorem isMinPower_of_isMax_hpAlphaFairObj {M N_RF K : ℕ} {α σSq P_T : ℝ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (hσ : 0 < σSq) (hP : 0 < P_T)
    (hchan : ∃ k : Fin K, effectiveChannelVec F (h k) ≠ 0)
    {BStar : Fin K → EuclideanSpace ℂ (Fin N_RF)} (hB : bbNormSq BStar ≤ P_T)
    (hne : hpAlphaFairObj α h F BStar σSq ≠ ⊥)
    (hmax : IsMaxOn (fun B' ↦ hpAlphaFairObj α h F B' σSq) {B | bbNormSq B ≤ P_T} BStar) :
    IsFeasibleBB h F σSq P_T (fun k ↦ sinr h F BStar σSq k) BStar ∧
      ∀ B : Fin K → EuclideanSpace ℂ (Fin N_RF),
        (∀ k : Fin K, sinr h F BStar σSq k ≤ sinr h F B σSq k) →
        bbNormSq BStar ≤ bbNormSq B := by
  refine ⟨(isFeasibleBB_iff _ _ _ _ _ _).2 ⟨fun _ ↦ le_rfl, by simpa [bbNormSq_def] using hB⟩,
    fun B hsinr ↦ ?_⟩
  by_contra hlt_B
  push Not at hlt_B
  obtain ⟨B₂, hB₂, hlt_obj⟩ :=
    exists_better_of_sinr_le_of_bbNormSq_lt h F hσ hP hchan hne (hlt_B.trans_le hB) hsinr
  exact absurd hlt_obj (not_lt.2 (hmax hB₂))

end PowerMinimization

/-! ### Normalized `2K`-parameter search-agent representation (`\eqref{eq_obj_3_BB}`) -/

section ParameterizedBB

/-- Normalization scalar `ε = P_T / ∑ k, v k` (`\eqref{eq_normalization}`). -/
noncomputable def normScalar {K : ℕ} (P_T : ℝ) (v : Fin K → ℝ) : ℝ :=
  P_T / ∑ k : Fin K, v k

/-- Definitional unfolding of `normScalar`. -/
theorem normScalar_def {K : ℕ} (P_T : ℝ) (v : Fin K → ℝ) :
    normScalar P_T v = P_T / ∑ k : Fin K, v k := by
  rw [normScalar]

/-- Feasibility predicate for a normalized `2K`-dimensional search agent
`a = (p̂, β̂) ∈ [0, 1]^K × [0, 1]^K` (`\eqref{eq_search_agent}` and `C_6`, `C_7` of
`\eqref{eq_obj_3_BB}`), guarding against zero-sum denominators. -/
def IsFeasibleAgent (K : ℕ) (a : (Fin K → ℝ) × (Fin K → ℝ)) : Prop :=
  (∀ k : Fin K, a.1 k ∈ Set.Icc 0 1 ∧ a.2 k ∈ Set.Icc 0 1) ∧
    0 < ∑ k : Fin K, a.1 k ∧ 0 < ∑ k : Fin K, a.2 k

/-- Equivalence characterization for `IsFeasibleAgent`. -/
theorem isFeasibleAgent_iff (K : ℕ) (a : (Fin K → ℝ) × (Fin K → ℝ)) :
    IsFeasibleAgent K a ↔
      (∀ k : Fin K, a.1 k ∈ Set.Icc 0 1 ∧ a.2 k ∈ Set.Icc 0 1) ∧
        0 < ∑ k : Fin K, a.1 k ∧ 0 < ∑ k : Fin K, a.2 k := by
  rw [IsFeasibleAgent]

/-- Parameterized digital BB precoder vector `b_k(a, ε)` (`\eqref{eq_BB_vector_2}`) obtained by
substituting the normalized power and dual parameters `ε_1 p̂_k` and `ε_2 β̂_k` into
`optBBVec`. -/
noncomputable def paramBBVec {M N_RF K : ℕ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (σSq P_T : ℝ) (a : (Fin K → ℝ) × (Fin K → ℝ)) :
    Fin K → EuclideanSpace ℂ (Fin N_RF) :=
  optBBVec h F σSq (fun k ↦ normScalar P_T a.1 * a.1 k) (fun k ↦ normScalar P_T a.2 * a.2 k)

/-- Definitional unfolding of `paramBBVec`. -/
theorem paramBBVec_def {M N_RF K : ℕ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (σSq P_T : ℝ) (a : (Fin K → ℝ) × (Fin K → ℝ)) :
    paramBBVec h F σSq P_T a =
      optBBVec h F σSq
        (fun k ↦ normScalar P_T a.1 * a.1 k) (fun k ↦ normScalar P_T a.2 * a.2 k) := by
  rw [paramBBVec]

/-- Whenever `0 ≤ P_T`, `0 < σSq`, `IsFeasibleAgent K a`, and all effective channels are nonzero,
the parameterized precoder `paramBBVec h F σSq P_T a` satisfies the exact power equality
`bbNormSq (paramBBVec h F σSq P_T a) = P_T`. -/
theorem bbNormSq_paramBBVec_eq {M N_RF K : ℕ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    {σSq P_T : ℝ} (hP : 0 ≤ P_T) (hσ : 0 < σSq)
    {a : (Fin K → ℝ) × (Fin K → ℝ)} (ha : IsFeasibleAgent K a)
    (hchan : ∀ k : Fin K, effectiveChannelVec F (h k) ≠ 0) :
    bbNormSq (paramBBVec h F σSq P_T a) = P_T := by
  obtain ⟨hIcc, hs1, hs2⟩ := (isFeasibleAgent_iff K a).1 ha
  have hp_nn : ∀ k : Fin K, 0 ≤ normScalar P_T a.1 * a.1 k := fun k ↦ by
    rw [normScalar_def]
    exact mul_nonneg (div_nonneg hP hs1.le) (hIcc k).1.1
  have hβ_nn : ∀ k : Fin K, 0 ≤ normScalar P_T a.2 * a.2 k := fun k ↦ by
    rw [normScalar_def]
    exact mul_nonneg (div_nonneg hP hs2.le) (hIcc k).2.1
  rw [paramBBVec_def, bbNormSq_optBBVec h F hσ hp_nn hβ_nn hchan, ← Finset.mul_sum,
    normScalar_def, div_mul_cancel₀ _ hs1.ne']

/-- For `0 < P_T`, any nonnegative weights `p β : Fin K → ℝ` summing to `P_T` are realized
by the explicit feasible normalized search agent `(p / P_T, β / P_T)`. -/
theorem exists_feasibleAgent_realizing_optBBVec {M N_RF K : ℕ}
    (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (σSq : ℝ) {P_T : ℝ} (hP : 0 < P_T) {p β : Fin K → ℝ}
    (hp : ∀ k : Fin K, 0 ≤ p k) (hβ : ∀ k : Fin K, 0 ≤ β k)
    (hp_sum : ∑ k : Fin K, p k = P_T) (hβ_sum : ∑ k : Fin K, β k = P_T) :
    let a : (Fin K → ℝ) × (Fin K → ℝ) := (fun k ↦ p k / P_T, fun k ↦ β k / P_T)
    IsFeasibleAgent K a ∧ paramBBVec h F σSq P_T a = optBBVec h F σSq p β := by
  intro a
  have hsum1 : ∑ k : Fin K, a.1 k = 1 := by
    dsimp [a]
    rw [← Finset.sum_div, hp_sum, div_self hP.ne']
  have hsum2 : ∑ k : Fin K, a.2 k = 1 := by
    dsimp [a]
    rw [← Finset.sum_div, hβ_sum, div_self hP.ne']
  have ha_mem : ∀ k : Fin K, a.1 k ∈ Set.Icc 0 1 ∧ a.2 k ∈ Set.Icc 0 1 := fun k ↦ by
    have hp_le : p k ≤ P_T := hp_sum ▸ Finset.single_le_sum (fun j _ ↦ hp j) (Finset.mem_univ k)
    have hβ_le : β k ≤ P_T := hβ_sum ▸ Finset.single_le_sum (fun j _ ↦ hβ j) (Finset.mem_univ k)
    exact ⟨⟨div_nonneg (hp k) hP.le, (div_le_one hP).2 hp_le⟩,
      ⟨div_nonneg (hβ k) hP.le, (div_le_one hP).2 hβ_le⟩⟩
  have hfeas : IsFeasibleAgent K a :=
    (isFeasibleAgent_iff K a).2 ⟨ha_mem, hsum1 ▸ zero_lt_one, hsum2 ▸ zero_lt_one⟩
  refine ⟨hfeas, ?_⟩
  rw [paramBBVec_def]
  have hp_eq : (fun k ↦ normScalar P_T a.1 * a.1 k) = p := funext fun k ↦ by
    rw [normScalar_def, hsum1, div_one]
    dsimp [a]
    exact mul_div_cancel₀ _ hP.ne'
  have hβ_eq : (fun k ↦ normScalar P_T a.2 * a.2 k) = β := funext fun k ↦ by
    rw [normScalar_def, hsum2, div_one]
    dsimp [a]
    exact mul_div_cancel₀ _ hP.ne'
  rw [hp_eq, hβ_eq]

/-- **Equivalence between `\eqref{eq_obj_2_BB}` and `\eqref{eq_obj_3_BB}`**: every feasible
search agent produces a precoder in `{B | bbNormSq B ≤ P_T}` (with `bbNormSq = P_T`), and
every global maximizer `BStar` on `{B | bbNormSq B ≤ P_T}` (with `K > 0`, `0 < P_T`, `0 < σSq`,
`0 ≤ α`, all `h̃_k ≠ 0`, and finite objective value) is matched in SINRs, UE rates, user powers,
and objective value by a feasible search agent `aStar` maximizing
`fun a ↦ hpAlphaFairObj α h F (paramBBVec h F σSq P_T a) σSq` over `{a | IsFeasibleAgent K a}`.
-/
theorem exists_isMaxOn_feasibleAgent_of_isMaxOn_ball {M N_RF K : ℕ} [NeZero K]
    {α σSq P_T : ℝ} (h : Fin K → Fin M → ℂ) (F : Matrix (Fin M) (Fin N_RF) ℂ)
    (hσ : 0 < σSq) (hP : 0 < P_T) (hα : 0 ≤ α)
    (hchan : ∀ k : Fin K, effectiveChannelVec F (h k) ≠ 0)
    {BStar : Fin K → EuclideanSpace ℂ (Fin N_RF)} (hB : bbNormSq BStar ≤ P_T)
    (hne : hpAlphaFairObj α h F BStar σSq ≠ ⊥)
    (hmax : IsMaxOn (fun B' ↦ hpAlphaFairObj α h F B' σSq) {B | bbNormSq B ≤ P_T} BStar) :
    ∃ aStar : (Fin K → ℝ) × (Fin K → ℝ),
      IsFeasibleAgent K aStar ∧
      IsMaxOn (fun a ↦ hpAlphaFairObj α h F (paramBBVec h F σSq P_T a) σSq)
        {a | IsFeasibleAgent K a} aStar ∧
      (∀ k : Fin K, sinr h F (paramBBVec h F σSq P_T aStar) σSq k = sinr h F BStar σSq k) ∧
      (∀ k : Fin K,
        ueRate h F (paramBBVec h F σSq P_T aStar) σSq k = ueRate h F BStar σSq k) ∧
      hpAlphaFairObj α h F (paramBBVec h F σSq P_T aStar) σSq =
        hpAlphaFairObj α h F BStar σSq ∧
      (∀ k : Fin K, ‖paramBBVec h F σSq P_T aStar k‖ ^ 2 = ‖BStar k‖ ^ 2) := by
  obtain ⟨BAligned, p, β, _, _, hsinr_al, hrate_al, hobj_al, hnorm_al, hp_nn, hβ_nn,
    hp_sum, hβ_sum, hB_eq⟩ :=
    proposition_one_global_exact h F hσ hP hα hchan hB hne hmax
  let aStar : (Fin K → ℝ) × (Fin K → ℝ) := (fun k ↦ p k / P_T, fun k ↦ β k / P_T)
  obtain ⟨ha_feas, ha_eq⟩ :=
    exists_feasibleAgent_realizing_optBBVec h F σSq hP hp_nn hβ_nn hp_sum hβ_sum
  have hB_param : paramBBVec h F σSq P_T aStar = BAligned := by
    rw [ha_eq]
    exact (funext hB_eq).symm
  refine ⟨aStar, ha_feas, fun a ha ↦ ?_, ?_, ?_, ?_, ?_⟩
  · change hpAlphaFairObj α h F (paramBBVec h F σSq P_T a) σSq ≤
      hpAlphaFairObj α h F (paramBBVec h F σSq P_T aStar) σSq
    rw [hB_param, hobj_al]
    exact hmax (bbNormSq_paramBBVec_eq h F hP.le hσ ha hchan).le
  · intro k; rw [hB_param, hsinr_al k]
  · intro k; rw [hB_param, hrate_al k]
  · rw [hB_param, hobj_al]
  · intro k; rw [hB_param, hnorm_al k]

end ParameterizedBB

end Papers.arxiv_2207_08588
