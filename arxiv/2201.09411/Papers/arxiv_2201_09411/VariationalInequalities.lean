module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Zhang, Chuchu Chen, "Stochastic
   asymptotical regularization for linear inverse problems", arXiv:2201.09411 (v1),
   https://arxiv.org/abs/2201.09411, DOI: https://doi.org/10.1088/1361-6420/aca70f. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2201_09411.ConverseResults
public import Papers.arxiv_2201_09411.HilbertSarFlow
public import Papers.arxiv_2201_09411.IndexFunctions
public import Papers.arxiv_2201_09411.SingularShowalter

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Intertwining

/-!
# Section 2.4 Variational Inequalities and Range Source Conditions

Formalizes Remark 2 (Eq. (56)) of Section 2.4 of Ye Zhang and Chuchu Chen, *Stochastic
asymptotical regularization for linear inverse problems* (`arXiv:2201.09411v1`,
`ChenZhang.tex`), under standard Lean axioms:

1. **Spectral tail and variational inequality equivalence**:
   `spectralTail_le_of_variational_ineq`, `variational_ineq_of_spectralTail_le`, and
   `iff_spectralTail_le_variational_ineq`.
2. **Range-type source conditions and variational inequalities**:
   `variational_ineq_of_hasSourceCondition`, `range_cfc_of_variational_ineq`, and
   `hasSourceCondition_of_variational_ineq`.
-/

public section

open Filter InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2201_09411

/-! ### Variational Inequalities and Range Source Conditions -/

section VariationalInequalities

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma norm_finset_sum_smul_u_sq {A : X →L[ℝ] Y}
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (N : ℕ) (c : ℕ → ℝ) :
    ‖∑ j ∈ Finset.range N, c j • (u j : X)‖ ^ 2 = ∑ j ∈ Finset.range N, (c j) ^ 2 := by
  have hu : Orthonormal ℝ (fun j : ℕ ↦ (u j : X)) :=
    (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ.subtypeₗᵢ.orthonormal_comp_iff.mpr u.orthonormal
  rw [← real_inner_self_eq_norm_sq, inner_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [sum_inner, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right,
      (orthonormal_iff_ite.mp hu i i).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h),
      mul_one, sq]
  · intro j _ hji
    rw [real_inner_smul_left, real_inner_smul_right,
      (orthonormal_iff_ite.mp hu j i).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hji),
      mul_zero, mul_zero]
  · exact fun hni ↦ absurd hi hni

private lemma two_pow_rpow (k : ℕ) (a : ℝ) : ((2 : ℝ) ^ k) ^ a = ((2 : ℝ) ^ a) ^ k := by
  rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, mul_comm,
    Real.rpow_mul zero_le_two, Real.rpow_natCast]

/-- **Remark 2 `(ii) → (i)`**: the variational inequality
`|⟪x₀ - x_dag, x⟫| ≤ C_b ‖cfc (indexZeroExt φ) A.gramOp x‖ ^ ν ‖x‖ ^ (1 - ν)` implies the
spectral tail decay `spectralTail A u lam x₀ x_dag s ≤ C_b ^ 2 * (φ s) ^ (2 * ν)`. -/
theorem spectralTail_le_of_variational_ineq {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) {x₀ x_dag : X}
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ)
    {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {ν : ℝ} (hν0 : 0 < ν) {C_b : ℝ}
    (hvar : ∀ x : X, |⟪x₀ - x_dag, x⟫_ℝ| ≤
        C_b * ‖cfc (indexZeroExt φ) A.gramOp x‖ ^ ν * ‖x‖ ^ (1 - ν)) :
    ∀ s > 0, spectralTail A u lam x₀ x_dag s ≤ C_b ^ 2 * (φ s) ^ (2 * ν) := fun s hs ↦ by
  have hcont_φ : Continuous (indexZeroExt φ) := continuous_indexZeroExt hφ
  have hCb_nn : 0 ≤ C_b := by
    have h0 := hvar (u 0 : X)
    have hpos : 0 < ‖cfc (indexZeroExt φ) A.gramOp (u 0 : X)‖ ^ ν * ‖(u 0 : X)‖ ^ (1 - ν) := by
      have hu0 : ‖(u 0 : X)‖ = 1 := u.orthonormal.1 0
      rw [cfc_gramOp_apply_u hA hcont_φ 0, indexZeroExt_of_pos φ (sq_pos_of_pos (hA.lam_pos 0)),
        norm_smul, Real.norm_of_nonneg (hφ.nonneg (sq_pos_of_pos (hA.lam_pos 0))),
        hu0, mul_one, Real.one_rpow, mul_one]
      exact Real.rpow_pos_of_pos (hφ.pos (sq_pos_of_pos (hA.lam_pos 0))) ν
    by_contra hlt
    have h0' : |⟪x₀ - x_dag, (u 0 : X)⟫_ℝ| ≤
        C_b * (‖cfc (indexZeroExt φ) A.gramOp (u 0 : X)‖ ^ ν * ‖(u 0 : X)‖ ^ (1 - ν)) := by
      simpa [mul_assoc] using h0
    linarith [abs_nonneg ⟪x₀ - x_dag, (u 0 : X)⟫_ℝ,
      mul_neg_of_neg_of_pos (not_le.mp hlt) hpos, h0']
  have hpart_le : ∀ N : ℕ, (∑ j ∈ Finset.range N,
        if (lam j) ^ 2 ≤ s then ⟪x₀ - x_dag, (u j : X)⟫_ℝ ^ 2 else 0) ≤
      C_b ^ 2 * (φ s) ^ (2 * ν) := fun N ↦ by
    set c : ℕ → ℝ := fun j ↦ if (lam j) ^ 2 ≤ s then ⟪x₀ - x_dag, (u j : X)⟫_ℝ else 0
    set S_N : ℝ := ∑ j ∈ Finset.range N, (c j) ^ 2
    rw [show (∑ j ∈ Finset.range N,
        if (lam j) ^ 2 ≤ s then ⟪x₀ - x_dag, (u j : X)⟫_ℝ ^ 2 else 0) = S_N from
      Finset.sum_congr rfl fun j _ ↦ by dsimp only [c]; split_ifs <;> simp]
    have hS_nn : 0 ≤ S_N := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · rw [← hS0]; exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hφ.nonneg hs) _)
    · set x_N : X := ∑ j ∈ Finset.range N, c j • (u j : X)
      have hxN_norm : ‖x_N‖ = Real.sqrt S_N := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_finset_sum_smul_u_sq u N c]
      have hxN_inner : ⟪x₀ - x_dag, x_N⟫_ℝ = S_N := by
        simp only [x_N, inner_sum, real_inner_smul_right]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [c]; split_ifs <;> ring
      have hTxN_norm : ‖cfc (indexZeroExt φ) A.gramOp x_N‖ ≤ φ s * Real.sqrt S_N := by
        have hTxN_eq : cfc (indexZeroExt φ) A.gramOp x_N =
            ∑ j ∈ Finset.range N, (indexZeroExt φ ((lam j) ^ 2) * c j) • (u j : X) := by
          simp only [x_N, map_sum, map_smul, cfc_gramOp_apply_u hA hcont_φ, smul_smul, mul_comm]
        have hsum_le : (∑ j ∈ Finset.range N, (indexZeroExt φ ((lam j) ^ 2) * c j) ^ 2) ≤
            (φ s) ^ 2 * S_N := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_; dsimp only [c]
          split_ifs with hj
          · rw [mul_pow]
            have hle := (hφ.monotone_indexZeroExt hj).trans_eq (indexZeroExt_of_pos φ hs)
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (hφ.indexZeroExt_nonneg _) hle 2) (sq_nonneg _)
          · simp
        rw [← Real.sqrt_sq (norm_nonneg _), hTxN_eq, norm_finset_sum_smul_u_sq u N]
        exact (Real.sqrt_le_sqrt hsum_le).trans_eq
          (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hφ.nonneg hs)])
      have hvar_N := hvar x_N
      rw [hxN_inner, abs_of_pos hS_pos, hxN_norm] at hvar_N
      have hrpow_T := Real.rpow_le_rpow (norm_nonneg _) hTxN_norm hν0.le
      rw [Real.mul_rpow (hφ.nonneg hs) (Real.sqrt_nonneg _)] at hrpow_T
      have hmul_S : Real.sqrt S_N * Real.sqrt S_N ≤ C_b * (φ s) ^ ν * Real.sqrt S_N := calc
        Real.sqrt S_N * Real.sqrt S_N = S_N := Real.mul_self_sqrt hS_pos.le
        _ ≤ C_b * ‖cfc (indexZeroExt φ) A.gramOp x_N‖ ^ ν * (Real.sqrt S_N) ^ (1 - ν) := hvar_N
        _ ≤ C_b * ((φ s) ^ ν * (Real.sqrt S_N) ^ ν) * (Real.sqrt S_N) ^ (1 - ν) := by gcongr
        _ = C_b * (φ s) ^ ν * ((Real.sqrt S_N) ^ ν * (Real.sqrt S_N) ^ (1 - ν)) := by ring
        _ = C_b * (φ s) ^ ν * Real.sqrt S_N := by
            rw [← Real.rpow_add (Real.sqrt_pos.mpr hS_pos), add_sub_cancel, Real.rpow_one]
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (le_of_mul_le_mul_right hmul_S (Real.sqrt_pos.mpr hS_pos)) 2
      rwa [Real.sq_sqrt hS_pos.le, mul_pow, ← Real.rpow_natCast ((φ s) ^ ν) 2,
        ← Real.rpow_mul (hφ.nonneg hs), Nat.cast_ofNat, mul_comm ν 2] at hsq
  rw [spectralTail_apply]
  exact le_of_tendsto (summable_spectralTail_term u lam hx s).hasSum.tendsto_sum_nat
    (Eventually.of_forall hpart_le)

private lemma spectralTail_finset_le {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) {x₀ x_dag : X}
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ)
    {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {ν C_a : ℝ} (hν0 : 0 < ν) (hCa : 0 ≤ C_a)
    (htail : ∀ s > 0, spectralTail A u lam x₀ x_dag s ≤ C_a * (φ s) ^ (2 * ν))
    (S : Finset ℕ) {B : ℝ} (hB : 0 < B) (hwB : ∀ j ∈ S, φ ((lam j) ^ 2) ≤ B) :
    ∑ j ∈ S, |⟪x₀ - x_dag, (u j : X)⟫_ℝ| ^ 2 ≤ C_a * B ^ (2 * ν) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨j_ex, hj_ex⟩
  · simpa using mul_nonneg hCa (Real.rpow_nonneg hB.le _)
  · have hex : ∃ j : ℕ, φ ((lam j) ^ 2) ≤ B := ⟨j_ex, hwB j_ex hj_ex⟩
    set j₀ : ℕ := Nat.find hex
    have hsub : ∑ j ∈ S, |⟪x₀ - x_dag, (u j : X)⟫_ℝ| ^ 2 ≤
        ∑ j ∈ S, if (lam j) ^ 2 ≤ (lam j₀) ^ 2 then |⟪x₀ - x_dag, (u j : X)⟫_ℝ| ^ 2 else 0 :=
      Finset.sum_le_sum fun j hj ↦ by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (pow_le_pow_left₀ (hA.lam_pos j).le
          (hA.lam_antitone (Nat.find_min' hex (hwB j hj))) 2) h]
    have htsum : (∑ j ∈ S, if (lam j) ^ 2 ≤ (lam j₀) ^ 2 then
          |⟪x₀ - x_dag, (u j : X)⟫_ℝ| ^ 2 else 0) ≤
        spectralTail A u lam x₀ x_dag ((lam j₀) ^ 2) := by
      rw [spectralTail_apply]
      simpa only [sq_abs] using (summable_spectralTail_term u lam hx ((lam j₀) ^ 2)).sum_le_tsum
        S (fun j _ ↦ by split_ifs <;> positivity)
    exact (hsub.trans (htsum.trans (htail ((lam j₀) ^ 2) (sq_pos_of_pos (hA.lam_pos j₀))))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (hφ.nonneg (sq_pos_of_pos (hA.lam_pos j₀))) (Nat.find_spec hex) (by positivity)) hCa)

private lemma sum_finset_dyadic_shells {S : Finset ℕ} {w g : ℕ → ℝ} (M : ℝ) {c_lo : ℝ}
    (hSne : S.Nonempty) (hc : 0 < c_lo) (hw_gt : ∀ j ∈ S, c_lo < w j)
    (hw_le : ∀ j ∈ S, w j ≤ M) (hg : ∀ j ∈ S, 0 ≤ g j) :
    ∃ K₀ : ℕ, (2 : ℝ) ^ K₀ ≤ M / c_lo ∧
      ∑ j ∈ S, g j ≤ ∑ k ∈ Finset.range (K₀ + 1),
        ∑ j ∈ S.filter (fun j ↦ M / (2 : ℝ) ^ (k + 1) < w j ∧ w j ≤ M / (2 : ℝ) ^ k), g j := by
  classical
  obtain ⟨j_ex, hj_ex⟩ := hSne
  have h1_lt : 1 < M / c_lo :=
    (one_lt_div hc).mpr ((hw_gt j_ex hj_ex).trans_le (hw_le j_ex hj_ex))
  have hex_K : ∃ K : ℕ, M / c_lo < (2 : ℝ) ^ K := pow_unbounded_of_one_lt (M / c_lo) one_lt_two
  set K : ℕ := Nat.find hex_K
  have hK_spec : M / c_lo < (2 : ℝ) ^ K := Nat.find_spec hex_K
  have hK_pos : 0 < K := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, pow_zero] at hK_spec; linarith
  set K₀ : ℕ := K - 1
  have hK0_le : (2 : ℝ) ^ K₀ ≤ M / c_lo := not_lt.mp (Nat.find_min hex_K (by omega : K₀ < K))
  let p : ℕ → ℕ → Prop := fun k j ↦ M / (2 : ℝ) ^ (k + 1) < w j ∧ w j ≤ M / (2 : ℝ) ^ k
  have hmem : ∀ j ∈ S, ∃ k ∈ Finset.range (K₀ + 1), p k j := fun j hj ↦ by
    have hMc_lt : M / (2 : ℝ) ^ (K₀ + 1) < c_lo := by
      rw [show K₀ + 1 = K by omega, div_lt_iff₀ (by positivity)]
      exact (div_lt_iff₀' hc).mp hK_spec
    have hex_k : ∃ k : ℕ, M / (2 : ℝ) ^ (k + 1) < w j := ⟨K₀, hMc_lt.trans (hw_gt j hj)⟩
    set k : ℕ := Nat.find hex_k
    refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.find_min' hex_k
      (hMc_lt.trans (hw_gt j hj)))), Nat.find_spec hex_k, ?_⟩
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · rw [hk0, pow_zero, div_one]; exact hw_le j hj
    · have hk1 := Nat.find_min hex_k (Nat.sub_lt hk_pos zero_lt_one)
      change ¬ M / (2 : ℝ) ^ (k - 1 + 1) < w j at hk1
      rw [Nat.sub_add_cancel hk_pos] at hk1; exact not_lt.mp hk1
  have hsum_eq : ∑ j ∈ S, g j ≤
      ∑ j ∈ S, ∑ k ∈ Finset.range (K₀ + 1), if p k j then g j else 0 :=
    Finset.sum_le_sum fun j hj ↦ by
      obtain ⟨k, hk, hjk⟩ := hmem j hj
      exact (Finset.single_le_sum (fun m _ ↦ by
        split_ifs
        · exact hg j hj
        · exact le_rfl) hk).trans_eq' (by simp [hjk])
  refine ⟨K₀, hK0_le, hsum_eq.trans_eq ?_⟩
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_filter (p k) g).symm

/-- **Remark 2 `(i) → (ii)`**: spectral tail decay
`spectralTail A u lam x₀ x_dag s ≤ C_a * (φ s) ^ (2 * ν)` implies the variational inequality
`|⟪x₀ - x_dag, x⟫| ≤ C_b * ‖cfc (indexZeroExt φ) A.gramOp x‖ ^ ν ‖x‖ ^ (1 - ν)`. -/
theorem variational_ineq_of_spectralTail_le {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) {x₀ x_dag : X}
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ)
    {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    {C_a : ℝ} (hCa : 0 ≤ C_a)
    (htail : ∀ s > 0, spectralTail A u lam x₀ x_dag s ≤ C_a * (φ s) ^ (2 * ν)) :
    ∃ C_b > 0, ∀ x : X, |⟪x₀ - x_dag, x⟫_ℝ| ≤
        C_b * ‖cfc (indexZeroExt φ) A.gramOp x‖ ^ ν * ‖x‖ ^ (1 - ν) := by
  classical
  set r : ℝ := (2 : ℝ) ^ (1 - ν)
  have hr1 : 1 < r := Real.one_lt_rpow one_lt_two (sub_pos.mpr hν1)
  set C_g : ℝ := 1 + 2 * r / (r - 1)
  set C_b : ℝ := (Real.sqrt C_a + 1) * C_g
  refine ⟨C_b, by positivity, fun x ↦ ?_⟩
  let T : X →L[ℝ] X := cfc (indexZeroExt φ) A.gramOp
  let w : ℕ → ℝ := fun j ↦ φ ((lam j) ^ 2)
  let a : ℕ → ℝ := fun j ↦ |⟪x₀ - x_dag, (u j : X)⟫_ℝ|
  let b : ℕ → ℝ := fun j ↦ |⟪x, (u j : X)⟫_ℝ|
  have hcont_φ : Continuous (indexZeroExt φ) := continuous_indexZeroExt hφ
  have hw_pos : ∀ j, 0 < w j := fun j ↦ hφ.pos (sq_pos_of_pos (hA.lam_pos j))
  have hw_le_M : ∀ j, w j ≤ w 0 := fun j ↦ hφ.monotoneOn (sq_pos_of_pos (hA.lam_pos j))
    (sq_pos_of_pos (hA.lam_pos 0))
    (pow_le_pow_left₀ (hA.lam_pos j).le (hA.lam_antitone (Nat.zero_le j)) 2)
  have hTx_coord : ∀ j, ⟪T x, (u j : X)⟫_ℝ = w j * ⟪x, (u j : X)⟫_ℝ := fun j ↦ by
    have hTu : T (u j : X) = w j • (u j : X) := by
      dsimp only [T, w]
      rw [cfc_gramOp_apply_u hA hcont_φ j, indexZeroExt_of_pos φ (sq_pos_of_pos (hA.lam_pos j))]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      (cfc_predicate (indexZeroExt φ) A.gramOp).star_eq, hTu, real_inner_smul_right]
  have hu_orth : Orthonormal ℝ (fun j : ℕ ↦ (u j : X)) :=
    (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ.subtypeₗᵢ.orthonormal_comp_iff.mpr u.orthonormal
  have hhas : HasSum (fun j : ℕ ↦ ⟪x₀ - x_dag, (u j : X)⟫_ℝ * ⟪x, (u j : X)⟫_ℝ)
      ⟪x₀ - x_dag, x⟫_ℝ := by
    let K : Submodule ℝ X := LinearMap.ker (A : X →ₗ[ℝ] Y)
    have hs := u.hasSum_inner_mul_inner ⟨x₀ - x_dag, hx⟩ (Kᗮ.orthogonalProjectionOnto x)
    rw [Kᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨x₀ - x_dag, hx⟩ x] at hs
    refine hs.congr_fun fun j ↦ ?_
    rw [show ⟪u j, Kᗮ.orthogonalProjectionOnto x⟫_ℝ = ⟪x, (u j : X)⟫_ℝ by
      rw [Kᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left (u j) x, real_inner_comm]]
    rfl
  by_cases hTx0 : ‖T x‖ = 0
  · have hsum0 : (fun j : ℕ ↦ ⟪x₀ - x_dag, (u j : X)⟫_ℝ * ⟪x, (u j : X)⟫_ℝ) = 0 := by
      ext j
      have h0 : w j * ⟪x, (u j : X)⟫_ℝ = 0 := by
        rw [← hTx_coord j, norm_eq_zero.mp hTx0, inner_zero_left]
      rw [(mul_eq_zero.mp h0).resolve_left (hw_pos j).ne', mul_zero]; rfl
    rw [hsum0] at hhas; rw [hhas.unique hasSum_zero, abs_zero]; positivity
  by_cases hx0 : ‖x‖ = 0
  · rw [norm_eq_zero.mp hx0, inner_zero_right, abs_zero, norm_zero,
      Real.zero_rpow (sub_pos.mpr hν1).ne', mul_zero]
  have hTx_pos : 0 < ‖T x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hTx0)
  have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
  have hb_sum : ∀ S : Finset ℕ, ∑ j ∈ S, (b j) ^ 2 ≤ ‖x‖ ^ 2 := fun S ↦ by
    simpa only [b, Real.norm_eq_abs, sq_abs, real_inner_comm _ x] using
      hu_orth.sum_inner_products_le (s := S) x
  have hwb_sum : ∀ S : Finset ℕ, ∑ j ∈ S, (w j * b j) ^ 2 ≤ ‖T x‖ ^ 2 := fun S ↦ by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
      (hu_orth.sum_inner_products_le (s := S) (T x))
    dsimp only [b]
    rw [Real.norm_eq_abs, sq_abs, real_inner_comm (T x) _, hTx_coord j, mul_pow, mul_pow, sq_abs]
  have hpart_bound : ∀ N : ℕ, ∑ j ∈ Finset.range N, a j * b j ≤
      Real.sqrt C_a * C_g * ‖T x‖ ^ ν * ‖x‖ ^ (1 - ν) := fun N ↦ by
    set c_cut : ℝ := ‖T x‖ / ‖x‖
    have hc_pos : 0 < c_cut := div_pos hTx_pos hx_pos
    set S_lo : Finset ℕ := (Finset.range N).filter fun j ↦ w j ≤ c_cut
    set S_hi : Finset ℕ := (Finset.range N).filter fun j ↦ ¬ w j ≤ c_cut
    have hsplit_N := (Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun j ↦ w j ≤ c_cut)
      (fun j ↦ a j * b j)).symm
    have hSlo_le : ∑ j ∈ S_lo, a j * b j ≤ Real.sqrt C_a * ‖T x‖ ^ ν * ‖x‖ ^ (1 - ν) := by
      have hsqrt := Real.sqrt_le_sqrt ((Finset.sum_mul_sq_le_sq_mul_sq S_lo a b).trans (mul_le_mul
        (spectralTail_finset_le hA hx hφ hν0 hCa htail S_lo hc_pos
          fun j hj ↦ (Finset.mem_filter.mp hj).2)
        (hb_sum S_lo) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (mul_nonneg hCa (Real.rpow_nonneg hc_pos.le _))))
      rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)),
        Real.sqrt_mul (mul_nonneg hCa (Real.rpow_nonneg hc_pos.le _)), Real.sqrt_mul hCa,
        Real.sqrt_sq hx_pos.le, show Real.sqrt (c_cut ^ (2 * ν)) = c_cut ^ ν by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hc_pos.le]; congr 1; ring] at hsqrt
      have hx_rpow : (‖x‖ ^ ν)⁻¹ * ‖x‖ = ‖x‖ ^ (1 - ν) := by
        rw [← Real.rpow_neg hx_pos.le ν, sub_eq_add_neg, Real.rpow_add hx_pos,
          Real.rpow_one, mul_comm]
      refine hsqrt.trans_eq ?_; dsimp only [c_cut]
      rw [Real.div_rpow hTx_pos.le hx_pos.le, div_eq_mul_inv,
        mul_assoc (Real.sqrt C_a), mul_assoc (‖T x‖ ^ ν), hx_rpow, ← mul_assoc]
    have hShi_le : ∑ j ∈ S_hi, a j * b j ≤
        Real.sqrt C_a * (2 * r / (r - 1)) * ‖T x‖ ^ ν * ‖x‖ ^ (1 - ν) := by
      rcases S_hi.eq_empty_or_nonempty with hShi_empty | hShi_ne
      · rw [hShi_empty, Finset.sum_empty]; positivity
      · set M : ℝ := w 0
        have hM_pos : 0 < M := hw_pos 0
        obtain ⟨K₀, hK0_le, hsum_shells⟩ := sum_finset_dyadic_shells M (g := fun j ↦ a j * b j)
          hShi_ne hc_pos (fun j hj ↦ not_le.mp (Finset.mem_filter.mp hj).2)
          (fun j _ ↦ hw_le_M j) (fun j _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
        let Shell : ℕ → Finset ℕ := fun k ↦
          S_hi.filter fun j ↦ M / (2 : ℝ) ^ (k + 1) < w j ∧ w j ≤ M / (2 : ℝ) ^ k
        have hpow_r : ∀ k : ℕ, r ^ k = (2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ (-ν) := fun k ↦ by
          dsimp only [r]; rw [← two_pow_rpow k (1 - ν), sub_eq_add_neg,
            Real.rpow_add (by positivity : (0 : ℝ) < 2 ^ k), Real.rpow_one]
        have hshell_bound : ∀ k : ℕ, ∑ j ∈ Shell k, a j * b j ≤
            (2 * Real.sqrt C_a * M ^ (ν - 1) * ‖T x‖) * r ^ k := fun k ↦ by
          have h1 := spectralTail_finset_le hA hx hφ hν0 hCa htail (Shell k) (by positivity)
            fun j hj ↦ (Finset.mem_filter.mp hj).2.2
          have h2 : ∑ j ∈ Shell k, (b j) ^ 2 ≤ ((2 : ℝ) ^ (k + 1) / M) ^ 2 * ‖T x‖ ^ 2 := by
            have hle_wb : ∑ j ∈ Shell k, (b j) ^ 2 ≤
                ((2 : ℝ) ^ (k + 1) / M) ^ 2 * ∑ j ∈ Shell k, (w j * b j) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
              have h1' : 1 ≤ ((2 : ℝ) ^ (k + 1) / M) * w j :=
                (by field_simp [hM_pos.ne'] :
                  1 = ((2 : ℝ) ^ (k + 1) / M) * (M / (2 : ℝ) ^ (k + 1))) ▸
                  mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hj).2.1.le (by positivity)
              rw [← mul_pow]
              exact pow_le_pow_left₀ (abs_nonneg _)
                ((le_mul_of_one_le_left (abs_nonneg _) h1').trans_eq (by ring)) 2
            exact hle_wb.trans (mul_le_mul_of_nonneg_left (hwb_sum (Shell k)) (sq_nonneg _))
          have hsqrt := Real.sqrt_le_sqrt ((Finset.sum_mul_sq_le_sq_mul_sq (Shell k) a b).trans
            (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (mul_nonneg hCa (Real.rpow_nonneg (by positivity) _))))
          rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)),
            Real.sqrt_mul (mul_nonneg hCa (Real.rpow_nonneg (by positivity) _)),
            Real.sqrt_mul hCa, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
            Real.sqrt_sq hTx_pos.le,
            show Real.sqrt ((M / (2 : ℝ) ^ k) ^ (2 * ν)) = M ^ ν * ((2 : ℝ) ^ k) ^ (-ν) by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
                show 2 * ν * (1 / 2) = ν by ring, Real.div_rpow hM_pos.le (by positivity),
                div_eq_mul_inv, Real.rpow_neg (by positivity)]] at hsqrt
          refine hsqrt.trans_eq ?_
          rw [pow_succ', div_eq_mul_inv, show M ^ (ν - 1) = M ^ ν * M⁻¹ by
            rw [sub_eq_add_neg, Real.rpow_add hM_pos, Real.rpow_neg_one], hpow_r k]; ring
        have hgeom : ∑ k ∈ Finset.range (K₀ + 1), r ^ k ≤
            r / (r - 1) * (M / c_cut) ^ (1 - ν) := by
          have hrK0 : r ^ K₀ ≤ (M / c_cut) ^ (1 - ν) := (two_pow_rpow K₀ (1 - ν)).symm ▸
            Real.rpow_le_rpow (by positivity) hK0_le (sub_pos.mpr hν1).le
          calc ∑ k ∈ Finset.range (K₀ + 1), r ^ k
              = (r ^ (K₀ + 1) - 1) / (r - 1) := (eq_div_iff (sub_pos.mpr hr1).ne').mpr
                (geom_sum_mul r (K₀ + 1))
            _ ≤ (r * r ^ K₀) / (r - 1) := div_le_div_of_nonneg_right
                (by rw [pow_succ']; linarith) (sub_pos.mpr hr1).le
            _ ≤ r / (r - 1) * (M / c_cut) ^ (1 - ν) := (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hrK0 (by positivity)) (sub_pos.mpr hr1).le).trans_eq
                (by ring)
        have hM_id : M ^ (ν - 1) * M ^ (1 - ν) = 1 := by
          rw [← Real.rpow_add hM_pos, sub_add_sub_cancel', sub_self, Real.rpow_zero]
        have hT_div : ‖T x‖ / ‖T x‖ ^ (1 - ν) = ‖T x‖ ^ ν := by
          rw [div_eq_iff (Real.rpow_pos_of_pos hTx_pos _).ne', ← Real.rpow_add hTx_pos,
            add_sub_cancel, Real.rpow_one]
        calc ∑ j ∈ S_hi, a j * b j
            ≤ (2 * Real.sqrt C_a * M ^ (ν - 1) * ‖T x‖) *
                ∑ k ∈ Finset.range (K₀ + 1), r ^ k :=
              hsum_shells.trans ((Finset.sum_le_sum fun k _ ↦ hshell_bound k).trans_eq
                (Finset.mul_sum _ _ _).symm)
          _ ≤ (2 * Real.sqrt C_a * M ^ (ν - 1) * ‖T x‖) *
                (r / (r - 1) * (M / c_cut) ^ (1 - ν)) :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ = Real.sqrt C_a * (2 * r / (r - 1)) * (M ^ (ν - 1) * M ^ (1 - ν)) *
                (‖T x‖ / ‖T x‖ ^ (1 - ν)) * ‖x‖ ^ (1 - ν) := by
              dsimp only [c_cut]
              rw [div_div_eq_mul_div, Real.div_rpow (by positivity) hTx_pos.le,
                Real.mul_rpow hM_pos.le hx_pos.le]; ring
          _ = Real.sqrt C_a * (2 * r / (r - 1)) * ‖T x‖ ^ ν * ‖x‖ ^ (1 - ν) := by
              rw [hM_id, hT_div]; ring
    linarith [hsplit_N, hSlo_le, hShi_le, show Real.sqrt C_a * ‖T x‖ ^ ν * ‖x‖ ^ (1 - ν) +
      Real.sqrt C_a * (2 * r / (r - 1)) * ‖T x‖ ^ ν * ‖x‖ ^ (1 - ν) =
      Real.sqrt C_a * C_g * ‖T x‖ ^ ν * ‖x‖ ^ (1 - ν) by dsimp only [C_g]; ring]
  have hpart_abs : ∀ N : ℕ, |∑ j ∈ Finset.range N, ⟪x₀ - x_dag, (u j : X)⟫_ℝ * ⟪x, (u j : X)⟫_ℝ| ≤
      C_b * ‖T x‖ ^ ν * ‖x‖ ^ (1 - ν) := fun N ↦ by
    have htri := Finset.abs_sum_le_sum_abs
      (fun j ↦ ⟪x₀ - x_dag, (u j : X)⟫_ℝ * ⟪x, (u j : X)⟫_ℝ) (Finset.range N)
    simp_rw [abs_mul] at htri
    have hcb : Real.sqrt C_a * C_g ≤ C_b :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    exact htri.trans ((hpart_bound N).trans (by gcongr))
  exact le_of_tendsto (hhas.tendsto_sum_nat.abs) (Eventually.of_forall hpart_abs)

/-- **Remark 2 `(i) ↔ (ii)`**: equivalence between spectral tail decay
`ω(s) ≤ C_a φ(s)^{2ν}` and the variational inequality
`|⟪x₀ - x_dag, x⟫| ≤ C_b ‖cfc (indexZeroExt φ) A.gramOp x‖ ^ ν ‖x‖ ^ (1 - ν)`. -/
theorem iff_spectralTail_le_variational_ineq {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) {x₀ x_dag : X}
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ)
    {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    (∃ C_a > 0, ∀ s > 0, spectralTail A u lam x₀ x_dag s ≤ C_a * (φ s) ^ (2 * ν)) ↔
      (∃ C_b > 0, ∀ x : X, |⟪x₀ - x_dag, x⟫_ℝ| ≤
          C_b * ‖cfc (indexZeroExt φ) A.gramOp x‖ ^ ν * ‖x‖ ^ (1 - ν)) :=
  ⟨fun ⟨_, hCa, htail⟩ ↦ variational_ineq_of_spectralTail_le hA hx hφ hν0 hν1 hCa.le htail,
    fun ⟨C_b, _, hvar⟩ ↦ ⟨max C_b 1 ^ 2, by positivity, fun s hs ↦
      (spectralTail_le_of_variational_ineq hA hx hφ hν0 hvar s hs).trans
        (mul_le_mul_of_nonneg_right
          (sq_le_sq' (by nlinarith [le_max_left C_b 1, le_max_right C_b 1]) (le_max_left _ _))
          (Real.rpow_nonneg (hφ.nonneg hs) _))⟩⟩

/-- **Remark 2 range-source implication**: any range-type source condition
`HasSourceCondition A x₀ x_dag (fun s ↦ (φ s) ^ ν) ρ` with `ν ∈ (0, 1)` implies both
`x₀ - x_dag ∈ (ker A)ᗮ` and the variational inequality. -/
theorem variational_ineq_of_hasSourceCondition {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) {x₀ x_dag : X}
    {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {ν ρ : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (hsrc : HasSourceCondition A x₀ x_dag (fun s ↦ (φ s) ^ ν) ρ) :
    x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ ∧
      ∃ C_b > 0, ∀ x : X, |⟪x₀ - x_dag, x⟫_ℝ| ≤
          C_b * ‖cfc (indexZeroExt φ) A.gramOp x‖ ^ ν * ‖x‖ ^ (1 - ν) := by
  rw [hasSourceCondition_def] at hsrc
  obtain ⟨w, hw_norm, hxw⟩ := hsrc
  have hcont : Continuous (indexZeroExt fun s ↦ (φ s) ^ ν) := by
    have heq : indexZeroExt (fun s ↦ (φ s) ^ ν) = fun s ↦ (indexZeroExt φ s) ^ ν := by
      ext s; by_cases hs : 0 < s
      · rw [indexZeroExt_of_pos _ hs, indexZeroExt_of_pos _ hs]
      · rw [indexZeroExt_of_nonpos _ (not_lt.mp hs), indexZeroExt_of_nonpos _ (not_lt.mp hs),
          Real.zero_rpow hν0.ne']
    rw [heq]; exact (continuous_indexZeroExt hφ).rpow_const fun _ ↦ Or.inr hν0.le
  have hx_mem : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ := by
    rw [hxw, Submodule.mem_orthogonal]; intro z hz
    have hAz : A.gramOp z = 0 := by
      rw [ContinuousLinearMap.gramOp_apply, show A z = 0 from LinearMap.mem_ker.mp hz, map_zero]
    let L : ℝ →L[ℝ] X := (1 : ℝ →L[ℝ] ℝ).smulRight z
    have hinter : L ∘L (0 : ℝ →L[ℝ] ℝ) = A.gramOp ∘L L := by ext1; simp [L, hAz]
    have hstar : L ∘L star (0 : ℝ →L[ℝ] ℝ) = star A.gramOp ∘L L := by
      rw [star_zero, A.isSelfAdjoint_gramOp.star_eq]; exact hinter
    have hev := DFunLike.congr_fun (L.comp_cfc_eq_cfc_comp hinter hstar
      (indexZeroExt fun s ↦ (φ s) ^ ν) hcont.continuousOn hcont.continuousOn (IsSelfAdjoint.zero _)
      A.isSelfAdjoint_gramOp) (1 : ℝ)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      show (0 : ℝ →L[ℝ] ℝ) = algebraMap ℝ (ℝ →L[ℝ] ℝ) 0 from (map_zero _).symm,
      cfc_algebraMap (0 : ℝ) (indexZeroExt fun s ↦ (φ s) ^ ν),
      indexZeroExt_zero, map_zero, zero_apply, map_zero] at hev
    have hTz : cfc (indexZeroExt fun s ↦ (φ s) ^ ν) A.gramOp z = 0 := by simpa [L] using hev.symm
    have hsa := cfc_predicate (indexZeroExt fun s ↦ (φ s) ^ ν) A.gramOp
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hsa.star_eq, hTz, inner_zero_left]
  have htail : ∀ s > 0, spectralTail A u lam x₀ x_dag s ≤ ρ ^ 2 * (φ s) ^ (2 * ν) := fun s hs ↦ by
    have hsa := cfc_predicate (indexZeroExt fun s ↦ (φ s) ^ ν) A.gramOp
    have hcoord : ∀ j : ℕ, ⟪x₀ - x_dag, (u j : X)⟫_ℝ =
        (φ ((lam j) ^ 2)) ^ ν * ⟪w, (u j : X)⟫_ℝ := fun j ↦ by
      rw [hxw, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        hsa.star_eq, cfc_gramOp_apply_u hA hcont j,
        indexZeroExt_of_pos _ (sq_pos_of_pos (hA.lam_pos j)), real_inner_smul_right]
    have hu_orth : Orthonormal ℝ (fun j : ℕ ↦ (u j : X)) :=
      (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ.subtypeₗᵢ.orthonormal_comp_iff.mpr u.orthonormal
    have hsum_w : Summable (fun j : ℕ ↦ ⟪w, (u j : X)⟫_ℝ ^ 2) :=
      (hu_orth.inner_products_summable w).congr fun j ↦ by
        rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
    have hbessel : (∑' j : ℕ, ⟪w, (u j : X)⟫_ℝ ^ 2) ≤ ‖w‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using
        hu_orth.tsum_inner_products_le w
    have hterm_le : ∀ j : ℕ, (if (lam j) ^ 2 ≤ s then ⟪x₀ - x_dag, (u j : X)⟫_ℝ ^ 2 else 0) ≤
        (φ s) ^ (2 * ν) * ⟪w, (u j : X)⟫_ℝ ^ 2 := fun j ↦ by
      split_ifs with hjs
      · rw [hcoord j, mul_pow]
        have hlam_sq : 0 < (lam j) ^ 2 := sq_pos_of_pos (hA.lam_pos j)
        have hle := Real.rpow_le_rpow (hφ.nonneg hlam_sq) (hφ.monotoneOn hlam_sq hs hjs) hν0.le
        have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (hφ.nonneg hlam_sq) _) hle 2
        rw [← Real.rpow_natCast ((φ s) ^ ν) 2, ← Real.rpow_mul (hφ.nonneg hs),
          Nat.cast_ofNat, mul_comm ν 2] at hsq
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      · exact mul_nonneg (Real.rpow_nonneg (hφ.nonneg hs) _) (sq_nonneg _)
    have htsum := Summable.tsum_le_tsum hterm_le (summable_spectralTail_term u lam hx_mem s)
      (hsum_w.mul_left ((φ s) ^ (2 * ν)))
    rw [tsum_mul_left] at htsum; rw [spectralTail_apply]
    exact htsum.trans <| (mul_le_mul_of_nonneg_left
      (hbessel.trans (pow_le_pow_left₀ (norm_nonneg _) hw_norm 2))
      (Real.rpow_nonneg (hφ.nonneg hs) _)).trans_eq (mul_comm _ _)
  exact ⟨hx_mem, variational_ineq_of_spectralTail_le hA hx_mem hφ hν0 hν1 (sq_nonneg ρ) htail⟩

/-- **Remark 2 converse to range source condition**: if
`x₀ - x_dag ∈ (ker A)ᗮ` satisfies the variational inequality for `φ` with `ν > 0`, and
`ψ` is continuous on `[0, ∞)` and satisfies `ψ s ≥ c * (φ s) ^ μ` on `(0, ‖A‖ ^ 2]` for
some `c > 0` and `0 ≤ μ < 1`, then `x₀ - x_dag ∈ R(ψ^ν(A* A))`. -/
theorem range_cfc_of_variational_ineq {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) {x₀ x_dag : X}
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ)
    {φ ψ : ℝ → ℝ} (hφ : IsIndexFunction φ) {ν C_b c μ : ℝ} (hν0 : 0 < ν)
    (hvar : ∀ x : X, |⟪x₀ - x_dag, x⟫_ℝ| ≤
        C_b * ‖cfc (indexZeroExt φ) A.gramOp x‖ ^ ν * ‖x‖ ^ (1 - ν))
    (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hc0 : 0 < c) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hψ_lb : ∀ s ∈ Set.Ioc 0 (‖A‖ ^ 2), c * (φ s) ^ μ ≤ ψ s) :
    ∃ w : X, x₀ - x_dag = cfc (fun s : ℝ ↦ (ψ (max s 0)) ^ ν) A.gramOp w := by
  classical
  have htail := spectralTail_le_of_variational_ineq hA hx hφ hν0 hvar
  set w : ℕ → ℝ := fun j ↦ φ ((lam j) ^ 2)
  set M : ℝ := w 0
  have hw_pos : ∀ j, 0 < w j := fun j ↦ hφ.pos (sq_pos_of_pos (hA.lam_pos j))
  have hw_le_M : ∀ j, w j ≤ M := fun j ↦ hφ.monotoneOn (sq_pos_of_pos (hA.lam_pos j))
    (sq_pos_of_pos (hA.lam_pos 0))
    (pow_le_pow_left₀ (hA.lam_pos j).le (hA.lam_antitone (Nat.zero_le j)) 2)
  have hM_pos : 0 < M := hw_pos 0
  have hlam_mem : ∀ j, (lam j) ^ 2 ∈ Set.Ioc 0 (‖A‖ ^ 2) := fun j ↦
    ⟨sq_pos_of_pos (hA.lam_pos j), pow_le_pow_left₀ (hA.lam_pos j).le
      ((hA.lam_antitone (Nat.zero_le j)).trans_eq (lam_zero_eq_opNorm hA)) 2⟩
  have hψ_pos : ∀ j, 0 < ψ ((lam j) ^ 2) := fun j ↦
    (mul_pos hc0 (Real.rpow_pos_of_pos (hw_pos j) μ)).trans_le (hψ_lb _ (hlam_mem j))
  let d : ℕ → ℝ := fun j ↦ ⟪x₀ - x_dag, (u j : X)⟫_ℝ / (ψ ((lam j) ^ 2)) ^ ν
  set α : ℝ := 2 * ν * (1 - μ)
  have hα_pos : 0 < α := mul_pos (mul_pos two_pos hν0) (sub_pos.mpr hμ1)
  set r₀ : ℝ := (2 : ℝ) ^ (-α)
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos two_pos _
  have hr₀_lt1 : r₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα_pos)
  set C₀ : ℝ := C_b ^ 2 * c ^ (-2 * ν) * M ^ α * (2 : ℝ) ^ (2 * μ * ν)
  set B : ℝ := C₀ * (1 - r₀)⁻¹
  have hpart : ∀ N : ℕ, ∑ j ∈ Finset.range N, (d j) ^ 2 ≤ B := fun N ↦ by
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · simpa using (by positivity : 0 ≤ B)
    · have hSne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr hN_pos⟩
      let c_lo : ℝ := ((Finset.range N).image w).min' (hSne.image w) / 2
      have hc_lo_pos : 0 < c_lo := half_pos (by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hSne.image w))
        exact hj ▸ hw_pos j)
      have hw_gt : ∀ j ∈ Finset.range N, c_lo < w j := fun j hj ↦ by
        have hm := Finset.min'_le _ (w j) (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
        dsimp only [c_lo] at hc_lo_pos ⊢; linarith
      obtain ⟨K₀, _, hsum_shells⟩ := sum_finset_dyadic_shells M (g := fun j ↦ (d j) ^ 2)
        hSne hc_lo_pos hw_gt (fun j _ ↦ hw_le_M j) (fun _ _ ↦ sq_nonneg _)
      let Shell : ℕ → Finset ℕ := fun k ↦ (Finset.range N).filter
        fun j ↦ M / (2 : ℝ) ^ (k + 1) < w j ∧ w j ≤ M / (2 : ℝ) ^ k
      have hshell : ∀ k : ℕ, ∑ j ∈ Shell k, (d j) ^ 2 ≤ C₀ * r₀ ^ k := fun k ↦ by
        have hden : c * (M / (2 : ℝ) ^ (k + 1)) ^ μ > 0 := by positivity
        have hden_le : ∀ j ∈ Shell k,
            (c * (M / (2 : ℝ) ^ (k + 1)) ^ μ) ^ (2 * ν) ≤ ((ψ ((lam j) ^ 2)) ^ ν) ^ 2 :=
          fun j hj ↦ by
            have hj1 : M / (2 : ℝ) ^ (k + 1) ≤ w j := (Finset.mem_filter.mp hj).2.1.le
            have hψ_ge : c * (M / (2 : ℝ) ^ (k + 1)) ^ μ ≤ ψ ((lam j) ^ 2) :=
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hj1 hμ0) hc0.le).trans
                (hψ_lb _ (hlam_mem j))
            rw [← Real.rpow_natCast ((ψ _) ^ ν) 2, ← Real.rpow_mul (hψ_pos j).le, Nat.cast_ofNat,
              mul_comm ν 2]
            exact Real.rpow_le_rpow hden.le hψ_ge (by positivity)
        have hsum_num : ∑ j ∈ Shell k, (d j) ^ 2 ≤
            (c * (M / (2 : ℝ) ^ (k + 1)) ^ μ) ^ (-2 * ν) *
              ∑ j ∈ Shell k, |⟪x₀ - x_dag, (u j : X)⟫_ℝ| ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [show (-2 * ν : ℝ) = -(2 * ν) by ring, Real.rpow_neg hden.le, inv_mul_eq_div]
          dsimp only [d]; rw [div_pow, sq_abs]
          exact div_le_div_of_nonneg_left (sq_nonneg _)
            (Real.rpow_pos_of_pos hden _) (hden_le j hj)
        have htail_k := spectralTail_finset_le hA hx hφ hν0 (sq_nonneg C_b) htail (Shell k)
          (by positivity : 0 < M / (2 : ℝ) ^ k) fun j hj ↦ (Finset.mem_filter.mp hj).2.2
        have halg : (c * (M / (2 : ℝ) ^ (k + 1)) ^ μ) ^ (-2 * ν) *
            (C_b ^ 2 * (M / (2 : ℝ) ^ k) ^ (2 * ν)) = C₀ * r₀ ^ k := by
          have hm1 : (M ^ μ) ^ (-2 * ν) = M ^ (-2 * μ * ν) := by
            rw [← Real.rpow_mul hM_pos.le]; ring_nf
          have hm2 : ((((2 : ℝ) ^ (k + 1)) ^ μ) ^ (-2 * ν))⁻¹ =
              (2 : ℝ) ^ (2 * μ * ν) * ((2 : ℝ) ^ (2 * μ * ν)) ^ k := by
            rw [← Real.rpow_mul (by positivity), show μ * (-2 * ν) = -(2 * μ * ν) by ring,
              Real.rpow_neg (by positivity), inv_inv, pow_succ',
              Real.mul_rpow zero_le_two (by positivity), two_pow_rpow]
          have hM_k : (M / (2 : ℝ) ^ k) ^ (2 * ν) = M ^ (2 * ν) * ((2 : ℝ) ^ (-2 * ν)) ^ k := by
            rw [Real.div_rpow hM_pos.le (by positivity), div_eq_mul_inv,
              ← Real.rpow_neg (by positivity), two_pow_rpow, show -(2 * ν) = -2 * ν by ring]
          have hpow_comb : ((2 : ℝ) ^ (2 * μ * ν)) ^ k * ((2 : ℝ) ^ (-2 * ν)) ^ k = r₀ ^ k := by
            rw [← mul_pow, ← Real.rpow_add two_pos]; dsimp only [r₀, α]; ring_nf
          have hM_comb : M ^ (-2 * μ * ν) * M ^ (2 * ν) = M ^ α := by
            rw [← Real.rpow_add hM_pos]; dsimp only [α]; ring_nf
          rw [Real.mul_rpow hc0.le (by positivity), Real.div_rpow hM_pos.le (by positivity),
            Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv, hm1, hm2, hM_k]
          calc c ^ (-2 * ν) * (M ^ (-2 * μ * ν) *
                  ((2 : ℝ) ^ (2 * μ * ν) * ((2 : ℝ) ^ (2 * μ * ν)) ^ k)) *
                  (C_b ^ 2 * (M ^ (2 * ν) * ((2 : ℝ) ^ (-2 * ν)) ^ k))
              = C_b ^ 2 * c ^ (-2 * ν) * (M ^ (-2 * μ * ν) * M ^ (2 * ν)) *
                  (2 : ℝ) ^ (2 * μ * ν) *
                  (((2 : ℝ) ^ (2 * μ * ν)) ^ k * ((2 : ℝ) ^ (-2 * ν)) ^ k) := by ring
            _ = C₀ * r₀ ^ k := by rw [hM_comb, hpow_comb]
        exact hsum_num.trans ((mul_le_mul_of_nonneg_left htail_k (by positivity)).trans_eq halg)
      have hgeom : ∑ k ∈ Finset.range (K₀ + 1), r₀ ^ k ≤ (1 - r₀)⁻¹ := by
        rw [inv_eq_one_div, geom_sum_eq hr₀_lt1.ne]
        calc (r₀ ^ (K₀ + 1) - 1) / (r₀ - 1) = (1 - r₀ ^ (K₀ + 1)) / (1 - r₀) := by
              rw [← neg_div_neg_eq]; ring_nf
          _ ≤ 1 / (1 - r₀) := div_le_div_of_nonneg_right
              (sub_le_self 1 (pow_nonneg hr₀_pos.le _)) (sub_pos.mpr hr₀_lt1).le
      exact (hsum_shells.trans (Finset.sum_le_sum fun k _ ↦ hshell k)).trans
        ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left hgeom (by positivity)))
  have hsum_d2 : Summable (fun j ↦ (d j) ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hpart
  have hd_mem : Memℓp d 2 := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr <|
    hsum_d2.congr fun j ↦ by
      simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  let w_K : (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ := u.repr.symm ⟨d, hd_mem⟩
  refine ⟨(w_K : X), ?_⟩
  let g : ℝ → ℝ := fun s ↦ (ψ (max s 0)) ^ ν
  have hg_cont : Continuous g :=
    (hψ_cont.comp_continuous (continuous_id.max continuous_const)
      fun s ↦ le_max_right s 0).rpow_const fun _ ↦ Or.inr hν0.le
  have hhas_w : HasSum (fun j : ℕ ↦ d j • u j) w_K := (u.hasSum_repr w_K).congr_fun fun j ↦ by
    have hrep : u.repr w_K j = d j := by change (u.repr (u.repr.symm ⟨d, hd_mem⟩)) j = d j; simp
    rw [hrep]
  let T : (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ →L[ℝ] X :=
    cfc g A.gramOp ∘L (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ.subtypeL
  have hhas_Tw :
      HasSum (fun j : ℕ ↦ ⟪x₀ - x_dag, (u j : X)⟫_ℝ • (u j : X)) (cfc g A.gramOp w_K) := by
    refine (hhas_w.mapL T).congr_fun fun j ↦ ?_
    rw [map_smul]; change _ = d j • cfc g A.gramOp (u j : X)
    rw [cfc_gramOp_apply_u hA hg_cont j, smul_smul]; dsimp only [g, d]
    rw [max_eq_left (sq_nonneg _), div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hψ_pos j) ν).ne']
  have hhas_x : HasSum (fun j : ℕ ↦ ⟪x₀ - x_dag, (u j : X)⟫_ℝ • (u j : X)) (x₀ - x_dag) := by
    refine ((u.hasSum_repr ⟨x₀ - x_dag, hx⟩).mapL
      (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ.subtypeL).congr_fun fun j ↦ ?_
    rw [Submodule.subtypeL_apply, Submodule.coe_smul_of_tower, u.repr_apply_apply,
      real_inner_comm]
    rfl
  exact hhas_x.unique hhas_Tw

/-- **Remark 2 `HasSourceCondition` form**: under the hypotheses of
`range_cfc_of_variational_ineq` together with `ψ 0 = 0`, `x₀ - x_dag` satisfies
`HasSourceCondition A x₀ x_dag (fun s ↦ (ψ s) ^ ν) ρ` for some `ρ ≥ 0`. -/
theorem hasSourceCondition_of_variational_ineq {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) {x₀ x_dag : X}
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ)
    {φ ψ : ℝ → ℝ} (hφ : IsIndexFunction φ) {ν C_b c μ : ℝ} (hν0 : 0 < ν)
    (hvar : ∀ x : X, |⟪x₀ - x_dag, x⟫_ℝ| ≤
        C_b * ‖cfc (indexZeroExt φ) A.gramOp x‖ ^ ν * ‖x‖ ^ (1 - ν))
    (hψ_cont : ContinuousOn ψ (Set.Ici 0)) (hψ0 : ψ 0 = 0)
    (hc0 : 0 < c) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hψ_lb : ∀ s ∈ Set.Ioc 0 (‖A‖ ^ 2), c * (φ s) ^ μ ≤ ψ s) :
    ∃ ρ ≥ 0, HasSourceCondition A x₀ x_dag (fun s ↦ (ψ s) ^ ν) ρ := by
  obtain ⟨w, hw⟩ :=
    range_cfc_of_variational_ineq hA hx hφ hν0 hvar hψ_cont hc0 hμ0 hμ1 hψ_lb
  refine ⟨‖w‖, norm_nonneg w, ?_⟩
  rw [hasSourceCondition_def]
  refine ⟨w, le_rfl, hw.trans (DFunLike.congr_fun (cfc_congr fun s hs ↦ ?_) w)⟩
  have hs0 : 0 ≤ s := spectrum_nonneg_of_nonneg A.nonneg_gramOp hs
  rcases hs0.eq_or_lt with rfl | hs_pos
  · rw [indexZeroExt_zero, max_self, hψ0, Real.zero_rpow hν0.ne']
  · rw [indexZeroExt_of_pos _ hs_pos, max_eq_left hs_pos.le]

end VariationalInequalities

end Papers.arxiv_2201_09411
