module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nana Dikhaminjia, Jemal Rogava, Mikheil
   Tsiklauri, "Parallel Type Decomposition Scheme for Quasi-Linear Abstract Hyperbolic
   Equation", arXiv:2202.12381, https://arxiv.org/abs/2202.12381, DOI:
   https://doi.org/10.1515/gmj-2022-2176. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12381.ResolventBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Error Estimates for the Approximate Solution (`Theorem 3.1` and `Result 2.2`)

This module formalizes Section 5 (`(5.2)`–`(5.15)`), the discrete sum Grönwall inequality, an
unbounded `ℓ²(ℕ, ℝ)` counterexample disproving the literal misprint `(5.16)`
together with its repaired summation form, `Theorem 3.1` (`(3.10)` ), and
`Result 2.2` (`O(τ^λ)` uniform convergence) for *Parallel Type Decomposition Scheme for
Quasi-Linear Abstract Hyperbolic Equation* (`arXiv:2202.12381v1`) by N. Dikhaminjia, J. Rogava,
and M. Tsiklauri.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2202_12381

open scoped InnerProductSpace

/-! ### 1. Discrete Sum Grönwall Inequality -/

/-- Discrete sum Grönwall inequality (`DRT-Preprint.tex:942–947`):
if `δ (j + 1) ≤ c * τ * ∑ i ∈ Icc 1 j, δ i + lam j` for `1 ≤ j ≤ k` with `0 ≤ c`, `0 ≤ τ`,
`δ ≥ 0`, and `lam j ≤ lam k` for all `j ≤ k`, then for `1 ≤ k`,
`δ (k + 1) ≤ Real.exp (c * ((k - 1 : ℕ) : ℝ) * τ) * (c * τ * δ 1 + lam k)`. -/
theorem discrete_sum_gronwall (δ lam : ℕ → ℝ) {c τ : ℝ} (hc : 0 ≤ c) (hτ : 0 ≤ τ)
    (hδ_nn : ∀ i, 0 ≤ δ i) {k : ℕ} (hlam_mono : ∀ j ≤ k, lam j ≤ lam k)
    (hrec : ∀ j ∈ Finset.Icc 1 k, δ (j + 1) ≤ c * τ * ∑ i ∈ Finset.Icc 1 j, δ i + lam j)
    (hk : 1 ≤ k) :
    δ (k + 1) ≤ Real.exp (c * ((k - 1 : ℕ) : ℝ) * τ) * (c * τ * δ 1 + lam k) := by
  have hct_nn : 0 ≤ c * τ := mul_nonneg hc hτ
  have haux : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      δ (j + 1) ≤ (1 + c * τ) ^ (j - 1) * (c * τ * δ 1 + lam k) ∧
      c * τ * ∑ i ∈ Finset.Icc 1 (j + 1), δ i + lam k ≤
        (1 + c * τ) ^ j * (c * τ * δ 1 + lam k) := by
    intro j hj1 hjk
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      cases m with
      | zero =>
        have h1_rec := hrec 1 (Finset.mem_Icc.mpr ⟨le_rfl, hjk⟩)
        simp only [Finset.Icc_self, Finset.sum_singleton] at h1_rec
        have hδ2 : δ 2 ≤ c * τ * δ 1 + lam k :=
          h1_rec.trans (add_le_add_right (hlam_mono 1 hjk) _)
        have hsum2 : ∑ i ∈ Finset.Icc 1 2, δ i = δ 1 + δ 2 := by
          rw [Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
        refine ⟨by simpa using hδ2, ?_⟩
        rw [Nat.zero_add, pow_one, hsum2]; nlinarith [hct_nn, hδ_nn 1, hδ2]
      | succ m =>
        obtain ⟨_, ih_sum⟩ := ih (m + 1) (by omega) (by omega) (by omega)
        have hδ_next : δ (m + 2 + 1) ≤ (1 + c * τ) ^ (m + 1) * (c * τ * δ 1 + lam k) :=
          (hrec (m + 2) (Finset.mem_Icc.mpr ⟨by omega, hjk⟩)).trans
            ((add_le_add_right (hlam_mono (m + 2) hjk) _).trans ih_sum)
        refine ⟨by simpa [Nat.add_sub_cancel] using hδ_next, ?_⟩
        rw [Finset.sum_Icc_succ_top (a := 1) (b := m + 2) (by omega), mul_add]
        calc c * τ * ∑ i ∈ Finset.Icc 1 (m + 2), δ i + c * τ * δ (m + 2 + 1) + lam k
            = (c * τ * ∑ i ∈ Finset.Icc 1 (m + 2), δ i + lam k) + c * τ * δ (m + 2 + 1) := by ring
          _ ≤ (1 + c * τ) ^ (m + 1) * (c * τ * δ 1 + lam k) +
              c * τ * ((1 + c * τ) ^ (m + 1) * (c * τ * δ 1 + lam k)) :=
              add_le_add ih_sum (mul_le_mul_of_nonneg_left hδ_next hct_nn)
          _ = (1 + c * τ) ^ (m + 2) * (c * τ * δ 1 + lam k) := by rw [pow_succ]; ring
  have h1ct_exp : 1 + c * τ ≤ Real.exp (c * τ) := by linarith [Real.add_one_le_exp (c * τ)]
  have hexp_pow : (1 + c * τ) ^ (k - 1) ≤ Real.exp (c * ((k - 1 : ℕ) : ℝ) * τ) := by
    have hpow := pow_le_pow_left₀ (by linarith) h1ct_exp (k - 1)
    rw [← Real.exp_nat_mul] at hpow
    simpa [mul_comm, mul_left_comm, mul_assoc] using hpow
  have hbase_nn : 0 ≤ c * τ * δ 1 + lam k := by
    have h1 := hrec 1 (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)
    simp only [Finset.Icc_self, Finset.sum_singleton] at h1
    linarith [hδ_nn 2, hlam_mono 1 hk]
  exact (haux k hk le_rfl).1.trans (mul_le_mul_of_nonneg_right hexp_pow hbase_nn)

/-! ### 2. Section 5 Estimates `(5.2)`–`(5.15)` -/

section Section5Bounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ} {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}

private lemma norm_schemeB_pow_le_one (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) (j : ℕ) :
    ‖schemeB Aj η τ ^ j‖ ≤ 1 := by
  have hB_le : ‖schemeB Aj η τ‖ ≤ 1 := by
    rw [schemeB_def]
    simpa using ContinuousLinearMap.opNorm_cfcSqrt_le
      (show schemeS Aj η τ ≤ (1 : ℝ) • (1 : H →L[ℝ] H) by
        rw [one_smul]; exact schemeS_le_one hs hη τ)
  cases j with
  | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ j => exact (norm_pow_le' _ (Nat.succ_pos j)).trans (pow_le_one₀ (norm_nonneg _) hB_le)

/-- Section 5 `(5.2)`:
`‖z_{k+1}‖ ≤ ν⁻¹/² ‖Δz₀ / τ‖ + ‖z₀‖ + ∑ i ∈ Icc 1 k, ‖(I - S)⁻¹/² r_i‖` for `1 ≤ k < n`. -/
theorem norm_gridError_le_init_add_sum_invSqrt_r (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {M : H → H} {f : ℝ → H} {φ₀ φ₁ : H}
    {T : ℝ} (hT : 0 < T) {u : ℝ → H} (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u)
    {n : ℕ} {v : ℕ → H} (hv : IsParallelSchemeRec Aj η M f T n v)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ‖gridError T n u v (k + 1)‖ ≤
      (Real.sqrt (schemeNu hs.hm_pos αj))⁻¹ *
        ‖(tau T n)⁻¹ • (gridError T n u v 1 - gridError T n u v 0)‖ +
        ‖gridError T n u v 0‖ +
        ∑ i ∈ Finset.Icc 1 k,
          ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n))
            (schemeR hs.hm_pos A Aj η M f u v T n i)‖ := by
  have hn : 0 < n := lt_of_lt_of_le hk1 hkn.le
  have hτ : 0 < tau T n := tau_pos hT hn
  let B := schemeB Aj η (tau T n); let S := schemeS Aj η (tau T n); let τ := tau T n
  have hrep := threeLayerRecurrence_diff_form_of_sq (schemeB_sq hs hη τ) hτ.ne' k
    fun i hi ↦ error_difference_eq hs hη hT hu hv (Finset.mem_Icc.mp hi).1
      (lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 hkn)
  have hB1 : ‖τ • chebyshevPropOp B (k : ℤ) (τ⁻¹ • (gridError T n u v 1 - gridError T n u v 0))‖ ≤
      (Real.sqrt (schemeNu hs.hm_pos αj))⁻¹ *
        ‖τ⁻¹ • (gridError T n u v 1 - gridError T n u v 0)‖ := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
    have hRk_eq : chebyshevPropOp B (k : ℤ) = B ^ (k - 1) * (B * chebyshevOpU B (k : ℤ)) := by
      rw [chebyshevPropOp_natCast]; conv_lhs => rw [hk_eq, pow_succ, ← hk_eq]; rw [mul_assoc]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ, hRk_eq, mul_apply_eq_comp]
    have h414 := norm_schemeB_mul_chebyshevOpU_le hs hη hτ k
    have hpow := norm_schemeB_pow_le_one hs hη τ (k - 1)
    have hop : ‖(B ^ (k - 1)) ((B * chebyshevOpU B (k : ℤ))
        (τ⁻¹ • (gridError T n u v 1 - gridError T n u v 0)))‖ ≤
        (τ * Real.sqrt (schemeNu hs.hm_pos αj))⁻¹ *
          ‖τ⁻¹ • (gridError T n u v 1 - gridError T n u v 0)‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      refine (mul_le_mul hpow ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right h414 (norm_nonneg _))) (norm_nonneg _) zero_le_one).trans_eq ?_
      exact one_mul _
    calc τ * _ ≤ τ * ((τ * Real.sqrt (schemeNu hs.hm_pos αj))⁻¹ *
          ‖τ⁻¹ • (gridError T n u v 1 - gridError T n u v 0)‖) :=
        mul_le_mul_of_nonneg_left hop hτ.le
      _ = _ := by rw [mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
  have hB2 : ‖(B ^ k * (chebyshevOpU B (k : ℤ) - B * chebyshevOpU B ((k : ℤ) - 1)))
      (gridError T n u v 0)‖ ≤ ‖gridError T n u v 0‖ := by
    have hmul : ‖B ^ k * (chebyshevOpU B (k : ℤ) - B * chebyshevOpU B ((k : ℤ) - 1))‖ ≤ 1 :=
      (norm_mul_le _ _).trans ((mul_le_mul (norm_schemeB_pow_le_one hs hη τ k)
        (norm_chebyshevOpU_schemeB_sub_mul_le hs hη τ k) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1))
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hmul)
  have hsum : ‖∑ i ∈ Finset.Icc 1 k,
      chebyshevPropOp B ((k : ℤ) - (i : ℤ)) (schemeR hs.hm_pos A Aj η M f u v T n i)‖ ≤
      ∑ i ∈ Finset.Icc 1 k,
        ‖ContinuousLinearMap.invSqrt (1 - S) (schemeR hs.hm_pos A Aj η M f u v T n i)‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    simpa [schemeRk_def] using
      norm_schemeRk_mul_invSqrt_one_sub_S_apply_le hs hη hτ.ne' ((k : ℤ) - (i : ℤ)) _
  rw [hrep]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) hsum)).trans
    (add_le_add (add_le_add hB1 hB2) le_rfl)

private lemma norm_A_schemeL_le (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α)
    (hα : 0 < α) {τ : ℝ} (hτ : τ ≠ 0) (u : A.domain) :
    ‖A ⟨schemeL A τ (u : H), schemeL_mem_domain hA hA_lb hα.le hτ (u : H)⟩‖ ≤ ‖A u‖ := by
  have hcomm := LinearPMap.apply_dampedInv_comm hA hA_lb hα (sq_pos_of_ne_zero hτ) u
  simp only [← schemeL_def] at hcomm; rw [hcomm]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_schemeL_le_one hA hA_lb hα.le τ))

private lemma norm_A_schemeL_le_inv_tau_posDefSqrt (hA : IsSelfAdjoint A)
    (hA_lb : A.HasLowerBound α) (hα : 0 < α) {τ : ℝ} (hτ : 0 < τ) (y : H)
    (hy : y ∈ (LinearPMap.posDefSqrt A).domain) :
    ‖A ⟨schemeL A τ y, schemeL_mem_domain hA hA_lb hα.le hτ.ne' y⟩‖ ≤
      τ⁻¹ * ‖LinearPMap.posDefSqrt A ⟨y, hy⟩‖ := by
  let u : A.domain := ⟨schemeL A τ y, schemeL_mem_domain hA hA_lb hα.le hτ.ne' y⟩
  let v : (LinearPMap.posDefSqrt A).domain := ⟨y, hy⟩
  have hcomm := LinearPMap.posDefSqrt_dampedInv_comm hA hA_lb hα (sq_nonneg τ) v
  simp only [← schemeL_def] at hcomm
  have hinner := LinearPMap.posDefSqrt_mem_posDefSqrt_domain_of_mem_domain hA hA_lb hα u
  have hsub : (⟨LinearPMap.posDefSqrt A ⟨(u : H),
      LinearPMap.domain_le_posDefSqrt_domain hA hA_lb hα u.2⟩, hinner⟩ :
      (LinearPMap.posDefSqrt A).domain) =
      ⟨schemeL A τ (LinearPMap.posDefSqrt A v),
        LinearPMap.domain_le_posDefSqrt_domain hA hA_lb hα
          (schemeL_mem_domain hA hA_lb hα.le hτ.ne' _)⟩ := Subtype.ext (by convert hcomm using 2)
  have hbound := LinearPMap.norm_posDefSqrt_dampedInv_le hA hA_lb hα (sq_pos_of_pos hτ)
    (LinearPMap.posDefSqrt A v)
  simp only [← schemeL_def] at hbound
  have hge : τ ≤ Real.sqrt (τ ^ 2 * (1 + τ ^ 2 * α)) := by
    have h1 : τ ^ 2 ≤ τ ^ 2 * (1 + τ ^ 2 * α) := by
      have : 0 ≤ τ ^ 2 * (τ ^ 2 * α) := by positivity
      linarith
    simpa [Real.sqrt_sq hτ.le] using Real.sqrt_le_sqrt h1
  have hsqrt_iter := LinearPMap.posDefSqrt_posDefSqrt_of_mem_domain hA hA_lb hα u
  calc ‖A u‖ = ‖LinearPMap.posDefSqrt A ⟨LinearPMap.posDefSqrt A ⟨(u : H),
          LinearPMap.domain_le_posDefSqrt_domain hA hA_lb hα u.2⟩, hinner⟩‖ := by rw [hsqrt_iter]
    _ = ‖LinearPMap.posDefSqrt A ⟨schemeL A τ (LinearPMap.posDefSqrt A v),
          LinearPMap.domain_le_posDefSqrt_domain hA hA_lb hα
            (schemeL_mem_domain hA hA_lb hα.le hτ.ne' _)⟩‖ := by rw [hsub]
    _ ≤ (Real.sqrt (τ ^ 2 * (1 + τ ^ 2 * α)))⁻¹ * ‖LinearPMap.posDefSqrt A v‖ := hbound
    _ ≤ τ⁻¹ * ‖LinearPMap.posDefSqrt A v‖ :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hτ hge) (norm_nonneg _)

private lemma schemeC1_nonneg (hs : IsEllipticSplitting A α Aj αj) {η : Fin m → ℝ}
    (hη : IsSchemeWeights η) : 0 ≤ schemeC1 hs η := by
  rw [schemeC1_def]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) 3)
    (add_nonneg (mul_nonneg (inv_nonneg.mpr (hη.eta_pos j).le) (schemeAjBound_nonneg hs j))
      zero_le_one)

private lemma schemeC2_nonneg (hs : IsEllipticSplitting A α Aj αj) (η : Fin m → ℝ) :
    0 ≤ schemeC2 hs η := by
  rw [schemeC2_def, schemeC0_def]
  exact add_nonneg (Nat.cast_nonneg m) (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (schemeAjBound_nonneg hs j))

private lemma schemeC3_nonneg (hs : IsEllipticSplitting A α Aj αj) (η : Fin m → ℝ) :
    0 ≤ schemeC3 hs η := by
  rw [schemeC3_def, schemeC0_def]
  exact add_nonneg (add_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (schemeAjBound_nonneg hs j))

/-- Section 5 `(5.4)`:
`‖(I - S)⁻¹/² r_{0,i}‖ ≤ τ² c₁ ‖A u(t_i)‖` for `i ≤ n`. -/
theorem norm_invSqrt_one_sub_schemeS_r0_le (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {M : H → H} {f : ℝ → H} {φ₀ φ₁ : H}
    {T : ℝ} (hT : 0 < T) {u : ℝ → H} (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u)
    {n i : ℕ} (hn : 0 < n) (hin : i ≤ n) :
    ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n))
        (schemeR0 A Aj η u T n i)‖ ≤
      tau T n ^ 2 * schemeC1 hs η * ‖solApplyA A u (gridPt T n i)‖ := by
  have hτ : 0 < tau T n := tau_pos hT hn
  have hu_mem : u (gridPt T n i) ∈ A.domain := hu.mem_domain (gridPt_mem_Icc hT hn hin)
  rw [schemeR0_def]
  refine (norm_invSqrt_one_sub_schemeS_S_sub_L hs hη hτ.ne' (u (gridPt T n i))).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) (schemeC1_nonneg hs hη)))
  simpa [solApplyA_def, opApplyOrZero_of_mem hu_mem] using
    norm_A_schemeL_le hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos hτ.ne' ⟨_, hu_mem⟩

/-- Section 5 `(5.5)`:
`‖(I - S)⁻¹/² r_{1,i}‖ ≤ τ c₁ J_i(t_{i-1}, A¹/² u)` for `1 ≤ i ≤ n`. -/
theorem norm_invSqrt_one_sub_schemeS_r1_le (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {M : H → H} {f : ℝ → H} {φ₀ φ₁ : H}
    {T : ℝ} (hT : 0 < T) {u : ℝ → H} (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u)
    {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n))
        (schemeR1 A Aj η u T n i)‖ ≤
      tau T n * schemeC1 hs η * schemeJ T n (solApplySqrtA A u) i (gridPt T n (i - 1)) := by
  have hn : 0 < n := lt_of_lt_of_le hi1 hin
  have hτ : 0 < tau T n := tau_pos hT hn
  have hu_i : u (gridPt T n i) ∈ (LinearPMap.posDefSqrt A).domain :=
    LinearPMap.domain_le_posDefSqrt_domain hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos
      (hu.mem_domain (gridPt_mem_Icc hT hn hin))
  have hu_p : u (gridPt T n (i - 1)) ∈ (LinearPMap.posDefSqrt A).domain :=
    LinearPMap.domain_le_posDefSqrt_domain hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos
      (hu.mem_domain (gridPt_mem_Icc hT hn (by omega)))
  have hdiff_mem : u (gridPt T n i) - u (gridPt T n (i - 1)) ∈ (LinearPMap.posDefSqrt A).domain :=
    (LinearPMap.posDefSqrt A).domain.sub_mem hu_i hu_p
  have hsqrt_diff : LinearPMap.posDefSqrt A ⟨u (gridPt T n i) - u (gridPt T n (i - 1)), hdiff_mem⟩ =
      solApplySqrtA A u (gridPt T n i) - solApplySqrtA A u (gridPt T n (i - 1)) := by
    rw [solApplySqrtA_def, solApplySqrtA_def, sqrtApplyOrZero_of_mem hu_i,
      sqrtApplyOrZero_of_mem hu_p]
    exact (LinearPMap.posDefSqrt A).map_sub ⟨_, hu_i⟩ ⟨_, hu_p⟩
  have h45 := norm_invSqrt_one_sub_schemeS_S_sub_L hs hη hτ.ne'
    (u (gridPt T n i) - u (gridPt T n (i - 1)))
  have hAL := norm_A_schemeL_le_inv_tau_posDefSqrt hs.isSelfAdjoint_A hs.hasLowerBound_A
    hs.alpha_pos hτ _ hdiff_mem
  rw [hsqrt_diff, ← schemeJ_def] at hAL
  rw [schemeR1_def]
  calc _ ≤ tau T n ^ 2 * schemeC1 hs η *
          ((tau T n)⁻¹ * schemeJ T n (solApplySqrtA A u) i (gridPt T n (i - 1))) :=
        h45.trans (mul_le_mul_of_nonneg_left hAL (mul_nonneg (sq_nonneg _) (schemeC1_nonneg hs hη)))
    _ = _ := by field_simp [hτ.ne']

/-- Section 5 `(5.6)`:
`τ² ‖(I - S)⁻¹/² L r_{2,i}‖ ≤ τ c₂ J_i(t_{i+1}, A¹/² u)` for `i < n`. -/
theorem sq_tau_mul_norm_invSqrt_one_sub_schemeS_L_r2_le (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {M : H → H} {f : ℝ → H} {φ₀ φ₁ : H}
    {T : ℝ} (hT : 0 < T) {u : ℝ → H} (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u)
    {n i : ℕ} (hin : i < n) :
    tau T n ^ 2 * ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n))
        (schemeL A (tau T n) (schemeR2 A u T n i))‖ ≤
      tau T n * schemeC2 hs η * schemeJ T n (solApplySqrtA A u) i (gridPt T n (i + 1)) := by
  have hn : 0 < n := Nat.zero_lt_of_lt hin
  have hτ : 0 < tau T n := tau_pos hT hn
  have hu_i := hu.mem_domain (gridPt_mem_Icc hT hn hin.le)
  have hu_i1 := hu.mem_domain (gridPt_mem_Icc hT hn hin)
  let d : A.domain := ⟨u (gridPt T n (i + 1)) - u (gridPt T n i), A.domain.sub_mem hu_i1 hu_i⟩
  have hr2_eq : schemeR2 A u T n i = A d := by
    rw [schemeR2_def, solApplyA_def, solApplyA_def, opApplyOrZero_of_mem hu_i1,
      opApplyOrZero_of_mem hu_i]
    exact (A.map_sub ⟨_, hu_i1⟩ ⟨_, hu_i⟩).symm
  have hd_sqrt : ‖LinearPMap.posDefSqrt A ⟨(d : H),
      LinearPMap.domain_le_posDefSqrt_domain hs.isSelfAdjoint_A hs.hasLowerBound_A
        hs.alpha_pos d.2⟩‖ = schemeJ T n (solApplySqrtA A u) i (gridPt T n (i + 1)) := by
    have hsi := LinearPMap.domain_le_posDefSqrt_domain hs.isSelfAdjoint_A hs.hasLowerBound_A
      hs.alpha_pos hu_i
    have hsi1 := LinearPMap.domain_le_posDefSqrt_domain hs.isSelfAdjoint_A hs.hasLowerBound_A
      hs.alpha_pos hu_i1
    have hsub : (⟨(d : H), LinearPMap.domain_le_posDefSqrt_domain hs.isSelfAdjoint_A
        hs.hasLowerBound_A hs.alpha_pos d.2⟩ : (LinearPMap.posDefSqrt A).domain) =
        ⟨u (gridPt T n (i + 1)), hsi1⟩ - ⟨u (gridPt T n i), hsi⟩ := Subtype.ext rfl
    rw [hsub, (LinearPMap.posDefSqrt A).map_sub ⟨_, hsi1⟩ ⟨_, hsi⟩, schemeJ_def,
      solApplySqrtA_def, solApplySqrtA_def, sqrtApplyOrZero_of_mem hsi,
      sqrtApplyOrZero_of_mem hsi1, norm_sub_rev]
  have h46 := norm_invSqrt_one_sub_schemeS_L_A hs hη hτ d
  rw [hd_sqrt] at h46
  rw [hr2_eq]
  calc _ ≤ tau T n ^ 2 * ((tau T n)⁻¹ * schemeC2 hs η *
          schemeJ T n (solApplySqrtA A u) i (gridPt T n (i + 1))) :=
        mul_le_mul_of_nonneg_left h46 (sq_nonneg _)
    _ = _ := by field_simp [hτ.ne']

/-- Section 5 `(5.7)`:
`‖(I - S)⁻¹/² L r_{3,i}‖ ≤ c₂ ∫_{t_{i-1}}^{t_{i+1}} (J_i(t, A¹/² u) + J_i(t, A⁻¹/² f̃)) dt`
for `1 ≤ i < n`. -/
theorem norm_invSqrt_one_sub_schemeS_L_r3_le (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {M : H → H} {f : ℝ → H} {φ₀ φ₁ : H}
    {T : ℝ} (hT : 0 < T) {u : ℝ → H} (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u)
    {n i : ℕ} (hi1 : 1 ≤ i) (hin : i < n) :
    ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n))
        (schemeL A (tau T n) (schemeR3 u T n i))‖ ≤
      schemeC2 hs η * ∫ t in gridPt T n (i - 1)..gridPt T n (i + 1),
        (schemeJ T n (solApplySqrtA A u) i t +
          schemeJ T n (fun s ↦ LinearPMap.posDefInvSqrt A (schemeFTilde M f u s)) i t) := by
  have hn : 0 < n := lt_of_lt_of_le hi1 hin.le
  have hτ : 0 < tau T n := tau_pos hT hn
  let Binv := LinearPMap.posDefInvSqrt A
  have hc2_nn := schemeC2_nonneg hs η
  have ha : gridPt T n (i - 1) ≤ gridPt T n i := gridPt_mono T n (T_pos := hT.le) (by omega)
  have hb : gridPt T n i ≤ gridPt T n (i + 1) := gridPt_mono T n (T_pos := hT.le) (by omega)
  have hI1 : Set.Icc (gridPt T n i) (gridPt T n (i + 1)) ⊆ Set.Icc 0 T := fun t ht ↦
    ⟨(gridPt_mem_Icc hT hn hin.le).1.trans ht.1, ht.2.trans (gridPt_mem_Icc hT hn hin).2⟩
  have hI0 : Set.Icc (gridPt T n (i - 1)) (gridPt T n i) ⊆ Set.Icc 0 T := fun t ht ↦
    ⟨(gridPt_mem_Icc hT hn (by omega)).1.trans ht.1, ht.2.trans (gridPt_mem_Icc hT hn hin.le).2⟩
  have hu'' := hu.continuousOn_solSecondDeriv hT
  have hint_R : IntervalIntegrable (fun t ↦ (gridPt T n (i + 1) - t) •
      (solSecondDeriv T u t - solSecondDeriv T u (gridPt T n i)))
      MeasureTheory.volume (gridPt T n i) (gridPt T n (i + 1)) :=
    (((continuous_const.sub continuous_id).continuousOn).smul
      ((hu''.mono hI1).sub continuousOn_const)).intervalIntegrable_of_Icc hb
  have hint_L : IntervalIntegrable (fun t ↦ (t - gridPt T n (i - 1)) •
      (solSecondDeriv T u t - solSecondDeriv T u (gridPt T n i)))
      MeasureTheory.volume (gridPt T n (i - 1)) (gridPt T n i) :=
    (((continuous_id.sub continuous_const).continuousOn).smul
      ((hu''.mono hI0).sub continuousOn_const)).intervalIntegrable_of_Icc ha
  have hBinv_r3 : Binv (schemeR3 u T n i) =
      (∫ t in gridPt T n i..gridPt T n (i + 1), (gridPt T n (i + 1) - t) •
        Binv (solSecondDeriv T u t - solSecondDeriv T u (gridPt T n i))) +
      (∫ t in gridPt T n (i - 1)..gridPt T n i, (t - gridPt T n (i - 1)) •
        Binv (solSecondDeriv T u t - solSecondDeriv T u (gridPt T n i))) := by
    rw [schemeR3_def, map_add, ← Binv.intervalIntegral_comp_comm hint_R,
      ← Binv.intervalIntegral_comp_comm hint_L]
    congr 1 <;> exact intervalIntegral.integral_congr fun t _ ↦ Binv.map_smul _ _
  have hftilde_cont : ContinuousOn (schemeFTilde M f u) (Set.Icc 0 T) :=
    ((((hu''.add hu.continuousOn_solApplyA).add hu.continuousOn_comp_M).congr
      fun t ht ↦ (hu.pde_eq hT ht).symm).sub hu.continuousOn_comp_M).congr fun t _ ↦ by
      rw [schemeFTilde_def]; rfl
  have hJ_cont : ContinuousOn (fun t ↦ schemeJ T n (solApplySqrtA A u) i t +
      schemeJ T n (fun s ↦ Binv (schemeFTilde M f u s)) i t) (Set.Icc 0 T) :=
    ((continuousOn_const.sub (hu.continuousOn_solApplySqrtA hs.isSelfAdjoint_A
      hs.hasLowerBound_A hs.alpha_pos)).norm.congr fun t _ ↦ by rw [schemeJ_def]; rfl).add
    ((continuousOn_const.sub (Binv.continuous.comp_continuousOn hftilde_cont)).norm.congr
      fun t _ ↦ by rw [schemeJ_def]; rfl)
  have h_pt_bound : ∀ t ∈ Set.Icc 0 T,
      ‖Binv (solSecondDeriv T u t - solSecondDeriv T u (gridPt T n i))‖ ≤
        schemeJ T n (solApplySqrtA A u) i t +
          schemeJ T n (fun s ↦ Binv (schemeFTilde M f u s)) i t := fun t ht ↦ by
    have hi_mem : gridPt T n i ∈ Set.Icc 0 T := gridPt_mem_Icc hT hn hin.le
    have hdiff : solSecondDeriv T u t - solSecondDeriv T u (gridPt T n i) =
        (schemeFTilde M f u t - schemeFTilde M f u (gridPt T n i)) -
          (solApplyA A u t - solApplyA A u (gridPt T n i)) := by
      rw [schemeFTilde_def, schemeFTilde_def, ← hu.pde_eq hT ht, ← hu.pde_eq hT hi_mem]; abel
    have hBA_t : Binv (solApplyA A u t) = solApplySqrtA A u t := by
      rw [solApplySqrtA_def, solApplyA_def]
      exact (sqrtApplyOrZero_eq_posDefInvSqrt_apply hs.isSelfAdjoint_A hs.hasLowerBound_A
        hs.alpha_pos (hu.mem_domain ht)).symm
    have hBA_i : Binv (solApplyA A u (gridPt T n i)) = solApplySqrtA A u (gridPt T n i) := by
      rw [solApplySqrtA_def, solApplyA_def]
      exact (sqrtApplyOrZero_eq_posDefInvSqrt_apply hs.isSelfAdjoint_A hs.hasLowerBound_A
        hs.alpha_pos (hu.mem_domain hi_mem)).symm
    rw [hdiff, map_sub, map_sub, map_sub, hBA_t, hBA_i]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [schemeJ_def, schemeJ_def, norm_sub_rev (solApplySqrtA A u t),
      norm_sub_rev (Binv (schemeFTilde M f u t)), add_comm]
  have hint_J0 : IntervalIntegrable (fun t ↦ schemeJ T n (solApplySqrtA A u) i t +
      schemeJ T n (fun s ↦ Binv (schemeFTilde M f u s)) i t)
      MeasureTheory.volume (gridPt T n (i - 1)) (gridPt T n i) :=
    (hJ_cont.mono hI0).intervalIntegrable_of_Icc ha
  have hint_J1 : IntervalIntegrable (fun t ↦ schemeJ T n (solApplySqrtA A u) i t +
      schemeJ T n (fun s ↦ Binv (schemeFTilde M f u s)) i t)
      MeasureTheory.volume (gridPt T n i) (gridPt T n (i + 1)) :=
    (hJ_cont.mono hI1).intervalIntegrable_of_Icc hb
  have hnorm_R : ‖∫ t in gridPt T n i..gridPt T n (i + 1), (gridPt T n (i + 1) - t) •
      Binv (solSecondDeriv T u t - solSecondDeriv T u (gridPt T n i))‖ ≤
      tau T n * ∫ t in gridPt T n i..gridPt T n (i + 1),
        (schemeJ T n (solApplySqrtA A u) i t +
          schemeJ T n (fun s ↦ Binv (schemeFTilde M f u s)) i t) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hb).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hb
      (((continuous_const.sub continuous_id).continuousOn.smul (Binv.continuous.comp_continuousOn
        ((hu''.mono hI1).sub continuousOn_const))).norm.intervalIntegrable_of_Icc hb)
      (hint_J1.const_mul _) fun t ht ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact mul_le_mul (by linarith [ht.1, gridPt_succ_sub T n i]) (h_pt_bound t (hI1 ht))
      (norm_nonneg _) hτ.le
  have hnorm_L : ‖∫ t in gridPt T n (i - 1)..gridPt T n i, (t - gridPt T n (i - 1)) •
      Binv (solSecondDeriv T u t - solSecondDeriv T u (gridPt T n i))‖ ≤
      tau T n * ∫ t in gridPt T n (i - 1)..gridPt T n i,
        (schemeJ T n (solApplySqrtA A u) i t +
          schemeJ T n (fun s ↦ Binv (schemeFTilde M f u s)) i t) := by
    refine (intervalIntegral.norm_integral_le_integral_norm ha).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ha
      (((continuous_id.sub continuous_const).continuousOn.smul (Binv.continuous.comp_continuousOn
        ((hu''.mono hI0).sub continuousOn_const))).norm.intervalIntegrable_of_Icc ha)
      (hint_J0.const_mul _) fun t ht ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact mul_le_mul (by linarith [ht.2, gridPt_sub_pred T n hi1]) (h_pt_bound t (hI0 ht))
      (norm_nonneg _) hτ.le
  have hBinv_norm : ‖Binv (schemeR3 u T n i)‖ ≤
      tau T n * ∫ t in gridPt T n (i - 1)..gridPt T n (i + 1),
        (schemeJ T n (solApplySqrtA A u) i t +
          schemeJ T n (fun s ↦ Binv (schemeFTilde M f u s)) i t) := by
    rw [hBinv_r3]
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (tau T n * ∫ t in gridPt T n i..gridPt T n (i + 1), _) +
            (tau T n * ∫ t in gridPt T n (i - 1)..gridPt T n i, _) := add_le_add hnorm_R hnorm_L
      _ = tau T n * ((∫ t in gridPt T n (i - 1)..gridPt T n i, _) +
            (∫ t in gridPt T n i..gridPt T n (i + 1), _)) := by ring
      _ = _ := by rw [intervalIntegral.integral_add_adjacent_intervals hint_J0 hint_J1]
  calc _ ≤ (tau T n)⁻¹ * schemeC2 hs η * ‖Binv (schemeR3 u T n i)‖ :=
        norm_invSqrt_one_sub_schemeS_L hs hη hτ (schemeR3 u T n i)
    _ ≤ (tau T n)⁻¹ * schemeC2 hs η * (tau T n * ∫ t in gridPt T n (i - 1)..gridPt T n (i + 1),
          (schemeJ T n (solApplySqrtA A u) i t +
            schemeJ T n (fun s ↦ Binv (schemeFTilde M f u s)) i t)) :=
        mul_le_mul_of_nonneg_left hBinv_norm (mul_nonneg (inv_nonneg.mpr hτ.le) hc2_nn)
    _ = schemeC2 hs η * ∫ t in gridPt T n (i - 1)..gridPt T n (i + 1),
          (schemeJ T n (solApplySqrtA A u) i t +
            schemeJ T n (fun s ↦ Binv (schemeFTilde M f u s)) i t) := by
        field_simp [hτ.ne']

/-- Section 5 `(5.8)`:
`r_{4,i} = τ² S₀ (M(u(t_i)) - M(v_i)) + τ² (S₀ - I) f̃(t_i) + τ⁴ A L f̃(t_i)`. -/
theorem schemeR4_eq_split (hm : 0 < m) (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α)
    (hα : 0 ≤ α) (Aj : Fin m → H →ₗ.[ℝ] H) (η : Fin m → ℝ)
    (M : H → H) (f u : ℝ → H) (v : ℕ → H) {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) (i : ℕ) :
    schemeR4 hm A Aj η M f u v T n i =
      (tau T n ^ 2) • schemeSj Aj η (tau T n) ⟨0, hm⟩ (M (u (gridPt T n i)) - M (v i)) +
      (tau T n ^ 2) • (schemeSj Aj η (tau T n) ⟨0, hm⟩ - 1) (schemeFTilde M f u (gridPt T n i)) +
      (tau T n ^ 4) • A ⟨schemeL A (tau T n) (schemeFTilde M f u (gridPt T n i)),
        schemeL_mem_domain hA hA_lb hα (tau_pos hT hn).ne' _⟩ := by
  have h1 := schemeZeta_eq_split hm hA hA_lb hα Aj η M f u hT hn i
  have hL : schemePsi hm Aj η M f T n v i -
      schemeL A (tau T n) (schemeFTilde M f u (gridPt T n i)) =
      schemeSj Aj η (tau T n) ⟨0, hm⟩ (M (u (gridPt T n i)) - M (v i)) +
        schemeZeta hm A Aj η M f u T n i := by
    rw [schemePsi_def, schemeZeta_def, sub_apply, schemeFTilde_def,
      show f (gridPt T n i) - M (v i) =
        (M (u (gridPt T n i)) - M (v i)) + (f (gridPt T n i) - M (u (gridPt T n i))) by abel,
      map_add]
    abel
  rw [schemeR4_def, hL, h1, smul_add, smul_add, smul_smul,
    show tau T n ^ 2 * tau T n ^ 2 = tau T n ^ 4 by ring, add_assoc]

/-- Section 5 `(5.14)`:
`‖(I - S)⁻¹/² r_{4,i}‖ ≤ τ ν⁻¹/² a ‖z_i‖ + τ² c₃ ‖f̃(t_i)‖`. -/
theorem norm_invSqrt_one_sub_schemeS_r4_le (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {M : H → H} {a : ℝ} (hM : IsOpLipschitz M a)
    (f u : ℝ → H) (v : ℕ → H) {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) (i : ℕ) :
    ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n))
        (schemeR4 hs.hm_pos A Aj η M f u v T n i)‖ ≤
      tau T n * (Real.sqrt (schemeNu hs.hm_pos αj))⁻¹ * a * ‖gridError T n u v i‖ +
        tau T n ^ 2 * schemeC3 hs η * ‖schemeFTilde M f u (gridPt T n i)‖ := by
  have hτ : 0 < tau T n := tau_pos hT hn
  rw [schemeR4_eq_split hs.hm_pos hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos.le
    Aj η M f u v hT hn i, map_add, map_add, map_smul, map_smul, map_smul]
  have h1 : ‖(tau T n ^ 2) • ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n))
      (schemeSj Aj η (tau T n) ⟨0, hs.hm_pos⟩ (M (u (gridPt T n i)) - M (v i)))‖ ≤
      tau T n * (Real.sqrt (schemeNu hs.hm_pos αj))⁻¹ * a * ‖gridError T n u v i‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hLip : ‖M (u (gridPt T n i)) - M (v i)‖ ≤ a * ‖gridError T n u v i‖ := by
      rw [gridError_def, norm_sub_rev (v i) (u (gridPt T n i))]; exact hM.norm_sub_le _ _
    calc tau T n ^ 2 * _
        ≤ tau T n ^ 2 * ((tau T n * Real.sqrt (schemeNu hs.hm_pos αj))⁻¹ *
            (a * ‖gridError T n u v i‖)) :=
          mul_le_mul_of_nonneg_left ((norm_invSqrt_one_sub_schemeS_Sj0_le hs hη hτ _).trans
            (mul_le_mul_of_nonneg_left hLip
              (inv_nonneg.mpr (mul_nonneg hτ.le (Real.sqrt_nonneg _))))) (sq_nonneg _)
      _ = _ := by rw [mul_inv]; field_simp [hτ.ne']
  have h2 : ‖(tau T n ^ 2) • ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n))
      ((schemeSj Aj η (tau T n) ⟨0, hs.hm_pos⟩ - 1) (schemeFTilde M f u (gridPt T n i)))‖ ≤
      tau T n ^ 2 * (Real.sqrt (η ⟨0, hs.hm_pos⟩))⁻¹ * ‖schemeFTilde M f u (gridPt T n i)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← neg_sub (1 : H →L[ℝ] H),
      neg_apply, map_neg, norm_neg, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (norm_invSqrt_one_sub_schemeS_one_sub_Sj hs hη hτ.ne' ⟨0, hs.hm_pos⟩ _) (sq_nonneg _)
  have h3 : ‖(tau T n ^ 4) • ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n))
      (A ⟨schemeL A (tau T n) (schemeFTilde M f u (gridPt T n i)),
        schemeL_mem_domain hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos.le
          hτ.ne' _⟩)‖ ≤
      tau T n ^ 2 * ((m : ℝ) + schemeC0 hs η) * ‖schemeFTilde M f u (gridPt T n i)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hτ.le 4),
      show tau T n ^ 4 = tau T n ^ 2 * tau T n ^ 2 by ring, mul_assoc (tau T n ^ 2)]
    exact (mul_le_mul_of_nonneg_left (sq_tau_mul_norm_invSqrt_one_sub_schemeS_A_L_le hs hη hτ _)
      (sq_nonneg _)).trans_eq (by ring)
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) h3)).trans ?_
  refine (add_le_add (add_le_add h1 h2) le_rfl).trans_eq ?_
  rw [schemeC3_def]; ring

/-- Section 5 `(5.15)`: combined bound on `‖(I - S)⁻¹/² r_i‖`. -/
theorem norm_invSqrt_one_sub_schemeS_r_le (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {M : H → H} {a : ℝ} (hM : IsOpLipschitz M a)
    {f : ℝ → H} {φ₀ φ₁ : H} {T : ℝ} (hT : 0 < T) {u : ℝ → H}
    (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u) (v : ℕ → H)
    {n i : ℕ} (hi1 : 1 ≤ i) (hin : i < n) :
    ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n))
        (schemeR hs.hm_pos A Aj η M f u v T n i)‖ ≤
      tau T n * schemeExpConst hs.hm_pos αj a * ‖gridError T n u v i‖ +
      tau T n ^ 2 * (schemeC1 hs η * ‖solApplyA A u (gridPt T n i)‖ +
        schemeC3 hs η * ‖schemeFTilde M f u (gridPt T n i)‖) +
      tau T n * (schemeC1 hs η * schemeJ T n (solApplySqrtA A u) i (gridPt T n (i - 1)) +
        schemeC2 hs η * schemeJ T n (solApplySqrtA A u) i (gridPt T n (i + 1))) +
      schemeC2 hs η * ∫ t in gridPt T n (i - 1)..gridPt T n (i + 1),
        (schemeJ T n (solApplySqrtA A u) i t +
          schemeJ T n (fun s ↦ LinearPMap.posDefInvSqrt A (schemeFTilde M f u s)) i t) := by
  have hn : 0 < n := lt_of_lt_of_le hi1 hin.le
  rw [schemeR_def, map_add, map_sub, map_add]
  have h0 := norm_invSqrt_one_sub_schemeS_r0_le hs hη hT hu hn hin.le
  have h1 := norm_invSqrt_one_sub_schemeS_r1_le hs hη hT hu hi1 hin.le
  have h2 := sq_tau_mul_norm_invSqrt_one_sub_schemeS_L_r2_le hs hη hT hu hin
  have h3 := norm_invSqrt_one_sub_schemeS_L_r3_le hs hη hT hu hi1 hin
  have h4 := norm_invSqrt_one_sub_schemeS_r4_le hs hη hM f u v hT hn i
  have hL23 : ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n))
      (schemeL A (tau T n) ((tau T n ^ 2) • schemeR2 A u T n i + schemeR3 u T n i))‖ ≤
      tau T n ^ 2 * ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n))
        (schemeL A (tau T n) (schemeR2 A u T n i))‖ +
      ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n))
        (schemeL A (tau T n) (schemeR3 u T n i))‖ := by
    rw [map_add, map_smul, map_add, map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have htri : ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n))
        (schemeR0 A Aj η u T n i) +
      ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n))
        (schemeR1 A Aj η u T n i) -
      ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n))
        (schemeL A (tau T n) ((tau T n ^ 2) • schemeR2 A u T n i + schemeR3 u T n i)) +
      ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n))
        (schemeR4 hs.hm_pos A Aj η M f u v T n i)‖ ≤
      ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n)) (schemeR0 A Aj η u T n i)‖ +
      ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n)) (schemeR1 A Aj η u T n i)‖ +
      tau T n ^ 2 * ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n))
        (schemeL A (tau T n) (schemeR2 A u T n i))‖ +
      ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n))
        (schemeL A (tau T n) (schemeR3 u T n i))‖ +
      ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n))
        (schemeR4 hs.hm_pos A Aj η M f u v T n i)‖ := by
    have ha := norm_add_le
      (ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n)) (schemeR0 A Aj η u T n i) +
        ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n)) (schemeR1 A Aj η u T n i) -
        ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n))
          (schemeL A (tau T n) ((tau T n ^ 2) • schemeR2 A u T n i + schemeR3 u T n i)))
      (ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n))
        (schemeR4 hs.hm_pos A Aj η M f u v T n i))
    have hb := norm_sub_le
      (ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n)) (schemeR0 A Aj η u T n i) +
        ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n)) (schemeR1 A Aj η u T n i))
      (ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n))
        (schemeL A (tau T n) ((tau T n ^ 2) • schemeR2 A u T n i + schemeR3 u T n i)))
    have hc := norm_add_le
      (ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n)) (schemeR0 A Aj η u T n i))
      (ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n)) (schemeR1 A Aj η u T n i))
    linarith
  rw [schemeExpConst_def]; linarith

/-- Repaired Section 5 `(5.16)`:
`‖z_{k+1}‖ ≤ c τ ∑ i ∈ Icc 1 k, ‖z_i‖ + (ν⁻¹/² ‖Δz₀ / τ‖ + ‖z₀‖ + Θ_k(τ))`. -/
theorem repaired_deltak_ineq (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {M : H → H} {a : ℝ} (hM : IsOpLipschitz M a)
    {f : ℝ → H} {φ₀ φ₁ : H} {T : ℝ} (hT : 0 < T) {u : ℝ → H}
    (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u) {n : ℕ} {v : ℕ → H}
    (hv : IsParallelSchemeRec Aj η M f T n v) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ‖gridError T n u v (k + 1)‖ ≤
      schemeExpConst hs.hm_pos αj a * tau T n *
        ∑ i ∈ Finset.Icc 1 k, ‖gridError T n u v i‖ +
      ((Real.sqrt (schemeNu hs.hm_pos αj))⁻¹ *
        ‖(tau T n)⁻¹ • (gridError T n u v 1 - gridError T n u v 0)‖ +
        ‖gridError T n u v 0‖ + schemeTheta hs η M f u T n k) := by
  have h52 := norm_gridError_le_init_add_sum_invSqrt_r hs hη hT hu hv hk1 hkn
  have hsum : ∑ i ∈ Finset.Icc 1 k,
      ‖ContinuousLinearMap.invSqrt (1 - schemeS Aj η (tau T n))
        (schemeR hs.hm_pos A Aj η M f u v T n i)‖ ≤
      schemeExpConst hs.hm_pos αj a * tau T n *
        ∑ i ∈ Finset.Icc 1 k, ‖gridError T n u v i‖ +
      schemeTheta hs η M f u T n k := by
    refine (Finset.sum_le_sum fun i hi ↦ norm_invSqrt_one_sub_schemeS_r_le hs hη hM hT hu v
      (Finset.mem_Icc.mp hi).1 (lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 hkn)).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, schemeTheta_def]; ring
  linarith

end Section5Bounds

/-! ### 3. Counterexample to Literal `(5.16)` -/

section Counterexample516

private lemma lpRealDiagOp_apply_smul_single' (d : ℕ → ℝ) (c : ℝ) (i : ℕ)
    (hm : c • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1 ∈ (LinearPMap.lpRealDiagOp d).domain) :
    LinearPMap.lpRealDiagOp d ⟨c • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1, hm⟩ =
      (c * d i) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1 := by
  have heq : (⟨c • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1, hm⟩ :
      (LinearPMap.lpRealDiagOp (𝕜 := ℝ) d).domain) =
      c • ⟨lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1,
        LinearPMap.lp_single_mem_lpRealDiagOp_domain (𝕜 := ℝ) d i (1 : ℝ)⟩ := Subtype.ext rfl
  rw [heq, (LinearPMap.lpRealDiagOp (𝕜 := ℝ) d).map_smul, LinearPMap.lpRealDiagOp_apply_single,
    smul_smul]; simp only [RCLike.ofReal_real_eq_id, id_eq]

private lemma dampedInv_lpRealDiagOp_single' {d : ℕ → ℝ} (hbd : ∀ n, (1 : ℝ) ≤ d n)
    {c : ℝ} (hc : 0 < c) (i : ℕ) :
    LinearPMap.dampedInv (LinearPMap.lpRealDiagOp (𝕜 := ℝ) d) c
        (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1) =
      (1 + c * d i)⁻¹ • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1 := by
  let e := lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ); let r := (1 + c * d i)⁻¹
  have hm := (LinearPMap.lpRealDiagOp (𝕜 := ℝ) d).domain.smul_mem r
    (LinearPMap.lp_single_mem_lpRealDiagOp_domain (𝕜 := ℝ) d i (1 : ℝ))
  have hpos : 0 < 1 + c * d i := by have := hbd i; positivity
  have hadd : r • e + c • LinearPMap.lpRealDiagOp (𝕜 := ℝ) d ⟨r • e, hm⟩ = e := by
    rw [lpRealDiagOp_apply_smul_single' d r i hm, smul_smul, ← add_smul,
      show r + c * (r * d i) = 1 by dsimp [r]; field_simp [hpos.ne'], one_smul]
  have hleft := LinearPMap.dampedInv_apply_add (LinearPMap.isSelfAdjoint_lpRealDiagOp d hbd)
    (LinearPMap.hasLowerBound_lpRealDiagOp d hbd) (by norm_num) hc ⟨r • e, hm⟩
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hleft; rwa [hadd] at hleft

/-- Unbounded `ℓ²(ℕ, ℝ)` counterexample disproving the literal misprint `(5.16)` (,
`DRT-Preprint.tex:934`), which writes `δ_{k+1} ≤ c τ δ_k + λ_k` without summing `∑_{i=1}^k δ_i`,
under **all** standing assumptions including `(E1.2)` (`IsParallelSchemeInit`):
for `d₁ n = n + 1`, `d₂ n = 2(n + 1)`, `d = 3(n + 1)`, `η = ![1 / 2, 1 / 2]`, `T = 4`, `n = 4`
(`τ = 1`), `u t = t² • e₀`, `φ₀ = φ₁ = 0`, `M` globally `229982`-Lipschitz,
`f t = (2 + 3 t²) • e₀ + M (u t)`, and the exact parallel scheme sequence `v` with `v₀ = 0`,
`v₁ = 0`, `v₂ = 50000 • e₀`, `v₃ = 9 • e₀`, `v₄ = (24 / 5 - 39971 / 3) • e₀`:
we have `D(A) < D(A^{1/2}) < ⊤`, `IsParallelScheme Aj η M f φ₀ φ₁ 4 4 v`, and at `k = 3`
(`1 ≤ 3 < 4`): `‖z₃‖ = 0` so `c τ ‖z₃‖ + ν⁻¹/² ‖Δz₀ / τ‖ + ‖z₀‖ + Θ₃(τ) ≤ 10201 < 200023 / 15 =
‖z₄‖`. -/
theorem not_literal_deltak_ineq :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let d₁ : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)
    let d₂ : ℕ → ℝ := fun n ↦ 2 * ((n + 1 : ℕ) : ℝ)
    let d : ℕ → ℝ := fun n ↦ 3 * ((n + 1 : ℕ) : ℝ)
    let A : H →ₗ.[ℝ] H := LinearPMap.lpRealDiagOp d
    let Aj : Fin 2 → H →ₗ.[ℝ] H := ![LinearPMap.lpRealDiagOp d₁, LinearPMap.lpRealDiagOp d₂]
    let αj : Fin 2 → ℝ := ![1, 2]
    let η : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let e₀ : H := lp.single 2 0 (1 : ℝ)
    let M : H → H := fun x ↦
      ((149995 : ℝ) * max 0 (1 - |x 0 - 1|) +
        (79987 : ℝ) * max 0 (1 - |x 0 - 50000|)) • e₀
    let u : ℝ → H := fun t ↦ (t ^ 2) • e₀
    let f : ℝ → H := fun t ↦ (2 + 3 * t ^ 2) • e₀ + M (u t)
    let φ₀ : H := 0
    let φ₁ : H := 0
    let v : ℕ → H := fun
      | 0 => 0
      | 1 => 0
      | 2 => (50000 : ℝ) • e₀
      | 3 => (9 : ℝ) • e₀
      | 4 => (24 / 5 - 39971 / 3 : ℝ) • e₀
      | _ => 0
    ∃ hs : IsEllipticSplitting A 3 Aj αj,
      IsSchemeWeights η ∧ IsOpLipschitz M 229982 ∧
      A.domain < (LinearPMap.posDefSqrt A).domain ∧
      (LinearPMap.posDefSqrt A).domain < ⊤ ∧
      IsClassicalHyperbolicSolution A M f φ₀ φ₁ 4 u ∧
      IsParallelScheme Aj η M f φ₀ φ₁ 4 4 v ∧
      schemeExpConst hs.hm_pos αj 229982 * tau 4 4 * ‖gridError 4 4 u v 3‖ +
        ((Real.sqrt (schemeNu hs.hm_pos αj))⁻¹ *
          ‖(tau 4 4)⁻¹ • (gridError 4 4 u v 1 - gridError 4 4 u v 0)‖ +
          ‖gridError 4 4 u v 0‖ + schemeTheta hs η M f u 4 4 3) <
        ‖gridError 4 4 u v 4‖ := by
  intro H d₁ d₂ d A Aj αj η e₀ M u f φ₀ φ₁ v
  have hbd₁ : ∀ n, (1 : ℝ) ≤ d₁ n := fun n ↦ by dsimp [d₁]; exact_mod_cast Nat.succ_pos n
  have hbd₂ : ∀ n, (2 : ℝ) ≤ d₂ n := fun n ↦ by dsimp [d₂, d₁]; linarith [hbd₁ n]
  have hbd : ∀ n, (3 : ℝ) ≤ d n := fun n ↦ by dsimp [d, d₁]; linarith [hbd₁ n]
  have hAj0 : Aj 0 = LinearPMap.lpRealDiagOp d₁ := rfl
  have hAj1 : Aj 1 = LinearPMap.lpRealDiagOp d₂ := rfl
  have hη0 : η 0 = 1 / 2 := rfl
  have hη1 : η 1 = 1 / 2 := rfl
  have hsplit : A = ∑ j : Fin 2, Aj j := by
    rw [Fin.sum_univ_two, hAj0, hAj1]
    refine LinearPMap.ext ?_ fun x hx hy ↦ ?_
    · ext g; dsimp only [A]
      rw [LinearPMap.add_domain, Submodule.mem_inf,
        LinearPMap.mem_lpRealDiagOp_domain_iff_summable,
        LinearPMap.mem_lpRealDiagOp_domain_iff_summable,
        LinearPMap.mem_lpRealDiagOp_domain_iff_summable]
      refine ⟨fun hg ↦ ⟨hg.of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ by
          dsimp [d, d₁]; nlinarith [sq_nonneg ‖g i‖],
        hg.of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ by
          dsimp [d, d₂]; nlinarith [sq_nonneg ‖g i‖]⟩, fun ⟨h1, _⟩ ↦ ?_⟩
      simpa only [show (fun i ↦ d i ^ 2 * ‖g i‖ ^ 2) = fun i ↦ 9 * (d₁ i ^ 2 * ‖g i‖ ^ 2) by
        ext i; dsimp [d, d₁]; ring] using h1.mul_left 9
    · ext i; rw [LinearPMap.add_domain] at hy
      have hadd := LinearPMap.add_apply (LinearPMap.lpRealDiagOp (𝕜 := ℝ) d₁)
        (LinearPMap.lpRealDiagOp (𝕜 := ℝ) d₂) ⟨x, ⟨hy.1, hy.2⟩⟩
      change (LinearPMap.lpRealDiagOp (𝕜 := ℝ) d ⟨x, hx⟩ : H) i =
        ((LinearPMap.lpRealDiagOp (𝕜 := ℝ) d₁ + LinearPMap.lpRealDiagOp (𝕜 := ℝ) d₂)
          ⟨x, hy⟩ : H) i
      rw [show (⟨x, hy⟩ : (LinearPMap.lpRealDiagOp (𝕜 := ℝ) d₁ +
          LinearPMap.lpRealDiagOp (𝕜 := ℝ) d₂).domain) = ⟨x, ⟨hy.1, hy.2⟩⟩ from Subtype.ext rfl,
        hadd, lp.coeFn_add, Pi.add_apply, LinearPMap.lpRealDiagOp_apply_coord,
        LinearPMap.lpRealDiagOp_apply_coord, LinearPMap.lpRealDiagOp_apply_coord]
      dsimp [d, d₁, d₂]; ring
  have hs : IsEllipticSplitting A 3 Aj αj := by
    rw [isEllipticSplitting_iff]
    refine ⟨by norm_num, LinearPMap.isSelfAdjoint_lpRealDiagOp d hbd,
      LinearPMap.hasLowerBound_lpRealDiagOp d hbd, by norm_num, fun j ↦ ?_, hsplit⟩
    fin_cases j
    · exact ⟨LinearPMap.isSelfAdjoint_lpRealDiagOp d₁ hbd₁,
        LinearPMap.hasLowerBound_lpRealDiagOp d₁ hbd₁, by dsimp [αj]; norm_num⟩
    · exact ⟨LinearPMap.isSelfAdjoint_lpRealDiagOp d₂ hbd₂,
        LinearPMap.hasLowerBound_lpRealDiagOp d₂ hbd₂, by dsimp [αj]; norm_num⟩
  have hη : IsSchemeWeights η := by
    rw [isSchemeWeights_iff]
    exact ⟨fun j ↦ by fin_cases j <;> simp [η] <;> norm_num,
      by simp [η, Fin.sum_univ_two]; norm_num⟩
  have he0_norm : ‖e₀‖ = 1 := by
    simpa [e₀] using lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num) (0 : ℕ) (1 : ℝ)
  have hM : IsOpLipschitz M 229982 := by
    rw [isOpLipschitz_iff]
    refine ⟨by norm_num, fun x y ↦ ?_⟩
    have hbump : ∀ c a b : ℝ, |max 0 (1 - |a - c|) - max 0 (1 - |b - c|)| ≤ |a - b| :=
        fun c a b ↦ by
      rw [max_comm 0 (1 - |a - c|), max_comm 0 (1 - |b - c|)]
      have ha := abs_max_sub_max_le_abs (1 - |a - c|) (1 - |b - c|) 0
      rw [show (1 - |a - c|) - (1 - |b - c|) = -(|a - c| - |b - c|) by ring, abs_neg] at ha
      exact ha.trans (by simpa [sub_sub_sub_cancel_right] using
        abs_abs_sub_abs_le_abs_sub (a - c) (b - c))
    have hxy0 : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) (x - y) 0
    have hcoeff : |(149995 : ℝ) * max 0 (1 - |x 0 - 1|) +
        (79987 : ℝ) * max 0 (1 - |x 0 - 50000|) -
        ((149995 : ℝ) * max 0 (1 - |y 0 - 1|) +
          (79987 : ℝ) * max 0 (1 - |y 0 - 50000|))| ≤ 229982 * ‖x - y‖ :=
      calc
        _ = |(149995 : ℝ) * (max 0 (1 - |x 0 - 1|) - max 0 (1 - |y 0 - 1|)) +
              (79987 : ℝ) * (max 0 (1 - |x 0 - 50000|) - max 0 (1 - |y 0 - 50000|))| := by
            congr 1; ring
        _ ≤ |(149995 : ℝ) * (max 0 (1 - |x 0 - 1|) - max 0 (1 - |y 0 - 1|))| +
              |(79987 : ℝ) * (max 0 (1 - |x 0 - 50000|) - max 0 (1 - |y 0 - 50000|))| :=
            abs_add_le _ _
        _ = 149995 * |max 0 (1 - |x 0 - 1|) - max 0 (1 - |y 0 - 1|)| +
              79987 * |max 0 (1 - |x 0 - 50000|) - max 0 (1 - |y 0 - 50000|)| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 149995),
              abs_of_pos (by norm_num : (0 : ℝ) < 79987)]
        _ ≤ 149995 * |x 0 - y 0| + 79987 * |x 0 - y 0| :=
            add_le_add (mul_le_mul_of_nonneg_left (hbump 1 (x 0) (y 0)) (by norm_num))
              (mul_le_mul_of_nonneg_left (hbump 50000 (x 0) (y 0)) (by norm_num))
        _ = 229982 * |x 0 - y 0| := by ring
        _ ≤ 229982 * ‖x - y‖ := by gcongr
    simpa [M, ← sub_smul, norm_smul, Real.norm_eq_abs, he0_norm, mul_one] using hcoeff
  have hsep := LinearPMap.nat_lpRealDiagOp_strict_domain_separation (𝕜 := ℝ) d (α := 3)
    (by norm_num) hbd fun R ↦ by
      obtain ⟨m, hm⟩ := exists_nat_gt R
      have h1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      exact ⟨m, by dsimp [d]; linarith⟩
  have he0_mem := LinearPMap.lp_single_mem_lpRealDiagOp_domain (𝕜 := ℝ) d 0 (1 : ℝ)
  have hu_mem : ∀ t : ℝ, u t ∈ A.domain := fun t ↦ A.domain.smul_mem (t ^ 2) he0_mem
  have hu_A : ∀ t : ℝ, A ⟨u t, hu_mem t⟩ = (3 * t ^ 2) • e₀ := fun t ↦ by
    change LinearPMap.lpRealDiagOp d ⟨(t ^ 2) • e₀, hu_mem t⟩ = (3 * t ^ 2) • e₀
    rw [lpRealDiagOp_apply_smul_single' d (t ^ 2) 0 (hu_mem t)]
    dsimp [d, e₀]; congr 1; ring
  have hu_sol : IsClassicalHyperbolicSolution A M f φ₀ φ₁ 4 u := by
    rw [isClassicalHyperbolicSolution_iff]
    refine ⟨fun t ↦ (2 * t) • e₀, fun _ ↦ (2 : ℝ) • e₀, fun t ↦ (3 * t ^ 2) • e₀,
      ((continuous_const.mul continuous_id).smul continuous_const).continuousOn,
      continuousOn_const, ((continuous_const.mul (continuous_pow 2)).smul
        continuous_const).continuousOn,
      (hM.continuous.comp ((continuous_pow 2).smul continuous_const)).continuousOn,
      by simp [u, φ₀], by simp [φ₁], fun t _ ↦ ⟨hu_mem t, ?_, ?_, hu_A t, ?_⟩⟩
    · simpa [u] using ((hasDerivAt_pow 2 t).smul_const e₀).hasDerivWithinAt
    · have hd : HasDerivAt (fun s : ℝ ↦ (2 * s) • e₀) ((2 : ℝ) • e₀) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).smul_const e₀
      exact hd.hasDerivWithinAt
    · dsimp only [f]; rw [← add_smul]
  have htau : tau 4 4 = 1 := by rw [tau_def]; norm_num
  have hS0_e0 : schemeSj Aj η 1 0 e₀ = ((1 / 3 : ℝ) • e₀) := by
    rw [schemeSj_def, hAj0, hη0, dampedInv_lpRealDiagOp_single' hbd₁ (by norm_num) 0]
    dsimp [d₁, e₀]; norm_num
  have hS1_e0 : schemeSj Aj η 1 1 e₀ = ((1 / 5 : ℝ) • e₀) := by
    rw [schemeSj_def, hAj1, hη1,
      dampedInv_lpRealDiagOp_single' (fun n ↦ by linarith [hbd₂ n]) (by norm_num) 0]
    dsimp [d₂, e₀]; norm_num
  have hM0 : M 0 = 0 := by simp [M]
  have hMe0 : M e₀ = ((149995 : ℝ) • e₀) := by
    have he00 : e₀ 0 = 1 := by simp [e₀]
    dsimp [M]; rw [he00]; norm_num
  have hM4e0 : M ((4 : ℝ) • e₀) = 0 := by
    have h4 : ((4 : ℝ) • e₀) 0 = 4 := by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; simp [e₀]
    dsimp [M]; rw [h4]; norm_num
  have hM5e4 : M ((50000 : ℝ) • e₀) = ((79987 : ℝ) • e₀) := by
    have h5 : ((50000 : ℝ) • e₀) 0 = 50000 := by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; simp [e₀]
    dsimp [M]; rw [h5]; norm_num
  have hstep_e0 : ∀ c2 c1 rhs : ℝ,
      (1 / 2 : ℝ) • schemeSj Aj η 1 0 ((2 * c2 - c1 + 2 * rhs) • e₀) +
        (1 / 2 : ℝ) • schemeSj Aj η 1 1 ((2 * c2 - c1) • e₀) =
      ((2 * c2 - c1) * (4 / 15) + rhs / 3) • e₀ := fun c2 c1 rhs ↦ by
    rw [map_smul, map_smul, hS0_e0, hS1_e0, smul_smul, smul_smul, smul_smul, smul_smul,
      ← add_smul]
    congr 1; ring
  have hv_scheme : IsParallelScheme Aj η M f φ₀ φ₁ 4 4 v := by
    rw [isParallelScheme_iff, isParallelSchemeInit_iff, isParallelSchemeRec_iff]
    refine ⟨⟨rfl, by simp [v, φ₀, φ₁]⟩, fun k hk1 hkn ↦ ?_⟩
    rw [isParallelSchemeStep_iff, Fin.sum_univ_two]
    have h0_ite : ((0 : Fin 2).1 = 0) := rfl
    have h1_ite : ¬((1 : Fin 2).1 = 0) := by decide
    have hf1 : f (gridPt 4 4 1) = (150000 : ℝ) • e₀ := by
      have hg1 : gridPt 4 4 1 = 1 := by simp [gridPt_def, htau]
      dsimp [f, u]; rw [hg1, one_pow, one_smul, hMe0, ← add_smul]; norm_num
    have hf2 : f (gridPt 4 4 2) = (14 : ℝ) • e₀ := by
      have hg2 : gridPt 4 4 2 = 2 := by simp [gridPt_def, htau]
      dsimp [f, u]; rw [hg2, show (2 : ℝ) ^ 2 = 4 by norm_num, hM4e0, add_zero]; norm_num
    have hf3 : f (gridPt 4 4 3) - M ((9 : ℝ) • e₀) = (29 : ℝ) • e₀ := by
      have hg3 : gridPt 4 4 3 = 3 := by simp [gridPt_def, htau]
      dsimp [f, u]; rw [hg3, show (3 : ℝ) ^ 2 = 9 by norm_num, add_sub_cancel_right]; norm_num
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
    · simp only [schemeLocalSol_def, htau, one_pow, one_mul, v, hη0, hη1, hf1, hM0, sub_zero,
        ite_eq_left_iff.mpr fun h ↦ absurd h0_ite h,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1_ite, add_zero, smul_zero, sub_self, zero_add]
      rw [map_zero, smul_zero, add_zero, smul_smul,
        show (1 / 2 : ℝ)⁻¹ * (150000 : ℝ) = (300000 : ℝ) by norm_num, map_smul, hS0_e0,
        smul_smul, smul_smul]
      congr 1; norm_num
    · simp only [schemeLocalSol_def, htau, one_pow, one_mul, v, hη0, hη1, hf2, hM5e4,
        ite_eq_left_iff.mpr fun h ↦ absurd h0_ite h,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1_ite, add_zero, sub_zero]
      have harg0 : (2 : ℝ) • ((50000 : ℝ) • e₀) +
            (1 / 2 : ℝ)⁻¹ • ((14 : ℝ) • e₀ - (79987 : ℝ) • e₀) =
          (2 * 50000 - 0 + 2 * (-79973 : ℝ)) • e₀ := by
        rw [← sub_smul, smul_smul, smul_smul, ← add_smul]; congr 1; norm_num
      have harg1 : (2 : ℝ) • ((50000 : ℝ) • e₀) = (2 * 50000 - 0 : ℝ) • e₀ := by
        rw [smul_smul]; congr 1; norm_num
      rw [harg0, harg1, hstep_e0 50000 0 (-79973)]; congr 1; norm_num
    · simp only [schemeLocalSol_def, htau, one_pow, one_mul, v, hη0, hη1, hf3,
        ite_eq_left_iff.mpr fun h ↦ absurd h0_ite h,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1_ite, add_zero]
      have harg0 : (2 : ℝ) • ((9 : ℝ) • e₀) - (50000 : ℝ) • e₀ +
            (1 / 2 : ℝ)⁻¹ • ((29 : ℝ) • e₀) =
          (2 * 9 - 50000 + 2 * (29 : ℝ)) • e₀ := by
        rw [smul_smul, smul_smul, ← sub_smul, ← add_smul]; congr 1; norm_num
      have harg1 : (2 : ℝ) • ((9 : ℝ) • e₀) - (50000 : ℝ) • e₀ =
          (2 * 9 - 50000 : ℝ) • e₀ := by rw [smul_smul, ← sub_smul]
      rw [harg0, harg1, hstep_e0 9 50000 29]; congr 1; norm_num
  have hnu : schemeNu hs.hm_pos αj = 1 := by
    rw [schemeNu_def]
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.le_inf' _ _ fun j _ ↦ ?_)
    fin_cases j <;> simp [αj]
  have ha_le : ∀ j : Fin 2, schemeAjBound hs j ≤ 1 := fun j ↦ by
    rw [schemeAjBound_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    let w : A.domain := ⟨LinearPMap.posDefInv A x,
      LinearPMap.posDefInv_mem_domain hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos x⟩
    have hAw : A w = x :=
      LinearPMap.apply_posDefInv hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos x
    have happ := LinearPMap.compPosDefInv_apply hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos
      (hs.isSelfAdjoint_Aj j).isClosed (hs.domain_le j) x
    rw [← schemeAjOp_def hs j] at happ
    have heq : schemeAjOp hs j x = (((j.1 + 1 : ℕ) : ℝ) / 3) • x := by
      ext i
      rw [happ, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; conv_rhs => rw [← hAw]
      rcases j with ⟨_ | _ | k, hk⟩
      · have hL : (Aj ⟨0, hk⟩ ⟨LinearPMap.posDefInv A x, hs.domain_le ⟨0, hk⟩ w.2⟩ : H) i =
            (LinearPMap.lpRealDiagOp d₁ ⟨(w : H), hAj0 ▸ hs.domain_le 0 w.2⟩ : H) i := rfl
        have hR : (A w : H) i = (LinearPMap.lpRealDiagOp d w : H) i := rfl
        rw [hL, hR, LinearPMap.lpRealDiagOp_apply_coord, LinearPMap.lpRealDiagOp_apply_coord]
        dsimp [d₁, d]; norm_num; ring
      · have hL : (Aj ⟨1, hk⟩ ⟨LinearPMap.posDefInv A x, hs.domain_le ⟨1, hk⟩ w.2⟩ : H) i =
            (LinearPMap.lpRealDiagOp d₂ ⟨(w : H), hAj1 ▸ hs.domain_le 1 w.2⟩ : H) i := rfl
        have hR : (A w : H) i = (LinearPMap.lpRealDiagOp d w : H) i := rfl
        rw [hL, hR, LinearPMap.lpRealDiagOp_apply_coord, LinearPMap.lpRealDiagOp_apply_coord]
        dsimp [d₂, d]; norm_num; ring
      · omega
    rw [heq, norm_smul, Real.norm_eq_abs, one_mul]
    fin_cases j <;> norm_num <;> linarith [norm_nonneg x]
  have hsqrt_eta : ∀ j : Fin 2, (Real.sqrt (η j))⁻¹ ≤ 2 := fun j ↦ by
    have h12 : η j = 1 / 2 := by fin_cases j <;> rfl
    rw [h12, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, inv_inv]
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hc0_le : schemeC0 hs η ≤ 4 := by
    rw [schemeC0_def, Fin.sum_univ_two]
    linarith [mul_le_mul (hsqrt_eta 0) (ha_le 0) (schemeAjBound_nonneg hs 0) (by norm_num),
      mul_le_mul (hsqrt_eta 1) (ha_le 1) (schemeAjBound_nonneg hs 1) (by norm_num)]
  have hc1_le : schemeC1 hs η ≤ 48 := by
    rw [schemeC1_def, Fin.sum_univ_two]
    have hterm : ∀ j : Fin 2,
        (Real.sqrt (η j))⁻¹ ^ 3 * ((η j)⁻¹ * schemeAjBound hs j + 1) ≤ 24 := fun j ↦ by
      have hpow : (Real.sqrt (η j))⁻¹ ^ 3 ≤ 8 :=
        (pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hsqrt_eta j) 3).trans_eq
          (by norm_num)
      have hinv : (η j)⁻¹ = 2 := by fin_cases j <;> simp [η]
      rw [hinv]
      nlinarith [ha_le j, schemeAjBound_nonneg hs j,
        pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (η j))) 3]
    linarith [hterm 0, hterm 1]
  have hc2_le : schemeC2 hs η ≤ 6 := by rw [schemeC2_def]; norm_num; linarith [hc0_le]
  have hc3_le : schemeC3 hs η ≤ 8 := by
    rw [schemeC3_def]; have h0 := hsqrt_eta 0; norm_num; linarith [h0, hc0_le]
  have hA_norm : ∀ t : ℝ, ‖solApplyA A u t‖ = 3 * t ^ 2 := fun t ↦ by
    rw [solApplyA_def, opApplyOrZero_of_mem (hu_mem t), hu_A t, norm_smul, he0_norm, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hFt_eq : ∀ t : ℝ, schemeFTilde M f u t = (2 + 3 * t ^ 2) • e₀ := fun t ↦ by
    rw [schemeFTilde_def]; dsimp [f]; abel
  have hFt_norm : ∀ t : ℝ, ‖schemeFTilde M f u t‖ = 2 + 3 * t ^ 2 := fun t ↦ by
    rw [hFt_eq t, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hinvSqrt_le : ‖LinearPMap.posDefInvSqrt A‖ ≤ 1 :=
    (LinearPMap.norm_posDefInvSqrt_le hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos).trans
      ((inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 3))))
  have hJ_bd : ∀ i ∈ Finset.Icc 1 3, ∀ t ∈ Set.Icc ((i - 1 : ℕ) : ℝ) ((i + 1 : ℕ) : ℝ),
      schemeJ 4 4 (solApplySqrtA A u) i t ≤ 24 ∧
      schemeJ 4 4 (fun s ↦ LinearPMap.posDefInvSqrt A (schemeFTilde M f u s)) i t ≤ 24 := by
    intro i hi t ht
    have hi1 := (Finset.mem_Icc.mp hi).1; have hi3 := (Finset.mem_Icc.mp hi).2
    have hgi : gridPt 4 4 i = (i : ℝ) := by simp [gridPt_def, htau]
    have ht0 : 0 ≤ t := (Nat.cast_nonneg _).trans ht.1
    have ht4 : t ≤ 4 := ht.2.trans (by exact_mod_cast (by omega : i + 1 ≤ 4))
    have hdiff : |(i : ℝ) ^ 2 - t ^ 2| ≤ 8 := by
      rw [show (i : ℝ) ^ 2 - t ^ 2 = ((i : ℝ) + t) * ((i : ℝ) - t) by ring, abs_mul]
      have hi_le : (i : ℝ) ≤ 4 := by exact_mod_cast (by omega : i ≤ 4)
      have h1 : |(i : ℝ) + t| ≤ 8 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |(i : ℝ) - t| ≤ 1 := by
        have hp : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by exact_mod_cast rfl
        have hs' : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by exact_mod_cast rfl
        rw [hp] at ht; rw [hs'] at ht
        exact abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      calc |(i : ℝ) + t| * |(i : ℝ) - t| ≤ 8 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
        _ = 8 := mul_one 8
    have hnorm_sub : ‖(3 * (i : ℝ) ^ 2 - 3 * t ^ 2) • e₀‖ ≤ 24 := by
      rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs,
        show 3 * (i : ℝ) ^ 2 - 3 * t ^ 2 = 3 * ((i : ℝ) ^ 2 - t ^ 2) by ring, abs_mul,
        abs_of_pos (by norm_num)]
      linarith
    refine ⟨?_, ?_⟩
    · rw [schemeJ_def, hgi, solApplySqrtA_def, solApplySqrtA_def,
        sqrtApplyOrZero_eq_posDefInvSqrt_apply hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos
          (hu_mem _),
        sqrtApplyOrZero_eq_posDefInvSqrt_apply hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos
          (hu_mem _),
        ← map_sub, opApplyOrZero_of_mem (hu_mem _), opApplyOrZero_of_mem (hu_mem _),
        hu_A _, hu_A _, ← sub_smul]
      exact (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        hinvSqrt_le).trans hnorm_sub)
    · rw [schemeJ_def, hgi, ← map_sub, hFt_eq _, hFt_eq _,
        show (2 + 3 * (i : ℝ) ^ 2) • e₀ - (2 + 3 * t ^ 2) • e₀ =
          (3 * (i : ℝ) ^ 2 - 3 * t ^ 2) • e₀ by rw [← sub_smul]; congr 1; ring]
      exact (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        hinvSqrt_le).trans hnorm_sub)
  have htheta : schemeTheta hs η M f u 4 4 3 ≤ 10200 := by
    have hc1_nn := schemeC1_nonneg hs hη
    have hc2_nn := schemeC2_nonneg hs η
    have hc3_nn := schemeC3_nonneg hs η
    have hS1 : ∑ i ∈ Finset.Icc 1 3, (schemeC1 hs η * ‖solApplyA A u (gridPt 4 4 i)‖ +
        schemeC3 hs η * ‖schemeFTilde M f u (gridPt 4 4 i)‖) ≤ 4584 := by
      refine (Finset.sum_le_sum fun i hi ↦ show _ ≤ (1528 : ℝ) from by
        have hi3 : i ≤ 3 := (Finset.mem_Icc.mp hi).2
        have hgi : gridPt 4 4 i = (i : ℝ) := by simp [gridPt_def, htau]
        rw [hgi, hA_norm _, hFt_norm _]
        have hi_sq : (i : ℝ) ^ 2 ≤ 9 := by
          have : (i : ℝ) ≤ 3 := by exact_mod_cast hi3
          nlinarith [Nat.cast_nonneg (α := ℝ) i]
        exact (add_le_add
          (mul_le_mul hc1_le (by linarith : 3 * (i : ℝ) ^ 2 ≤ 27) (by positivity) (by norm_num))
          (mul_le_mul hc3_le (by linarith : 2 + 3 * (i : ℝ) ^ 2 ≤ 29) (by positivity)
            (by norm_num))).trans_eq (by norm_num)).trans (by norm_num)
    have hS2 : ∑ i ∈ Finset.Icc 1 3,
        (schemeC1 hs η * schemeJ 4 4 (solApplySqrtA A u) i (gridPt 4 4 (i - 1)) +
          schemeC2 hs η * schemeJ 4 4 (solApplySqrtA A u) i (gridPt 4 4 (i + 1))) ≤ 3888 := by
      refine (Finset.sum_le_sum fun i hi ↦ show _ ≤ (1296 : ℝ) from by
        have hgp : gridPt 4 4 (i - 1) = ((i - 1 : ℕ) : ℝ) := by simp [gridPt_def, htau]
        have hgn : gridPt 4 4 (i + 1) = ((i + 1 : ℕ) : ℝ) := by simp [gridPt_def, htau]
        have hle_i : ((i - 1 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.sub_le i 1).trans (Nat.le_succ i)
        have hJp := (hJ_bd i hi _ ⟨le_rfl, hle_i⟩).1
        have hJn := (hJ_bd i hi _ ⟨hle_i, le_rfl⟩).1
        rw [hgp, hgn]
        exact (add_le_add (mul_le_mul hc1_le hJp (by rw [schemeJ_def]; exact norm_nonneg _)
            (by norm_num))
          (mul_le_mul hc2_le hJn (by rw [schemeJ_def]; exact norm_nonneg _)
            (by norm_num))).trans_eq (by norm_num)).trans (by norm_num)
    have hS3 : schemeC2 hs η * ∑ i ∈ Finset.Icc 1 3,
        ∫ t in gridPt 4 4 (i - 1)..gridPt 4 4 (i + 1),
          (schemeJ 4 4 (solApplySqrtA A u) i t +
            schemeJ 4 4 (fun s ↦ LinearPMap.posDefInvSqrt A (schemeFTilde M f u s)) i t) ≤
        1728 := by
      have hsum : ∑ i ∈ Finset.Icc 1 3,
          ∫ t in gridPt 4 4 (i - 1)..gridPt 4 4 (i + 1),
            (schemeJ 4 4 (solApplySqrtA A u) i t +
              schemeJ 4 4 (fun s ↦ LinearPMap.posDefInvSqrt A (schemeFTilde M f u s)) i t) ≤
          288 := by
        refine (Finset.sum_le_sum fun i hi ↦ show _ ≤ (96 : ℝ) from by
          have hi1 := (Finset.mem_Icc.mp hi).1; have hi3 := (Finset.mem_Icc.mp hi).2
          have hgp : gridPt 4 4 (i - 1) = ((i - 1 : ℕ) : ℝ) := by simp [gridPt_def, htau]
          have hgn : gridPt 4 4 (i + 1) = ((i + 1 : ℕ) : ℝ) := by simp [gridPt_def, htau]
          have hle : gridPt 4 4 (i - 1) ≤ gridPt 4 4 (i + 1) :=
            gridPt_mono 4 4 (T_pos := by norm_num) (by omega)
          have hI : Set.Icc (gridPt 4 4 (i - 1)) (gridPt 4 4 (i + 1)) ⊆ Set.Icc 0 4 := fun t ht ↦
            ⟨(gridPt_mem_Icc (by norm_num) (by norm_num) (by omega : i - 1 ≤ 4)).1.trans ht.1,
              ht.2.trans (gridPt_mem_Icc (by norm_num) (by norm_num)
                (by omega : i + 1 ≤ 4)).2⟩
          have hftilde_cont : ContinuousOn (schemeFTilde M f u) (Set.Icc 0 4) :=
            (((continuous_const (y := (2 : ℝ))).add
              ((continuous_const (y := (3 : ℝ))).mul (continuous_pow 2))).smul
              (continuous_const (y := e₀))).continuousOn.congr fun t _ ↦ hFt_eq t
          have hcont : ContinuousOn (fun t ↦ schemeJ 4 4 (solApplySqrtA A u) i t +
              schemeJ 4 4 (fun s ↦ LinearPMap.posDefInvSqrt A (schemeFTilde M f u s)) i t)
              (Set.Icc (gridPt 4 4 (i - 1)) (gridPt 4 4 (i + 1))) :=
            ((continuousOn_const.sub ((hu_sol.continuousOn_solApplySqrtA hs.isSelfAdjoint_A
              hs.hasLowerBound_A hs.alpha_pos).mono hI)).norm.congr fun t _ ↦ by
                rw [schemeJ_def]; rfl).add
            ((continuousOn_const.sub ((LinearPMap.posDefInvSqrt A).continuous.comp_continuousOn
              (hftilde_cont.mono hI))).norm.congr fun t _ ↦ by rw [schemeJ_def]; rfl)
          rw [← show ∫ _ in gridPt 4 4 (i - 1)..gridPt 4 4 (i + 1), (48 : ℝ) = 96 by
            rw [intervalIntegral.integral_const,
              show gridPt 4 4 (i + 1) - gridPt 4 4 (i - 1) = 2 * tau 4 4 by
                linarith [gridPt_succ_sub 4 4 i, gridPt_sub_pred 4 4 hi1], htau, smul_eq_mul]
            norm_num]
          refine intervalIntegral.integral_mono_on hle (hcont.intervalIntegrable_of_Icc hle)
            continuousOn_const.intervalIntegrable fun t ht ↦ ?_
          rw [hgp, hgn] at ht
          have hj := hJ_bd i hi t ht
          linarith [hj.1, hj.2]).trans (by norm_num)
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 3,
          ∫ t in gridPt 4 4 (i - 1)..gridPt 4 4 (i + 1),
            (schemeJ 4 4 (solApplySqrtA A u) i t +
              schemeJ 4 4 (fun s ↦ LinearPMap.posDefInvSqrt A (schemeFTilde M f u s)) i t) :=
        Finset.sum_nonneg fun i _ ↦ intervalIntegral.integral_nonneg
          (gridPt_mono 4 4 (T_pos := by norm_num) (by omega)) fun t _ ↦ by
            rw [schemeJ_def, schemeJ_def]; positivity
      exact (mul_le_mul hc2_le hsum hsum_nn (by norm_num)).trans_eq (by norm_num)
    rw [schemeTheta_def, htau]; dsimp only; rw [one_pow, one_mul, one_mul]
    linarith [hS1, hS2, hS3]
  have hz0 : gridError 4 4 u v 0 = 0 := by simp [u, v]
  have hz1 : gridError 4 4 u v 1 = -e₀ := by
    have hg1 : gridPt 4 4 1 = 1 := by simp [gridPt_def, htau]
    simp [gridError_def, hg1, u, v]
  have hz3 : gridError 4 4 u v 3 = 0 := by
    have hg3 : gridPt 4 4 3 = 3 := by simp [gridPt_def, htau]
    simp only [gridError_def, hg3, u, v]; norm_num
  have hz4 : gridError 4 4 u v 4 = -(200023 / 15 : ℝ) • e₀ := by
    have hg4 : gridPt 4 4 4 = 4 := by simp [gridPt_def, htau]
    simp only [gridError_def, hg4, u, v]
    rw [← sub_smul]; norm_num
  refine ⟨hs, hη, hM, hsep.1, hsep.2, hu_sol, hv_scheme, ?_⟩
  rw [hz0, hz1, hz3, hz4, htau, hnu, inv_one, one_smul, sub_zero, norm_zero,
    mul_zero, add_zero, zero_add, Real.sqrt_one, inv_one, one_mul, norm_neg, he0_norm, norm_smul,
    Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num), he0_norm, mul_one]
  linarith [htheta]

end Counterexample516

/-! ### 4. Theorem 3.1 (`(3.10)` ) and Result 2.2 -/

section Theorem31AndResult22

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ} {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}

private lemma schemeTheta_nonneg (hs : IsEllipticSplitting A α Aj αj) {η : Fin m → ℝ}
    (hη : IsSchemeWeights η) (M : H → H) (f u : ℝ → H) {T : ℝ} (hT : 0 < T)
    (n : ℕ) (hn : 0 < n) (k : ℕ) : 0 ≤ schemeTheta hs η M f u T n k := by
  rw [schemeTheta_def]
  refine add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦
    add_nonneg (mul_nonneg (schemeC1_nonneg hs hη) (norm_nonneg _))
      (mul_nonneg (schemeC3_nonneg hs η) (norm_nonneg _)))) ?_) ?_
  · refine mul_nonneg (tau_pos hT hn).le (Finset.sum_nonneg fun _ _ ↦ ?_)
    rw [schemeJ_def, schemeJ_def]
    exact add_nonneg (mul_nonneg (schemeC1_nonneg hs hη) (norm_nonneg _))
      (mul_nonneg (schemeC2_nonneg hs η) (norm_nonneg _))
  · refine mul_nonneg (schemeC2_nonneg hs η) (Finset.sum_nonneg fun i _ ↦
      intervalIntegral.integral_nonneg (gridPt_mono T n (T_pos := hT.le) (by omega)) fun t _ ↦ ?_)
    rw [schemeJ_def, schemeJ_def]
    exact add_nonneg (norm_nonneg _) (norm_nonneg _)

private lemma schemeTheta_mono (hs : IsEllipticSplitting A α Aj αj) {η : Fin m → ℝ}
    (hη : IsSchemeWeights η) (M : H → H) (f u : ℝ → H) {T : ℝ} (hT : 0 < T)
    {n j k : ℕ} (hn : 0 < n) (hjk : j ≤ k) :
    schemeTheta hs η M f u T n j ≤ schemeTheta hs η M f u T n k := by
  have hτ := tau_pos hT hn
  have hIcc : Finset.Icc 1 j ⊆ Finset.Icc 1 k := Finset.Icc_subset_Icc_right hjk
  rw [schemeTheta_def, schemeTheta_def]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hIcc fun l _ _ ↦
      add_nonneg (mul_nonneg (schemeC1_nonneg hs hη) (norm_nonneg _))
        (mul_nonneg (schemeC3_nonneg hs η) (norm_nonneg _))) (sq_nonneg _)
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hIcc fun l _ _ ↦ ?_)
      hτ.le
    rw [schemeJ_def, schemeJ_def]
    exact add_nonneg (mul_nonneg (schemeC1_nonneg hs hη) (norm_nonneg _))
      (mul_nonneg (schemeC2_nonneg hs η) (norm_nonneg _))
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hIcc fun l _ _ ↦
      intervalIntegral.integral_nonneg (gridPt_mono T n (T_pos := hT.le) (by omega))
        fun t _ ↦ ?_) (schemeC2_nonneg hs η)
    rw [schemeJ_def, schemeJ_def]
    exact add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- **Theorem 3.1** (`(3.10)` ): error estimate for the parallel decomposition scheme
`‖z_{k+1}‖ ≤ exp(c t_{k-1}) (γ₀ ‖Δz₀ / τ‖ + γ₁ ‖z₀‖ + Θ_k(τ))` for all `1 ≤ k < n`. -/
theorem theorem_three_one (hs : IsEllipticSplitting A α Aj αj) {η : Fin m → ℝ}
    (hη : IsSchemeWeights η) {M : H → H} {a : ℝ} (hM : IsOpLipschitz M a)
    {f : ℝ → H} {φ₀ φ₁ : H} {T : ℝ} (hT : 0 < T) {u : ℝ → H}
    (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u) {n : ℕ} {v : ℕ → H}
    (hv : IsParallelSchemeRec Aj η M f T n v) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ‖gridError T n u v (k + 1)‖ ≤
      Real.exp (schemeExpConst hs.hm_pos αj a * gridPt T n (k - 1)) *
        (schemeGamma0 hs.hm_pos αj a T n *
            ‖(tau T n)⁻¹ • (gridError T n u v 1 - gridError T n u v 0)‖ +
          schemeGamma1 hs.hm_pos αj a T n * ‖gridError T n u v 0‖ +
          schemeTheta hs η M f u T n k) := by
  have hn : 0 < n := lt_of_lt_of_le hk1 hkn.le
  have hτ : 0 < tau T n := tau_pos hT hn
  have hc_nn : 0 ≤ schemeExpConst hs.hm_pos αj a := by
    rw [schemeExpConst_def]; exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hM.a_pos.le
  let δ : ℕ → ℝ := fun j ↦ ‖gridError T n u v j‖
  let lam : ℕ → ℝ := fun j ↦
    (Real.sqrt (schemeNu hs.hm_pos αj))⁻¹ *
      ‖(tau T n)⁻¹ • (gridError T n u v 1 - gridError T n u v 0)‖ +
    ‖gridError T n u v 0‖ + schemeTheta hs η M f u T n j
  have hgron := discrete_sum_gronwall δ lam hc_nn hτ.le (fun _ ↦ norm_nonneg _)
    (fun j hjk ↦ by dsimp only [lam]; linarith [schemeTheta_mono hs hη M f u hT hn hjk])
    (fun j hj ↦ repaired_deltak_ineq hs hη hM hT hu hv
      (Finset.mem_Icc.mp hj).1 (lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 hkn)) hk1
  have hδ1 : δ 1 ≤ tau T n * ‖(tau T n)⁻¹ • (gridError T n u v 1 - gridError T n u v 0)‖ +
      ‖gridError T n u v 0‖ := by
    have hsplit : gridError T n u v 1 =
        tau T n • ((tau T n)⁻¹ • (gridError T n u v 1 - gridError T n u v 0)) +
          gridError T n u v 0 := by rw [smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]; abel
    dsimp only [δ]; conv_lhs => rw [hsplit]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
  have hcoef : schemeExpConst hs.hm_pos αj a * tau T n * δ 1 + lam k ≤
      schemeGamma0 hs.hm_pos αj a T n *
          ‖(tau T n)⁻¹ • (gridError T n u v 1 - gridError T n u v 0)‖ +
        schemeGamma1 hs.hm_pos αj a T n * ‖gridError T n u v 0‖ +
        schemeTheta hs η M f u T n k := by
    dsimp only [lam]
    have hmul := mul_le_mul_of_nonneg_left hδ1 (mul_nonneg hc_nn hτ.le)
    rw [schemeGamma0_def, schemeGamma1_def]; linarith
  rw [gridPt_def, ← mul_assoc]
  exact hgron.trans (mul_le_mul_of_nonneg_left hcoef (Real.exp_pos _).le)

private lemma norm_sub_le_mul_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g g' : ℝ → E} {T K : ℝ}
    (hg : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt g (g' t) (Set.Icc 0 T) t)
    (hK : ∀ t ∈ Set.Icc 0 T, ‖g' t‖ ≤ K) {s t : ℝ} (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) :
    ‖g s - g t‖ ≤ K * |s - t| := by
  have hseg : ∀ a b : ℝ, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T → a ≤ b → ‖g b - g a‖ ≤ K * (b - a) :=
    fun a b ha hb hab ↦
      norm_image_sub_le_of_norm_deriv_le_segment'
        (fun x hx ↦ (hg x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩).mono
          fun _ hy ↦ ⟨ha.1.trans hy.1, hy.2.trans hb.2⟩)
        (fun x hx ↦ hK x ⟨ha.1.trans hx.1, hx.2.le.trans hb.2⟩) b (Set.right_mem_Icc.mpr hab)
  rcases le_total s t with hst | hts
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]; exact hseg s t hs ht hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]; exact hseg t s ht hs hts

/-- **Result 2.2** (`DRT-Preprint.tex:376–381`): if `f` and `A^{1/2} u` are `λ`-Hölder on
`[0, T]` (`0 < λ ≤ 1`), then `‖u(t_k) - v_k‖ ≤ C τ^λ` uniformly in `n ≥ 1` and `0 ≤ k ≤ n`. -/
theorem result_two_two (hs : IsEllipticSplitting A α Aj αj) {η : Fin m → ℝ}
    (hη : IsSchemeWeights η) {M : H → H} {a : ℝ} (hM : IsOpLipschitz M a)
    {f : ℝ → H} {φ₀ φ₁ : H} {T : ℝ} (hT : 0 < T) {u : ℝ → H}
    (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1)
    (hf_hold : ∃ Lf : ℝ, 0 ≤ Lf ∧
      ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ‖f s - f t‖ ≤ Lf * |s - t| ^ lam)
    (hAu_hold : ∃ Lu : ℝ, 0 ≤ Lu ∧ ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      ‖solApplySqrtA A u s - solApplySqrtA A u t‖ ≤ Lu * |s - t| ^ lam) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {v : ℕ → H}, IsParallelScheme Aj η M f φ₀ φ₁ T n v →
      ∀ k : ℕ, k ≤ n → ‖u (gridPt T n k) - v k‖ ≤ C * (tau T n) ^ lam := by
  obtain ⟨Lf, hLf, hf_h⟩ := hf_hold; obtain ⟨Lu, hLu, hAu_h⟩ := hAu_hold
  have hc_Icc : IsCompact (Set.Icc (0 : ℝ) T) := isCompact_Icc
  obtain ⟨K1, hK1_bd⟩ := hc_Icc.exists_bound_of_continuousOn (hu.continuousOn_solDeriv hT)
  obtain ⟨K2, hK2_bd⟩ := hc_Icc.exists_bound_of_continuousOn (hu.continuousOn_solSecondDeriv hT)
  obtain ⟨KA, hKA_bd⟩ := hc_Icc.exists_bound_of_continuousOn hu.continuousOn_solApplyA
  have hftilde_cont : ContinuousOn (schemeFTilde M f u) (Set.Icc 0 T) :=
    (((((hu.continuousOn_solSecondDeriv hT).add hu.continuousOn_solApplyA).add
      hu.continuousOn_comp_M).congr fun t ht ↦ (hu.pde_eq hT ht).symm).sub
      hu.continuousOn_comp_M).congr fun t _ ↦ by rw [schemeFTilde_def]; rfl
  obtain ⟨Kf, hKf_bd⟩ := hc_Icc.exists_bound_of_continuousOn hftilde_cont
  let K1' := max K1 0; let K2' := max K2 0; let KA' := max KA 0; let Kf' := max Kf 0
  have hK1' : ∀ t ∈ Set.Icc 0 T, ‖solDeriv T u t‖ ≤ K1' := fun t ht ↦
    (hK1_bd t ht).trans (le_max_left _ _)
  have hK2' : ∀ t ∈ Set.Icc 0 T, ‖solSecondDeriv T u t‖ ≤ K2' := fun t ht ↦
    (hK2_bd t ht).trans (le_max_left _ _)
  have hKA' : ∀ t ∈ Set.Icc 0 T, ‖solApplyA A u t‖ ≤ KA' := fun t ht ↦
    (hKA_bd t ht).trans (le_max_left _ _)
  have hKf' : ∀ t ∈ Set.Icc 0 T, ‖schemeFTilde M f u t‖ ≤ Kf' := fun t ht ↦
    (hKf_bd t ht).trans (le_max_left _ _)
  let c := schemeExpConst hs.hm_pos αj a; let c1 := schemeC1 hs η
  let c2 := schemeC2 hs η; let c3 := schemeC3 hs η
  have hc_nn : 0 ≤ c := by
    dsimp only [c]; rw [schemeExpConst_def]
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hM.a_pos.le
  have hc1_nn := schemeC1_nonneg hs hη; have hc2_nn := schemeC2_nonneg hs η
  have hc3_nn := schemeC3_nonneg hs η
  let Tpow := max 1 T ^ (1 - lam)
  let Lft := Lf + a * K1' * Tpow
  have hLft_nn : 0 ≤ Lft := add_nonneg hLf (mul_nonneg (mul_nonneg hM.a_pos.le (le_max_right _ _))
    (by positivity))
  let B0 := ((Real.sqrt (schemeNu hs.hm_pos αj))⁻¹ + c * T ^ 2) * K2' * Tpow
  let Bth := T * (c1 * KA' + c3 * Kf') * Tpow +
    (c1 + c2) * T * Lu + 2 * c2 * T * (Lu + (Real.sqrt α)⁻¹ * Lft)
  let C := max 1 (max (K2' * max 1 T ^ (2 - lam)) (Real.exp (c * T) * (B0 + Bth)))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun {n} hn {v} hv k hk ↦ ?_⟩
  have hτ : 0 < tau T n := tau_pos hT hn
  have hτ_le_T : tau T n ≤ T := by rw [tau_def]; exact div_le_self hT.le (by exact_mod_cast hn)
  have hτ_le_max : tau T n ≤ max 1 T := hτ_le_T.trans (le_max_right _ _)
  have hτ_rpow : tau T n ^ (1 - lam) ≤ Tpow :=
    Real.rpow_le_rpow hτ.le hτ_le_max (sub_nonneg.mpr hlam1)
  have hτ_one : tau T n = tau T n ^ (1 - lam) * tau T n ^ lam := by
    rw [← Real.rpow_add hτ, sub_add_cancel, Real.rpow_one]
  rw [isParallelScheme_iff, isParallelSchemeInit_iff] at hv
  obtain ⟨⟨hv0, hv1⟩, hv_rec⟩ := hv
  have h_z1_dz0 : ‖(tau T n)⁻¹ • (gridError T n u v 1 - gridError T n u v 0)‖ ≤
      K2' * tau T n := by
    have hsub_icc : Set.Icc (0 : ℝ) (tau T n) ⊆ Set.Icc 0 T :=
      fun _ hx ↦ ⟨hx.1, hx.2.trans hτ_le_T⟩
    have hu'_cont := (hu.continuousOn_solDeriv hT).mono hsub_icc
    have hftc : u (tau T n) - u 0 = ∫ t in (0 : ℝ)..tau T n, solDeriv T u t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.le
        ((hu.continuousOn_u hT).mono hsub_icc)
        (fun t ht ↦ (hu.hasDerivWithinAt_solDeriv hT ⟨ht.1.le, ht.2.le.trans hτ_le_T⟩).hasDerivAt
          (Icc_mem_nhds ht.1 (ht.2.trans_le hτ_le_T)))
        (hu'_cont.intervalIntegrable_of_Icc hτ.le)).symm
    have hdz0 : gridError T n u v 1 - gridError T n u v 0 =
        ∫ t in (0 : ℝ)..tau T n, (solDeriv T u 0 - solDeriv T u t) := by
      simp only [gridError_def, gridPt_def, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul,
        hv0, hv1, hu.apply_zero, sub_self, sub_zero]
      rw [show φ₀ + tau T n • φ₁ - u (tau T n) = tau T n • φ₁ - (u (tau T n) - u 0) by
          rw [hu.apply_zero]; abel, hftc,
        ← show ∫ _ in (0 : ℝ)..tau T n, solDeriv T u 0 = tau T n • φ₁ by
          rw [intervalIntegral.integral_const, sub_zero, hu.solDeriv_zero hT],
        intervalIntegral.integral_sub continuousOn_const.intervalIntegrable
          (hu'_cont.intervalIntegrable_of_Icc hτ.le)]
    have hnorm_int : ‖∫ t in (0 : ℝ)..tau T n, (solDeriv T u 0 - solDeriv T u t)‖ ≤
        K2' * tau T n ^ 2 := by
      refine (intervalIntegral.norm_integral_le_integral_norm hτ.le).trans ?_
      have hlin : ∫ t in (0 : ℝ)..tau T n, (K2' * t) = K2' * (tau T n ^ 2 / 2) := by
        rw [intervalIntegral.integral_const_mul, integral_id]; ring
      have hint_K : IntervalIntegrable (fun t ↦ K2' * t) MeasureTheory.volume 0 (tau T n) :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      have hmono := intervalIntegral.integral_mono_on hτ.le
        (((continuousOn_const.sub hu'_cont).norm).intervalIntegrable_of_Icc hτ.le)
        hint_K fun t ht ↦ by
        have := norm_sub_le_mul_of_hasDerivWithinAt
          (fun x hx ↦ hu.hasDerivWithinAt_solSecondDeriv hT hx) hK2'
          (Set.left_mem_Icc.mpr hT.le) ⟨ht.1, ht.2.trans hτ_le_T⟩
        rwa [zero_sub, abs_neg, abs_of_nonneg ht.1] at this
      exact hmono.trans (hlin.le.trans (by nlinarith [le_max_right K2 0, sq_nonneg (tau T n)]))
    rw [hdz0, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ)]
    calc _ ≤ (tau T n)⁻¹ * (K2' * tau T n ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr hτ.le)
      _ = _ := by field_simp [hτ.ne']
  rw [norm_sub_rev, ← gridError_def]
  have hz0 : gridError T n u v 0 = 0 := by simp [gridError_def, hv0, hu.apply_zero]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [hz0, norm_zero]; exact mul_nonneg hC_pos.le (Real.rpow_nonneg hτ.le _)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_pos) with h1 | hk_ge2
  · rw [← h1]
    have hz1 : gridError T n u v 1 =
        tau T n • ((tau T n)⁻¹ • (gridError T n u v 1 - gridError T n u v 0)) := by
      rw [hz0, sub_zero, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul]
    have hnorm1 : ‖gridError T n u v 1‖ ≤ K2' * tau T n ^ 2 := by
      conv_lhs => rw [hz1]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
      exact (mul_le_mul_of_nonneg_left h_z1_dz0 hτ.le).trans_eq (by ring)
    have hpow_2 : tau T n ^ 2 = tau T n ^ (2 - lam) * tau T n ^ lam := by
      rw [← Real.rpow_add hτ, show (2 - lam) + lam = (2 : ℝ) by ring]; norm_num
    have hpow_le : tau T n ^ (2 - lam) ≤ max 1 T ^ (2 - lam) :=
      Real.rpow_le_rpow hτ.le hτ_le_max (by linarith)
    calc ‖gridError T n u v 1‖ ≤ K2' * (tau T n ^ (2 - lam) * tau T n ^ lam) := by rwa [← hpow_2]
      _ ≤ (K2' * max 1 T ^ (2 - lam)) * tau T n ^ lam := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (le_max_right K2 0)) (Real.rpow_nonneg hτ.le _)
      _ ≤ C * tau T n ^ lam := mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hτ.le _)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
    have hmn : m + 1 < n := by omega
    have hthm := theorem_three_one hs hη hM hT hu hv_rec (by omega : 1 ≤ m + 1) hmn
    have hexp_le : Real.exp (c * gridPt T n ((m + 1) - 1)) ≤ Real.exp (c * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (gridPt_mem_Icc hT hn (by omega : (m + 1) - 1 ≤ n)).2 hc_nn)
    have hgamma0_le : schemeGamma0 hs.hm_pos αj a T n ≤
        (Real.sqrt (schemeNu hs.hm_pos αj))⁻¹ + c * T ^ 2 := by rw [schemeGamma0_def]; gcongr
    have hinit_le : schemeGamma0 hs.hm_pos αj a T n *
          ‖(tau T n)⁻¹ • (gridError T n u v 1 - gridError T n u v 0)‖ +
        schemeGamma1 hs.hm_pos αj a T n * ‖gridError T n u v 0‖ ≤ B0 * tau T n ^ lam := by
      rw [hz0, norm_zero, mul_zero, add_zero]
      calc schemeGamma0 hs.hm_pos αj a T n *
              ‖(tau T n)⁻¹ • (gridError T n u v 1 - 0)‖
          ≤ ((Real.sqrt (schemeNu hs.hm_pos αj))⁻¹ + c * T ^ 2) * (K2' * tau T n) := by
            rw [← hz0]; exact mul_le_mul hgamma0_le h_z1_dz0 (norm_nonneg _) (by positivity)
        _ = (((Real.sqrt (schemeNu hs.hm_pos αj))⁻¹ + c * T ^ 2) * K2') *
              tau T n ^ (1 - lam) * tau T n ^ lam := by
            rw [mul_assoc (((Real.sqrt (schemeNu hs.hm_pos αj))⁻¹ + c * T ^ 2) * K2'),
              ← hτ_one]; ring
        _ ≤ B0 * tau T n ^ lam := by
            have hK_nn : 0 ≤ ((Real.sqrt (schemeNu hs.hm_pos αj))⁻¹ + c * T ^ 2) * K2' :=
              mul_nonneg (by positivity) (le_max_right K2 0)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hτ_rpow hK_nn) (Real.rpow_nonneg hτ.le lam)
    have hftilde_hold : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
        ‖schemeFTilde M f u s - schemeFTilde M f u t‖ ≤ Lft * |s - t| ^ lam := by
      intro s hs_mem t ht_mem
      have hrpow_st : |s - t| = |s - t| ^ (1 - lam) * |s - t| ^ lam := by
        rcases eq_or_lt_of_le (abs_nonneg (s - t)) with h0 | hpos
        · rw [← h0, Real.zero_rpow hlam0.ne', mul_zero]
        · rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
      have hst_pow : |s - t| ^ (1 - lam) ≤ Tpow :=
        Real.rpow_le_rpow (abs_nonneg _) ((abs_sub_le_iff.mpr ⟨by linarith [hs_mem.2, ht_mem.1],
          by linarith [ht_mem.2, hs_mem.1]⟩).trans (le_max_right _ _)) (sub_nonneg.mpr hlam1)
      have hMu : ‖M (u s) - M (u t)‖ ≤ a * K1' * Tpow * |s - t| ^ lam :=
        calc ‖M (u s) - M (u t)‖ ≤ a * ‖u s - u t‖ := hM.norm_sub_le _ _
          _ ≤ a * (K1' * |s - t|) := mul_le_mul_of_nonneg_left (norm_sub_le_mul_of_hasDerivWithinAt
              (fun x hx ↦ hu.hasDerivWithinAt_solDeriv hT hx) hK1' hs_mem ht_mem) hM.a_pos.le
          _ = a * K1' * (|s - t| ^ (1 - lam) * |s - t| ^ lam) := by rw [← hrpow_st]; ring
          _ ≤ a * K1' * Tpow * |s - t| ^ lam := by
              rw [mul_assoc (a * K1')]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hst_pow (Real.rpow_nonneg (abs_nonneg _) _))
                (mul_nonneg hM.a_pos.le (le_max_right K1 0))
      rw [show schemeFTilde M f u s - schemeFTilde M f u t = (f s - f t) - (M (u s) - M (u t)) by
        rw [schemeFTilde_def, schemeFTilde_def]; abel]
      exact (norm_sub_le _ _).trans ((add_le_add (hf_h s hs_mem t ht_mem) hMu).trans_eq
        (by dsimp only [Lft]; ring))
    have hcard : ((Finset.Icc 1 (m + 1)).card : ℝ) * tau T n ≤ T := by
      rw [Nat.card_Icc, show m + 1 + 1 - 1 = m + 1 by omega]
      calc ((m + 1 : ℕ) : ℝ) * tau T n ≤ (n : ℝ) * (T / n) := by
            rw [← tau_def]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn.le) hτ.le
        _ = T := mul_div_cancel₀ T (by exact_mod_cast (Nat.ne_of_gt hn))
    have hS1 : tau T n ^ 2 * ∑ i ∈ Finset.Icc 1 (m + 1),
          (c1 * ‖solApplyA A u (gridPt T n i)‖ + c3 * ‖schemeFTilde M f u (gridPt T n i)‖) ≤
        T * (c1 * KA' + c3 * Kf') * Tpow * tau T n ^ lam := by
      have hterm : ∑ i ∈ Finset.Icc 1 (m + 1),
            (c1 * ‖solApplyA A u (gridPt T n i)‖ + c3 * ‖schemeFTilde M f u (gridPt T n i)‖) ≤
          ((Finset.Icc 1 (m + 1)).card : ℝ) * (c1 * KA' + c3 * Kf') := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun i hi ↦ add_le_add
          (mul_le_mul_of_nonneg_left (hKA' _ (gridPt_mem_Icc hT hn
            ((Finset.mem_Icc.mp hi).2.trans hmn.le))) hc1_nn)
          (mul_le_mul_of_nonneg_left (hKf' _ (gridPt_mem_Icc hT hn
            ((Finset.mem_Icc.mp hi).2.trans hmn.le))) hc3_nn)
      have hK_nn : 0 ≤ c1 * KA' + c3 * Kf' := add_nonneg (mul_nonneg hc1_nn (le_max_right KA 0))
        (mul_nonneg hc3_nn (le_max_right Kf 0))
      calc tau T n ^ 2 * _ ≤ tau T n ^ 2 * (((Finset.Icc 1 (m + 1)).card : ℝ) *
            (c1 * KA' + c3 * Kf')) := mul_le_mul_of_nonneg_left hterm (sq_nonneg _)
        _ = (((Finset.Icc 1 (m + 1)).card : ℝ) * tau T n) * (c1 * KA' + c3 * Kf') * tau T n := by
            ring
        _ ≤ T * (c1 * KA' + c3 * Kf') * (tau T n ^ (1 - lam) * tau T n ^ lam) := by
            rw [← hτ_one]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hK_nn) hτ.le
        _ ≤ _ := by
            rw [mul_assoc (T * _)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hτ_rpow
              (Real.rpow_nonneg hτ.le _)) (mul_nonneg hT.le hK_nn)
    have hS2 : tau T n * ∑ i ∈ Finset.Icc 1 (m + 1),
          (c1 * schemeJ T n (solApplySqrtA A u) i (gridPt T n (i - 1)) +
            c2 * schemeJ T n (solApplySqrtA A u) i (gridPt T n (i + 1))) ≤
        (c1 + c2) * T * Lu * tau T n ^ lam := by
      have hterm : ∑ i ∈ Finset.Icc 1 (m + 1),
            (c1 * schemeJ T n (solApplySqrtA A u) i (gridPt T n (i - 1)) +
              c2 * schemeJ T n (solApplySqrtA A u) i (gridPt T n (i + 1))) ≤
          ((Finset.Icc 1 (m + 1)).card : ℝ) * ((c1 + c2) * (Lu * tau T n ^ lam)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi1 := (Finset.mem_Icc.mp hi).1; have him := (Finset.mem_Icc.mp hi).2
        have hi_mem : gridPt T n i ∈ Set.Icc 0 T := gridPt_mem_Icc hT hn (by omega)
        have hJp : schemeJ T n (solApplySqrtA A u) i (gridPt T n (i - 1)) ≤ Lu * tau T n ^ lam := by
          rw [schemeJ_def]
          have := hAu_h _ hi_mem _ (gridPt_mem_Icc hT hn (by omega : i - 1 ≤ n))
          rwa [gridPt_sub_pred T n hi1, abs_of_pos hτ] at this
        have hJn : schemeJ T n (solApplySqrtA A u) i (gridPt T n (i + 1)) ≤ Lu * tau T n ^ lam := by
          rw [schemeJ_def]
          have := hAu_h _ hi_mem _ (gridPt_mem_Icc hT hn (by omega : i + 1 ≤ n))
          rwa [show gridPt T n i - gridPt T n (i + 1) = -(tau T n) by
            linarith [gridPt_succ_sub T n i], abs_neg, abs_of_pos hτ] at this
        exact (add_le_add (mul_le_mul_of_nonneg_left hJp hc1_nn)
          (mul_le_mul_of_nonneg_left hJn hc2_nn)).trans_eq (by ring)
      calc tau T n * _ ≤ tau T n * (((Finset.Icc 1 (m + 1)).card : ℝ) *
            ((c1 + c2) * (Lu * tau T n ^ lam))) := mul_le_mul_of_nonneg_left hterm hτ.le
        _ = (c1 + c2) * (((Finset.Icc 1 (m + 1)).card : ℝ) * tau T n) * Lu * tau T n ^ lam := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcard (add_nonneg hc1_nn hc2_nn)) hLu)
            (Real.rpow_nonneg hτ.le _)
    have hS3 : c2 * ∑ i ∈ Finset.Icc 1 (m + 1),
          ∫ t in gridPt T n (i - 1)..gridPt T n (i + 1),
            (schemeJ T n (solApplySqrtA A u) i t +
              schemeJ T n (fun s ↦ LinearPMap.posDefInvSqrt A (schemeFTilde M f u s)) i t) ≤
        2 * c2 * T * (Lu + (Real.sqrt α)⁻¹ * Lft) * tau T n ^ lam := by
      have hterm : ∑ i ∈ Finset.Icc 1 (m + 1),
            ∫ t in gridPt T n (i - 1)..gridPt T n (i + 1),
              (schemeJ T n (solApplySqrtA A u) i t +
                schemeJ T n (fun s ↦ LinearPMap.posDefInvSqrt A (schemeFTilde M f u s)) i t) ≤
          ((Finset.Icc 1 (m + 1)).card : ℝ) *
            ((2 * tau T n) * ((Lu + (Real.sqrt α)⁻¹ * Lft) * tau T n ^ lam)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi1 := (Finset.mem_Icc.mp hi).1; have him := (Finset.mem_Icc.mp hi).2
        have ha : gridPt T n (i - 1) ≤ gridPt T n (i + 1) :=
          gridPt_mono T n (T_pos := hT.le) (by omega)
        have hI : Set.Icc (gridPt T n (i - 1)) (gridPt T n (i + 1)) ⊆ Set.Icc 0 T := fun t ht ↦
          ⟨(gridPt_mem_Icc hT hn (by omega : i - 1 ≤ n)).1.trans ht.1,
            ht.2.trans (gridPt_mem_Icc hT hn (by omega : i + 1 ≤ n)).2⟩
        have hi_mem : gridPt T n i ∈ Set.Icc 0 T := gridPt_mem_Icc hT hn (by omega)
        have hcont : ContinuousOn (fun t ↦ schemeJ T n (solApplySqrtA A u) i t +
            schemeJ T n (fun s ↦ LinearPMap.posDefInvSqrt A (schemeFTilde M f u s)) i t)
            (Set.Icc (gridPt T n (i - 1)) (gridPt T n (i + 1))) :=
          ((continuousOn_const.sub ((hu.continuousOn_solApplySqrtA hs.isSelfAdjoint_A
            hs.hasLowerBound_A hs.alpha_pos).mono hI)).norm.congr
            fun t _ ↦ by rw [schemeJ_def]; rfl).add
          ((continuousOn_const.sub ((LinearPMap.posDefInvSqrt A).continuous.comp_continuousOn
            (hftilde_cont.mono hI))).norm.congr fun t _ ↦ by rw [schemeJ_def]; rfl)
        rw [← show ∫ _ in gridPt T n (i - 1)..gridPt T n (i + 1),
            ((Lu + (Real.sqrt α)⁻¹ * Lft) * tau T n ^ lam) =
            (2 * tau T n) * ((Lu + (Real.sqrt α)⁻¹ * Lft) * tau T n ^ lam) by
          rw [intervalIntegral.integral_const,
            show gridPt T n (i + 1) - gridPt T n (i - 1) = 2 * tau T n by
              linarith [gridPt_succ_sub T n i, gridPt_sub_pred T n hi1], smul_eq_mul]]
        refine intervalIntegral.integral_mono_on ha (hcont.intervalIntegrable_of_Icc ha)
          continuousOn_const.intervalIntegrable fun t ht ↦ ?_
        have hdist : |gridPt T n i - t| ≤ tau T n := abs_le.mpr
          ⟨by linarith [ht.1, ht.2, gridPt_succ_sub T n i, gridPt_sub_pred T n hi1],
            by linarith [ht.1, ht.2, gridPt_succ_sub T n i, gridPt_sub_pred T n hi1]⟩
        have hrpow_t : |gridPt T n i - t| ^ lam ≤ tau T n ^ lam :=
          Real.rpow_le_rpow (abs_nonneg _) hdist hlam0.le
        have h1 : schemeJ T n (solApplySqrtA A u) i t ≤ Lu * tau T n ^ lam := by
          rw [schemeJ_def]
          exact (hAu_h _ hi_mem _ (hI ht)).trans (mul_le_mul_of_nonneg_left hrpow_t hLu)
        have h2 : schemeJ T n (fun s ↦ LinearPMap.posDefInvSqrt A (schemeFTilde M f u s)) i t ≤
            (Real.sqrt α)⁻¹ * Lft * tau T n ^ lam := by
          rw [schemeJ_def, ← map_sub]
          exact (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul
            (LinearPMap.norm_posDefInvSqrt_le hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos)
            ((hftilde_hold _ hi_mem _ (hI ht)).trans (mul_le_mul_of_nonneg_left hrpow_t hLft_nn))
            (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq (by ring))
        exact (add_le_add h1 h2).trans_eq (by ring)
      calc c2 * _ ≤ c2 * (((Finset.Icc 1 (m + 1)).card : ℝ) *
            ((2 * tau T n) * ((Lu + (Real.sqrt α)⁻¹ * Lft) * tau T n ^ lam))) :=
            mul_le_mul_of_nonneg_left hterm hc2_nn
        _ = 2 * c2 * (((Finset.Icc 1 (m + 1)).card : ℝ) * tau T n) *
              (Lu + (Real.sqrt α)⁻¹ * Lft) * tau T n ^ lam := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcard (by positivity))
            (add_nonneg hLu (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hLft_nn)))
            (Real.rpow_nonneg hτ.le _)
    have htheta_le : schemeTheta hs η M f u T n (m + 1) ≤ Bth * tau T n ^ lam := by
      rw [schemeTheta_def]; dsimp only [Bth]
      exact (add_le_add (add_le_add hS1 hS2) hS3).trans_eq (by ring)
    have hrhs_nn : 0 ≤ schemeGamma0 hs.hm_pos αj a T n *
          ‖(tau T n)⁻¹ • (gridError T n u v 1 - gridError T n u v 0)‖ +
        schemeGamma1 hs.hm_pos αj a T n * ‖gridError T n u v 0‖ +
        schemeTheta hs η M f u T n (m + 1) := by
      have hg0 : 0 ≤ schemeGamma0 hs.hm_pos αj a T n := by rw [schemeGamma0_def]; positivity
      have hg1 : 0 ≤ schemeGamma1 hs.hm_pos αj a T n := by rw [schemeGamma1_def]; positivity
      exact add_nonneg (add_nonneg (mul_nonneg hg0 (norm_nonneg _))
        (mul_nonneg hg1 (norm_nonneg _))) (schemeTheta_nonneg hs hη M f u hT n hn (m + 1))
    calc ‖gridError T n u v (m + 1 + 1)‖
        ≤ Real.exp (c * gridPt T n ((m + 1) - 1)) * _ := hthm
      _ ≤ Real.exp (c * T) * (B0 * tau T n ^ lam + Bth * tau T n ^ lam) :=
          mul_le_mul hexp_le (add_le_add hinit_le htheta_le) hrhs_nn (Real.exp_pos _).le
      _ = (Real.exp (c * T) * (B0 + Bth)) * tau T n ^ lam := by ring
      _ ≤ C * tau T n ^ lam := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hτ.le _)

end Theorem31AndResult22

end Papers.arxiv_2202_12381
