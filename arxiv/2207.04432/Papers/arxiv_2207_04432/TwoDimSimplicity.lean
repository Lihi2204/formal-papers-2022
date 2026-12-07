/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikun Zhou, Yilan Tan, Limeng Xia, "Simple
   weight modules for Yangian $\mathrm{Y}(\mathfrak{sl}_{2})$", arXiv:2207.04432,
   https://arxiv.org/abs/2207.04432, DOI: https://doi.org/10.1142/s0219498824502347. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
module

public import Papers.arxiv_2207_04432.TwoDimWeightModules

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Simplicity Criterion for Uniformly Two-Dimensional Weight Modules (Theorem 5.2)

This module proves **Theorem 5.2** (Section 5, lines 667–719) of Zhou, Tan, and Xia
(`arXiv:2207.04432`), classifying when $U = V(\mu, \tau, b_\mu) \otimes_{\mathbb{C}} W_1(r)$
is a simple $\mathrm{Y}(\mathfrak{sl}_{2})$-module:

- `theorem5_2_simplicity_iff` & `theorem5_2_simplicity_iff_pm_sqrt`:
  $U$ is simple if and only if
  $$b_\mu \neq \frac{\mu^2 + \mu \pm \mu \sqrt{\tau}}{2} - a_\mu + \mu(r - 1).$$
- `theorem5_2_nonvacuity`: Joint realizability exhibiting both an irreducible instance and a
  reducible instance of $V(\mu, \tau, b_\mu) \otimes_{\mathbb{C}} W_1(r)$.
- `real_coset_representative_counterexample`: Witness showing that non-real complex weight
  cosets (such as $(1 + i) + 2\mathbb{Z}$) contain no representative in $(0, 2] \subset \mathbb{R}$,
  whereas they uniquely meet $\{z \in \mathbb{C} \mid 0 < \mathrm{Re}(z) \le 2\}$.
-/

public section

namespace Papers.arxiv_2207_04432

open Yangian

section Section5Simplicity

variable {μ τ bμ : ℂ} {hμ : μ ≠ 0} {r : ℂ}

private lemma y_smul_c_smul_tensor (y : YangianSl2) (c : ℂ)
    (u : Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)) :
    y • (c • u) = c • (y • u) := by
  rw [← algebraMap_smul YangianSl2 c u, ← mul_smul, ← Algebra.commutes, mul_smul,
    algebraMap_smul]

private lemma denseCoeffB_diff_identity (hμ : μ ≠ 0) (k : ℤ) :
    denseCoeffB μ τ bμ k - denseCoeffB μ τ bμ (k + 1) + 2 * μ + 6 * (k : ℂ) + 4 =
      -2 * ((bμ + aCoeff τ μ) / μ) := by
  simp only [denseCoeffB_def, aCoeff_def]
  field_simp [hμ]
  push_cast
  ring

/-- **Theorem 5.2** (Section 5, lines 667–719):
$U = V(\mu, \tau, b_\mu) \otimes_{\mathbb{C}} W_1(r)$ ($\mu \neq 0$,
$\tau \neq (\mu + 2k + 1)^2$ for all $k \in \mathbb{Z}$) is a simple
$\mathrm{Y}(\mathfrak{sl}_{2})$-module if and only if
$$b_\mu \neq \frac{\mu^2 + \mu \pm \mu \sqrt{\tau}}{2} - a_\mu + \mu(r - 1).$$ -/
theorem theorem5_2_simplicity_iff (ha : ∀ k : ℤ, aCoeff τ (μ + 2 * (k : ℂ)) ≠ 0) :
    IsSimpleModule YangianSl2 (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)) ↔
      ¬ ∃ s : ℂ, s ^ 2 = τ ∧ bμ = (μ ^ 2 + μ + μ * s) / 2 - aCoeff τ μ + μ * (r - 1) := by
  obtain ⟨hU_weight, hU_dim2⟩ :=
    twoDim_isWeightModule_and_finrank_two (μ := μ) (τ := τ) (bμ := bμ) (hμ := hμ) (r := r)
  constructor
  · intro hsimp
    rintro ⟨s, hs, hb⟩
    let t : ℂ := -((μ + 1) + s) / 2
    have ht_quad : t ^ 2 + (μ + 1) * t - aCoeff τ μ = 0 := by
      simp only [t, aCoeff_def]
      linear_combination ((1 : ℂ) / 4) * hs
    have ht_eq : r - 1 - (bμ + aCoeff τ μ) / μ = t := by
      field_simp [hμ]
      simp only [hb, t]
      ring
    let v₀ : Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r) :=
      t • eMinus μ τ bμ hμ r 0 + ePlus μ τ bμ hμ r 0
    have hv₀_ne : v₀ ≠ 0 := by
      intro hv0
      simp only [v₀] at hv0
      have hv0' : t • eMinus μ τ bμ hμ r 0 + (1 : ℂ) • ePlus μ τ bμ hμ r 0 = 0 := by
        simpa using hv0
      exact one_ne_zero (eMinus_ePlus_linearIndependent 0 t 1 hv0').2
    have hv₀_ws :
        v₀ ∈ sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)) (μ + 1) := by
      have hm := (eMinus_and_ePlus_mem_weightSpace (μ := μ) (τ := τ) (bμ := bμ) (hμ := hμ)
        (r := r) 0).1
      have hp := (eMinus_and_ePlus_mem_weightSpace (μ := μ) (τ := τ) (bμ := bμ) (hμ := hμ)
        (r := r) 0).2
      simp only [Int.cast_zero, mul_zero, add_zero] at hm hp
      exact (sl2WeightSpace _ (μ + 1)).add_mem ((sl2WeightSpace _ (μ + 1)).smul_mem t hm) hp
    have hh1_v0 : sl2H 1 • v₀ = (denseCoeffB μ τ bμ 0 + μ + r - 2 * t) • v₀ := by
      obtain ⟨hhm, hhp⟩ := twoDim_h1_actions (μ := μ) (τ := τ) (bμ := bμ) (hμ := hμ) (r := r) 0
      have hdiff : denseCoeffB μ τ bμ 0 - denseCoeffB μ τ bμ 1 + 2 * μ + 2 + 2 * r = 2 * t := by
        have hd := denseCoeffB_diff_identity (μ := μ) (τ := τ) (bμ := bμ) hμ 0
        simp only [Int.cast_zero, mul_zero, add_zero] at hd
        have h01 : (0 : ℤ) + 1 = 1 := rfl
        rw [h01] at hd
        linear_combination hd + 2 * ht_eq
      have hc1 : t * (denseCoeffB μ τ bμ (0 + 1) - (μ + 2 * ((0 + 1 : ℤ) : ℂ)) - r) =
          (denseCoeffB μ τ bμ 0 + μ + r - 2 * t) * t := by
        have h01 : (0 : ℤ) + 1 = 1 := rfl
        rw [h01, Int.cast_one]
        linear_combination -t * hdiff
      have hc2 : -(t * (2 : ℂ)) + (denseCoeffB μ τ bμ 0 + (μ + 2 * ((0 : ℤ) : ℂ)) + r) =
          denseCoeffB μ τ bμ 0 + μ + r - 2 * t := by
        push_cast; ring
      simp only [v₀, smul_add, y_smul_c_smul_tensor, hhm, hhp, smul_sub, smul_smul]
      rw [hc1, ← hc2]
      module
    have hxp_v0 : sl2E 0 • v₀ =
        (t + aCoeff τ μ) • ((t - 1) • eMinus μ τ bμ hμ r 1 + ePlus μ τ bμ hμ r 1) := by
      obtain ⟨hxm, hxp, _, _⟩ := twoDim_sl2_actions (μ := μ) (τ := τ) (bμ := bμ) (hμ := hμ)
        (r := r) 0
      have ha2 : aCoeff τ (μ + 2 * ((1 : ℤ) : ℂ)) = aCoeff τ μ - (μ + 2) := by
        have h := aCoeff_shift_two τ μ
        have hcast : μ + 2 * ((1 : ℤ) : ℂ) = μ + 2 := by push_cast; ring
        rw [hcast]
        linear_combination -h
      have hc : t * aCoeff τ (μ + 2 * ((1 : ℤ) : ℂ)) = (t + aCoeff τ μ) * (t - 1) := by
        rw [ha2]; linear_combination -ht_quad
      simp only [v₀, smul_add, y_smul_c_smul_tensor, hxm, hxp, Int.cast_zero, mul_zero, add_zero,
        zero_add, smul_smul, hc]
      module
    have hxm_xp_v0 : sl2F 0 • (sl2E 0 • v₀) = (t + aCoeff τ μ) • v₀ := by
      obtain ⟨_, _, hxm, hxp⟩ := twoDim_sl2_actions (μ := μ) (τ := τ) (bμ := bμ) (hμ := hμ)
        (r := r) 1
      rw [hxp_v0, y_smul_c_smul_tensor, smul_add, y_smul_c_smul_tensor, hxm, hxp]
      have hk : (1 : ℤ) - 1 = 0 := sub_self 1
      rw [hk]
      simp only [v₀]
      module
    have hxm_v0 : sl2F 0 • v₀ = (t + 1) • eMinus μ τ bμ hμ r (-1) + ePlus μ τ bμ hμ r (-1) := by
      obtain ⟨_, _, hxm, hxp⟩ := twoDim_sl2_actions (μ := μ) (τ := τ) (bμ := bμ) (hμ := hμ)
        (r := r) 0
      simp only [v₀, smul_add, y_smul_c_smul_tensor, hxm, hxp, zero_sub]
      module
    have hxp_xm_v0 : sl2E 0 • (sl2F 0 • v₀) = (t + μ + 1 + aCoeff τ μ) • v₀ := by
      obtain ⟨hxm, hxp, _, _⟩ := twoDim_sl2_actions (μ := μ) (τ := τ) (bμ := bμ) (hμ := hμ)
        (r := r) (-1)
      rw [hxm_v0, smul_add, y_smul_c_smul_tensor, hxm, hxp]
      have hk : (-1 : ℤ) + 1 = 0 := neg_add_cancel 1
      rw [hk]
      have ham2 : aCoeff τ (μ + 2 * ((-1 : ℤ) : ℂ)) = aCoeff τ μ + μ := by
        have h := aCoeff_shift τ μ
        have heq : μ + 2 * ((-1 : ℤ) : ℂ) = μ - 2 := by push_cast; ring
        rwa [heq]
      have hc1 : (t + 1) * aCoeff τ (μ + 2 * ((0 : ℤ) : ℂ)) =
          (t + μ + 1 + aCoeff τ μ) * t := by
        simp only [Int.cast_zero, mul_zero, add_zero]
        linear_combination -ht_quad
      simp only [v₀, smul_add, smul_smul]
      rw [hc1, ham2]
      module
    have hh1_xp_v0 : ∃ c1 : ℂ, sl2H 1 • (sl2E 0 • v₀) = c1 • (sl2E 0 • v₀) := by
      refine ⟨denseCoeffB μ τ bμ 1 + (μ + 2) + r - 2 * (t - 1), ?_⟩
      obtain ⟨hhm, hhp⟩ := twoDim_h1_actions (μ := μ) (τ := τ) (bμ := bμ) (hμ := hμ) (r := r) 1
      have hdiff : denseCoeffB μ τ bμ 1 - denseCoeffB μ τ bμ 2 + 2 * μ + 8 + 2 * r = 2 * t := by
        have hd := denseCoeffB_diff_identity (μ := μ) (τ := τ) (bμ := bμ) hμ 1
        have h12 : (1 : ℤ) + 1 = 2 := rfl
        rw [h12] at hd
        linear_combination hd + 2 * ht_eq
      have hc1 : (t + aCoeff τ μ) * ((t - 1) *
          (denseCoeffB μ τ bμ (1 + 1) - (μ + 2 * ((1 + 1 : ℤ) : ℂ)) - r)) =
          (denseCoeffB μ τ bμ 1 + (μ + 2) + r - 2 * (t - 1)) * ((t + aCoeff τ μ) * (t - 1)) := by
        have h12 : (1 : ℤ) + 1 = 2 := rfl
        rw [h12]
        push_cast at hdiff ⊢
        linear_combination -(t + aCoeff τ μ) * (t - 1) * hdiff
      have hc2 : (t + aCoeff τ μ) *
          (denseCoeffB μ τ bμ 1 + (μ + 2 * ((1 : ℤ) : ℂ)) + r) =
          (denseCoeffB μ τ bμ 1 + (μ + 2) + r - 2 * (t - 1)) * (t + aCoeff τ μ) +
            (t + aCoeff τ μ) * ((t - 1) * 2) := by
        push_cast; ring
      rw [hxp_v0, y_smul_c_smul_tensor, smul_add, y_smul_c_smul_tensor, hhm, hhp]
      simp only [smul_sub, smul_add, smul_smul]
      rw [hc1, hc2]
      module
    have hh1_xm_v0 : ∃ cm1 : ℂ, sl2H 1 • (sl2F 0 • v₀) = cm1 • (sl2F 0 • v₀) := by
      refine ⟨denseCoeffB μ τ bμ (-1) + (μ + 2 * ((-1 : ℤ) : ℂ)) + r - 2 * (t + 1), ?_⟩
      obtain ⟨hhm, hhp⟩ := twoDim_h1_actions (μ := μ) (τ := τ) (bμ := bμ) (hμ := hμ) (r := r) (-1)
      have hk : (-1 : ℤ) + 1 = 0 := neg_add_cancel 1
      have hdiff : denseCoeffB μ τ bμ (-1) - denseCoeffB μ τ bμ 0 + 2 * μ - 4 + 2 * r = 2 * t := by
        have hd := denseCoeffB_diff_identity (μ := μ) (τ := τ) (bμ := bμ) hμ (-1)
        rw [hk] at hd
        linear_combination hd + 2 * ht_eq
      have hc1 : (t + 1) * (denseCoeffB μ τ bμ (-1 + 1) - (μ + 2 * ((-1 + 1 : ℤ) : ℂ)) - r) =
          (denseCoeffB μ τ bμ (-1) + (μ + 2 * ((-1 : ℤ) : ℂ)) + r - 2 * (t + 1)) * (t + 1) := by
        rw [hk]
        push_cast at hdiff ⊢
        linear_combination -(t + 1) * hdiff
      have hc2 : denseCoeffB μ τ bμ (-1) + (μ + 2 * ((-1 : ℤ) : ℂ)) + r =
          (denseCoeffB μ τ bμ (-1) + (μ + 2 * ((-1 : ℤ) : ℂ)) + r - 2 * (t + 1)) +
            (t + 1) * 2 := by
        push_cast; ring
      rw [hxm_v0, smul_add, y_smul_c_smul_tensor, hhm, hhp]
      simp only [smul_sub, smul_smul]
      rw [hc1, hc2]
      module
    let wSeqU : ℤ → Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)
      | Int.ofNat n => (sl2E 0 ^ n) • v₀
      | Int.negSucc n => (sl2F 0 ^ (n + 1)) • v₀
    have hw_ws : ∀ k : ℤ,
        wSeqU k ∈ sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))
          (μ + 2 * (k : ℂ) + 1) := by
      intro k
      cases k with
      | ofNat n =>
        induction n with
        | zero => simpa [wSeqU] using hv₀_ws
        | succ n ihn =>
          change (sl2E 0 ^ (n + 1)) • v₀ ∈ _
          rw [pow_succ', mul_smul]
          have hm := lemma2_9_xPlus_mem ihn 0
          have heq : μ + 2 * ((Int.ofNat n : ℤ) : ℂ) + 1 + 2 =
              μ + 2 * ((Int.ofNat (n + 1) : ℤ) : ℂ) + 1 := by
            simp only [Int.ofNat_eq_natCast]; push_cast; ring
          rwa [heq] at hm
      | negSucc n =>
        induction n with
        | zero =>
          change (sl2F 0 ^ 1) • v₀ ∈ _
          rw [pow_one]
          have hm := lemma2_9_xMinus_mem hv₀_ws 0
          have heq : μ + 1 - 2 = μ + 2 * ((Int.negSucc 0 : ℤ) : ℂ) + 1 := by push_cast; ring
          rwa [heq] at hm
        | succ n ihn =>
          change (sl2F 0 ^ (n + 1 + 1)) • v₀ ∈ _
          rw [pow_succ', mul_smul]
          have hm := lemma2_9_xMinus_mem ihn 0
          have heq : μ + 2 * ((Int.negSucc n : ℤ) : ℂ) + 1 - 2 =
              μ + 2 * ((Int.negSucc (n + 1) : ℤ) : ℂ) + 1 := by push_cast; ring
          rwa [heq] at hm
    have hxm_pos : ∀ n : ℕ, ∃ γ : ℂ, sl2F 0 • ((sl2E 0 ^ (n + 1)) • v₀) =
        γ • ((sl2E 0 ^ n) • v₀) := by
      intro n
      induction n with
      | zero => exact ⟨t + aCoeff τ μ, by simpa using hxm_xp_v0⟩
      | succ n ihn =>
        rcases ihn with ⟨γ, hγ⟩
        have hc := congr_arg (fun a : YangianSl2 ↦ a • ((sl2E 0 ^ (n + 1)) • v₀))
          (sl2E_comm_sl2F 0 0)
        simp only [Nat.zero_add, sub_smul, mul_smul] at hc
        have hh0 : sl2H 0 • ((sl2E 0 ^ (n + 1)) • v₀) =
            (μ + 2 * ((Int.ofNat (n + 1) : ℤ) : ℂ) + 1) • ((sl2E 0 ^ (n + 1)) • v₀) :=
          mem_sl2WeightSpace_iff.mp (hw_ws (Int.ofNat (n + 1)))
        refine ⟨γ - (μ + 2 * ((Int.ofNat (n + 1) : ℤ) : ℂ) + 1), ?_⟩
        rw [pow_succ', mul_smul]
        have heq : sl2F 0 • (sl2E 0 • ((sl2E 0 ^ (n + 1)) • v₀)) =
            sl2E 0 • (sl2F 0 • ((sl2E 0 ^ (n + 1)) • v₀)) -
              sl2H 0 • ((sl2E 0 ^ (n + 1)) • v₀) := by
          rw [← hc]; abel
        rw [heq, hγ, hh0, y_smul_c_smul_tensor, ← mul_smul, ← pow_succ', ← sub_smul]
    have hxp_neg : ∀ n : ℕ, ∃ δ : ℂ, sl2E 0 • ((sl2F 0 ^ (n + 1)) • v₀) =
        δ • ((sl2F 0 ^ n) • v₀) := by
      intro n
      induction n with
      | zero => exact ⟨t + μ + 1 + aCoeff τ μ, by simpa using hxp_xm_v0⟩
      | succ n ihn =>
        rcases ihn with ⟨δ, hδ⟩
        have hc := congr_arg (fun a : YangianSl2 ↦ a • ((sl2F 0 ^ (n + 1)) • v₀))
          (sl2E_comm_sl2F 0 0)
        simp only [Nat.zero_add, sub_smul, mul_smul] at hc
        have hh0 : sl2H 0 • ((sl2F 0 ^ (n + 1)) • v₀) =
            (μ + 2 * ((Int.negSucc n : ℤ) : ℂ) + 1) • ((sl2F 0 ^ (n + 1)) • v₀) :=
          mem_sl2WeightSpace_iff.mp (hw_ws (Int.negSucc n))
        refine ⟨δ + (μ + 2 * ((Int.negSucc n : ℤ) : ℂ) + 1), ?_⟩
        rw [pow_succ', mul_smul]
        have heq : sl2E 0 • (sl2F 0 • ((sl2F 0 ^ (n + 1)) • v₀)) =
            sl2F 0 • (sl2E 0 • ((sl2F 0 ^ (n + 1)) • v₀)) +
              sl2H 0 • ((sl2F 0 ^ (n + 1)) • v₀) := by
          rw [← hc]; abel
        rw [heq, hδ, hh0, y_smul_c_smul_tensor, ← mul_smul, ← pow_succ', ← add_smul]
    have c_y_smul : ∀ (c : ℂ) (y : YangianSl2)
        (w : Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)),
        (c • y) • w = c • (y • w) := fun c y w ↦ by
      rw [Algebra.smul_def, mul_smul, algebraMap_smul]
    have y_c_mul : ∀ (y : YangianSl2) (c : ℂ) (x : YangianSl2),
        y * (c • x) = c • (y * x) := fun y c x ↦ Algebra.mul_smul_comm c y x
    have c_y_mul : ∀ (c : ℂ) (y x : YangianSl2),
        (c • y) * x = c • (y * x) := fun c y x ↦ Algebra.smul_mul_assoc c y x
    have c_smul_c_smul : ∀ (c₁ c₂ : ℂ)
        (w : Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)),
        c₁ • (c₂ • w) = (c₁ * c₂) • w :=
      fun c₁ c₂ w ↦ smul_smul c₁ c₂ w
    have y_mul_smul : ∀ (y₁ y₂ : YangianSl2)
        (w : Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)),
        (y₁ * y₂) • w = y₁ • (y₂ • w) :=
      fun y₁ y₂ w ↦ mul_smul y₁ y₂ w
    have y_sub_smul : ∀ (y₁ y₂ : YangianSl2)
        (w : Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)),
        (y₁ - y₂) • w = y₁ • w - y₂ • w :=
      fun y₁ y₂ w ↦ sub_smul y₁ y₂ w
    have c_smul_sub : ∀ (c : ℂ)
        (w₁ w₂ : Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)),
        c • (w₁ - w₂) = c • w₁ - c • w₂ :=
      fun c w₁ w₂ ↦ smul_sub c w₁ w₂
    have hh1_pos : ∀ n : ℕ, ∃ c : ℂ, sl2H 1 • ((sl2E 0 ^ n) • v₀) = c • ((sl2E 0 ^ n) • v₀) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ihn =>
        cases n with
        | zero => exact ⟨denseCoeffB μ τ bμ 0 + μ + r - 2 * t, by simpa using hh1_v0⟩
        | succ n =>
          cases n with
          | zero => rcases hh1_xp_v0 with ⟨c1, hc1⟩; exact ⟨c1, by simpa using hc1⟩
          | succ m =>
            rcases ihn m (by omega) with ⟨cm, hcm⟩
            rcases ihn (m + 1) (by omega) with ⟨cm1, hcm1⟩
            let u := (sl2E 0 ^ m) • v₀
            have hu_ws :
                u ∈ sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))
                  (μ + 2 * ((Int.ofNat m : ℤ) : ℂ) + 1) :=
              hw_ws (Int.ofNat m)
            have hxu_ws : sl2E 0 • u ∈
                sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))
                  (μ + 2 * ((Int.ofNat (m + 1) : ℤ) : ℂ) + 1) := by
              have h := hw_ws (Int.ofNat (m + 1))
              change (sl2E 0 ^ (m + 1)) • v₀ ∈ _ at h
              rwa [pow_succ', mul_smul] at h
            have hcm_u : sl2H 1 • u = cm • u := hcm
            have hcm1' : sl2H 1 • (sl2E 0 • u) = cm1 • (sl2E 0 • u) := by
              have h := hcm1
              rwa [pow_succ', mul_smul] at h
            have hxp1_apply :
                ∀ {ν : ℂ} {z : Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)},
                  z ∈ sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)) ν →
                  sl2E 1 • z =
                    ((1 : ℂ) / 2) • (sl2H 1 • (sl2E 0 • z)) -
                      ((1 : ℂ) / 2) • (sl2E 0 • (sl2H 1 • z)) -
                      (ν + 1) • (sl2E 0 • z) := by
              intro ν z hz
              have hs := congr_arg (fun a : YangianSl2 ↦ a • z) (lemma2_4_step_xPlus 0)
              have hh0z : sl2H 0 • z = ν • z := mem_sl2WeightSpace_iff.mp hz
              have hh0xz : sl2H 0 • (sl2E 0 • z) = (ν + 2) • (sl2E 0 • z) :=
                mem_sl2WeightSpace_iff.mp (lemma2_9_xPlus_mem hz 0)
              rw [bracket_def, sub_mul, mul_sub, c_y_mul, y_c_mul] at hs
              simp only [sq, y_sub_smul, c_y_smul, y_mul_smul, hh0z, hh0xz, y_smul_c_smul_tensor,
                c_smul_c_smul, c_smul_sub] at hs
              rw [hs]
              have hsc : ((1 / 2 : ℂ) * ((1 / 2 : ℂ) * ((ν + 2) * (ν + 2)))) -
                  ((1 / 2 : ℂ) * ((1 / 2 : ℂ) * (ν * ν))) = ν + 1 := by ring
              have h2' :
                  ((1 / 2 : ℂ) • (sl2H 1 • (sl2E 0 • z)) -
                    ((1 / 2 : ℂ) * ((1 / 2 : ℂ) * ((ν + 2) * (ν + 2)))) • (sl2E 0 • z)) -
                  ((1 / 2 : ℂ) • (sl2E 0 • (sl2H 1 • z)) -
                    ((1 / 2 : ℂ) * ((1 / 2 : ℂ) * (ν * ν))) • (sl2E 0 • z)) =
                  ((1 : ℂ) / 2) • (sl2H 1 • (sl2E 0 • z)) -
                    ((1 : ℂ) / 2) • (sl2E 0 • (sl2H 1 • z)) -
                    (((1 / 2 : ℂ) * ((1 / 2 : ℂ) * ((ν + 2) * (ν + 2)))) -
                      ((1 / 2 : ℂ) * ((1 / 2 : ℂ) * (ν * ν)))) • (sl2E 0 • z) := by
                simp only [sub_smul]; abel
              rw [h2', hsc]
            have hxp1_u : sl2E 1 • u =
                ((1 / 2) * (cm1 - cm) - ((μ + 2 * ((Int.ofNat m : ℤ) : ℂ) + 1) + 1)) •
                  (sl2E 0 • u) := by
              rw [hxp1_apply hu_ws, hcm_u, hcm1', y_smul_c_smul_tensor,
                c_smul_c_smul, c_smul_c_smul, ← sub_smul, ← sub_smul]
              congr 1; ring
            have hrel := congr_arg (fun a : YangianSl2 ↦ a • u) (sl2E_succ_comm_sl2E_self 0)
            simp only [sub_smul, sq, y_mul_smul] at hrel
            rw [hxp1_apply hxu_ws, hxp1_u, y_smul_c_smul_tensor, hcm1',
              y_smul_c_smul_tensor, c_smul_c_smul] at hrel
            have hpow_eq : (sl2E 0 ^ (m + 2)) • v₀ = sl2E 0 • (sl2E 0 • u) := by
              dsimp [u]
              rw [pow_succ', mul_smul, pow_succ', mul_smul]
            rw [hpow_eq]
            refine ⟨cm1 + 2 * ((μ + 2 * ((Int.ofNat (m + 1) : ℤ) : ℂ) + 1) + 1) +
              2 * (((1 / 2) * (cm1 - cm) -
                ((μ + 2 * ((Int.ofNat m : ℤ) : ℂ) + 1) + 1)) + 1), ?_⟩
            have h2 := congr_arg (fun v ↦ (2 : ℂ) • v) hrel
            simp only [smul_sub, c_smul_c_smul] at h2
            rw [show (2 : ℂ) * ((1 : ℂ) / 2) = 1 from by norm_num, one_smul] at h2
            have h2' : sl2H 1 • (sl2E 0 • (sl2E 0 • u)) =
                (2 : ℂ) • (sl2E 0 • (sl2E 0 • u)) +
                  ((2 : ℂ) * ((1 / 2) * (cm1 - cm) -
                    ((μ + 2 * ((Int.ofNat m : ℤ) : ℂ) + 1) + 1))) •
                    (sl2E 0 • (sl2E 0 • u)) +
                  ((2 : ℂ) * ((μ + 2 * ((Int.ofNat (m + 1) : ℤ) : ℂ) + 1) + 1)) •
                    (sl2E 0 • (sl2E 0 • u)) +
                  ((2 : ℂ) * ((1 / 2) * cm1)) • (sl2E 0 • (sl2E 0 • u)) := by
              rw [← sub_eq_zero, ← sub_eq_zero.mpr h2]
              abel
            rw [h2']
            simp only [← add_smul]
            congr 1; ring
    have hh1_neg : ∀ n : ℕ, ∃ c : ℂ, sl2H 1 • ((sl2F 0 ^ n) • v₀) = c • ((sl2F 0 ^ n) • v₀) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ihn =>
        cases n with
        | zero => exact ⟨denseCoeffB μ τ bμ 0 + μ + r - 2 * t, by simpa using hh1_v0⟩
        | succ n =>
          cases n with
          | zero => rcases hh1_xm_v0 with ⟨cm1, hcm1⟩; exact ⟨cm1, by simpa using hcm1⟩
          | succ m =>
            rcases ihn m (by omega) with ⟨cm, hcm⟩
            rcases ihn (m + 1) (by omega) with ⟨cm1, hcm1⟩
            let u := (sl2F 0 ^ m) • v₀
            have hu_ws :
                u ∈ sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))
                  (μ + 2 * ((Int.ofNat 0 - (m : ℤ) : ℤ) : ℂ) + 1) := by
              cases m with
              | zero => simpa [u] using hv₀_ws
              | succ m' =>
                have heq : (Int.ofNat 0 - ((m' + 1 : ℕ) : ℤ) : ℤ) = Int.negSucc m' := by
                  rw [Int.negSucc_eq]; push_cast; ring
                rw [heq]; exact hw_ws (Int.negSucc m')
            have hxu_ws : sl2F 0 • u ∈
                sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))
                  (μ + 2 * ((Int.negSucc m : ℤ) : ℂ) + 1) := by
              have h := hw_ws (Int.negSucc m)
              change (sl2F 0 ^ (m + 1)) • v₀ ∈ _ at h
              rwa [pow_succ', mul_smul] at h
            have hcm_u : sl2H 1 • u = cm • u := hcm
            have hcm1' : sl2H 1 • (sl2F 0 • u) = cm1 • (sl2F 0 • u) := by
              have h := hcm1
              rwa [pow_succ', mul_smul] at h
            have hxm1_apply :
                ∀ {ν : ℂ} {z : Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)},
                  z ∈ sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)) ν →
                  sl2F 1 • z =
                    -((1 : ℂ) / 2) • (sl2H 1 • (sl2F 0 • z)) +
                      ((1 : ℂ) / 2) • (sl2F 0 • (sl2H 1 • z)) -
                      (ν - 1) • (sl2F 0 • z) := by
              intro ν z hz
              have hs := congr_arg (fun a : YangianSl2 ↦ a • z) (lemma2_4_step_xMinus 0)
              have hh0z : sl2H 0 • z = ν • z := mem_sl2WeightSpace_iff.mp hz
              have hh0xz : sl2H 0 • (sl2F 0 • z) = (ν - 2) • (sl2F 0 • z) :=
                mem_sl2WeightSpace_iff.mp (lemma2_9_xMinus_mem hz 0)
              rw [neg_smul, c_y_smul, bracket_def, sub_mul, mul_sub, c_y_mul, y_c_mul] at hs
              simp only [sq, y_sub_smul, c_y_smul, y_mul_smul, hh0z, hh0xz, y_smul_c_smul_tensor,
                c_smul_c_smul, c_smul_sub] at hs
              rw [hs]
              have hsc : ((1 / 2 : ℂ) * ((1 / 2 : ℂ) * (ν * ν))) -
                  ((1 / 2 : ℂ) * ((1 / 2 : ℂ) * ((ν - 2) * (ν - 2)))) = ν - 1 := by ring
              have h2' :
                  -(((1 / 2 : ℂ) • (sl2H 1 • (sl2F 0 • z)) -
                    ((1 / 2 : ℂ) * ((1 / 2 : ℂ) * ((ν - 2) * (ν - 2)))) • (sl2F 0 • z)) -
                  ((1 / 2 : ℂ) • (sl2F 0 • (sl2H 1 • z)) -
                    ((1 / 2 : ℂ) * ((1 / 2 : ℂ) * (ν * ν))) • (sl2F 0 • z))) =
                  -((1 : ℂ) / 2) • (sl2H 1 • (sl2F 0 • z)) +
                    ((1 : ℂ) / 2) • (sl2F 0 • (sl2H 1 • z)) -
                    (((1 / 2 : ℂ) * ((1 / 2 : ℂ) * (ν * ν))) -
                      ((1 / 2 : ℂ) * ((1 / 2 : ℂ) * ((ν - 2) * (ν - 2))))) • (sl2F 0 • z) := by
                rw [neg_smul]; simp only [sub_smul]; abel
              rw [h2', hsc, neg_smul]
            have hxm1_u : sl2F 1 • u =
                (-((1 / 2) * (cm1 - cm)) -
                  ((μ + 2 * ((Int.ofNat 0 - (m : ℤ) : ℤ) : ℂ) + 1) - 1)) •
                  (sl2F 0 • u) := by
              rw [hxm1_apply hu_ws, hcm_u, hcm1', y_smul_c_smul_tensor,
                c_smul_c_smul, c_smul_c_smul, ← add_smul, ← sub_smul]
              congr 1; ring
            have hrel := congr_arg (fun a : YangianSl2 ↦ a • u) (sl2F_succ_comm_sl2F_self 0)
            simp only [sub_smul, neg_smul, sq, y_mul_smul] at hrel
            rw [hxm1_apply hxu_ws, hxm1_u, y_smul_c_smul_tensor, hcm1',
              y_smul_c_smul_tensor, c_smul_c_smul] at hrel
            have hpow_eq : (sl2F 0 ^ (m + 2)) • v₀ = sl2F 0 • (sl2F 0 • u) := by
              dsimp [u]
              rw [pow_succ', mul_smul, pow_succ', mul_smul]
            rw [hpow_eq]
            refine ⟨cm1 - 2 * ((μ + 2 * ((Int.negSucc m : ℤ) : ℂ) + 1) - 1) -
              2 * ((-((1 / 2) * (cm1 - cm)) -
                ((μ + 2 * ((Int.ofNat 0 - (m : ℤ) : ℤ) : ℂ) + 1) - 1)) - 1), ?_⟩
            have h2 := congr_arg (fun v ↦ (-2 : ℂ) • v) hrel
            simp only [smul_sub, smul_add, smul_neg, c_smul_c_smul] at h2
            rw [show (-2 : ℂ) * -((1 : ℂ) / 2) = 1 from by norm_num, one_smul] at h2
            have h2' : sl2H 1 • (sl2F 0 • (sl2F 0 • u)) =
                ((-2 : ℂ) * (-((1 / 2) * (cm1 - cm)) -
                    ((μ + 2 * ((Int.ofNat 0 - (m : ℤ) : ℤ) : ℂ) + 1) - 1))) •
                    (sl2F 0 • (sl2F 0 • u)) +
                  ((-2 : ℂ) * ((μ + 2 * ((Int.negSucc m : ℤ) : ℂ) + 1) - 1)) •
                    (sl2F 0 • (sl2F 0 • u)) -
                  ((-2 : ℂ) * ((1 / 2) * cm1)) • (sl2F 0 • (sl2F 0 • u)) -
                  (-2 : ℂ) • (sl2F 0 • (sl2F 0 • u)) := by
              rw [← sub_eq_zero, ← sub_eq_zero.mpr h2]
              abel
            rw [h2']
            simp only [sub_eq_add_neg, ← neg_smul, ← add_smul]
            congr 1
            rw [Int.negSucc_eq]; push_cast; ring
    let W₀ : Submodule ℂ (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)) :=
      Submodule.span ℂ (Set.range wSeqU)
    have hW₀_y : ∀ a : YangianSl2, ∀ w ∈ W₀, a • w ∈ W₀ := by
      intro a
      have ha_mem :
          a ∈ Algebra.adjoin ℂ ({sl2E 0, sl2F 0, sl2H 0, sl2H 1} : Set YangianSl2) := by
        rw [lemma2_4_adjoin_lowGenerators]; exact Algebra.mem_top
      induction ha_mem using Algebra.adjoin_induction with
      | mem x hx =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        intro w hw
        induction hw using Submodule.span_induction with
        | mem _ hmem =>
          rcases hmem with ⟨k, rfl⟩
          rcases hx with rfl | rfl | rfl | rfl
          · cases k with
            | ofNat n =>
              change sl2E 0 • ((sl2E 0 ^ n) • v₀) ∈ W₀
              rw [← mul_smul, ← pow_succ']
              exact Submodule.subset_span ⟨Int.ofNat (n + 1), rfl⟩
            | negSucc n =>
              rcases hxp_neg n with ⟨δ, hδ⟩
              change sl2E 0 • ((sl2F 0 ^ (n + 1)) • v₀) ∈ W₀
              rw [hδ]
              cases n with
              | zero => exact W₀.smul_mem δ (Submodule.subset_span ⟨Int.ofNat 0, by simp [wSeqU]⟩)
              | succ n' => exact W₀.smul_mem δ (Submodule.subset_span ⟨Int.negSucc n', rfl⟩)
          · cases k with
            | ofNat n =>
              cases n with
              | zero =>
                change sl2F 0 • ((sl2E 0 ^ 0) • v₀) ∈ W₀
                rw [pow_zero, one_smul]
                exact Submodule.subset_span
                  ⟨Int.negSucc 0, by change (sl2F 0 ^ (0 + 1)) • v₀ = _; rw [zero_add, pow_one]⟩
              | succ n' =>
                rcases hxm_pos n' with ⟨γ, hγ⟩
                change sl2F 0 • ((sl2E 0 ^ (n' + 1)) • v₀) ∈ W₀
                rw [hγ]
                exact W₀.smul_mem γ (Submodule.subset_span ⟨Int.ofNat n', rfl⟩)
            | negSucc n =>
              change sl2F 0 • ((sl2F 0 ^ (n + 1)) • v₀) ∈ W₀
              rw [← mul_smul, ← pow_succ']
              exact Submodule.subset_span ⟨Int.negSucc (n + 1), rfl⟩
          · rw [mem_sl2WeightSpace_iff.mp (hw_ws k)]
            exact W₀.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
          · cases k with
            | ofNat n =>
              rcases hh1_pos n with ⟨c, hc⟩
              change sl2H 1 • ((sl2E 0 ^ n) • v₀) ∈ W₀
              rw [hc]
              exact W₀.smul_mem c (Submodule.subset_span ⟨Int.ofNat n, rfl⟩)
            | negSucc n =>
              rcases hh1_neg (n + 1) with ⟨c, hc⟩
              change sl2H 1 • ((sl2F 0 ^ (n + 1)) • v₀) ∈ W₀
              rw [hc]
              exact W₀.smul_mem c (Submodule.subset_span ⟨Int.negSucc n, rfl⟩)
        | zero => simp
        | add u1 u2 _ _ hu1 hu2 => rw [smul_add]; exact W₀.add_mem hu1 hu2
        | smul c u1 _ hu1 => rw [y_smul_c_smul_tensor]; exact W₀.smul_mem c hu1
      | algebraMap c =>
        intro w hw; rw [algebraMap_smul]; exact W₀.smul_mem c hw
      | add x y _ _ ihx ihy =>
        intro w hw; rw [add_smul]; exact W₀.add_mem (ihx w hw) (ihy w hw)
      | mul x y _ _ ihx ihy =>
        intro w hw; rw [mul_smul]; exact ihx _ (ihy w hw)
    let W : Submodule YangianSl2 (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)) :=
      { carrier := W₀
        zero_mem' := W₀.zero_mem
        add_mem' := W₀.add_mem
        smul_mem' := fun a _ hw ↦ hW₀_y a _ hw }
    have hW_ne_bot : W ≠ ⊥ := by
      intro hbot
      have hv : v₀ ∈ W := Submodule.subset_span ⟨Int.ofNat 0, by simp [wSeqU]⟩
      rw [hbot, Submodule.mem_bot] at hv
      exact hv₀_ne hv
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      have h_ws_le :
          sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)) (μ + 1) ≤ W₀ :=
        fun x _ ↦ show x ∈ W from htop ▸ Submodule.mem_top
      have h_eq_span :
          sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)) (μ + 1) =
            Submodule.span ℂ {v₀} := by
        apply le_antisymm
        · intro x hx
          have hxW : x ∈ W₀ := h_ws_le hx
          have hdecomp : x ∈ Submodule.span ℂ {v₀} ⊔
              ⨆ (k : ℤ) (_ : k ≠ 0),
                sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))
                  (μ + 2 * (k : ℂ) + 1) := by
            have hW₀_le : W₀ ≤ Submodule.span ℂ {v₀} ⊔
                ⨆ (k : ℤ) (_ : k ≠ 0),
                  sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))
                    (μ + 2 * (k : ℂ) + 1) := by
              rw [Submodule.span_le]
              rintro _ ⟨k, rfl⟩
              by_cases hk0 : k = 0
              · subst hk0; exact Submodule.mem_sup_left (by simp [wSeqU])
              · exact Submodule.mem_sup_right
                  (Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hk0 (hw_ws k)))
            exact hW₀_le hxW
          rw [Submodule.mem_sup] at hdecomp
          rcases hdecomp with ⟨y, hy0, z, hz_rest, rfl⟩
          have hy_ws :
              y ∈ sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))
                (μ + 1) := by
            rw [Submodule.mem_span_singleton] at hy0
            rcases hy0 with ⟨c, rfl⟩
            exact (sl2WeightSpace _ (μ + 1)).smul_mem c hv₀_ws
          have hz_ws :
              z ∈ sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))
                (μ + 1) :=
            add_sub_cancel_left y z ▸ (sl2WeightSpace _ (μ + 1)).sub_mem hx hy_ws
          have hz_other :
              z ∈ ⨆ (ν : ℂ) (_ : ν ≠ μ + 1),
                sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)) ν := by
            have h_le :
                (⨆ (k : ℤ) (_ : k ≠ 0),
                  sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))
                    (μ + 2 * (k : ℂ) + 1)) ≤
                ⨆ (ν : ℂ) (_ : ν ≠ μ + 1),
                  sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)) ν := by
              refine iSup₂_le fun k hk0 ↦ ?_
              have hne : μ + 2 * (k : ℂ) + 1 ≠ μ + 1 := by
                intro heq
                have hk' : (k : ℂ) = ((0 : ℤ) : ℂ) := by
                  rw [Int.cast_zero]
                  exact (mul_eq_zero.mp (show (2 : ℂ) * (k : ℂ) = 0 by
                    linear_combination heq)).resolve_left two_ne_zero
                exact hk0 (Int.cast_injective hk')
              exact le_iSup_of_le (μ + 2 * (k : ℂ) + 1)
                (le_iSup (fun _ : μ + 2 * (k : ℂ) + 1 ≠ μ + 1 ↦
                  sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))
                    (μ + 2 * (k : ℂ) + 1)) hne)
            exact h_le hz_rest
          have hz0 : z = 0 :=
            Submodule.disjoint_def.mp (sl2WeightSpace_iSupIndep _ (μ + 1)) z hz_ws hz_other
          rw [hz0, add_zero]
          exact hy0
        · rw [Submodule.span_singleton_le_iff_mem]
          exact hv₀_ws
      have hfr1 :
          Module.finrank ℂ
            (sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))
              (μ + 1)) = 1 := by
        rw [h_eq_span]; exact finrank_span_singleton hv₀_ne
      have hfr2 := hU_dim2 0
      have h0 : μ + 2 * ((0 : ℤ) : ℂ) + 1 = μ + 1 := by ring
      rw [h0] at hfr2
      omega
    rcases hsimp.eq_bot_or_eq_top W with hbot | htop
    · exact hW_ne_bot hbot
    · exact hW_ne_top htop
  · intro hnot_crit
    have hne_bot_top :
        (⊥ : Submodule YangianSl2
          (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))) ≠ ⊤ :=
      fun h ↦ (twoDimBasis μ τ bμ hμ r).ne_zero (0, 1)
        ((Submodule.mem_bot YangianSl2).mp (h ▸ Submodule.mem_top))
    refine { exists_pair_ne := ⟨⊥, ⊤, hne_bot_top⟩, eq_bot_or_eq_top := ?_ }
    intro V
    by_cases hbot : V = ⊥
    · exact Or.inl hbot
    · right
      by_contra hne_top
      obtain ⟨x, hxV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hwi := (isSl2WeightModule_iff _).mp hU_weight
      let _ : DirectSum.Decomposition
          (sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))) :=
        hwi.chooseDecomposition
      have hex_ws : ∃ k : ℤ, ∃ z ∈ V,
          z ∈ sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))
            (μ + 2 * (k : ℂ) + 1) ∧ z ≠ 0 := by
        classical
        by_contra! hall_zero
        have hx_eq0 : x = 0 := by
          rw [← DirectSum.sum_support_decompose
            (sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))) x]
          refine Finset.sum_eq_zero fun ν _ ↦ ?_
          set comp : Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r) :=
            (DirectSum.decompose
              (sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))) x ν :
              Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))
          have hcomp_V : comp ∈ V := submodule_mem_weight_component hU_weight V hxV ν
          have hcomp_ws :
              comp ∈ sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)) ν :=
            (DirectSum.decompose
              (sl2WeightSpace (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r))) x ν).2
          by_cases hc0 : comp = 0
          · exact hc0
          · exfalso
            let B := twoDimBasis μ τ bμ hμ r
            have hsupp_ne : (B.repr comp).support.Nonempty :=
              Finsupp.support_nonempty_iff.mpr fun h0 ↦
                hc0 (B.repr.injective (by simpa using h0))
            obtain ⟨⟨m, s⟩, hp⟩ := hsupp_ne
            have hp_ne : B.repr comp (m, s) ≠ 0 := Finsupp.mem_support_iff.mp hp
            have h_act_p : ∀ q : ℤ × Fin 2, sl2H 0 • B q =
                (μ + 2 * (q.1 : ℂ) + (if q.2 = 0 then -1 else 1)) • B q := by
              rintro ⟨q1, q2⟩
              fin_cases q2 <;> dsimp
              · rw [twoDimBasis_apply, Sl2Tensor.sl2H_zero_tmul, DenseModule.h_zero_basis,
                  Sl2EvalModule.sl2H_one_basis_zero, pow_zero, neg_one_smul, ← Sl2Tensor.smul_tmul',
                  Sl2Tensor.tmul_neg]
                module
              · rw [twoDimBasis_apply, Sl2Tensor.sl2H_zero_tmul, DenseModule.h_zero_basis,
                  Sl2EvalModule.sl2H_one_basis_one, pow_zero, one_smul, ← Sl2Tensor.smul_tmul']
                module
            have heig_comp := mem_sl2WeightSpace_iff.mp hcomp_ws
            have hsum_comp : ∑ p ∈ (B.repr comp).support, B.repr comp p • B p = comp := by
              simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
                B.linearCombination_repr comp
            conv_lhs at heig_comp => rw [← hsum_comp]
            simp only [Finset.smul_sum, y_smul_c_smul_tensor, h_act_p] at heig_comp
            have hcoord := congr_arg (B.coord (m, s)) heig_comp
            simp only [map_sum, map_smul, Module.Basis.coord_apply, B.repr_self,
              Finsupp.single_apply, smul_eq_mul] at hcoord
            rw [Finset.sum_eq_single (m, s)
              (fun q _ hqm ↦ by
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqm), mul_zero, mul_zero])
              (fun hnot ↦ absurd hp hnot)] at hcoord
            simp only [↓reduceIte, mul_one] at hcoord
            have hν_eq : ν = μ + 2 * (m : ℂ) + (if s = 0 then -1 else 1) :=
              (mul_right_inj' hp_ne).mp (by linear_combination -hcoord)
            fin_cases s
            · simp only [Fin.zero_eta, ↓reduceIte] at hν_eq
              have hν_eq' : ν = μ + 2 * ((m - 1 : ℤ) : ℂ) + 1 := by
                rw [hν_eq]; push_cast; ring
              exact hc0 (hall_zero (m - 1) comp hcomp_V (hν_eq' ▸ hcomp_ws))
            · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte] at hν_eq
              exact hc0 (hall_zero m comp hcomp_V (hν_eq ▸ hcomp_ws))
        exact hx0 hx_eq0
      rcases hex_ws with ⟨k, z, hzV, hz_ws, hz0⟩
      let B := twoDimBasis μ τ bμ hμ r
      let a := B.repr z (k + 1, 0)
      let b := B.repr z (k, 1)
      have hz_eq : z = a • eMinus μ τ bμ hμ r k + b • ePlus μ τ bμ hμ r k :=
        mem_sl2WeightSpace_twoDim_eq k hz_ws
      have h_weight_absurd : ∀ k' : ℤ,
          eMinus μ τ bμ hμ r k' ∈ V → ePlus μ τ bμ hμ r k' ∈ V → False := by
        intro k' hm hp
        apply hne_top
        refine lemma5_1_submodule_eq_top ha k' V ?_
        intro w hw
        rw [mem_sl2WeightSpace_twoDim_eq k' hw, ← algebraMap_smul YangianSl2,
          ← algebraMap_smul YangianSl2]
        exact V.add_mem (V.smul_mem _ hm) (V.smul_mem _ hp)
      have ha_ne : a ≠ 0 := by
        intro ha0
        have hb_ne : b ≠ 0 := fun hb0 ↦
          hz0 (by rw [hz_eq, ha0, hb0, zero_smul, zero_smul, add_zero])
        have hp_in : ePlus μ τ bμ hμ r k ∈ V := by
          have hz' : b • ePlus μ τ bμ hμ r k ∈ V := by simpa [hz_eq, ha0] using hzV
          have hinv := V.smul_mem (algebraMap ℂ YangianSl2 b⁻¹) hz'
          rwa [algebraMap_smul, smul_smul, inv_mul_cancel₀ hb_ne, one_smul] at hinv
        obtain ⟨_, _, _, hxp_xm_k⟩ :=
          twoDim_sl2_actions (μ := μ) (τ := τ) (bμ := bμ) (hμ := hμ) (r := r) k
        obtain ⟨hxm_km1, hxp_km1, _, _⟩ :=
          twoDim_sl2_actions (μ := μ) (τ := τ) (bμ := bμ) (hμ := hμ) (r := r) (k - 1)
        have hstep1 := V.smul_mem (sl2F 0) hp_in
        rw [hxp_xm_k] at hstep1
        have hstep2 := V.smul_mem (sl2E 0) hstep1
        rw [smul_add, hxm_km1, hxp_km1] at hstep2
        have hk1 : k - 1 + 1 = k := sub_add_cancel k 1
        rw [hk1] at hstep2
        have hm_smul : aCoeff τ (μ + 2 * (k : ℂ)) • eMinus μ τ bμ hμ r k ∈ V := by
          have hsub := V.sub_mem hstep2
            (V.smul_mem (algebraMap ℂ YangianSl2 (1 + aCoeff τ (μ + 2 * ((k - 1 : ℤ) : ℂ))))
              hp_in)
          rw [algebraMap_smul] at hsub
          convert hsub using 1; module
        have hm_in : eMinus μ τ bμ hμ r k ∈ V := by
          have hinv := V.smul_mem (algebraMap ℂ YangianSl2
            (aCoeff τ (μ + 2 * (k : ℂ)))⁻¹) hm_smul
          rwa [algebraMap_smul, smul_smul, inv_mul_cancel₀ (ha k), one_smul] at hinv
        exact h_weight_absurd k hm_in hp_in
      have hb_ne : b ≠ 0 := by
        intro hb0
        have hm_in : eMinus μ τ bμ hμ r k ∈ V := by
          have hz' : a • eMinus μ τ bμ hμ r k ∈ V := by simpa [hz_eq, hb0] using hzV
          have hinv := V.smul_mem (algebraMap ℂ YangianSl2 a⁻¹) hz'
          rwa [algebraMap_smul, smul_smul, inv_mul_cancel₀ ha_ne, one_smul] at hinv
        obtain ⟨hxm_k, _, _, _⟩ :=
          twoDim_sl2_actions (μ := μ) (τ := τ) (bμ := bμ) (hμ := hμ) (r := r) k
        obtain ⟨_, _, hxm_kp1, hxp_kp1⟩ :=
          twoDim_sl2_actions (μ := μ) (τ := τ) (bμ := bμ) (hμ := hμ) (r := r) (k + 1)
        have hstep1 := V.smul_mem (sl2E 0) hm_in
        rw [hxm_k] at hstep1
        have hstep2 := V.smul_mem (sl2F 0) hstep1
        rw [smul_add, y_smul_c_smul_tensor, hxm_kp1, hxp_kp1] at hstep2
        have hk1 : k + 1 - 1 = k := add_sub_cancel_right k 1
        rw [hk1] at hstep2
        have hp_in : ePlus μ τ bμ hμ r k ∈ V := by
          have hsub := V.sub_mem hstep2
            (V.smul_mem (algebraMap ℂ YangianSl2 (aCoeff τ (μ + 2 * ((k + 1 : ℤ) : ℂ)) + 1))
              hm_in)
          rw [algebraMap_smul] at hsub
          convert hsub using 1; module
        exact h_weight_absurd k hm_in hp_in
      have hh1_z_in : sl2H 1 • z ∈ V := V.smul_mem (sl2H 1) hzV
      obtain ⟨hhm_k, hhp_k⟩ := twoDim_h1_actions (μ := μ) (τ := τ) (bμ := bμ) (hμ := hμ) (r := r) k
      have hh1_z_eq : sl2H 1 • z =
          (a * (denseCoeffB μ τ bμ (k + 1) - (μ + 2 * ((k + 1 : ℤ) : ℂ)) - r)) •
            eMinus μ τ bμ hμ r k +
          (b * (denseCoeffB μ τ bμ k + (μ + 2 * (k : ℂ)) + r) - 2 * a) •
            ePlus μ τ bμ hμ r k := by
        rw [hz_eq, smul_add, y_smul_c_smul_tensor, y_smul_c_smul_tensor, hhm_k, hhp_k]
        module
      have h_prop1 : (b * (denseCoeffB μ τ bμ k + (μ + 2 * (k : ℂ)) + r) - 2 * a) -
          (b * (denseCoeffB μ τ bμ (k + 1) - (μ + 2 * ((k + 1 : ℤ) : ℂ)) - r)) = 0 := by
        set lam := denseCoeffB μ τ bμ (k + 1) - (μ + 2 * ((k + 1 : ℤ) : ℂ)) - r
        have hw_in : sl2H 1 • z - lam • z ∈ V := by
          rw [← algebraMap_smul YangianSl2]
          exact V.sub_mem hh1_z_in (V.smul_mem _ hzV)
        have hw_eq : sl2H 1 • z - lam • z =
            ((b * (denseCoeffB μ τ bμ k + (μ + 2 * (k : ℂ)) + r) - 2 * a) - b * lam) •
              ePlus μ τ bμ hμ r k := by
          rw [hh1_z_eq, hz_eq]
          module
        by_contra hne0
        have hp_in : ePlus μ τ bμ hμ r k ∈ V := by
          rw [hw_eq] at hw_in
          have hinv := V.smul_mem (algebraMap ℂ YangianSl2
            ((b * (denseCoeffB μ τ bμ k + (μ + 2 * (k : ℂ)) + r) - 2 * a) - b * lam)⁻¹) hw_in
          rwa [algebraMap_smul, smul_smul, inv_mul_cancel₀ hne0, one_smul] at hinv
        have hm_in : eMinus μ τ bμ hμ r k ∈ V := by
          have hsub := V.sub_mem hzV (V.smul_mem (algebraMap ℂ YangianSl2 b) hp_in)
          rw [hz_eq, algebraMap_smul, add_sub_cancel_right] at hsub
          have hinv := V.smul_mem (algebraMap ℂ YangianSl2 a⁻¹) hsub
          rwa [algebraMap_smul, smul_smul, inv_mul_cancel₀ ha_ne, one_smul] at hinv
        exact h_weight_absurd k hm_in hp_in
      have hxp_z_in : sl2E 0 • z ∈ V := V.smul_mem (sl2E 0) hzV
      obtain ⟨hxm_k, hxp_k, _, _⟩ :=
        twoDim_sl2_actions (μ := μ) (τ := τ) (bμ := bμ) (hμ := hμ) (r := r) k
      let a' := a * aCoeff τ (μ + 2 * ((k + 1 : ℤ) : ℂ))
      let b' := a + b * aCoeff τ (μ + 2 * (k : ℂ))
      have hxp_z_eq :
          sl2E 0 • z = a' • eMinus μ τ bμ hμ r (k + 1) + b' • ePlus μ τ bμ hμ r (k + 1) := by
        rw [hz_eq, smul_add, y_smul_c_smul_tensor, y_smul_c_smul_tensor, hxm_k, hxp_k]
        simp only [a', b', smul_add, smul_smul, add_smul]
        abel
      have ha'_ne : a' ≠ 0 := mul_ne_zero ha_ne (ha (k + 1))
      obtain ⟨hhm_kp1, hhp_kp1⟩ :=
        twoDim_h1_actions (μ := μ) (τ := τ) (bμ := bμ) (hμ := hμ) (r := r) (k + 1)
      have hh1_xp_z_in : sl2H 1 • (sl2E 0 • z) ∈ V := V.smul_mem (sl2H 1) hxp_z_in
      have hh1_xp_z_eq : sl2H 1 • (sl2E 0 • z) =
          (a' * (denseCoeffB μ τ bμ (k + 1 + 1) - (μ + 2 * ((k + 1 + 1 : ℤ) : ℂ)) - r)) •
            eMinus μ τ bμ hμ r (k + 1) +
          (b' * (denseCoeffB μ τ bμ (k + 1) + (μ + 2 * ((k + 1 : ℤ) : ℂ)) + r) - 2 * a') •
            ePlus μ τ bμ hμ r (k + 1) := by
        rw [hxp_z_eq, smul_add, y_smul_c_smul_tensor, y_smul_c_smul_tensor, hhm_kp1, hhp_kp1]
        module
      have h_prop2 :
          (b' * (denseCoeffB μ τ bμ (k + 1) + (μ + 2 * ((k + 1 : ℤ) : ℂ)) + r) - 2 * a') -
          (b' * (denseCoeffB μ τ bμ (k + 1 + 1) - (μ + 2 * ((k + 1 + 1 : ℤ) : ℂ)) - r)) = 0 := by
        set lam' := denseCoeffB μ τ bμ (k + 1 + 1) - (μ + 2 * ((k + 1 + 1 : ℤ) : ℂ)) - r
        have hw_in : sl2H 1 • (sl2E 0 • z) - lam' • (sl2E 0 • z) ∈ V := by
          rw [← algebraMap_smul YangianSl2]
          exact V.sub_mem hh1_xp_z_in (V.smul_mem _ hxp_z_in)
        have hw_eq : sl2H 1 • (sl2E 0 • z) - lam' • (sl2E 0 • z) =
            ((b' * (denseCoeffB μ τ bμ (k + 1) + (μ + 2 * ((k + 1 : ℤ) : ℂ)) + r) - 2 * a') -
              b' * lam') • ePlus μ τ bμ hμ r (k + 1) := by
          rw [hh1_xp_z_eq, hxp_z_eq]
          module
        by_contra hne0
        have hp1_in : ePlus μ τ bμ hμ r (k + 1) ∈ V := by
          rw [hw_eq] at hw_in
          have hinv := V.smul_mem (algebraMap ℂ YangianSl2
            ((b' * (denseCoeffB μ τ bμ (k + 1) + (μ + 2 * ((k + 1 : ℤ) : ℂ)) + r) - 2 * a') -
              b' * lam')⁻¹) hw_in
          rwa [algebraMap_smul, smul_smul, inv_mul_cancel₀ hne0, one_smul] at hinv
        have hm1_in : eMinus μ τ bμ hμ r (k + 1) ∈ V := by
          have hsub := V.sub_mem hxp_z_in (V.smul_mem (algebraMap ℂ YangianSl2 b') hp1_in)
          rw [hxp_z_eq, algebraMap_smul, add_sub_cancel_right] at hsub
          have hinv := V.smul_mem (algebraMap ℂ YangianSl2 a'⁻¹) hsub
          rwa [algebraMap_smul, smul_smul, inv_mul_cancel₀ ha'_ne, one_smul] at hinv
        exact h_weight_absurd (k + 1) hm1_in hp1_in
      let t := a / b
      have ht_val : t = r - 1 - (bμ + aCoeff τ μ) / μ - (k : ℂ) := by
        have hd := denseCoeffB_diff_identity (μ := μ) (τ := τ) (bμ := bμ) hμ k
        simp only [t]
        field_simp [hb_ne, hμ] at hd h_prop1 ⊢
        push_cast at h_prop1
        linear_combination -(1 / 2) * μ * h_prop1 + (1 / 2) * b * hd
      have h_ab : a = t * b := (div_mul_cancel₀ a hb_ne).symm
      clear_value t
      have ht_quad : t ^ 2 + (μ + 2 * (k : ℂ) + 1) * t - aCoeff τ (μ + 2 * (k : ℂ)) = 0 := by
        have hd := denseCoeffB_diff_identity (μ := μ) (τ := τ) (bμ := bμ) hμ (k + 1)
        have ha_rel : aCoeff τ (μ + 2 * (k : ℂ)) - aCoeff τ (μ + 2 * ((k + 1 : ℤ) : ℂ)) =
            μ + 2 * ((k + 1 : ℤ) : ℂ) := by
          have h := aCoeff_shift_two τ (μ + 2 * (k : ℂ))
          have hcast : μ + 2 * (k : ℂ) + 2 = μ + 2 * ((k + 1 : ℤ) : ℂ) := by push_cast; ring
          rw [hcast] at h
          linear_combination h
        simp only [a', b'] at h_prop2
        rw [h_ab] at h_prop2
        have h_fact : b * ((t + aCoeff τ (μ + 2 * (k : ℂ))) *
            (denseCoeffB μ τ bμ (k + 1) - denseCoeffB μ τ bμ (k + 1 + 1) +
              2 * (μ + 2 * ((k + 1 : ℤ) : ℂ)) + 2 * r + 2) -
            2 * t * aCoeff τ (μ + 2 * ((k + 1 : ℤ) : ℂ))) = 0 := by
          push_cast at h_prop2 ⊢
          linear_combination h_prop2
        have h_inner := (mul_eq_zero.mp h_fact).resolve_left hb_ne
        have h_comb : (t + aCoeff τ (μ + 2 * (k : ℂ))) * (2 * (t - 1)) -
            2 * t * aCoeff τ (μ + 2 * ((k + 1 : ℤ) : ℂ)) = 0 := by
          push_cast at hd h_inner ⊢
          linear_combination h_inner - (t + aCoeff τ (μ + 2 * (k : ℂ))) * (hd - 2 * ht_val)
        push_cast at ha_rel h_comb ⊢
        linear_combination (1 / 2) * h_comb - t * ha_rel
      apply hnot_crit
      refine ⟨-(2 * t + μ + 2 * (k : ℂ) + 1), ?_, ?_⟩
      · simp only [aCoeff_def] at ht_quad
        linear_combination 4 * ht_quad
      · field_simp [hμ] at ht_val ⊢
        linear_combination 2 * ht_val

/-- **Theorem 5.2** (explicit `± sqrtTau` formulation matching line 668 of `main.tex`). -/
theorem theorem5_2_simplicity_iff_pm_sqrt (ha : ∀ k : ℤ, aCoeff τ (μ + 2 * (k : ℂ)) ≠ 0)
    (sqrtTau : ℂ) (hsqrt : sqrtTau ^ 2 = τ) :
    IsSimpleModule YangianSl2 (Sl2Tensor (DenseModule μ τ bμ hμ) (Sl2EvalModule 1 r)) ↔
      bμ ≠ (μ ^ 2 + μ + μ * sqrtTau) / 2 - aCoeff τ μ + μ * (r - 1) ∧
      bμ ≠ (μ ^ 2 + μ - μ * sqrtTau) / 2 - aCoeff τ μ + μ * (r - 1) := by
  rw [theorem5_2_simplicity_iff ha]
  constructor
  · intro hnot
    refine ⟨fun hp ↦ hnot ⟨sqrtTau, hsqrt, hp⟩,
      fun hm ↦ hnot ⟨-sqrtTau, by ring_nf; exact hsqrt, ?_⟩⟩
    linear_combination hm
  · rintro ⟨hp, hm⟩ ⟨s, hs, hbeq⟩
    have hdiff : (s - sqrtTau) * (s + sqrtTau) = 0 := by linear_combination hs - hsqrt
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · apply hp
      have hs_eq : s = sqrtTau := sub_eq_zero.mp h1
      rw [← hs_eq]; exact hbeq
    · apply hm
      have hs_eq : s = -sqrtTau := eq_neg_of_add_eq_zero_left h2
      rw [hbeq, hs_eq]; ring

/-- Joint non-vacuity witness for **Theorem 5.2**: at $\mu = \frac{1}{2}$, $\tau = 0$, $r = 0$,
$b_\mu = 0$ yields a simple tensor-product weight module, whereas the critical value
$b_\mu = \frac{7}{16}$ yields a reducible tensor-product weight module. -/
theorem theorem5_2_nonvacuity :
    ∃ (μ τ r bSimp bRed : ℂ) (hμ : μ ≠ 0),
      (∀ k : ℤ, aCoeff τ (μ + 2 * (k : ℂ)) ≠ 0) ∧
      IsSimpleModule YangianSl2 (Sl2Tensor (DenseModule μ τ bSimp hμ) (Sl2EvalModule 1 r)) ∧
      ¬ IsSimpleModule YangianSl2 (Sl2Tensor (DenseModule μ τ bRed hμ) (Sl2EvalModule 1 r)) := by
  have hμ0 : ((1 : ℂ) / 2) ≠ 0 := by norm_num
  have ha0 : ∀ k : ℤ, aCoeff (0 : ℂ) ((1 : ℂ) / 2 + 2 * (k : ℂ)) ≠ 0 := by
    intro k hk
    simp only [aCoeff_def] at hk
    have hk2 : ((4 * k + 3 : ℤ) : ℂ) ^ 2 = 0 := by push_cast; linear_combination -16 * hk
    have hk' : ((4 * k + 3 : ℤ) : ℂ) = ((0 : ℤ) : ℂ) := by
      simpa only [Int.cast_zero] using sq_eq_zero_iff.mp hk2
    have hkZ : 4 * k + 3 = 0 := Int.cast_injective hk'
    omega
  refine ⟨(1 : ℂ) / 2, 0, 0, 0, (7 : ℂ) / 16, hμ0, ha0, ?_, ?_⟩
  · rw [theorem5_2_simplicity_iff_pm_sqrt (μ := (1 : ℂ) / 2) (τ := 0) (bμ := 0)
      (hμ := hμ0) (r := 0) ha0 0 (by norm_num)]
    simp only [aCoeff_def]
    norm_num
  · rw [theorem5_2_simplicity_iff_pm_sqrt (μ := (1 : ℂ) / 2) (τ := 0) (bμ := (7 : ℂ) / 16)
      (hμ := hμ0) (r := 0) ha0 0 (by norm_num)]
    simp only [aCoeff_def]
    norm_num

/-- **Coset Representative Witness** (`main.tex`, lines 303, 366, 646): For complex weights such
as $\mu = 1 + i$, the coset $\mu + 2\mathbb{Z}$ contains no real element in $(0, 2] \subset
\mathbb{R}$, whereas it has a unique representative in
$\{z \in \mathbb{C} \mid 0 < \mathrm{Re}(z) \le 2\}$. -/
theorem real_coset_representative_counterexample :
    (¬ ∃ (m : ℤ) (x : ℝ), (0 < x ∧ x ≤ 2) ∧ (1 + Complex.I) + 2 * (m : ℂ) = (x : ℂ)) ∧
    (∃! m : ℤ, 0 < ((1 + Complex.I) + 2 * (m : ℂ)).re ∧
      ((1 + Complex.I) + 2 * (m : ℂ)).re ≤ 2) := by
  refine ⟨?_, ⟨0, by simp, ?_⟩⟩
  · rintro ⟨m, x, _, heq⟩
    have him := congr_arg Complex.im heq
    simp at him
  · rintro m ⟨h1, h2⟩
    simp only [Complex.add_re, Complex.one_re, Complex.I_re, add_zero, Complex.mul_re,
      Complex.re_ofNat, Complex.intCast_re, Complex.im_ofNat, Complex.intCast_im, mul_zero,
      sub_zero] at h1 h2
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · have hm1 : (m : ℝ) ≤ ((-1 : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
      have hle : 1 + 2 * (m : ℝ) ≤ -1 := by
        have hadd := add_le_add_left (mul_le_mul_of_nonneg_left hm1 (zero_le_two : (0 : ℝ) ≤ 2)) 1
        norm_num at hadd
        rwa [add_comm]
      exact absurd (lt_of_lt_of_le h1 hle) (by norm_num)
    · rfl
    · have hm1 : ((1 : ℤ) : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr (by omega)
      have hge : 3 ≤ 1 + 2 * (m : ℝ) := by
        have hadd := add_le_add_left (mul_le_mul_of_nonneg_left hm1 (zero_le_two : (0 : ℝ) ≤ 2)) 1
        norm_num at hadd
        rwa [add_comm 1]
      exact absurd (le_trans hge h2) (by norm_num)

end Section5Simplicity

end Papers.arxiv_2207_04432
