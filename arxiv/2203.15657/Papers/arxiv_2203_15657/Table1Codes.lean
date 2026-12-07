module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipak K. Bhunia, Cristina
   Fernández-Córdoba, Mercè Villanueva, "Construction and Linearity of Z_pZ_{p^2}-Linear
   Generalized Hadamard Codes", arXiv:2203.15657 (v1), https://arxiv.org/abs/2203.15657.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15657.Construction
public import Papers.arxiv_2203_15657.LinearityAndKernel

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Ranks of Ternary $\mathbb{Z}_3\mathbb{Z}_9$-Linear GH Codes and Table 1 Comparison Families

This module formalizes the rank formulas and comparison code families needed for Section 6 and
Table 1 (`arXiv:2203.15657v1`):

1. **Step-2 rank recurrence**: `codeRank_ghLinearCode_succ_right` proves
   $r(H_p^{t_1, t_2 + 1}) = r(H_p^{t_1, t_2}) + 1$ for every prime $p$ and $t_1, t_2 \ge 1$.
2. **Exact ternary rank formula**: `codeRank_ghLinearCode_ternary` proves
   $r(H_3^{t_1, t_2}) = (t_1 + t_2) + \binom{t_1 + 1}{2} + \binom{t_1 + 2}{3}$ for all
   $t_1, t_2 \ge 1$, recovering every non-linear $\mathbb{Z}_3\mathbb{Z}_9$ rank in Table 1.
3. **Sylvester $\mathbb{Z}_p$-linear GH codes**: `sylvesterAdditiveCode` and
   `sylvesterLinearCode` formalize the $(p^t, 0; 0, t + 1)$ linear GH codes in Table 1.
4. **$\mathbb{Z}_{p^2}$-linear GH codes**: `zpSqAdditiveGHCode` and `zpSqLinearGHCode`
   formalize the $(0, p^{t - 1}; t_1, t_2)$ $\mathbb{Z}_{p^2}$-linear GH codes, together with
   their exact ranks and kernel dimensions for $p = 3$.
-/

public section

namespace Papers.arxiv_2203_15657

open Finset Function

/-! ### 0. Shared Gray-map additivity helper for multiples of `p` -/

section GrayAddHelpers

lemma mul_p_pAryCarry_eq_zero_of_mod {p : ℕ} [Fact p.Prime]
    {u v : ZMod (p ^ 2)} (hu : u.val % p = 0) :
    (p : ZMod (p ^ 2)) * Coding.pAryCarry p u v = 0 := by
  have hp : p.Prime := Fact.out
  have hlow0 : Coding.pAryLow p u = 0 := by rw [Coding.pAryLow_def]; exact hu
  have hnot : ¬ p ≤ Coding.pAryLow p u + Coding.pAryLow p v := by
    rw [hlow0, zero_add]
    exact not_le.mpr (Coding.pAryLow_lt hp.pos v)
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    have h := ZMod.natCast_self (p ^ 2)
    push_cast at h
    simpa [sq] using h
  simp only [Coding.pAryCarry_def, hnot, ↓reduceIte]
  push_cast
  calc (p : ZMod (p ^ 2)) * (0 + (if p ≤ Coding.pAryHigh p u + Coding.pAryHigh p v then
          (1 : ZMod (p ^ 2)) else 0) * (p : ZMod (p ^ 2)))
      = (if p ≤ Coding.pAryHigh p u + Coding.pAryHigh p v then (1 : ZMod (p ^ 2)) else 0) *
          ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by ring
    _ = 0 := by rw [hp2, mul_zero]

lemma mixedGrayMap_add_of_snd_mod_zero {p α₁ α₂ : ℕ} [Fact p.Prime]
    {w : MixedWord p α₁ α₂} (hw : ∀ k : Fin α₂, (w.2 k).val % p = 0)
    (v : MixedWord p α₁ α₂) :
    Coding.mixedGrayMap p α₁ α₂ (w + v) =
      Coding.mixedGrayMap p α₁ α₂ w + Coding.mixedGrayMap p α₁ α₂ v := by
  rw [mixedGrayMap_add_carry]
  congr 1
  ext k
  · simp
  · simp [mul_p_pAryCarry_eq_zero_of_mod (hw k)]

end GrayAddHelpers

/-! ### 1. Step-2 rank recurrence `r(H_p^{t₁, t₂+1}) = r(H_p^{t₁, t₂}) + 1` -/

section StepTwoRank

private def repStepTwo (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    (Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂) → ZMod p) →ₗ[ZMod p]
      (Fin (alpha1 p t₁ (t₂ + 1) + p * alpha2 p t₁ (t₂ + 1)) → ZMod p) where
  toFun v idx :=
    match (Coding.mixedGrayIndexEquiv p (alpha1 p t₁ (t₂ + 1)) (alpha2 p t₁ (t₂ + 1))).symm idx with
    | Sum.inl col' =>
      let bc := (stepTwoLeftEquiv p (alpha1 p t₁ t₂)).symm
        (finCongr (alpha1_succ_right p t₁ t₂ ht₁ ht₂) col')
      v (Coding.mixedGrayIndexEquiv p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂) (Sum.inl bc.2))
    | Sum.inr (col', j) =>
      let bc := (stepTwoRightEquiv p (alpha2 p t₁ t₂)).symm
        (finCongr (alpha2_succ_right p t₁ t₂ ht₁ ht₂) col')
      v (Coding.mixedGrayIndexEquiv p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂) (Sum.inr (bc.2, j)))
  map_add' u v := by
    ext idx
    dsimp only
    cases h : (Coding.mixedGrayIndexEquiv p (alpha1 p t₁ (t₂ + 1))
        (alpha2 p t₁ (t₂ + 1))).symm idx <;> simp [h]
  map_smul' a v := by
    ext idx
    dsimp only
    cases h : (Coding.mixedGrayIndexEquiv p (alpha1 p t₁ (t₂ + 1))
        (alpha2 p t₁ (t₂ + 1))).symm idx <;> simp [h]

private lemma repStepTwo_injective (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Function.Injective (repStepTwo p t₁ t₂ ht₁ ht₂) := by
  have hp : p.Prime := Fact.out
  intro u v huv
  ext idx
  obtain ⟨s, hs⟩ := (Coding.mixedGrayIndexEquiv p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)).surjective idx
  subst hs
  rcases s with c | ⟨c, j⟩
  · let col' := finCongr (alpha1_succ_right p t₁ t₂ ht₁ ht₂).symm
      (stepTwoLeftEquiv p (alpha1 p t₁ t₂) (⟨0, hp.pos⟩, c))
    let idx' := Coding.mixedGrayIndexEquiv p (alpha1 p t₁ (t₂ + 1))
      (alpha2 p t₁ (t₂ + 1)) (Sum.inl col')
    have h := congrFun huv idx'
    simpa [repStepTwo, col', idx'] using h
  · let col' := finCongr (alpha2_succ_right p t₁ t₂ ht₁ ht₂).symm
      (stepTwoRightEquiv p (alpha2 p t₁ t₂) (⟨0, hp.pos⟩, c))
    let idx' := Coding.mixedGrayIndexEquiv p (alpha1 p t₁ (t₂ + 1))
      (alpha2 p t₁ (t₂ + 1)) (Sum.inr (col', j))
    have h := congrFun huv idx'
    simpa [repStepTwo, col', idx'] using h

private lemma repStepTwo_mixedGrayMap (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (cd : (Fin t₁ → ZMod (p ^ 2)) × (Fin t₂ → ZMod p)) :
    let d' : Fin (t₂ + 1) → ZMod p := fun j ↦
      if hj : j.val < t₂ then cd.2 ⟨j.val, hj⟩ else 0
    repStepTwo p t₁ t₂ ht₁ ht₂
      (Coding.mixedGrayMap p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)
        (rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂ cd)) =
      Coding.mixedGrayMap p (alpha1 p t₁ (t₂ + 1)) (alpha2 p t₁ (t₂ + 1))
        (rowComboHomWith t₁ (t₂ + 1) (standardGenTuple p) ht₁ (Nat.succ_pos t₂) (cd.1, d')) := by
  intro d'
  ext idx
  obtain ⟨s, hs⟩ :=
    (Coding.mixedGrayIndexEquiv p (alpha1 p t₁ (t₂ + 1)) (alpha2 p t₁ (t₂ + 1))).surjective idx
  subst hs
  have hd_cast : (fun j : Fin t₂ ↦ d' j.castSucc) = cd.2 := by
    ext j; simp [d', j.isLt]
  have hd_last : d' (Fin.last t₂) = 0 := by simp [d']
  rcases s with col' | ⟨col', j⟩
  · let bc := (stepTwoLeftEquiv p (alpha1 p t₁ t₂)).symm
      (finCongr (alpha1_succ_right p t₁ t₂ ht₁ ht₂) col')
    have hcol' : col' = finCongr (alpha1_succ_right p t₁ t₂ ht₁ ht₂).symm
        (stepTwoLeftEquiv p (alpha1 p t₁ t₂) bc) := by
      simp [bc]
    simp only [repStepTwo, LinearMap.coe_mk, AddHom.coe_mk, Coding.mixedGrayMap_inl,
      Equiv.symm_apply_apply]
    conv_rhs =>
      rw [hcol', rowComboHomWith_succ_right_fst t₁ t₂ (standardGenTuple p) ht₁ ht₂
        (cd.1, d') bc.1 bc.2]
    dsimp only
    rw [hd_cast, hd_last, zero_mul, add_zero]
  · let bc := (stepTwoRightEquiv p (alpha2 p t₁ t₂)).symm
      (finCongr (alpha2_succ_right p t₁ t₂ ht₁ ht₂) col')
    have hcol' : col' = finCongr (alpha2_succ_right p t₁ t₂ ht₁ ht₂).symm
        (stepTwoRightEquiv p (alpha2 p t₁ t₂) bc) := by
      simp [bc]
    simp only [repStepTwo, LinearMap.coe_mk, AddHom.coe_mk, Coding.mixedGrayMap_inr,
      Equiv.symm_apply_apply]
    conv_rhs =>
      rw [hcol', rowComboHomWith_succ_right_snd t₁ t₂ (standardGenTuple p) ht₁ ht₂
        (cd.1, d') bc.1 bc.2]
    dsimp only
    rw [hd_cast, hd_last, ZMod.val_zero, Nat.cast_zero, zero_mul, add_zero]

private lemma mixedGrayMap_add_last_row (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (cd : (Fin t₁ → ZMod (p ^ 2)) × (Fin (t₂ + 1) → ZMod p)) :
    let d_pref : Fin (t₂ + 1) → ZMod p := fun j ↦
      if j.val < t₂ then cd.2 j else 0
    let d_last : Fin (t₂ + 1) → ZMod p := Pi.single (Fin.last t₂) (cd.2 (Fin.last t₂))
    let w_last : MixedWord p (alpha1 p t₁ (t₂ + 1)) (alpha2 p t₁ (t₂ + 1)) :=
      rowComboHomWith t₁ (t₂ + 1) (standardGenTuple p) ht₁ (Nat.succ_pos t₂) (0, d_last)
    Coding.mixedGrayMap p (alpha1 p t₁ (t₂ + 1)) (alpha2 p t₁ (t₂ + 1))
        (rowComboHomWith t₁ (t₂ + 1) (standardGenTuple p) ht₁ (Nat.succ_pos t₂) cd) =
      Coding.mixedGrayMap p (alpha1 p t₁ (t₂ + 1)) (alpha2 p t₁ (t₂ + 1))
          (rowComboHomWith t₁ (t₂ + 1) (standardGenTuple p) ht₁ (Nat.succ_pos t₂) (cd.1, d_pref)) +
        Coding.mixedGrayMap p (alpha1 p t₁ (t₂ + 1)) (alpha2 p t₁ (t₂ + 1)) w_last := by
  intro d_pref d_last w_last
  have hp : p.Prime := Fact.out
  have hsplit : cd = (cd.1, d_pref) + (0, d_last) := by
    ext j
    · simp
    · simp only [Prod.snd_add, Pi.add_apply, d_pref, d_last]
      by_cases hj : j.val < t₂
      · have hne : j ≠ Fin.last t₂ := by
          intro h; subst h; exact Nat.lt_irrefl t₂ hj
        simp [hj, Pi.single_eq_of_ne hne]
      · have hjlt : j.val < t₂ + 1 := j.isLt
        have heq : j = Fin.last t₂ := Fin.ext (by simp [Fin.val_last]; omega)
        subst heq; simp [Pi.single_eq_same]
  have hmod : ∀ col' : Fin (alpha2 p t₁ (t₂ + 1)), (w_last.2 col').val % p = 0 := by
    intro col'
    let bc := (stepTwoRightEquiv p (alpha2 p t₁ t₂)).symm
      (finCongr (alpha2_succ_right p t₁ t₂ ht₁ ht₂) col')
    have hcol' : col' = finCongr (alpha2_succ_right p t₁ t₂ ht₁ ht₂).symm
        (stepTwoRightEquiv p (alpha2 p t₁ t₂) bc) := by
      simp [bc]
    rw [hcol']
    dsimp only [w_last]
    rw [rowComboHomWith_succ_right_snd t₁ t₂ (standardGenTuple p) ht₁ ht₂]
    have h0 : rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂
        (0, fun j : Fin t₂ ↦ d_last j.castSucc) = 0 := by
      have hcast : (fun j : Fin t₂ ↦ d_last j.castSucc) = 0 := by
        ext j; simp [d_last, Fin.ne_of_lt (Fin.castSucc_lt_last j)]
      rw [hcast, Prod.mk_zero_zero, map_zero]
    rw [h0, Prod.snd_zero, Pi.zero_apply, zero_add]
    dsimp only [d_last]
    rw [Pi.single_eq_same]
    have hval : ((cd.2 (Fin.last t₂)).val : ZMod (p ^ 2)) *
        ((p : ZMod (p ^ 2)) * (bc.1.val : ZMod (p ^ 2))) =
        ((p * ((cd.2 (Fin.last t₂)).val * bc.1.val) : ℕ) : ZMod (p ^ 2)) := by
      push_cast; ring
    rw [hval, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by decide)),
      Nat.mul_mod_right]
  have hsum_word :
      rowComboHomWith t₁ (t₂ + 1) (standardGenTuple p) ht₁ (Nat.succ_pos t₂) cd =
        w_last + rowComboHomWith t₁ (t₂ + 1) (standardGenTuple p) ht₁ (Nat.succ_pos t₂)
          (cd.1, d_pref) := by
    conv_lhs => rw [hsplit, map_add, add_comm]
  rw [hsum_word, mixedGrayMap_add_of_snd_mod_zero hmod]
  exact add_comm _ _

private lemma lastRow_grayMap_eq_smul (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (lam : ZMod p) :
    let d_lam : Fin (t₂ + 1) → ZMod p := Pi.single (Fin.last t₂) lam
    let d_one : Fin (t₂ + 1) → ZMod p := Pi.single (Fin.last t₂) (1 : ZMod p)
    Coding.mixedGrayMap p (alpha1 p t₁ (t₂ + 1)) (alpha2 p t₁ (t₂ + 1))
      (rowComboHomWith t₁ (t₂ + 1) (standardGenTuple p) ht₁ (Nat.succ_pos t₂) (0, d_lam)) =
      lam • Coding.mixedGrayMap p (alpha1 p t₁ (t₂ + 1)) (alpha2 p t₁ (t₂ + 1))
        (rowComboHomWith t₁ (t₂ + 1) (standardGenTuple p) ht₁ (Nat.succ_pos t₂) (0, d_one)) := by
  intro d_lam d_one
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  ext idx
  obtain ⟨s, hs⟩ :=
    (Coding.mixedGrayIndexEquiv p (alpha1 p t₁ (t₂ + 1)) (alpha2 p t₁ (t₂ + 1))).surjective idx
  subst hs
  have h0 : ∀ (f : Fin (t₂ + 1) → ZMod p), (∀ j : Fin t₂, f j.castSucc = 0) →
      rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂
        (0, fun j : Fin t₂ ↦ f j.castSucc) = 0 := by
    intro f hf
    have hzero : ((0 : Fin t₁ → ZMod (p ^ 2)), fun j : Fin t₂ ↦ f j.castSucc) = 0 := by
      ext j <;> simp [hf]
    rw [hzero, map_zero]
  have hd_lam0 : ∀ j : Fin t₂, d_lam j.castSucc = 0 := fun j ↦ by
    simp [d_lam, Fin.ne_of_lt (Fin.castSucc_lt_last j)]
  have hd_one0 : ∀ j : Fin t₂, d_one j.castSucc = 0 := fun j ↦ by
    simp [d_one, Fin.ne_of_lt (Fin.castSucc_lt_last j)]
  rcases s with col' | ⟨col', j⟩
  · let bc := (stepTwoLeftEquiv p (alpha1 p t₁ t₂)).symm
      (finCongr (alpha1_succ_right p t₁ t₂ ht₁ ht₂) col')
    have hcol' : col' = finCongr (alpha1_succ_right p t₁ t₂ ht₁ ht₂).symm
        (stepTwoLeftEquiv p (alpha1 p t₁ t₂) bc) := by
      simp [bc]
    simp only [Pi.smul_apply, smul_eq_mul, Coding.mixedGrayMap_inl]
    rw [hcol', rowComboHomWith_succ_right_fst t₁ t₂ (standardGenTuple p) ht₁ ht₂,
      rowComboHomWith_succ_right_fst t₁ t₂ (standardGenTuple p) ht₁ ht₂,
      h0 d_lam hd_lam0, h0 d_one hd_one0, Prod.fst_zero, Pi.zero_apply, zero_add, zero_add]
    dsimp only [d_lam, d_one]
    rw [Pi.single_eq_same, Pi.single_eq_same, one_mul]
  · let bc := (stepTwoRightEquiv p (alpha2 p t₁ t₂)).symm
      (finCongr (alpha2_succ_right p t₁ t₂ ht₁ ht₂) col')
    have hcol' : col' = finCongr (alpha2_succ_right p t₁ t₂ ht₁ ht₂).symm
        (stepTwoRightEquiv p (alpha2 p t₁ t₂) bc) := by
      simp [bc]
    simp only [Pi.smul_apply, smul_eq_mul, Coding.mixedGrayMap_inr]
    rw [hcol', rowComboHomWith_succ_right_snd t₁ t₂ (standardGenTuple p) ht₁ ht₂,
      rowComboHomWith_succ_right_snd t₁ t₂ (standardGenTuple p) ht₁ ht₂,
      h0 d_lam hd_lam0, h0 d_one hd_one0, Prod.snd_zero, Pi.zero_apply, zero_add, zero_add]
    dsimp only [d_lam, d_one]
    rw [Pi.single_eq_same, Pi.single_eq_same, ZMod.val_one, Nat.cast_one, one_mul]
    have hmul_lam : (((lam.val : ZMod (p ^ 2)) *
        ((p : ZMod (p ^ 2)) * (bc.1.val : ZMod (p ^ 2))))) =
        (((lam * (bc.1.val : ZMod p)).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by
      have hk : ((lam * (bc.1.val : ZMod p)).val : ℕ) % p =
          (lam.val * bc.1.val) % p := by
        rw [ZMod.val_mul, ZMod.val_natCast_of_lt bc.1.isLt, Nat.mod_mod]
      have hdiv : (lam.val * bc.1.val) =
          p * ((lam.val * bc.1.val) / p) + (lam * (bc.1.val : ZMod p)).val := by
        have hlt : (lam * (bc.1.val : ZMod p)).val < p := ZMod.val_lt _
        have hmod : (lam.val * bc.1.val) % p = (lam * (bc.1.val : ZMod p)).val := by
          rw [← hk, Nat.mod_eq_of_lt hlt]
        rw [← hmod]
        exact (Nat.div_add_mod _ _).symm
      have hcast := congrArg (fun n : ℕ ↦ (n : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) hdiv
      push_cast at hcast
      have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
        have h := ZMod.natCast_self (p ^ 2)
        push_cast at h; simpa [sq] using h
      calc (lam.val : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (bc.1.val : ZMod (p ^ 2)))
          = ((lam.val : ZMod (p ^ 2)) * (bc.1.val : ZMod (p ^ 2))) * (p : ZMod (p ^ 2)) := by
              ring
        _ = (p : ZMod (p ^ 2)) * ((lam.val * bc.1.val / p : ℕ) : ZMod (p ^ 2)) *
              (p : ZMod (p ^ 2)) +
            ((lam * (bc.1.val : ZMod p)).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
              rw [hcast]; ring
        _ = ((lam * (bc.1.val : ZMod p)).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
              have : (p : ZMod (p ^ 2)) * ((lam.val * bc.1.val / p : ℕ) : ZMod (p ^ 2)) *
                  (p : ZMod (p ^ 2)) =
                  ((lam.val * bc.1.val / p : ℕ) : ZMod (p ^ 2)) *
                    ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by ring
              rw [this, hp2, mul_zero, zero_add]
    have hmul_1 : ((p : ZMod (p ^ 2)) * (bc.1.val : ZMod (p ^ 2))) =
        (((bc.1.val : ZMod p).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by
      rw [ZMod.val_natCast_of_lt bc.1.isLt]; ring
    rw [hmul_lam, hmul_1, carletGrayMap_mul_p_cast, carletGrayMap_mul_p_cast]

/-- Exact step-2 rank recurrence: for any prime `p` and `t₁, t₂ ≥ 1`,
`codeRank (ZMod p) (ghLinearCode p t₁ (t₂ + 1)) = codeRank (ZMod p) (ghLinearCode p t₁ t₂) + 1`. -/
theorem codeRank_ghLinearCode_succ_right {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Coding.codeRank (ZMod p) (ghLinearCode p t₁ (t₂ + 1)) =
      Coding.codeRank (ZMod p) (ghLinearCode p t₁ t₂) + 1 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let f := repStepTwo p t₁ t₂ ht₁ ht₂
  let d_one : Fin (t₂ + 1) → ZMod p := Pi.single (Fin.last t₂) (1 : ZMod p)
  let v_last := Coding.mixedGrayMap p (alpha1 p t₁ (t₂ + 1)) (alpha2 p t₁ (t₂ + 1))
    (rowComboHomWith t₁ (t₂ + 1) (standardGenTuple p) ht₁ (Nat.succ_pos t₂) (0, d_one))
  let S₁ := Submodule.span (ZMod p) (ghLinearCode p t₁ t₂)
  let S₂ : Submodule (ZMod p) (Fin (alpha1 p t₁ (t₂ + 1) + p * alpha2 p t₁ (t₂ + 1)) → ZMod p) :=
    Submodule.span (ZMod p) {v_last}
  have hspan_eq :
      Submodule.span (ZMod p) (ghLinearCode p t₁ (t₂ + 1)) =
        S₁.map f ⊔ S₂ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      rw [ghLinearCode_def, ghLinearCodeWith_def, ghAdditiveCodeWith_standard, Set.mem_image] at hx
      rcases hx with ⟨w, hw, rfl⟩
      rw [SetLike.mem_coe, ghAdditiveCode_def,
        ← range_rowComboHomWith t₁ (t₂ + 1) (standardGenTuple p) ht₁ (Nat.succ_pos t₂)] at hw
      obtain ⟨cd, rfl⟩ := hw
      rw [mixedGrayMap_add_last_row p t₁ t₂ ht₁ ht₂ cd]
      let cd₀ : (Fin t₁ → ZMod (p ^ 2)) × (Fin t₂ → ZMod p) := (cd.1, fun j ↦ cd.2 j.castSucc)
      have hrep : Coding.mixedGrayMap p (alpha1 p t₁ (t₂ + 1)) (alpha2 p t₁ (t₂ + 1))
          (rowComboHomWith t₁ (t₂ + 1) (standardGenTuple p) ht₁ (Nat.succ_pos t₂)
            (cd.1, fun j ↦ if j.val < t₂ then cd.2 j else 0)) =
          f (Coding.mixedGrayMap p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)
            (rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂ cd₀)) := by
        have hd_eq : (fun j : Fin (t₂ + 1) ↦ if j.val < t₂ then cd.2 j else 0) =
            fun j : Fin (t₂ + 1) ↦ if hj : j.val < t₂ then cd₀.2 ⟨j.val, hj⟩ else 0 := by
          ext j; split_ifs with hj <;> simp [cd₀]
        rw [hd_eq]
        exact (repStepTwo_mixedGrayMap p t₁ t₂ ht₁ ht₂ cd₀).symm
      rw [hrep, lastRow_grayMap_eq_smul p t₁ t₂ ht₁ ht₂]
      refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
      · refine Submodule.mem_map_of_mem (Submodule.subset_span ?_)
        rw [ghLinearCode_def, ghLinearCodeWith_def, ghAdditiveCodeWith_standard, ghAdditiveCode_def,
          ← range_rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂]
        exact ⟨_, ⟨cd₀, rfl⟩, rfl⟩
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · refine sup_le ?_ ?_
      · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
        intro x hx
        rw [ghLinearCode_def, ghLinearCodeWith_def, ghAdditiveCodeWith_standard,
          Set.mem_image] at hx
        rcases hx with ⟨w, hw, rfl⟩
        rw [SetLike.mem_coe, ghAdditiveCode_def,
          ← range_rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂] at hw
        obtain ⟨cd, rfl⟩ := hw
        rw [SetLike.mem_coe, Submodule.mem_comap, repStepTwo_mixedGrayMap]
        apply Submodule.subset_span
        rw [ghLinearCode_def, ghLinearCodeWith_def, ghAdditiveCodeWith_standard, ghAdditiveCode_def,
          ← range_rowComboHomWith t₁ (t₂ + 1) (standardGenTuple p) ht₁ (Nat.succ_pos t₂)]
        exact ⟨_, ⟨_, rfl⟩, rfl⟩
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        apply Submodule.subset_span
        rw [ghLinearCode_def, ghLinearCodeWith_def, ghAdditiveCodeWith_standard, ghAdditiveCode_def,
          ← range_rowComboHomWith t₁ (t₂ + 1) (standardGenTuple p) ht₁ (Nat.succ_pos t₂)]
        exact ⟨_, ⟨_, rfl⟩, rfl⟩
  have hd_one0 : ∀ j : Fin t₂, d_one j.castSucc = 0 := fun j ↦ by
    simp [d_one, Fin.ne_of_lt (Fin.castSucc_lt_last j)]
  have h0 : rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂
      (0, fun j : Fin t₂ ↦ d_one j.castSucc) = 0 := by
    have hzero : ((0 : Fin t₁ → ZMod (p ^ 2)), fun j : Fin t₂ ↦ d_one j.castSucc) = 0 := by
      ext j <;> simp [hd_one0]
    rw [hzero, map_zero]
  have hv_ne : v_last ≠ 0 := by
    intro hv0
    let c₀ : Fin (alpha1 p t₁ t₂) := ⟨0, alpha1_pos p t₁ t₂ hp.two_le⟩
    let col₁ := finCongr (alpha1_succ_right p t₁ t₂ ht₁ ht₂).symm
      (stepTwoLeftEquiv p (alpha1 p t₁ t₂) (⟨1, hp.one_lt⟩, c₀))
    let idx₁ := Coding.mixedGrayIndexEquiv p (alpha1 p t₁ (t₂ + 1))
      (alpha2 p t₁ (t₂ + 1)) (Sum.inl col₁)
    have h := congrFun hv0 idx₁
    dsimp only [v_last, idx₁] at h
    rw [Coding.mixedGrayMap_inl, Pi.zero_apply] at h
    dsimp only [col₁] at h
    rw [rowComboHomWith_succ_right_fst t₁ t₂ (standardGenTuple p) ht₁ ht₂, h0,
      Prod.fst_zero, Pi.zero_apply, zero_add] at h
    dsimp only [d_one] at h
    rw [Pi.single_eq_same, one_mul] at h
    simp at h
  have hnotmem : v_last ∉ S₁.map f := by
    rintro ⟨u, _, hu⟩
    let c₀ : Fin (alpha1 p t₁ t₂) := ⟨0, alpha1_pos p t₁ t₂ hp.two_le⟩
    let col₀ := finCongr (alpha1_succ_right p t₁ t₂ ht₁ ht₂).symm
      (stepTwoLeftEquiv p (alpha1 p t₁ t₂) (⟨0, hp.pos⟩, c₀))
    let col₁ := finCongr (alpha1_succ_right p t₁ t₂ ht₁ ht₂).symm
      (stepTwoLeftEquiv p (alpha1 p t₁ t₂) (⟨1, hp.one_lt⟩, c₀))
    let idx₀ := Coding.mixedGrayIndexEquiv p (alpha1 p t₁ (t₂ + 1))
      (alpha2 p t₁ (t₂ + 1)) (Sum.inl col₀)
    let idx₁ := Coding.mixedGrayIndexEquiv p (alpha1 p t₁ (t₂ + 1))
      (alpha2 p t₁ (t₂ + 1)) (Sum.inl col₁)
    have hf_eq : f u idx₀ = f u idx₁ := by
      simp only [f, repStepTwo, LinearMap.coe_mk, AddHom.coe_mk, idx₀, idx₁,
        Equiv.symm_apply_apply]
      simp only [col₀, col₁, finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
        Equiv.symm_apply_apply]
    rw [hu] at hf_eq
    have hv0 : v_last idx₀ = 0 := by
      dsimp only [v_last, idx₀]
      rw [Coding.mixedGrayMap_inl]
      dsimp only [col₀]
      rw [rowComboHomWith_succ_right_fst t₁ t₂ (standardGenTuple p) ht₁ ht₂, h0]
      simp [d_one]
    have hv1 : v_last idx₁ = 1 := by
      dsimp only [v_last, idx₁]
      rw [Coding.mixedGrayMap_inl]
      dsimp only [col₁]
      rw [rowComboHomWith_succ_right_fst t₁ t₂ (standardGenTuple p) ht₁ ht₂, h0]
      simp [d_one]
    rw [hv0, hv1] at hf_eq
    exact zero_ne_one hf_eq
  have hdisj : Disjoint (S₁.map f) S₂ := by
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    rw [Submodule.mem_span_singleton] at hx2
    rcases hx2 with ⟨a, rfl⟩
    by_cases ha : a = 0
    · simp [ha]
    · exfalso
      apply hnotmem
      have hsmul : a⁻¹ • (a • v_last) ∈ S₁.map f := Submodule.smul_mem _ a⁻¹ hx1
      rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at hsmul
  have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq (S₁.map f) S₂
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hdim_sum
  have hdim_S2 : Module.finrank (ZMod p) S₂ = 1 := finrank_span_singleton hv_ne
  have hdim_map : Module.finrank (ZMod p) (S₁.map f) = Module.finrank (ZMod p) S₁ :=
    (Submodule.equivMapOfInjective f (repStepTwo_injective p t₁ t₂ ht₁ ht₂) S₁).finrank_eq.symm
  rw [Coding.codeRank_def, Coding.codeRank_def]
  change Module.finrank (ZMod p) (Submodule.span (ZMod p) (ghLinearCode p t₁ (t₂ + 1))) =
    Module.finrank (ZMod p) S₁ + 1
  rw [hspan_eq]
  omega

end StepTwoRank

/-! ### 2. Combinatorics for ternary carry polynomials and matrix column surjectivity -/

section TernaryChooseHelpers

/-- Ordered pairs `p.1 < p.2` in `Fin t`. -/
abbrev FinPairs (t : ℕ) : Type :=
  {p : Fin t × Fin t // p.1 < p.2}

/-- Ordered triples `q.1 < q.2.1 < q.2.2` in `Fin t`. -/
abbrev FinTriples (t : ℕ) : Type :=
  {q : Fin t × Fin t × Fin t // q.1 < q.2.1 ∧ q.2.1 < q.2.2}

/-- Equivalence splitting `FinPairs (m + 1)` into `FinPairs m` and pairs ending at `m`. -/
def finPairsSuccEquiv (m : ℕ) : FinPairs (m + 1) ≃ FinPairs m ⊕ Fin m where
  toFun p :=
    if h : p.1.2.val < m then
      Sum.inl ⟨(⟨p.1.1.val, Nat.lt_trans p.2 h⟩, ⟨p.1.2.val, h⟩), p.2⟩
    else
      Sum.inr ⟨p.1.1.val, by
        have h1 := p.2; have h2 := p.1.2.isLt; exact Nat.lt_of_lt_of_le h1 (by omega)⟩
  invFun
    | Sum.inl p => ⟨(p.1.1.castSucc, p.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr p.2⟩
    | Sum.inr i => ⟨(i.castSucc, Fin.last m), Fin.castSucc_lt_last i⟩
  left_inv p := by
    rcases p with ⟨⟨i, j⟩, hij⟩
    dsimp only
    split_ifs with hj
    · rfl
    · have hjlt := j.isLt
      have hjeq : j = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
      ext <;> simp [hjeq]
  right_inv
    | Sum.inl ⟨⟨i, j⟩, hij⟩ => by simp [j.isLt]
    | Sum.inr i => by simp [Fin.val_last]

/-- Equivalence splitting `FinTriples (m + 1)` into `FinTriples m` and triples ending at `m`. -/
def finTriplesSuccEquiv (m : ℕ) : FinTriples (m + 1) ≃ FinTriples m ⊕ FinPairs m where
  toFun q :=
    if h : q.1.2.2.val < m then
      Sum.inl
        ⟨(⟨q.1.1.val, Nat.lt_trans q.2.1 (Nat.lt_trans q.2.2 h)⟩,
          ⟨q.1.2.1.val, Nat.lt_trans q.2.2 h⟩,
          ⟨q.1.2.2.val, h⟩),
          q.2.1, q.2.2⟩
    else
      Sum.inr
        ⟨(⟨q.1.1.val, Nat.lt_of_lt_of_le q.2.1 (by have := q.1.2.2.isLt; have := q.2.2; omega)⟩,
          ⟨q.1.2.1.val, Nat.lt_of_lt_of_le q.2.2 (by have := q.1.2.2.isLt; omega)⟩),
          q.2.1⟩
  invFun
    | Sum.inl q =>
      ⟨(q.1.1.castSucc, q.1.2.1.castSucc, q.1.2.2.castSucc),
        Fin.castSucc_lt_castSucc_iff.mpr q.2.1,
        Fin.castSucc_lt_castSucc_iff.mpr q.2.2⟩
    | Sum.inr p =>
      ⟨(p.1.1.castSucc, p.1.2.castSucc, Fin.last m),
        Fin.castSucc_lt_castSucc_iff.mpr p.2,
        Fin.castSucc_lt_last p.1.2⟩
  left_inv q := by
    rcases q with ⟨⟨i, j, k⟩, hij, hjk⟩
    dsimp only
    split_ifs with hk
    · rfl
    · have hklt := k.isLt
      have hkeq : k = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
      ext <;> simp [hkeq]
  right_inv
    | Sum.inl ⟨⟨i, j, k⟩, hij, hjk⟩ => by simp [k.isLt]
    | Sum.inr ⟨⟨i, j⟩, hij⟩ => by simp [Fin.val_last]

/-- Cardinality of `FinPairs m` is `Nat.choose m 2`. -/
lemma card_finPairs (m : ℕ) : Fintype.card (FinPairs m) = Nat.choose m 2 := by
  induction m with
  | zero => simp [FinPairs]
  | succ m ih =>
    rw [Fintype.card_congr (finPairsSuccEquiv m), Fintype.card_sum, Fintype.card_fin, ih,
      Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Cardinality of `FinTriples m` is `Nat.choose m 3`. -/
lemma card_finTriples (m : ℕ) : Fintype.card (FinTriples m) = Nat.choose m 3 := by
  induction m with
  | zero => simp [FinTriples]
  | succ m ih =>
    rw [Fintype.card_congr (finTriplesSuccEquiv m), Fintype.card_sum, card_finPairs, ih,
      Nat.choose_succ_succ, add_comm]

lemma natCast_choose_add_two_zmod3 (a b : ℕ) :
    ((Nat.choose (a + b) 2 : ℕ) : ZMod 3) =
      (Nat.choose a 2 : ZMod 3) + (a : ZMod 3) * (b : ZMod 3) + (Nat.choose b 2 : ZMod 3) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    rw [ih, Nat.choose_succ_succ b 1, Nat.choose_one_right]
    push_cast
    ring

lemma natCast_choose_add_three_zmod3 (a b : ℕ) :
    ((Nat.choose (a + b) 3 : ℕ) : ZMod 3) =
      (Nat.choose a 3 : ZMod 3) + (Nat.choose a 2 : ZMod 3) * (b : ZMod 3) +
        (a : ZMod 3) * (Nat.choose b 2 : ZMod 3) + (Nat.choose b 3 : ZMod 3) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ]
    push_cast
    rw [ih, natCast_choose_add_two_zmod3, Nat.choose_succ_succ b 2, Nat.choose_succ_succ b 1,
      Nat.choose_one_right]
    push_cast
    ring

lemma natCast_div_three_eq_choose (n : ℕ) :
    ((n / 3 : ℕ) : ZMod 3) = (Nat.choose n 3 : ZMod 3) := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | n + 3 =>
    have hdiv : (n + 3) / 3 = n / 3 + 1 := by omega
    rw [hdiv]
    push_cast
    rw [natCast_div_three_eq_choose n]
    rw [Nat.choose_succ_succ (n + 2) 2, Nat.choose_succ_succ (n + 1) 2,
      Nat.choose_succ_succ (n + 1) 1, Nat.choose_succ_succ n 2,
      Nat.choose_succ_succ n 1, Nat.choose_one_right, Nat.choose_one_right]
    push_cast
    have h3 : (3 : ZMod 3) = 0 := by decide
    calc (Nat.choose n 3 : ZMod 3) + 1
        = (Nat.choose n 3 : ZMod 3) + (3 : ZMod 3) * (Nat.choose n 2 : ZMod 3) +
            (3 : ZMod 3) * (n : ZMod 3) + 1 := by rw [h3]; ring
      _ = (n : ZMod 3) + 1 + ((n : ZMod 3) + (Nat.choose n 2 : ZMod 3)) +
            ((n : ZMod 3) + (Nat.choose n 2 : ZMod 3) +
              ((Nat.choose n 2 : ZMod 3) + (Nat.choose n 3 : ZMod 3))) := by ring

lemma natCast_mod_nine_div_three (n : ℕ) :
    (((n % 9) / 3 : ℕ) : ZMod 3) = ((n / 3 : ℕ) : ZMod 3) := by
  have hdiv : n / 3 = 3 * (n / 9) + (n % 9) / 3 := by omega
  rw [hdiv]
  push_cast
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3, zero_mul, zero_add]

lemma choose_sum_two_zmod3 :
    ∀ (n : ℕ) (f : Fin n → ℕ),
      ((Nat.choose (∑ i : Fin n, f i) 2 : ℕ) : ZMod 3) =
        (∑ i : Fin n, (Nat.choose (f i) 2 : ZMod 3)) +
          ∑ p : FinPairs n, (f p.1.1 : ZMod 3) * (f p.1.2 : ZMod 3)
  | 0, _ => by simp [FinPairs]
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc, natCast_choose_add_two_zmod3, choose_sum_two_zmod3 m]
    have hsum1 :
        ∑ i : Fin (m + 1), (Nat.choose (f i) 2 : ZMod 3) =
          (∑ i : Fin m, (Nat.choose (f i.castSucc) 2 : ZMod 3)) +
            (Nat.choose (f (Fin.last m)) 2 : ZMod 3) := Fin.sum_univ_castSucc _
    have hsum2 :
        ∑ p : FinPairs (m + 1), (f p.1.1 : ZMod 3) * (f p.1.2 : ZMod 3) =
          (∑ p : FinPairs m, (f p.1.1.castSucc : ZMod 3) * (f p.1.2.castSucc : ZMod 3)) +
            ∑ i : Fin m, (f i.castSucc : ZMod 3) * (f (Fin.last m) : ZMod 3) := by
      rw [← Equiv.sum_comp (finPairsSuccEquiv m).symm, Fintype.sum_sum_type]
      rfl
    rw [hsum1, hsum2]
    simp only [Nat.cast_sum, Finset.sum_mul]
    ring

lemma choose_sum_three_zmod3 :
    ∀ (n : ℕ) (f : Fin n → ℕ),
      ((Nat.choose (∑ i : Fin n, f i) 3 : ℕ) : ZMod 3) =
        (∑ i : Fin n, (Nat.choose (f i) 3 : ZMod 3)) +
          (∑ p : FinPairs n,
            ((Nat.choose (f p.1.1) 2 : ZMod 3) * (f p.1.2 : ZMod 3) +
              (f p.1.1 : ZMod 3) * (Nat.choose (f p.1.2) 2 : ZMod 3))) +
          ∑ q : FinTriples n,
            (f q.1.1 : ZMod 3) * (f q.1.2.1 : ZMod 3) * (f q.1.2.2 : ZMod 3)
  | 0, _ => by simp [FinPairs, FinTriples]
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc, natCast_choose_add_three_zmod3, choose_sum_three_zmod3 m,
      choose_sum_two_zmod3 m]
    have h1 :
        ∑ i : Fin (m + 1), (Nat.choose (f i) 3 : ZMod 3) =
          (∑ i : Fin m, (Nat.choose (f i.castSucc) 3 : ZMod 3)) +
            (Nat.choose (f (Fin.last m)) 3 : ZMod 3) := Fin.sum_univ_castSucc _
    have h2 :
        ∑ p : FinPairs (m + 1),
            ((Nat.choose (f p.1.1) 2 : ZMod 3) * (f p.1.2 : ZMod 3) +
              (f p.1.1 : ZMod 3) * (Nat.choose (f p.1.2) 2 : ZMod 3)) =
          (∑ p : FinPairs m,
            ((Nat.choose (f p.1.1.castSucc) 2 : ZMod 3) * (f p.1.2.castSucc : ZMod 3) +
              (f p.1.1.castSucc : ZMod 3) * (Nat.choose (f p.1.2.castSucc) 2 : ZMod 3))) +
            ∑ i : Fin m,
              ((Nat.choose (f i.castSucc) 2 : ZMod 3) * (f (Fin.last m) : ZMod 3) +
                (f i.castSucc : ZMod 3) * (Nat.choose (f (Fin.last m)) 2 : ZMod 3)) := by
      rw [← Equiv.sum_comp (finPairsSuccEquiv m).symm, Fintype.sum_sum_type]
      rfl
    have h3 :
        ∑ q : FinTriples (m + 1),
            (f q.1.1 : ZMod 3) * (f q.1.2.1 : ZMod 3) * (f q.1.2.2 : ZMod 3) =
          (∑ q : FinTriples m,
            (f q.1.1.castSucc : ZMod 3) * (f q.1.2.1.castSucc : ZMod 3) *
              (f q.1.2.2.castSucc : ZMod 3)) +
            ∑ p : FinPairs m,
              (f p.1.1.castSucc : ZMod 3) * (f p.1.2.castSucc : ZMod 3) *
                (f (Fin.last m) : ZMod 3) := by
      rw [← Equiv.sum_comp (finTriplesSuccEquiv m).symm, Fintype.sum_sum_type]
      rfl
    rw [h1, h2, h3]
    simp only [Nat.cast_sum, Finset.sum_mul, Finset.sum_add_distrib, add_mul]
    ring

lemma choose_mul_two_zmod3 (u a : Fin 3) :
    (Nat.choose (u.val * a.val) 2 : ZMod 3) =
      (2 : ZMod 3) * (u.val : ZMod 3) ^ 2 * (a.val : ZMod 3) ^ 2 +
        (u.val : ZMod 3) * (a.val : ZMod 3) := by
  fin_cases u <;> fin_cases a <;> decide

lemma choose_mul_three_zmod3 (u a : Fin 3) :
    (Nat.choose (u.val * a.val) 3 : ZMod 3) =
      ((2 : ZMod 3) * (u.val : ZMod 3) ^ 2 + (u.val : ZMod 3)) *
        ((2 : ZMod 3) * (a.val : ZMod 3) ^ 2 + (a.val : ZMod 3)) := by
  fin_cases u <;> fin_cases a <;> decide

lemma genMatrixLeft_one_surj {p : ℕ} [Fact p.Prime] :
    ∀ (t₁ : ℕ) (_ht₁ : 1 ≤ t₁) (z : Fin t₁ → ZMod p),
      ∃ col : Fin (alpha1 p t₁ 1),
        ∀ i : Fin t₁, genMatrixLeft p t₁ 1 ⟨i.val + 1, by omega⟩ col = z i
  | 0, ht₁, _ => absurd ht₁ (by omega)
  | 1, _, z => by
    have hp : p.Prime := Fact.out
    have : NeZero p := ⟨hp.ne_zero⟩
    let b : Fin p := ⟨(z 0).val, ZMod.val_lt _⟩
    refine ⟨(finCongr (alpha1_one_one p)).symm b, fun i ↦ ?_⟩
    fin_cases i
    simp [genMatrixLeft_def, genMatrixLeftWith_one_one, baseLeftMatrix_apply, b]
  | m + 2, _, z => by
    have hp : p.Prime := Fact.out
    have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨c, hc⟩ := genMatrixLeft_one_surj (m + 1) (by omega) (fun i ↦ z i.castSucc)
    let b : Fin p := ⟨(z (Fin.last (m + 1))).val, ZMod.val_lt _⟩
    refine ⟨finCongr (alpha1_succ_left p (m + 1) 1 (by omega) le_rfl).symm
      (stepOneLeftEquiv p (alpha1 p (m + 1) 1) (b, c)), fun i ↦ ?_⟩
    by_cases hi : i.val < m + 1
    · have hstep := genMatrixLeftWith_stepOne_row p (m + 1) (standardGenTuple p) (by omega)
        ⟨i.val + 1, by omega⟩ b c
      rw [← genMatrixLeft_def, ← genMatrixLeft_def] at hstep
      simpa using hstep.trans (hc ⟨i.val, hi⟩)
    · have hilt := i.isLt
      have heq : i = Fin.last (m + 1) := Fin.ext (by simp [Fin.val_last]; omega)
      subst heq
      have hstep := genMatrixLeftWith_stepOne_last p (m + 1) (standardGenTuple p) (by omega) b c
      rw [← genMatrixLeft_def] at hstep
      simpa [Fin.val_last, b, ZMod.natCast_zmod_val] using hstep

lemma genMatrixRight_one_mod_surj {p : ℕ} [Fact p.Prime] :
    ∀ (t₁ : ℕ) (_ht₁ : 1 ≤ t₁) (y : Fin t₁ → ZMod p), y ≠ 0 →
      ∃ col : Fin (alpha2 p t₁ 1),
        ∀ i : Fin t₁,
          ((genMatrixRight p t₁ 1 ⟨i.val + 1, by omega⟩ col).val : ZMod p) = y i
  | 0, ht₁, _, _ => absurd ht₁ (by omega)
  | 1, _, y, hy => by
    have hp : p.Prime := Fact.out
    have : NeZero p := ⟨hp.ne_zero⟩
    have hy0 : y 0 ≠ 0 := fun h0 ↦ hy (funext fun i ↦ by fin_cases i; exact h0)
    have hval_pos : 0 < (y 0).val := Nat.pos_of_ne_zero fun h0 ↦ hy0 ((ZMod.val_eq_zero _).mp h0)
    let k : Fin (p - 1) := ⟨(y 0).val - 1, by have := ZMod.val_lt (y 0); omega⟩
    refine ⟨(finCongr (alpha2_one_one p)).symm k, fun i ↦ ?_⟩
    fin_cases i
    simp only [genMatrixRight_def, genMatrixRightWith_one_one, baseRightMatrix_apply,
      zero_add, Nat.one_ne_zero, ↓reduceIte, Equiv.apply_symm_apply, standardGenTuple_apply]
    have hlt : k.val + 1 < p ^ 2 := by
      have hk := k.isLt
      have hsq : p ≤ p ^ 2 := Nat.le_self_pow (by decide) p
      omega
    rw [ZMod.val_natCast_of_lt hlt]
    have hk_eq : k.val + 1 = (y 0).val := by simp [k]; omega
    rw [hk_eq, ZMod.natCast_zmod_val]
    rfl
  | m + 2, _, y, hy => by
    have hp : p.Prime := Fact.out
    have : NeZero p := ⟨hp.ne_zero⟩
    let y' : Fin (m + 1) → ZMod p := fun i ↦ y i.castSucc
    by_cases hy' : y' = 0
    · have hylast : y (Fin.last (m + 1)) ≠ 0 := by
        intro h0
        apply hy
        ext i
        by_cases hi : i.val < m + 1
        · exact congrFun hy' ⟨i.val, hi⟩
        · have hilt := i.isLt
          have heq : i = Fin.last (m + 1) := Fin.ext (by simp [Fin.val_last]; omega)
          subst heq; exact h0
      have hval_pos : 0 < (y (Fin.last (m + 1))).val :=
        Nat.pos_of_ne_zero fun h0 ↦ hylast ((ZMod.val_eq_zero _).mp h0)
      let b : Fin (p - 1) :=
        ⟨(y (Fin.last (m + 1))).val - 1, by
          have := ZMod.val_lt (y (Fin.last (m + 1))); omega⟩
      let c : Fin (alpha1 p (m + 1) 1) := ⟨0, alpha1_pos p (m + 1) 1 hp.two_le⟩
      refine ⟨finCongr (alpha2_succ_left p (m + 1) 1 (by omega) le_rfl).symm
        (stepOneRightEquiv p (alpha1 p (m + 1) 1) (alpha2 p (m + 1) 1) (Sum.inl (b, c))),
        fun i ↦ ?_⟩
      by_cases hi : i.val < m + 1
      · have hstep := genMatrixRightWith_stepOne_row_inl p (m + 1) (standardGenTuple p)
          (by omega) ⟨i.val + 1, by omega⟩ b c
        rw [← genMatrixRight_def, ← genMatrixLeft_def] at hstep
        have hrow :
            genMatrixRight p (m + 2) 1 ⟨i.val + 1, by omega⟩
              (finCongr (alpha2_succ_left p (m + 1) 1 (by omega) le_rfl).symm
                (stepOneRightEquiv p (alpha1 p (m + 1) 1) (alpha2 p (m + 1) 1) (Sum.inl (b, c)))) =
              liftMulP p (genMatrixLeft p (m + 1) 1 ⟨i.val + 1, by omega⟩ c) := by
          convert hstep using 2
        rw [hrow, liftMulP_apply]
        have hlt : p * (genMatrixLeft p (m + 1) 1 ⟨i.val + 1, by omega⟩ c).val < p ^ 2 := by
          have := ZMod.val_lt (genMatrixLeft p (m + 1) 1 ⟨i.val + 1, by omega⟩ c)
          nlinarith [hp.pos]
        rw [← Nat.cast_mul, ZMod.val_natCast_of_lt hlt]
        push_cast
        rw [ZMod.natCast_self, zero_mul]
        exact (congrFun hy' ⟨i.val, hi⟩).symm
      · have hilt := i.isLt
        have heq : i = Fin.last (m + 1) := Fin.ext (by simp [Fin.val_last]; omega)
        subst heq
        have hstep := genMatrixRightWith_stepOne_last_inl p (m + 1) (standardGenTuple p)
          (by omega) b c
        rw [← genMatrixRight_def] at hstep
        have hrow :
            genMatrixRight p (m + 2) 1 ⟨(Fin.last (m + 1)).val + 1, by omega⟩
              (finCongr (alpha2_succ_left p (m + 1) 1 (by omega) le_rfl).symm
                (stepOneRightEquiv p (alpha1 p (m + 1) 1) (alpha2 p (m + 1) 1) (Sum.inl (b, c)))) =
              ((b.val + 1 : ℕ) : ZMod (p ^ 2)) := by
          convert hstep using 2
          ext; simp [Fin.val_last]
        rw [hrow]
        have hlt : b.val + 1 < p ^ 2 := by
          have hb := b.isLt; have hsq : p ≤ p ^ 2 := Nat.le_self_pow (by decide) p; omega
        rw [ZMod.val_natCast_of_lt hlt]
        have hb_eq : b.val + 1 = (y (Fin.last (m + 1))).val := by simp [b]; omega
        rw [hb_eq, ZMod.natCast_zmod_val]
    · obtain ⟨c, hc⟩ := genMatrixRight_one_mod_surj (m + 1) (by omega) y' hy'
      let b : Fin (p ^ 2) := ⟨(y (Fin.last (m + 1))).val,
        Nat.lt_of_lt_of_le (ZMod.val_lt _) (Nat.le_self_pow (by decide) p)⟩
      refine ⟨finCongr (alpha2_succ_left p (m + 1) 1 (by omega) le_rfl).symm
        (stepOneRightEquiv p (alpha1 p (m + 1) 1) (alpha2 p (m + 1) 1) (Sum.inr (b, c))),
        fun i ↦ ?_⟩
      by_cases hi : i.val < m + 1
      · have hstep := genMatrixRightWith_stepOne_row_inr p (m + 1) (standardGenTuple p)
          (by omega) ⟨i.val + 1, by omega⟩ b c
        rw [← genMatrixRight_def, ← genMatrixRight_def] at hstep
        have hrow :
            genMatrixRight p (m + 2) 1 ⟨i.val + 1, by omega⟩
              (finCongr (alpha2_succ_left p (m + 1) 1 (by omega) le_rfl).symm
                (stepOneRightEquiv p (alpha1 p (m + 1) 1) (alpha2 p (m + 1) 1) (Sum.inr (b, c)))) =
              genMatrixRight p (m + 1) 1 ⟨i.val + 1, by omega⟩ c := by
          convert hstep using 2
        rw [hrow]
        exact hc ⟨i.val, hi⟩
      · have hilt := i.isLt
        have heq : i = Fin.last (m + 1) := Fin.ext (by simp [Fin.val_last]; omega)
        subst heq
        have hstep := genMatrixRightWith_stepOne_last_inr p (m + 1) (standardGenTuple p)
          (by omega) b c
        rw [← genMatrixRight_def] at hstep
        have hrow :
            genMatrixRight p (m + 2) 1 ⟨(Fin.last (m + 1)).val + 1, by omega⟩
              (finCongr (alpha2_succ_left p (m + 1) 1 (by omega) le_rfl).symm
                (stepOneRightEquiv p (alpha1 p (m + 1) 1) (alpha2 p (m + 1) 1) (Sum.inr (b, c)))) =
              (b.val : ZMod (p ^ 2)) := by
          convert hstep using 2
          ext; simp [Fin.val_last]
        rw [hrow, ZMod.val_natCast_of_lt b.isLt]
        simp [b]

end TernaryChooseHelpers

end Papers.arxiv_2203_15657
