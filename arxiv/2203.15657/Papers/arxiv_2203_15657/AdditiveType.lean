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

public import Papers.arxiv_2203_15657.RowCombinations

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Injectivity of Row Combinations, Generator Row Orders, and Additive Type

This module establishes the left-kernel characterization and injectivity of `rowComboHomWith` for
valid generator tuples `a`, verifies the exact additive orders ($p$ and $p^2$) of the rows of
$A_{p, a}^{t_1, t_2}$, and proves Proposition 3.1 giving the additive type
$(\alpha_1, \alpha_2; t_1, t_2)$ and cardinality $p^{2t_1 + t_2}$ of
$\mathcal{H}_{p, a}^{t_1, t_2}$, $\mathcal{H}_p^{t_1, t_2}$, $H_{p, a}^{t_1, t_2}$, and
$H_p^{t_1, t_2}$.

## Main declarations

* `rowComboHomWith_eq_zero_left_iff`, `rowComboHomWith_injective`.
* `addOrderOf_genRowWith_order_p`, `addOrderOf_genRowWith_order_sq`,
  `addOrderOf_genRow_order_p`, `addOrderOf_genRow_order_sq`.
* `ghAdditiveCodeWithEquiv`, `hasCodeType_ghAdditiveCodeWith`, `hasCodeType_ghAdditiveCode`,
  `natCard_ghAdditiveCodeWith`, `natCard_ghAdditiveCode`, `natCard_ghLinearCode`,
  `natCard_ghLinearCodeWith`.

## Source correspondence

* `arXiv:2203.15657v1`:
  * Section 3 (paragraph on row orders, Proposition 3.1, Eq. (9)):
    `addOrderOf_genRow_order_p`, `addOrderOf_genRow_order_sq`, `hasCodeType_ghAdditiveCode`,
    `natCard_ghAdditiveCode`, `natCard_ghLinearCode`.
  * Section 4:
    `rowComboHomWith_eq_zero_left_iff`, `rowComboHomWith_injective`,
    `addOrderOf_genRowWith_order_p`, `addOrderOf_genRowWith_order_sq`,
    `hasCodeType_ghAdditiveCodeWith`, `natCard_ghAdditiveCodeWith`, `natCard_ghLinearCodeWith`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_15657

open Finset Function

section AdditiveTypeTheorem

/-- Left-block vanishing characterization: `(rowComboHomWith t₁ t₂ a ht₁ ht₂ cd).1 = 0` holds
if and only if every `cd.1 i` is divisible by `p` (i.e. `(cd.1 i).val % p = 0`) and `cd.2 = 0`. -/
theorem rowComboHomWith_eq_zero_left_iff {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (a : Fin (p - 1) → ZMod (p ^ 2)) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (cd : (Fin t₁ → ZMod (p ^ 2)) × (Fin t₂ → ZMod p)) :
    (rowComboHomWith t₁ t₂ a ht₁ ht₂ cd).1 = 0 ↔
      (∀ i : Fin t₁, (cd.1 i).val % p = 0) ∧ cd.2 = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro hleft
    induction t₂, ht₂ using Nat.le_induction with
    | base =>
      induction t₁, ht₁ using Nat.le_induction with
      | base =>
        have hl0 := congrFun hleft ⟨0, alpha1_pos p 1 1 hp.two_le⟩
        have hl1 := congrFun hleft ⟨1, by rw [alpha1_one_one]; exact hp.one_lt⟩
        rw [rowComboHomWith_fst] at hl0 hl1
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, ↓reduceIte,
          Finset.sum_singleton, genMatrixLeftWith_one_one, baseLeftMatrix_apply,
          Nat.one_ne_zero, Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, mul_one,
          Pi.zero_apply] at hl0 hl1
        have hd : cd.2 0 = 0 := hl0
        have hc0_mod : ((cd.1 0).val : ZMod p) = 0 := by
          rw [hd, add_zero] at hl1
          exact hl1
        refine ⟨fun i ↦ ?_, funext fun j ↦ ?_⟩
        · have hi0 : i = 0 := Subsingleton.elim i 0
          subst hi0
          rw [← ZMod.val_natCast p (cd.1 0).val, hc0_mod, ZMod.val_zero]
        · fin_cases j; exact hd
      | succ t₁ ht₁ ih₁ =>
        let c_prev : Fin t₁ → ZMod (p ^ 2) := fun i ↦ cd.1 i.castSucc
        let c_last : ZMod (p ^ 2) := cd.1 (Fin.last t₁)
        let colL (b : Fin p) (c : Fin (alpha1 p t₁ 1)) : Fin (alpha1 p (t₁ + 1) 1) :=
          finCongr (alpha1_succ_left p t₁ 1 ht₁ le_rfl).symm
            (stepOneLeftEquiv p (alpha1 p t₁ 1) (b, c))
        let b0 : Fin p := ⟨0, hp.pos⟩
        let b1 : Fin p := ⟨1, hp.one_lt⟩
        let c0 : Fin (alpha1 p t₁ 1) := ⟨0, alpha1_pos p t₁ 1 hp.two_le⟩
        have h0 := congrFun hleft (colL b0 c0)
        have h1 := congrFun hleft (colL b1 c0)
        rw [rowComboHomWith_succ_left_one_fst (ht₁ := ht₁)] at h0 h1
        simp only [b0, b1, Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one,
          Pi.zero_apply] at h0 h1
        have hcast0 : (c_last.val : ZMod p) = 0 := by rw [h0, zero_add] at h1; exact h1
        have hprev : (rowComboHomWith t₁ 1 a ht₁ le_rfl (c_prev, cd.2)).1 = 0 := by
          ext col
          have hl := congrFun hleft (colL b0 col)
          rw [rowComboHomWith_succ_left_one_fst (ht₁ := ht₁)] at hl
          simpa [b0] using hl
        obtain ⟨hc_prev, hd_eq⟩ := ih₁ (c_prev, cd.2) hprev
        refine ⟨fun i ↦ Fin.lastCases ?_ hc_prev i, hd_eq⟩
        rw [← ZMod.val_natCast p c_last.val, hcast0, ZMod.val_zero]
    | succ t₂ ht₂ ih₂ =>
      let d_prev : Fin t₂ → ZMod p := fun j ↦ cd.2 j.castSucc
      let d_last : ZMod p := cd.2 (Fin.last t₂)
      let colL (b : Fin p) (c : Fin (alpha1 p t₁ t₂)) : Fin (alpha1 p t₁ (t₂ + 1)) :=
        finCongr (alpha1_succ_right p t₁ t₂ ht₁ ht₂).symm
          (stepTwoLeftEquiv p (alpha1 p t₁ t₂) (b, c))
      let b0 : Fin p := ⟨0, hp.pos⟩
      let b1 : Fin p := ⟨1, hp.one_lt⟩
      let c0 : Fin (alpha1 p t₁ t₂) := ⟨0, alpha1_pos p t₁ t₂ hp.two_le⟩
      have h0 := congrFun hleft (colL b0 c0)
      have h1 := congrFun hleft (colL b1 c0)
      rw [rowComboHomWith_succ_right_fst (ht₁ := ht₁) (ht₂ := ht₂)] at h0 h1
      simp only [b0, b1, Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one,
        Pi.zero_apply] at h0 h1
      have hd_last : d_last = 0 := by rw [h0, zero_add] at h1; exact h1
      have hprev : (rowComboHomWith t₁ t₂ a ht₁ ht₂ (cd.1, d_prev)).1 = 0 := by
        ext col
        have hl := congrFun hleft (colL b0 col)
        rw [rowComboHomWith_succ_right_fst (ht₁ := ht₁) (ht₂ := ht₂)] at hl
        simpa [b0] using hl
      obtain ⟨hc_eq, hd_prev⟩ := ih₂ (cd.1, d_prev) hprev
      refine ⟨hc_eq, funext fun j ↦ Fin.lastCases hd_last ?_ j⟩
      intro j'
      exact congrFun hd_prev j'
  · rintro ⟨hc, hd⟩
    ext col
    rw [rowComboHomWith_fst]
    simp only [hd, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmod : ((cd.1 i).val : ZMod p) = 0 := by
      rw [← ZMod.natCast_mod, hc i, Nat.cast_zero]
    rw [hmod, zero_mul]

/-- For any valid generator tuple `a`, `rowComboHomWith` is injective. -/
theorem rowComboHomWith_injective {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Function.Injective (rowComboHomWith t₁ t₂ a ht₁ ht₂) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [injective_iff_map_eq_zero]
  intro cd hcd
  have hleft : (rowComboHomWith t₁ t₂ a ht₁ ht₂ cd).1 = 0 := congrArg Prod.fst hcd
  have hright : (rowComboHomWith t₁ t₂ a ht₁ ht₂ cd).2 = 0 := congrArg Prod.snd hcd
  obtain ⟨_, hd0⟩ := (rowComboHomWith_eq_zero_left_iff t₁ t₂ a ht₁ ht₂ cd).mp hleft
  have hkey : ∀ (s₂ : ℕ) (hs₂ : 1 ≤ s₂) (cd' : (Fin t₁ → ZMod (p ^ 2)) × (Fin s₂ → ZMod p)),
      (rowComboHomWith t₁ s₂ a ht₁ hs₂ cd').2 = 0 → cd'.2 = 0 → cd'.1 = 0 := by
    intro s₂ hs₂
    induction s₂, hs₂ using Nat.le_induction with
    | base =>
      have hbase : ∀ (s₁ : ℕ) (hs₁ : 1 ≤ s₁) (cd' : (Fin s₁ → ZMod (p ^ 2)) × (Fin 1 → ZMod p)),
          (rowComboHomWith s₁ 1 a hs₁ le_rfl cd').2 = 0 → cd'.2 = 0 → cd'.1 = 0 := by
        intro s₁ hs₁
        induction s₁, hs₁ using Nat.le_induction with
        | base =>
          intro cd' hr' hd'
          let k0 : Fin (p - 1) := ⟨0, Nat.sub_pos_of_lt hp.one_lt⟩
          have hr0 := congrFun hr' (finCongr (alpha2_one_one p).symm k0)
          rw [rowComboHomWith_snd, hd'] at hr0
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            genMatrixRightWith_one_one, baseRightMatrix_apply, finCongr_apply, Pi.zero_apply,
            ZMod.val_zero, Nat.cast_zero, zero_mul, add_zero, Fin.val_zero] at hr0
          have hc0' : cd'.1 0 = 0 :=
            (ha.isUnit_entry k0).mul_left_eq_zero.mp (by simpa using hr0)
          exact funext fun i ↦ by fin_cases i; exact hc0'
        | succ s₁ hs₁ ih₁ =>
          intro cd' hr' hd'
          let c_prev : Fin s₁ → ZMod (p ^ 2) := fun i ↦ cd'.1 i.castSucc
          let c_last : ZMod (p ^ 2) := cd'.1 (Fin.last s₁)
          let colR (b : Fin (p ^ 2)) (c : Fin (alpha2 p s₁ 1)) : Fin (alpha2 p (s₁ + 1) 1) :=
            finCongr (alpha2_succ_left p s₁ 1 hs₁ le_rfl).symm
              (stepOneRightEquiv p (alpha1 p s₁ 1) (alpha2 p s₁ 1) (Sum.inr (b, c)))
          let b0 : Fin (p ^ 2) := ⟨0, pow_pos hp.pos 2⟩
          let b1 : Fin (p ^ 2) := ⟨1, by nlinarith [hp.two_le]⟩
          let c0 : Fin (alpha2 p s₁ 1) := ⟨0, alpha2_pos p s₁ 1 hp.two_le hs₁ le_rfl⟩
          have hr0 := congrFun hr' (colR b0 c0)
          have hr1 := congrFun hr' (colR b1 c0)
          rw [rowComboHomWith_succ_left_one_snd_inr (ht₁ := hs₁)] at hr0 hr1
          simp only [b0, b1, Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one,
            Pi.zero_apply] at hr0 hr1
          have hc_last : c_last = 0 := by rw [hr0, zero_add] at hr1; exact hr1
          have hprev_r : (rowComboHomWith s₁ 1 a hs₁ le_rfl (c_prev, cd'.2)).2 = 0 := by
            ext col
            have hr := congrFun hr' (colR b0 col)
            rw [rowComboHomWith_succ_left_one_snd_inr (ht₁ := hs₁)] at hr
            simpa [b0] using hr
          have hc_prev := ih₁ (c_prev, cd'.2) hprev_r hd'
          exact funext (Fin.lastCases hc_last (congrFun hc_prev))
      exact hbase t₁ ht₁
    | succ s₂ hs₂ ih₂ =>
      intro cd' hr' hd'
      let d_prev : Fin s₂ → ZMod p := fun j ↦ cd'.2 j.castSucc
      let colR (b : Fin p) (c : Fin (alpha2 p t₁ s₂)) : Fin (alpha2 p t₁ (s₂ + 1)) :=
        finCongr (alpha2_succ_right p t₁ s₂ ht₁ hs₂).symm
          (stepTwoRightEquiv p (alpha2 p t₁ s₂) (b, c))
      let b0 : Fin p := ⟨0, hp.pos⟩
      have hd_prev : d_prev = 0 := funext fun j ↦ by simp [d_prev, hd']
      have hprev_r : (rowComboHomWith t₁ s₂ a ht₁ hs₂ (cd'.1, d_prev)).2 = 0 := by
        ext col
        have hr := congrFun hr' (colR b0 col)
        rw [rowComboHomWith_succ_right_snd (ht₁ := ht₁) (ht₂ := hs₂)] at hr
        simpa [b0] using hr
      exact ih₂ (cd'.1, d_prev) hprev_r hd_prev
  have hc0 := hkey t₂ ht₂ cd hright hd0
  ext i
  · exact congrFun hc0 i
  · exact congrFun hd0 i

/-- Every order-$p$ generator row (`r = 0` or `t₁ + 1 ≤ r`) of $A_{p, a}^{t_1, t_2}$ has exact
additive order $p$ (for $p$ prime and $t_1, t_2 \ge 1$). -/
theorem addOrderOf_genRowWith_order_p {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (a : Fin (p - 1) → ZMod (p ^ 2)) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (r : Fin (t₁ + t₂)) (hr : r.val = 0 ∨ t₁ + 1 ≤ r.val) :
    addOrderOf (genRowWith p t₁ t₂ a r) = p := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  apply addOrderOf_eq_prime
  · ext col
    · rw [Prod.smul_fst, Pi.smul_apply, nsmul_eq_mul, genRowWith_fst, ZMod.natCast_self, zero_mul]
      rfl
    · obtain ⟨z, hz⟩ := genMatrixRightWith_order_p_row_dvd t₁ t₂ a ht₁ ht₂ r hr col
      rw [Prod.smul_snd, Pi.smul_apply, nsmul_eq_mul, genRowWith_snd]
      have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
        have h := ZMod.natCast_self (p ^ 2); push_cast at h; simpa [sq] using h
      rw [hz, ← mul_assoc, hp2, zero_mul]
      rfl
  · intro h0
    let j : Fin t₂ := if hj : r.val = 0 then ⟨0, by omega⟩ else ⟨r.val - t₁, by omega⟩
    have hj_eq : (if j.val = 0 then (⟨0, by omega⟩ : Fin (t₁ + t₂))
        else ⟨t₁ + j.val, by omega⟩) = r := by
      rcases hr with hr0 | hr_ge
      · have hj_val : j.val = 0 := by simp [j, hr0]
        simp only [hj_val, ↓reduceIte]
        exact Fin.ext hr0.symm
      · have hr_ne : r.val ≠ 0 := by omega
        have hj_val : j.val = r.val - t₁ := by simp [j, hr_ne]
        have hj0 : j.val ≠ 0 := by omega
        simp only [hj0, ↓reduceIte]
        exact Fin.ext (by simp only [hj_val]; omega)
    have hcd : (rowComboHomWith t₁ t₂ a ht₁ ht₂ (0, Pi.single j 1)).1 = 0 := by
      ext col
      rw [rowComboHomWith_fst]
      simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, zero_mul, Finset.sum_const_zero,
        zero_add]
      rw [Finset.sum_eq_single j]
      · simp only [Pi.single_eq_same, one_mul, hj_eq]
        rw [← genRowWith_fst p t₁ t₂ a r, congrFun (congrArg Prod.fst h0) col]
        rfl
      · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    obtain ⟨_, hd⟩ := (rowComboHomWith_eq_zero_left_iff t₁ t₂ a ht₁ ht₂ _).mp hcd
    have h1 : (1 : ZMod p) = 0 := by simpa using congrFun hd j
    exact one_ne_zero h1

/-- Every order-$p$ generator row (`r = 0` or `t₁ + 1 ≤ r`) of $A_p^{t_1, t_2}$ has exact additive
order $p$. -/
theorem addOrderOf_genRow_order_p {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (r : Fin (t₁ + t₂)) (hr : r.val = 0 ∨ t₁ + 1 ≤ r.val) :
    addOrderOf (genRow p t₁ t₂ r) = p := by
  rw [genRow_def]
  exact addOrderOf_genRowWith_order_p t₁ t₂ (standardGenTuple p) ht₁ ht₂ r hr

/-- Every order-$p^2$ generator row (`1 ≤ r ≤ t₁`) of $A_{p, a}^{t_1, t_2}$ has exact additive
order $p^2$ (for $p$ prime, $t_1, t_2 \ge 1$, and valid `a`). -/
theorem addOrderOf_genRowWith_order_sq {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (r : Fin (t₁ + t₂)) (hr1 : 1 ≤ r.val) (hr2 : r.val ≤ t₁) :
    addOrderOf (genRowWith p t₁ t₂ a r) = p ^ 2 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hdvd : addOrderOf (genRowWith p t₁ t₂ a r) ∣ p ^ 2 := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    ext col
    · rw [Prod.smul_fst, Pi.smul_apply, nsmul_eq_mul, genRowWith_fst]
      push_cast; rw [ZMod.natCast_self, zero_pow (by decide), zero_mul]; rfl
    · rw [Prod.smul_snd, Pi.smul_apply, nsmul_eq_mul, genRowWith_snd, ZMod.natCast_self,
        zero_mul]
      rfl
  let i0 : Fin t₁ := ⟨r.val - 1, by omega⟩
  have hmul : ∀ c : ℕ, c • genRowWith p t₁ t₂ a r =
      rowComboHomWith t₁ t₂ a ht₁ ht₂ (Pi.single i0 (c : ZMod (p ^ 2)), 0) := by
    intro c
    ext col
    · rw [rowComboHomWith_fst]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single i0]
      · have hr_eq : (⟨i0.val + 1, by omega⟩ : Fin (t₁ + t₂)) = r := Fin.ext (by simp [i0]; omega)
        have hcast : ((c : ZMod (p ^ 2)).val : ZMod p) = (c : ZMod p) := by
          have hc : c = p ^ 2 * (c / p ^ 2) + c % p ^ 2 := (Nat.div_add_mod c (p ^ 2)).symm
          have hc' := congrArg (fun n : ℕ ↦ (n : ZMod p)) hc
          push_cast at hc'
          rw [ZMod.natCast_self, zero_pow (by decide), zero_mul, zero_add] at hc'
          rw [ZMod.val_natCast, hc']
        rw [Pi.single_eq_same, hcast, hr_eq, Prod.smul_fst, Pi.smul_apply, nsmul_eq_mul,
          genRowWith_fst]
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro hi; exact absurd (Finset.mem_univ i0) hi
    · rw [rowComboHomWith_snd]
      simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, zero_mul, Finset.sum_const_zero,
        add_zero]
      rw [Finset.sum_eq_single i0]
      · have hr_eq : (⟨i0.val + 1, by omega⟩ : Fin (t₁ + t₂)) = r := Fin.ext (by simp [i0]; omega)
        rw [Pi.single_eq_same, hr_eq, Prod.smul_snd, Pi.smul_apply, nsmul_eq_mul, genRowWith_snd]
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro hi; exact absurd (Finset.mem_univ i0) hi
  have hnot_p : ¬ addOrderOf (genRowWith p t₁ t₂ a r) ∣ p := by
    intro hdiv
    have hp0 : p • genRowWith p t₁ t₂ a r = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hdiv
    rw [hmul] at hp0
    have hinj := rowComboHomWith_injective t₁ t₂ ha ht₁ ht₂
    have h0 := hinj (hp0.trans (map_zero _).symm)
    have hpz := congrFun (congrArg Prod.fst h0) i0
    simp only [Pi.single_eq_same, Pi.zero_apply, Prod.fst_zero] at hpz
    have hlt : p < p ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hp.pos hp.one_lt
    have hval := congrArg ZMod.val hpz
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
    exact hp.ne_zero hval
  rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨k, hk2, hk⟩
  rcases le_or_gt k 1 with hk1 | hk_gt
  · exfalso; apply hnot_p; rw [hk]
    simpa using Nat.pow_dvd_pow p hk1
  · have : k = 2 := by omega
    rw [hk, this]

/-- Every order-$p^2$ generator row (`1 ≤ r ≤ t₁`) of $A_p^{t_1, t_2}$ has exact additive
order $p^2$. -/
theorem addOrderOf_genRow_order_sq {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (r : Fin (t₁ + t₂)) (hr1 : 1 ≤ r.val) (hr2 : r.val ≤ t₁) :
    addOrderOf (genRow p t₁ t₂ r) = p ^ 2 := by
  rw [genRow_def]
  exact addOrderOf_genRowWith_order_sq t₁ t₂ (isValidGenTuple_standardGenTuple p) ht₁ ht₂ r hr1 hr2

/-- Explicit additive isomorphism witnessing that $\mathcal{H}_{p, a}^{t_1, t_2}$ has type
$(\alpha_1, \alpha_2; t_1, t_2)$. -/
noncomputable def ghAdditiveCodeWithEquiv {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    ghAdditiveCodeWith p t₁ t₂ a ≃+ (Fin t₁ → ZMod (p ^ 2)) × (Fin t₂ → ZMod p) :=
  ((AddEquiv.ofBijective (rowComboHomWith t₁ t₂ a ht₁ ht₂).rangeRestrict
      ⟨fun _ _ h ↦ rowComboHomWith_injective t₁ t₂ ha ht₁ ht₂ (Subtype.ext_iff.mp h),
        (rowComboHomWith t₁ t₂ a ht₁ ht₂).rangeRestrict_surjective⟩).trans
    (AddEquiv.addSubgroupCongr (range_rowComboHomWith t₁ t₂ a ht₁ ht₂))).symm

/-- For $p$ prime, $t_1, t_2 \ge 1$, and any valid generator tuple `a`, the generated additive code
$\mathcal{H}_{p, a}^{t_1, t_2}$ is of type $(\alpha_1, \alpha_2; t_1, t_2)$. -/
theorem hasCodeType_ghAdditiveCodeWith {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    HasCodeType p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂) t₁ t₂ (ghAdditiveCodeWith p t₁ t₂ a) := by
  rw [hasCodeType_def]
  exact ⟨ghAdditiveCodeWithEquiv t₁ t₂ ha ht₁ ht₂⟩

/-- Proposition: for $t_1, t_2 \ge 1$ and $p$ prime,
$\mathcal{H}_p^{t_1, t_2}$ is a $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive code of type
$(p^{t_1 + t_2 - 1}, (p - 1) \sum_{i = 1}^{t_1} p^{t_1 + t_2 + i - 3}; t_1, t_2)$. -/
theorem hasCodeType_ghAdditiveCode {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    HasCodeType p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂) t₁ t₂ (ghAdditiveCode p t₁ t₂) := by
  rw [ghAdditiveCode_def]
  exact hasCodeType_ghAdditiveCodeWith t₁ t₂ (isValidGenTuple_standardGenTuple p) ht₁ ht₂

/-- Exact cardinality $p^{2t_1 + t_2}$ of $\mathcal{H}_{p, a}^{t_1, t_2}$ for any valid generator
tuple `a`. -/
theorem natCard_ghAdditiveCodeWith {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Nat.card (ghAdditiveCodeWith p t₁ t₂ a) = p ^ (2 * t₁ + t₂) :=
  card_eq_of_hasCodeType (hasCodeType_ghAdditiveCodeWith t₁ t₂ ha ht₁ ht₂)

/-- Exact cardinality $p^{2t_1 + t_2}$ of $\mathcal{H}_p^{t_1, t_2}$. -/
theorem natCard_ghAdditiveCode {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Nat.card (ghAdditiveCode p t₁ t₂) = p ^ (2 * t₁ + t₂) :=
  card_eq_of_hasCodeType (hasCodeType_ghAdditiveCode t₁ t₂ ht₁ ht₂)

/-- Exact cardinality $p^{2t_1 + t_2}$ of $H_p^{t_1, t_2} = \Phi(\mathcal{H}_p^{t_1, t_2})$. -/
theorem natCard_ghLinearCode {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Nat.card (ghLinearCode p t₁ t₂) = p ^ (2 * t₁ + t₂) := by
  rw [ghLinearCode_def, ghLinearCodeWith_def, ghAdditiveCodeWith_standard,
    Nat.card_image_of_injective (Coding.mixedGrayMap_injective p _ _)]
  exact natCard_ghAdditiveCode t₁ t₂ ht₁ ht₂

/-- Exact cardinality $p^{2t_1 + t_2}$ of $H_{p, a}^{t_1, t_2}$. -/
theorem natCard_ghLinearCodeWith {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Nat.card (ghLinearCodeWith p t₁ t₂ a) = p ^ (2 * t₁ + t₂) := by
  rw [ghLinearCodeWith_def, Nat.card_image_of_injective (Coding.mixedGrayMap_injective p _ _)]
  exact natCard_ghAdditiveCodeWith t₁ t₂ ha ht₁ ht₂

end AdditiveTypeTheorem

end Papers.arxiv_2203_15657
