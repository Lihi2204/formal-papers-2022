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

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Punctured Generalized Hadamard Codes and Minimum Distance Analysis

This module formalizes the punctured codes $\mathcal{H}_1$, $\mathcal{H}_2$, and
$H_2 = \Phi(\mathcal{H}_2)$ of $\mathcal{H}_p^{t_1, t_2}$ (`arXiv:2203.15657v1`, Section 3)
and resolves the minimum Hamming distance of $H_2$:

1. **Left punctured code $\mathcal{H}_1 = \mathrm{ghLeftCode}\;p\;t_1\;t_2$**: constructs the
   normalized generalized Hadamard core matrix `ghLeftCoreMatrix` of order
   $\alpha_1(p, t_1, t_2) = p^{t_1 + t_2 - 1}$ and proves that $\mathcal{H}_1$ is a generalized
   Hadamard code over $\mathbb{Z}_p$ (`isGenHadamardCode_ghLeftCode`) with minimum Hamming
   distance $(p - 1)\alpha_1 / p$ (`hammingMinDist_ghLeftCode`).
2. **Right punctured code $H_2 = \mathrm{ghRightLinearCode}\;p\;t_1\;t_2$ and
   erratum**: establishes the universal lower bound
   $(p - 1)\alpha_2 - p^{t_1 + t_2 - 2} \le d_{\mathrm{H}}(H_2)$
   (`hammingMinDist_ghRightLinearCode_ge`), proves equality
   $d_{\mathrm{H}}(H_2) = (p - 1)\alpha_2 - p^{t_1 + t_2 - 2}$ whenever $3 \le p$ or
   $2 \le t_1$ (`hammingMinDist_ghRightLinearCode_eq`, refuting Remark 3.1 in
   `not_hammingMinDist_ghRightLinearCode_eq_remark2` and concretely for $(p, t_1, t_2) = (3, 1, 1)$
   in `remark2_counterexample_H3_11`), and proves $d_{\mathrm{H}}(H_2) = (2 - 1)\alpha_2$ in the
   surviving binary case $(p, t_1) = (2, 1)$ (`hammingMinDist_ghRightLinearCode_two_one`).

## Main declarations

* `leftRowCombo`, `leftCoreRowEquiv`, `ghLeftCoreMatrix`, `isGenHadamardCode_ghLeftCode`,
  `hammingMinDist_ghLeftCode`.
* `remark2_counterexample_H3_11`, `hammingMinDist_ghRightLinearCode_ge`,
  `hammingMinDist_ghRightLinearCode_eq`, `not_hammingMinDist_ghRightLinearCode_eq_remark2`,
  `hammingMinDist_ghRightLinearCode_two_one`.

## Source correspondence

* `arXiv:2203.15657v1`:
  * Section 3 (punctured codes $\mathcal{H}_1$, $\mathcal{H}_2$, $H_2 = \Phi(\mathcal{H}_2)$ and
    Remark 3.1, `main.tex:471-473`): `ghLeftCoreMatrix`, `isGenHadamardCode_ghLeftCode`,
    `hammingMinDist_ghLeftCode`, `remark2_counterexample_H3_11`,
    `hammingMinDist_ghRightLinearCode_ge`, `hammingMinDist_ghRightLinearCode_eq`,
    `not_hammingMinDist_ghRightLinearCode_eq_remark2`, `hammingMinDist_ghRightLinearCode_two_one`.

## Formalization Notes

* Section 3, Remark 3.1 (`main.tex:471-473`): the paper asserts $d_{\mathrm{H}}(H_2) =
  (p - 1)\alpha_2$ by subtracting $(p - 1)\alpha_1 / p$ from $(p - 1)(\alpha_1 + p\alpha_2) / p$,
  overlooking codewords whose left projection is a nonzero constant vector of weight $\alpha_1$
  rather than $(p - 1)\alpha_1 / p$. Whenever $3 \le p$ or $2 \le t_1$, the exact minimum Hamming
  distance of $H_2$ is $(p - 1)\alpha_2 - p^{t_1 + t_2 - 2}$
  (`hammingMinDist_ghRightLinearCode_eq`), while $(p - 1)\alpha_2$ holds only when $p = 2$ and
  $t_1 = 1$ (`hammingMinDist_ghRightLinearCode_two_one`).
-/

public section

namespace Papers.arxiv_2203_15657

open Finset Function Matrix

/-! ### 1. Left punctured code $\mathcal{H}_1$ as a generalized Hadamard code -/

section LeftPuncturedCode

/-- Linear combination of the non-all-one rows of `genMatrixLeft p t₁ t₂` (row indices `1, ..., t₁`
and `t₁ + 1, ..., t₁ + t₂ - 1`) over $\mathbb{Z}_p$. -/
def leftRowCombo (p t₁ t₂ : ℕ) (ht₂ : 1 ≤ t₂)
    (uv : (Fin t₁ → ZMod p) × (Fin (t₂ - 1) → ZMod p)) :
    Fin (alpha1 p t₁ t₂) → ZMod p :=
  fun col ↦
    (∑ i : Fin t₁, uv.1 i * genMatrixLeft p t₁ t₂ ⟨i.val + 1, by omega⟩ col) +
      (∑ j : Fin (t₂ - 1), uv.2 j * genMatrixLeft p t₁ t₂ ⟨t₁ + j.val + 1, by omega⟩ col)

/-- Definitional expansion of `leftRowCombo`. -/
theorem leftRowCombo_def (p t₁ t₂ : ℕ) (ht₂ : 1 ≤ t₂)
    (uv : (Fin t₁ → ZMod p) × (Fin (t₂ - 1) → ZMod p)) :
    leftRowCombo p t₁ t₂ ht₂ uv = fun col ↦
      (∑ i : Fin t₁, uv.1 i * genMatrixLeft p t₁ t₂ ⟨i.val + 1, by omega⟩ col) +
        (∑ j : Fin (t₂ - 1),
          uv.2 j * genMatrixLeft p t₁ t₂ ⟨t₁ + j.val + 1, by omega⟩ col) := (rfl)

@[simp, grind =]
theorem leftRowCombo_apply (p t₁ t₂ : ℕ) (ht₂ : 1 ≤ t₂)
    (uv : (Fin t₁ → ZMod p) × (Fin (t₂ - 1) → ZMod p)) (col : Fin (alpha1 p t₁ t₂)) :
    leftRowCombo p t₁ t₂ ht₂ uv col =
      (∑ i : Fin t₁, uv.1 i * genMatrixLeft p t₁ t₂ ⟨i.val + 1, by omega⟩ col) +
        (∑ j : Fin (t₂ - 1),
          uv.2 j * genMatrixLeft p t₁ t₂ ⟨t₁ + j.val + 1, by omega⟩ col) := (rfl)

private lemma leftRowCombo_zero (p t₁ t₂ : ℕ) (ht₂ : 1 ≤ t₂) :
    leftRowCombo p t₁ t₂ ht₂ 0 = 0 := by
  ext col; simp [leftRowCombo_apply]

private lemma leftRowCombo_sub (p t₁ t₂ : ℕ) (ht₂ : 1 ≤ t₂)
    (uv₁ uv₂ : (Fin t₁ → ZMod p) × (Fin (t₂ - 1) → ZMod p)) :
    leftRowCombo p t₁ t₂ ht₂ (uv₁ - uv₂) =
      leftRowCombo p t₁ t₂ ht₂ uv₁ - leftRowCombo p t₁ t₂ ht₂ uv₂ := by
  ext col
  simp only [leftRowCombo_apply, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_mul,
    Finset.sum_sub_distrib]
  ring

private lemma sum_fin_const_left (n c : ℕ) : (∑ _ : Fin n, c) = n * c := by
  simp [Finset.sum_const, smul_eq_mul]

private lemma sum_ite_linear_zmod {p : ℕ} [Fact p.Prime] (x₀ x : ZMod p) {μ : ZMod p}
    (hμ : μ ≠ 0) : (∑ b : Fin p, if x₀ + μ * (b.val : ZMod p) = x then 1 else 0) = 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hinj : Function.Injective (fun b : Fin p ↦ x₀ + μ * (b.val : ZMod p)) := fun b₁ b₂ hb ↦ by
    have h1 := mul_left_cancel₀ hμ (add_left_cancel hb)
    exact Fin.ext (by rw [← ZMod.val_natCast_of_lt b₁.isLt, ← ZMod.val_natCast_of_lt b₂.isLt, h1])
  obtain ⟨b₀, hb₀⟩ :=
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by rw [Fintype.card_fin, ZMod.card]⟩).surjective x
  rw [Finset.sum_eq_single b₀]
  · simp [hb₀]
  · intro b _ hb
    have hne : x₀ + μ * (b.val : ZMod p) ≠ x := fun h ↦ hb (hinj (h.trans hb₀.symm))
    simp [hne]
  · intro hb; exact absurd (Finset.mem_univ b₀) hb

private lemma leftRowCombo_succ_left_one {p : ℕ} [Fact p.Prime] (t₁ : ℕ) (ht₁ : 1 ≤ t₁)
    (uv : (Fin (t₁ + 1) → ZMod p) × (Fin (1 - 1) → ZMod p))
    (b : Fin p) (c : Fin (alpha1 p t₁ 1)) :
    leftRowCombo p (t₁ + 1) 1 le_rfl uv
        (finCongr (alpha1_succ_left p t₁ 1 ht₁ le_rfl).symm
          (stepOneLeftEquiv p (alpha1 p t₁ 1) (b, c))) =
      leftRowCombo p t₁ 1 le_rfl (fun i ↦ uv.1 i.castSucc, uv.2) c +
        uv.1 (Fin.last t₁) * (b.val : ZMod p) := by
  simp only [leftRowCombo_apply, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
  have hempty : ∀ (f : Fin (1 - 1) → ZMod p), (∑ j : Fin (1 - 1), f j) = 0 := fun f ↦
    Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (finCongr (Nat.sub_self 1) j)
  rw [hempty, hempty, add_zero, add_zero]
  have h1 : (∑ i : Fin t₁, uv.1 i.castSucc *
      genMatrixLeft p (t₁ + 1) 1 ⟨i.val + 1, by omega⟩
        (finCongr (alpha1_succ_left p t₁ 1 ht₁ le_rfl).symm
          (stepOneLeftEquiv p (alpha1 p t₁ 1) (b, c)))) =
      ∑ i : Fin t₁, uv.1 i.castSucc * genMatrixLeft p t₁ 1 ⟨i.val + 1, by omega⟩ c :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [genMatrixLeft_def, genMatrixLeft_def,
        genMatrixLeftWith_stepOne_row p t₁ (standardGenTuple p) ht₁ ⟨i.val + 1, by omega⟩ b c]
  have hlast : genMatrixLeft p (t₁ + 1) 1 ⟨t₁ + 1, by omega⟩
      (finCongr (alpha1_succ_left p t₁ 1 ht₁ le_rfl).symm
        (stepOneLeftEquiv p (alpha1 p t₁ 1) (b, c))) = (b.val : ZMod p) := by
    rw [genMatrixLeft_def, genMatrixLeftWith_stepOne_last p t₁ (standardGenTuple p) ht₁ b c]
  rw [h1, hlast]

private lemma leftRowCombo_succ_right {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (uv : (Fin t₁ → ZMod p) × (Fin ((t₂ + 1) - 1) → ZMod p))
    (b : Fin p) (c : Fin (alpha1 p t₁ t₂)) :
    leftRowCombo p t₁ (t₂ + 1) (by omega) uv
        (finCongr (alpha1_succ_right p t₁ t₂ ht₁ ht₂).symm
          (stepTwoLeftEquiv p (alpha1 p t₁ t₂) (b, c))) =
      leftRowCombo p t₁ t₂ ht₂ (uv.1, fun j : Fin (t₂ - 1) ↦ uv.2 ⟨j.val, by omega⟩) c +
        uv.2 ⟨t₂ - 1, by omega⟩ * (b.val : ZMod p) := by
  simp only [leftRowCombo_apply]
  have h1 : (∑ i : Fin t₁, uv.1 i *
      genMatrixLeft p t₁ (t₂ + 1) ⟨i.val + 1, by omega⟩
        (finCongr (alpha1_succ_right p t₁ t₂ ht₁ ht₂).symm
          (stepTwoLeftEquiv p (alpha1 p t₁ t₂) (b, c)))) =
      ∑ i : Fin t₁, uv.1 i * genMatrixLeft p t₁ t₂ ⟨i.val + 1, by omega⟩ c :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [genMatrixLeft_def, genMatrixLeft_def,
        genMatrixLeftWith_stepTwo_row p t₁ t₂ (standardGenTuple p) ht₁ ht₂
          ⟨i.val + 1, by omega⟩ b c]
  let e : Fin ((t₂ - 1) + 1) ≃ Fin ((t₂ + 1) - 1) := finCongr (by omega)
  have h2 : (∑ j : Fin ((t₂ + 1) - 1), uv.2 j *
      genMatrixLeft p t₁ (t₂ + 1) ⟨t₁ + j.val + 1, by omega⟩
        (finCongr (alpha1_succ_right p t₁ t₂ ht₁ ht₂).symm
          (stepTwoLeftEquiv p (alpha1 p t₁ t₂) (b, c)))) =
      (∑ j : Fin (t₂ - 1), uv.2 ⟨j.val, by omega⟩ *
        genMatrixLeft p t₁ t₂ ⟨t₁ + j.val + 1, by omega⟩ c) +
      uv.2 ⟨t₂ - 1, by omega⟩ * (b.val : ZMod p) := by
    rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hev : (e j.castSucc).val = j.val := rfl
      have hidx : (⟨t₁ + (e j.castSucc).val + 1, by omega⟩ : Fin (t₁ + (t₂ + 1))) =
          ⟨(⟨t₁ + j.val + 1, by omega⟩ : Fin (t₁ + t₂)).val, by omega⟩ := Fin.ext (by simp [hev])
      have heq : e j.castSucc = ⟨j.val, by omega⟩ := Fin.ext hev
      rw [hidx, heq, genMatrixLeft_def, genMatrixLeft_def,
        genMatrixLeftWith_stepTwo_row p t₁ t₂ (standardGenTuple p) ht₁ ht₂
          ⟨t₁ + j.val + 1, by omega⟩ b c]
    · have hev : (e (Fin.last (t₂ - 1))).val = t₂ - 1 := rfl
      have hidx : (⟨t₁ + (e (Fin.last (t₂ - 1))).val + 1, by omega⟩ : Fin (t₁ + (t₂ + 1))) =
          ⟨t₁ + t₂, by omega⟩ := Fin.ext (by simp [hev]; omega)
      have heq : e (Fin.last (t₂ - 1)) = ⟨t₂ - 1, by omega⟩ := Fin.ext hev
      rw [hidx, heq, genMatrixLeft_def,
        genMatrixLeftWith_stepTwo_last p t₁ t₂ (standardGenTuple p) ht₁ ht₂ b c]
  rw [h1, h2, add_assoc]

private lemma count_leftRowCombo {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (uv : (Fin t₁ → ZMod p) × (Fin (t₂ - 1) → ZMod p)) (hne : uv ≠ 0) (x : ZMod p) :
    #{col : Fin (alpha1 p t₁ t₂) | leftRowCombo p t₁ t₂ ht₂ uv col = x} =
      p ^ (t₁ + t₂ - 2) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  induction t₂, ht₂ using Nat.le_induction with
  | base =>
    induction t₁, ht₁ using Nat.le_induction with
    | base =>
      have hu0 : uv.1 0 ≠ 0 := fun h0 ↦ hne (Prod.ext
        (funext fun i ↦ by fin_cases i; exact h0)
        (funext fun j ↦ Fin.elim0 j))
      have heval : ∀ col : Fin (alpha1 p 1 1),
          leftRowCombo p 1 1 le_rfl uv col = uv.1 0 * (col.val : ZMod p) := fun col ↦ by
        simp only [leftRowCombo_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero,
          zero_add, Finset.sum_singleton, genMatrixLeft_one_one, baseLeftMatrix_apply,
          Nat.one_ne_zero, ↓reduceIte]
        exact add_eq_left.mpr (Finset.sum_eq_zero fun j _ ↦ Fin.elim0 j)
      have hinj : Function.Injective (fun col : Fin (alpha1 p 1 1) ↦
          leftRowCombo p 1 1 le_rfl uv col) := fun c₁ c₂ hc ↦ by
        dsimp only at hc
        rw [heval c₁, heval c₂] at hc
        have hcast := mul_left_cancel₀ hu0 hc
        have h1 := lt_of_lt_of_eq c₁.isLt (alpha1_one_one p)
        have h2 := lt_of_lt_of_eq c₂.isLt (alpha1_one_one p)
        exact Fin.ext (by rw [← ZMod.val_natCast_of_lt h1, ← ZMod.val_natCast_of_lt h2, hcast])
      obtain ⟨c₀, hc₀⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨hinj, by rw [Fintype.card_fin, alpha1_one_one, ZMod.card]⟩).surjective x
      rw [show (Finset.univ.filter fun col : Fin (alpha1 p 1 1) ↦
          leftRowCombo p 1 1 le_rfl uv col = x) = {c₀} by
        ext col
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun h ↦ hinj (h.trans hc₀.symm), fun h ↦ h ▸ hc₀⟩, Finset.card_singleton]
      simp
    | succ t₁ ht₁ ih₁ =>
      let u_prev : Fin t₁ → ZMod p := fun i ↦ uv.1 i.castSucc
      let u_last : ZMod p := uv.1 (Fin.last t₁)
      let eL : Fin p × Fin (alpha1 p t₁ 1) ≃ Fin (alpha1 p (t₁ + 1) 1) :=
        (stepOneLeftEquiv p (alpha1 p t₁ 1)).trans
          (finCongr (alpha1_succ_left p t₁ 1 ht₁ le_rfl).symm)
      rw [Finset.card_filter, ← Equiv.sum_comp eL, Fintype.sum_prod_type, Finset.sum_comm]
      have hterm : ∀ (c : Fin (alpha1 p t₁ 1)) (b : Fin p),
          (if leftRowCombo p (t₁ + 1) 1 le_rfl uv (eL (b, c)) = x then 1 else 0) =
            if leftRowCombo p t₁ 1 le_rfl (u_prev, uv.2) c + u_last * (b.val : ZMod p) = x
            then 1 else 0 := fun c b ↦ by
        have he : eL (b, c) = finCongr (alpha1_succ_left p t₁ 1 ht₁ le_rfl).symm
            (stepOneLeftEquiv p (alpha1 p t₁ 1) (b, c)) := rfl
        rw [he, leftRowCombo_succ_left_one t₁ ht₁]
      simp_rw [hterm]
      by_cases hul0 : u_last = 0
      · have hprev_ne : (u_prev, uv.2) ≠ 0 := fun h0 ↦ hne (Prod.ext
          (funext (Fin.lastCases hul0 fun i ↦ congrFun (congrArg Prod.fst h0) i))
          (funext fun j ↦ Fin.elim0 j))
        have hih := ih₁ (u_prev, uv.2) hprev_ne
        rw [Finset.card_filter] at hih
        simp only [hul0, zero_mul, add_zero, sum_fin_const_left, ← Finset.mul_sum, hih]
        rw [show (t₁ + 1) + 1 - 2 = 1 + (t₁ + 1 - 2) by omega, pow_add, pow_one]
      · simp_rw [sum_ite_linear_zmod _ x hul0, sum_fin_const_left, mul_one, alpha1_def]
        congr 1
  | succ t₂ ht₂ ih₂ =>
    let v_prev : Fin (t₂ - 1) → ZMod p := fun j ↦ uv.2 ⟨j.val, by omega⟩
    let v_last : ZMod p := uv.2 ⟨t₂ - 1, by omega⟩
    let eL : Fin p × Fin (alpha1 p t₁ t₂) ≃ Fin (alpha1 p t₁ (t₂ + 1)) :=
      (stepTwoLeftEquiv p (alpha1 p t₁ t₂)).trans
        (finCongr (alpha1_succ_right p t₁ t₂ ht₁ ht₂).symm)
    rw [Finset.card_filter, ← Equiv.sum_comp eL, Fintype.sum_prod_type, Finset.sum_comm]
    have hterm : ∀ (c : Fin (alpha1 p t₁ t₂)) (b : Fin p),
        (if leftRowCombo p t₁ (t₂ + 1) (by omega) uv (eL (b, c)) = x then 1 else 0) =
          if leftRowCombo p t₁ t₂ ht₂ (uv.1, v_prev) c + v_last * (b.val : ZMod p) = x
          then 1 else 0 := fun c b ↦ by
      have he : eL (b, c) = finCongr (alpha1_succ_right p t₁ t₂ ht₁ ht₂).symm
          (stepTwoLeftEquiv p (alpha1 p t₁ t₂) (b, c)) := rfl
      rw [he, leftRowCombo_succ_right t₁ t₂ ht₁ ht₂]
    simp_rw [hterm]
    by_cases hvl0 : v_last = 0
    · have hprev_ne : (uv.1, v_prev) ≠ 0 := fun h0 ↦ hne (Prod.ext
        ((congrArg Prod.fst h0).trans Prod.fst_zero)
        (funext fun j ↦ by
          by_cases hj : j.val = t₂ - 1
          · rw [show j = ⟨t₂ - 1, by omega⟩ from Fin.ext hj]; exact hvl0
          · exact congrFun (congrArg Prod.snd h0) ⟨j.val, by omega⟩))
      have hih := ih₂ (uv.1, v_prev) hprev_ne
      rw [Finset.card_filter] at hih
      simp only [hvl0, zero_mul, add_zero, sum_fin_const_left, ← Finset.mul_sum, hih]
      rw [show t₁ + (t₂ + 1) - 2 = 1 + (t₁ + t₂ - 2) by omega, pow_add, pow_one]
    · simp_rw [sum_ite_linear_zmod _ x hvl0, sum_fin_const_left, mul_one, alpha1_def]
      congr 1

/-- Canonical bijection indexing the rows of `ghLeftCoreMatrix`, mapping index `0` to `(0, 0)`. -/
noncomputable def leftCoreRowEquiv (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Fin (alpha1 p t₁ t₂) ≃ (Fin t₁ → ZMod p) × (Fin (t₂ - 1) → ZMod p) :=
  let hp : p.Prime := Fact.out
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let hcard : Fintype.card ((Fin t₁ → ZMod p) × (Fin (t₂ - 1) → ZMod p)) = alpha1 p t₁ t₂ := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      ZMod.card, ← pow_add, alpha1_def]
    congr 1; omega
  let e₀ := (Fintype.equivFin _).trans (finCongr hcard)
  let z : Fin (alpha1 p t₁ t₂) := ⟨0, alpha1_pos p t₁ t₂ hp.two_le⟩
  (e₀.trans (Equiv.swap (e₀ 0) z)).symm

private lemma leftCoreRowEquiv_zero (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (i : Fin (alpha1 p t₁ t₂)) (hi : i.val = 0) :
    leftCoreRowEquiv p t₁ t₂ ht₁ ht₂ i = 0 := by
  have hpos : 0 < alpha1 p t₁ t₂ := alpha1_pos p t₁ t₂ (Fact.out : p.Prime).two_le
  rw [show i = ⟨0, hpos⟩ from Fin.ext hi]; dsimp only [leftCoreRowEquiv]
  rw [Equiv.symm_apply_eq, Equiv.trans_apply, Equiv.swap_apply_left]

/-- Normalized generalized Hadamard core matrix associated with the left punctured code
$\mathcal{H}_1 = \mathrm{ghLeftCode}\;p\;t_1\;t_2$. -/
noncomputable def ghLeftCoreMatrix (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Matrix (Fin (alpha1 p t₁ t₂)) (Fin (alpha1 p t₁ t₂)) (ZMod p) :=
  Matrix.of fun i j ↦ leftRowCombo p t₁ t₂ ht₂ (leftCoreRowEquiv p t₁ t₂ ht₁ ht₂ i) j

/-- Definitional expansion of `ghLeftCoreMatrix`. -/
theorem ghLeftCoreMatrix_def (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    ghLeftCoreMatrix p t₁ t₂ ht₁ ht₂ = Matrix.of fun i j ↦
      leftRowCombo p t₁ t₂ ht₂ (leftCoreRowEquiv p t₁ t₂ ht₁ ht₂ i) j := (rfl)

@[simp, grind =]
theorem ghLeftCoreMatrix_apply (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (i j : Fin (alpha1 p t₁ t₂)) :
    ghLeftCoreMatrix p t₁ t₂ ht₁ ht₂ i j =
      leftRowCombo p t₁ t₂ ht₂ (leftCoreRowEquiv p t₁ t₂ ht₁ ht₂ i) j := (rfl)

private lemma ghLeftCoreMatrix_row_zero {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (i j : Fin (alpha1 p t₁ t₂)) (hi : i.val = 0) :
    ghLeftCoreMatrix p t₁ t₂ ht₁ ht₂ i j = 0 := by
  rw [ghLeftCoreMatrix_apply, leftCoreRowEquiv_zero p t₁ t₂ ht₁ ht₂ i hi,
    leftRowCombo_zero, Pi.zero_apply]

private lemma ghLeftCoreMatrix_col_zero {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (i j : Fin (alpha1 p t₁ t₂)) (hj : j.val = 0) :
    ghLeftCoreMatrix p t₁ t₂ ht₁ ht₂ i j = 0 := by
  have hp : p.Prime := Fact.out
  rw [ghLeftCoreMatrix_apply, leftRowCombo_apply, genMatrixLeft_def]
  rw [Finset.sum_eq_zero fun k _ ↦ ?_, Finset.sum_eq_zero fun r _ ↦ ?_, add_zero]
  · rw [genMatrixLeftWith_col_zero p t₁ t₂ (standardGenTuple p) hp.two_le ht₁ ht₂ _ j hj]
    simp
  · rw [genMatrixLeftWith_col_zero p t₁ t₂ (standardGenTuple p) hp.two_le ht₁ ht₂ _ j hj]
    simp

private lemma isGenHadamard_ghLeftCoreMatrix {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Matrix.IsGenHadamard p (p ^ (t₁ + t₂ - 2)) (ghLeftCoreMatrix p t₁ t₂ ht₁ ht₂) := by
  rw [Matrix.isGenHadamard_def]
  refine ⟨?_, fun i₁ i₂ hij x ↦ ?_⟩
  · rw [Fintype.card_fin, alpha1_def, show t₁ + t₂ - 1 = (t₁ + t₂ - 2) + 1 by omega, pow_succ']
  · let uv₁ := leftCoreRowEquiv p t₁ t₂ ht₁ ht₂ i₁
    let uv₂ := leftCoreRowEquiv p t₁ t₂ ht₁ ht₂ i₂
    have hne : uv₁ - uv₂ ≠ 0 := fun h0 ↦
      hij ((leftCoreRowEquiv p t₁ t₂ ht₁ ht₂).injective (sub_eq_zero.mp h0))
    have hsub : ∀ s : Fin (alpha1 p t₁ t₂),
        ghLeftCoreMatrix p t₁ t₂ ht₁ ht₂ i₁ s - ghLeftCoreMatrix p t₁ t₂ ht₁ ht₂ i₂ s =
          leftRowCombo p t₁ t₂ ht₂ (uv₁ - uv₂) s := fun s ↦ by
      rw [ghLeftCoreMatrix_apply, ghLeftCoreMatrix_apply, leftRowCombo_sub, Pi.sub_apply]
    simp_rw [hsub]
    exact count_leftRowCombo t₁ t₂ ht₁ ht₂ (uv₁ - uv₂) hne x

private lemma rowComboHomWith_fst_eq_leftRowCombo {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (cd : (Fin t₁ → ZMod (p ^ 2)) × (Fin t₂ → ZMod p)) :
    (rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂ cd).1 =
      fun col ↦ leftRowCombo p t₁ t₂ ht₂
        (fun i ↦ ((cd.1 i).val : ZMod p), fun j ↦ cd.2 ⟨j.val + 1, by omega⟩) col +
        cd.2 ⟨0, by omega⟩ := by
  ext col
  rw [rowComboHomWith_fst, leftRowCombo_apply, genMatrixLeft_def]
  let e : Fin ((t₂ - 1) + 1) ≃ Fin t₂ := finCongr (by omega)
  have hsum2 : (∑ j : Fin t₂, cd.2 j *
      genMatrixLeftWith p t₁ t₂ (standardGenTuple p)
        (if j.val = 0 then ⟨0, by omega⟩ else ⟨t₁ + j.val, by omega⟩) col) =
      cd.2 ⟨0, by omega⟩ + ∑ j : Fin (t₂ - 1), cd.2 ⟨j.val + 1, by omega⟩ *
        genMatrixLeftWith p t₁ t₂ (standardGenTuple p) ⟨t₁ + j.val + 1, by omega⟩ col := by
    rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
    have he0 : e 0 = ⟨0, by omega⟩ := Fin.ext rfl
    rw [he0]
    simp only [↓reduceIte,
      genMatrixLeftWith_row_zero p t₁ t₂ (standardGenTuple p) ht₁ ht₂ ⟨0, _⟩ rfl, mul_one]
    congr 1
  rw [hsum2]; ring

private lemma ghLeftCode_eq_genHadamardCode {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    ghLeftCode p t₁ t₂ = Coding.genHadamardCode (ghLeftCoreMatrix p t₁ t₂ ht₁ ht₂) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  ext c
  rw [ghLeftCode_def, Coding.mem_genHadamardCode_iff, Set.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, ghAdditiveCode_def,
      ← range_rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂] at hw
    obtain ⟨cd, rfl⟩ := hw
    refine ⟨(leftCoreRowEquiv p t₁ t₂ ht₁ ht₂).symm
      (fun i ↦ ((cd.1 i).val : ZMod p), fun j ↦ cd.2 ⟨j.val + 1, by omega⟩),
      cd.2 ⟨0, by omega⟩, ?_⟩
    rw [rowComboHomWith_fst_eq_leftRowCombo]
    ext col; simp [ghLeftCoreMatrix_apply]
  · rintro ⟨i, lam, rfl⟩
    let uv := leftCoreRowEquiv p t₁ t₂ ht₁ ht₂ i
    let cd : (Fin t₁ → ZMod (p ^ 2)) × (Fin t₂ → ZMod p) :=
      (fun k ↦ ((uv.1 k).val : ZMod (p ^ 2)),
        fun j ↦ if hj : j.val = 0 then lam else uv.2 ⟨j.val - 1, by omega⟩)
    refine ⟨rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂ cd, ?_, ?_⟩
    · rw [SetLike.mem_coe, ghAdditiveCode_def,
        ← range_rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂]
      exact ⟨cd, rfl⟩
    · rw [rowComboHomWith_fst_eq_leftRowCombo]
      have hfst : (fun k : Fin t₁ ↦ ((cd.1 k).val : ZMod p)) = uv.1 := funext fun k ↦ by
        have hlt : (uv.1 k).val < p ^ 2 :=
          (uv.1 k).val_lt.trans (by rw [sq]; exact lt_mul_of_one_lt_right hp.pos hp.one_lt)
        dsimp only [cd]
        rw [ZMod.val_natCast_of_lt hlt, ZMod.natCast_zmod_val]
      have hsnd : (fun j : Fin (t₂ - 1) ↦ cd.2 ⟨j.val + 1, by omega⟩) = uv.2 :=
        funext fun j ↦ by simp [cd]
      have hd0 : cd.2 ⟨0, by omega⟩ = lam := by simp [cd]
      rw [hfst, hsnd, hd0]
      dsimp only [uv]
      ext col; simp [ghLeftCoreMatrix_apply]

/-- For $p$ prime and $t_1, t_2 \ge 1$, the left punctured code
$\mathcal{H}_1 = \mathrm{ghLeftCode}\;p\;t_1\;t_2$ is a generalized Hadamard code over
$\mathbb{Z}_p$. -/
theorem isGenHadamardCode_ghLeftCode {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Coding.IsGenHadamardCode p (ghLeftCode p t₁ t₂) := by
  rw [Coding.isGenHadamardCode_def]
  refine ⟨p ^ (t₁ + t₂ - 2), ghLeftCoreMatrix p t₁ t₂ ht₁ ht₂, ?_,
    isGenHadamard_ghLeftCoreMatrix t₁ t₂ ht₁ ht₂,
    ghLeftCoreMatrix_row_zero t₁ t₂ ht₁ ht₂, ghLeftCoreMatrix_col_zero t₁ t₂ ht₁ ht₂,
    ghLeftCode_eq_genHadamardCode t₁ t₂ ht₁ ht₂⟩
  rw [alpha1_def, show t₁ + t₂ - 1 = (t₁ + t₂ - 2) + 1 by omega, pow_succ']

/-- For $p$ prime and $t_1, t_2 \ge 1$, the minimum Hamming distance of the left punctured code
$\mathcal{H}_1 = \mathrm{ghLeftCode}\;p\;t_1\;t_2$ equals $(p - 1)(\alpha_1 / p)$. -/
theorem hammingMinDist_ghLeftCode {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Set.hammingMinDist (ghLeftCode p t₁ t₂) = (p - 1) * (alpha1 p t₁ t₂ / p) :=
  (isGenHadamardCode_ghLeftCode t₁ t₂ ht₁ ht₂).hammingMinDist_eq (Fact.out : p.Prime).two_le

end LeftPuncturedCode

/-! ### 2. Right punctured code $H_2 = \Phi(\mathcal{H}_2)$ and Remark 3.1 analysis -/

section RightPuncturedCode

private lemma prime_ne_zero_zmod_sq {p : ℕ} [Fact p.Prime] : (p : ZMod (p ^ 2)) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  intro h0
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt (by rw [sq]; exact lt_mul_of_one_lt_right hp.pos hp.one_lt),
    ZMod.val_zero] at hv
  exact hp.ne_zero hv

private lemma snd_mem_ghRightAdditiveCode (p t₁ t₂ : ℕ)
    {w : MixedWord p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)} (hw : w ∈ ghAdditiveCode p t₁ t₂) :
    w.2 ∈ ghRightAdditiveCode p t₁ t₂ := by
  rw [ghRightAdditiveCode_def, AddSubgroup.mem_map]
  exact ⟨w, hw, rfl⟩

private lemma mixedGrayMap_mem_ghRightLinearCode (p t₁ t₂ : ℕ)
    {u₂ : Fin (alpha2 p t₁ t₂) → ZMod (p ^ 2)} (hu₂ : u₂ ∈ ghRightAdditiveCode p t₁ t₂) :
    Coding.mixedGrayMap p 0 (alpha2 p t₁ t₂) (0, u₂) ∈ ghRightLinearCode p t₁ t₂ := by
  rw [ghRightLinearCode_def, Set.mem_image]
  exact ⟨(0, u₂), ⟨u₂, hu₂, rfl⟩, rfl⟩

private lemma zero_mem_ghRightLinearCode (p t₁ t₂ : ℕ) :
    (0 : Fin (0 + p * alpha2 p t₁ t₂) → ZMod p) ∈ ghRightLinearCode p t₁ t₂ := by
  rw [← Coding.mixedGrayMap_zero p 0 (alpha2 p t₁ t₂)]
  exact mixedGrayMap_mem_ghRightLinearCode p t₁ t₂ (ghRightAdditiveCode p t₁ t₂).zero_mem

/-- Concrete counterexample to Remark 3.1 (`arXiv:2203.15657v1`, Section 3, `main.tex:471-473`) at
$(p, t_1, t_2) = (3, 1, 1)$: $H_2 = \Phi(\mathcal{H}_2)$ has minimum Hamming distance at most
$3 < 4 = (3 - 1)\alpha_2(3, 1, 1)$, witnessed by the right projection of
`genRow 3 1 1 0 - 3 • genRow 3 1 1 1`. -/
theorem remark2_counterexample_H3_11 :
    Set.hammingMinDist (ghRightLinearCode 3 1 1) ≤ 3 ∧ (3 - 1) * alpha2 3 1 1 = 4 := by
  refine ⟨?_, by simp [alpha2_one_one]⟩
  let w : MixedWord 3 (alpha1 3 1 1) (alpha2 3 1 1) := genRow 3 1 1 0 - 3 • genRow 3 1 1 1
  have hw_mem : w ∈ ghAdditiveCode 3 1 1 :=
    (ghAdditiveCode 3 1 1).sub_mem (genRow_mem_ghAdditiveCode 3 1 1 0)
      ((ghAdditiveCode 3 1 1).nsmul_mem (genRow_mem_ghAdditiveCode 3 1 1 1) 3)
  let c : Fin (0 + 3 * alpha2 3 1 1) → ZMod 3 := Coding.mixedGrayMap 3 0 (alpha2 3 1 1) (0, w.2)
  have hc_mem : c ∈ ghRightLinearCode 3 1 1 :=
    mixedGrayMap_mem_ghRightLinearCode 3 1 1 (snd_mem_ghRightAdditiveCode 3 1 1 hw_mem)
  have h0_mem : (0 : Fin (0 + 3 * alpha2 3 1 1) → ZMod 3) ∈ ghRightLinearCode 3 1 1 :=
    zero_mem_ghRightLinearCode 3 1 1
  have ha2_311 : alpha2 3 1 1 = 2 := by simp [alpha2_one_one]
  let k0 : Fin (alpha2 3 1 1) := ⟨0, by omega⟩
  let k1 : Fin (alpha2 3 1 1) := ⟨1, by omega⟩
  have hw2_0 : w.2 k0 = 0 := by
    change (genRow 3 1 1 0).2 k0 - 3 • (genRow 3 1 1 1).2 k0 = 0
    rw [genRow_def, genRow_def, genRowWith_snd, genRowWith_snd, genMatrixRightWith_one_one,
      baseRightMatrix_apply, baseRightMatrix_apply]
    have hk0 : (finCongr (alpha2_one_one 3) k0).val = 0 := rfl
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero, standardGenTuple_apply, hk0]
    decide
  have hw2_1 : w.2 k1 = (6 : ZMod 9) := by
    change (genRow 3 1 1 0).2 k1 - 3 • (genRow 3 1 1 1).2 k1 = 6
    rw [genRow_def, genRow_def, genRowWith_snd, genRowWith_snd, genMatrixRightWith_one_one,
      baseRightMatrix_apply, baseRightMatrix_apply]
    have hk1 : (finCongr (alpha2_one_one 3) k1).val = 1 := rfl
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero, standardGenTuple_apply, hk1]
    decide
  have hc_ne : c ≠ 0 := by
    intro h0
    have hpair := Coding.mixedGrayMap_injective 3 0 (alpha2 3 1 1)
      (h0.trans (Coding.mixedGrayMap_zero 3 0 _).symm)
    have hval := congrFun (congrArg Prod.snd hpair) k1
    simp only [Prod.snd_zero, Pi.zero_apply] at hval
    rw [hw2_1] at hval
    exact absurd hval (by decide)
  have hle := Set.hammingMinDist_le hc_mem h0_mem hc_ne
  have hdist : hammingDist c 0 = 3 := by
    rw [hammingDist_zero_right, Coding.hammingNorm_mixedGrayMap, Coding.mixedHomogeneousWeight_def,
      hammingNorm_zero, zero_add, Coding.vecHomogeneousWeight_def]
    let e : Fin 2 ≃ Fin (alpha2 3 1 1) := finCongr ha2_311.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_two]
    have he0 : e 0 = k0 := Fin.ext rfl
    have he1 : e 1 = k1 := Fin.ext rfl
    rw [he0, he1, hw2_0, hw2_1, Coding.homogeneousWeight_zero, zero_add,
      Coding.homogeneousWeight_def]
    decide
  exact hle.trans_eq hdist

private def rightLiftedCode (p t₁ t₂ : ℕ) : ZpZp2AdditiveCode p 0 (alpha2 p t₁ t₂) :=
  (ghRightAdditiveCode p t₁ t₂).map
    (AddMonoidHom.inr (Fin 0 → ZMod p) (Fin (alpha2 p t₁ t₂) → ZMod (p ^ 2)))

private lemma ghRightLinearCode_eq_image_rightLiftedCode (p t₁ t₂ : ℕ) :
    ghRightLinearCode p t₁ t₂ =
      Coding.mixedGrayMap p 0 (alpha2 p t₁ t₂) ''
        (rightLiftedCode p t₁ t₂ : Set (MixedWord p 0 (alpha2 p t₁ t₂))) := by
  ext c; simp [ghRightLinearCode_def, rightLiftedCode]

private lemma rightLiftedCode_nontrivial {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    (rightLiftedCode p t₁ t₂ : Set (MixedWord p 0 (alpha2 p t₁ t₂))).Nontrivial := by
  have hp : p.Prime := Fact.out
  let w0 := genRow p t₁ t₂ ⟨0, by omega⟩
  have hw0_mem : (0, w0.2) ∈ rightLiftedCode p t₁ t₂ :=
    ⟨w0.2, snd_mem_ghRightAdditiveCode p t₁ t₂
      (genRow_mem_ghAdditiveCode p t₁ t₂ ⟨0, by omega⟩), rfl⟩
  have hw0_ne : (0, w0.2) ≠ (0 : MixedWord p 0 (alpha2 p t₁ t₂)) := by
    intro h0
    let k0 : Fin (alpha2 p t₁ t₂) := ⟨0, alpha2_pos p t₁ t₂ hp.two_le ht₁ ht₂⟩
    have hk0 := congrFun (congrArg Prod.snd h0) k0
    simp only [w0, genRow_def, genRowWith_snd,
      genMatrixRightWith_row_zero t₁ t₂ (standardGenTuple p) ht₁ ht₂ ⟨0, by omega⟩ rfl k0,
      Prod.snd_zero, Pi.zero_apply] at hk0
    exact prime_ne_zero_zmod_sq hk0
  exact ⟨(0, w0.2), hw0_mem, 0, (rightLiftedCode p t₁ t₂).zero_mem, hw0_ne⟩

private lemma ghLinearCode_minDist_decomp {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Set.hammingMinDist (ghLinearCode p t₁ t₂) =
      (p - 1) * p ^ (t₁ + t₂ - 2) + (p - 1) * alpha2 p t₁ t₂ := by
  have hp : p.Prime := Fact.out
  rw [hammingMinDist_ghLinearCode t₁ t₂ ht₁ ht₂, alpha1_def,
    show t₁ + t₂ - 1 = (t₁ + t₂ - 2) + 1 by omega, pow_succ', ← mul_add,
    Nat.mul_div_cancel_left (p ^ (t₁ + t₂ - 2) + alpha2 p t₁ t₂) hp.pos, mul_add]

/-- Universal lower bound on the minimum Hamming distance of $H_2 = \Phi(\mathcal{H}_2)$ for all
primes $p$ and $t_1, t_2 \ge 1$:
$(p - 1)\alpha_2(p, t_1, t_2) - p^{t_1 + t_2 - 2} \le d_{\mathrm{H}}(H_2)$. -/
theorem hammingMinDist_ghRightLinearCode_ge {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    (p - 1) * alpha2 p t₁ t₂ - p ^ (t₁ + t₂ - 2) ≤
      Set.hammingMinDist (ghRightLinearCode p t₁ t₂) := by
  have hp : p.Prime := Fact.out
  rw [ghRightLinearCode_eq_image_rightLiftedCode,
    Coding.hammingMinDist_image_mixedGrayMap (p := p) (rightLiftedCode p t₁ t₂)
      (rightLiftedCode_nontrivial t₁ t₂ ht₁ ht₂)]
  obtain ⟨z₀, hz₀, w₀, hw₀, hz₀_ne⟩ := rightLiftedCode_nontrivial (p := p) t₁ t₂ ht₁ ht₂
  refine le_csInf ⟨Coding.mixedHomogeneousWeight p 0 (alpha2 p t₁ t₂) (z₀ - w₀),
    z₀ - w₀, (rightLiftedCode p t₁ t₂).sub_mem hz₀ hw₀, sub_ne_zero.mpr hz₀_ne, rfl⟩ ?_
  rintro d ⟨z, hz, hz_ne, rfl⟩
  rw [rightLiftedCode, AddSubgroup.mem_map] at hz
  obtain ⟨u₂, hu₂, rfl⟩ := hz
  rw [ghRightAdditiveCode_def, AddSubgroup.mem_map] at hu₂
  obtain ⟨w, hw_mem, rfl⟩ := hu₂
  have hw_ne : w ≠ 0 := fun h0 ↦ hz_ne (by simp [h0])
  let c := Coding.mixedGrayMap p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂) w
  have hc_mem : c ∈ ghLinearCode p t₁ t₂ := by
    rw [ghLinearCode_def, ghLinearCodeWith_def, ghAdditiveCodeWith_standard]
    exact ⟨w, hw_mem, rfl⟩
  have hc_ne : c ≠ 0 := fun h0 ↦ hw_ne (Coding.mixedGrayMap_injective p
    (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)
    (h0.trans (Coding.mixedGrayMap_zero p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)).symm))
  have hle := Set.hammingMinDist_le hc_mem (zero_mem_ghLinearCode p t₁ t₂) hc_ne
  rw [ghLinearCode_minDist_decomp t₁ t₂ ht₁ ht₂, hammingDist_zero_right,
    Coding.hammingNorm_mixedGrayMap, Coding.mixedHomogeneousWeight_def] at hle
  have hleft_le : hammingNorm w.1 ≤ (p - 1) * p ^ (t₁ + t₂ - 2) + p ^ (t₁ + t₂ - 2) := by
    calc hammingNorm w.1 ≤ Fintype.card (Fin (alpha1 p t₁ t₂)) := Finset.card_le_univ _
      _ = p ^ ((t₁ + t₂ - 2) + 1) := by
          rw [Fintype.card_fin, alpha1_def, show t₁ + t₂ - 1 = (t₁ + t₂ - 2) + 1 by omega]
      _ = ((p - 1) + 1) * p ^ (t₁ + t₂ - 2) := by rw [pow_succ', Nat.sub_add_cancel hp.pos]
      _ = (p - 1) * p ^ (t₁ + t₂ - 2) + p ^ (t₁ + t₂ - 2) := by ring
  have hwt0 : Coding.mixedHomogeneousWeight p 0 (alpha2 p t₁ t₂) (0, w.2) =
      Coding.vecHomogeneousWeight p (alpha2 p t₁ t₂) w.2 := by
    simp [Coding.mixedHomogeneousWeight_def]
  change (p - 1) * alpha2 p t₁ t₂ - p ^ (t₁ + t₂ - 2) ≤
    Coding.mixedHomogeneousWeight p 0 (alpha2 p t₁ t₂) (0, w.2)
  rw [hwt0]; omega

private lemma exists_right_col_row0_p_row1_zero {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 2 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    ∃ col : Fin (alpha2 p t₁ t₂),
      genMatrixRight p t₁ t₂ ⟨0, by omega⟩ col = (p : ZMod (p ^ 2)) ∧
        genMatrixRight p t₁ t₂ ⟨1, by omega⟩ col = 0 := by
  have hp : p.Prime := Fact.out
  induction t₂, ht₂ using Nat.le_induction with
  | base =>
    induction t₁, ht₁ using Nat.le_induction with
    | base =>
      let b0 : Fin (p - 1) := ⟨0, Nat.sub_pos_of_lt hp.one_lt⟩
      let c0 : Fin (alpha1 p 1 1) := ⟨0, alpha1_pos p 1 1 hp.two_le⟩
      refine ⟨finCongr (alpha2_succ_left p 1 1 le_rfl le_rfl).symm
        (stepOneRightEquiv p (alpha1 p 1 1) (alpha2 p 1 1) (Sum.inl (b0, c0))), ?_, ?_⟩
      · rw [genMatrixRight_def,
          genMatrixRightWith_stepOne_row_inl p 1 (standardGenTuple p) le_rfl ⟨0, by decide⟩ b0 c0,
          genMatrixLeftWith_one_one, baseLeftMatrix_apply]
        simp [liftMulP_one]
      · rw [genMatrixRight_def,
          genMatrixRightWith_stepOne_row_inl p 1 (standardGenTuple p) le_rfl ⟨1, by decide⟩ b0 c0,
          genMatrixLeftWith_one_one, baseLeftMatrix_apply]
        simp [c0]
    | succ t₁ ht₁ ih₁ =>
      obtain ⟨col, h0, h1⟩ := ih₁
      refine ⟨finCongr (alpha2_succ_left p t₁ 1 (by omega) le_rfl).symm
        (stepOneRightEquiv p (alpha1 p t₁ 1) (alpha2 p t₁ 1)
          (Sum.inr (⟨0, pow_pos hp.pos 2⟩, col))), ?_, ?_⟩
      · rw [genMatrixRight_def,
          genMatrixRightWith_stepOne_row_inr p t₁ (standardGenTuple p) (by omega)
            ⟨0, by omega⟩ ⟨0, pow_pos hp.pos 2⟩ col, ← genMatrixRight_def]
        exact h0
      · rw [genMatrixRight_def,
          genMatrixRightWith_stepOne_row_inr p t₁ (standardGenTuple p) (by omega)
            ⟨1, by omega⟩ ⟨0, pow_pos hp.pos 2⟩ col, ← genMatrixRight_def]
        exact h1
  | succ t₂ ht₂ ih₂ =>
    obtain ⟨col, h0, h1⟩ := ih₂
    refine ⟨finCongr (alpha2_succ_right p t₁ t₂ (by omega) ht₂).symm
      (stepTwoRightEquiv p (alpha2 p t₁ t₂) (⟨0, hp.pos⟩, col)), ?_, ?_⟩
    · rw [genMatrixRight_def,
        genMatrixRightWith_stepTwo_row p t₁ t₂ (standardGenTuple p) (by omega) ht₂
          ⟨0, by omega⟩ ⟨0, hp.pos⟩ col, ← genMatrixRight_def]
      exact h0
    · rw [genMatrixRight_def,
        genMatrixRightWith_stepTwo_row p t₁ t₂ (standardGenTuple p) (by omega) ht₂
          ⟨1, by omega⟩ ⟨0, hp.pos⟩ col, ← genMatrixRight_def]
      exact h1

private lemma hammingNorm_witness_sub {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    hammingNorm (Coding.mixedGrayMap p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)
      (genRow p t₁ t₂ ⟨0, by omega⟩ - p • genRow p t₁ t₂ ⟨1, by omega⟩)) =
      (p - 1) * p ^ (t₁ + t₂ - 2) + (p - 1) * alpha2 p t₁ t₂ := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let j0 : Fin t₂ := ⟨0, by omega⟩
  let i0 : Fin t₁ := ⟨0, by omega⟩
  have hsingle : rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂ (0, Pi.single j0 1) =
      (fun _ ↦ 1, fun _ ↦ ((1 : ZMod p).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by
    ext col
    · rw [rowComboHomWith_fst]
      simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, zero_mul, Finset.sum_const_zero,
        zero_add]
      rw [Finset.sum_eq_single j0]
      · simp [j0, genMatrixLeftWith_row_zero p t₁ t₂ (standardGenTuple p) ht₁ ht₂ ⟨0, _⟩ rfl]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hj; exact absurd (Finset.mem_univ j0) hj
    · rw [rowComboHomWith_snd]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single j0]
      · simp [j0, genMatrixRightWith_row_zero t₁ t₂ (standardGenTuple p) ht₁ ht₂ ⟨0, _⟩ rfl]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hj; exact absurd (Finset.mem_univ j0) hj
  have hrow0 : genRow p t₁ t₂ ⟨0, by omega⟩ =
      rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂ (0, Pi.single j0 1) := by
    rw [hsingle]; ext col
    · rw [genRow_def, genRowWith_fst]
      exact genMatrixLeftWith_row_zero p t₁ t₂ (standardGenTuple p) ht₁ ht₂ ⟨0, _⟩ rfl col
    · rw [genRow_def, genRowWith_snd]
      simp [genMatrixRightWith_row_zero t₁ t₂ (standardGenTuple p) ht₁ ht₂ ⟨0, _⟩ rfl, ZMod.val_one]
  have hrow1 : p • genRow p t₁ t₂ ⟨1, by omega⟩ =
      rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂ (Pi.single i0 (p : ZMod (p ^ 2)), 0) := by
    ext col
    · rw [Prod.smul_fst, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
        rowComboHomWith_fst]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single i0]
      · have hval : ((p : ZMod (p ^ 2)).val : ZMod p) = 0 := by
          rw [ZMod.val_natCast_of_lt (by rw [sq]; exact lt_mul_of_one_lt_right hp.pos hp.one_lt),
            ZMod.natCast_self]
        rw [Pi.single_eq_same, hval, zero_mul]
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro hi; exact absurd (Finset.mem_univ i0) hi
    · rw [Prod.smul_snd, Pi.smul_apply, nsmul_eq_mul, rowComboHomWith_snd]
      simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, zero_mul, Finset.sum_const_zero,
        add_zero]
      rw [Finset.sum_eq_single i0]
      · rw [Pi.single_eq_same, genRow_def, genRowWith_snd]
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro hi; exact absurd (Finset.mem_univ i0) hi
  let uv : (Fin t₁ → ZMod (p ^ 2)) × (Fin (t₂ - 1) → ZMod p) :=
    (Pi.single i0 (-(p : ZMod (p ^ 2))), 0)
  let idx := (coreRowEquiv p t₁ t₂ ht₁ ht₂).symm uv
  have hw_eq : genRow p t₁ t₂ ⟨0, by omega⟩ - p • genRow p t₁ t₂ ⟨1, by omega⟩ =
      rowComboHomWith t₁ t₂ (standardGenTuple p) ht₁ ht₂
        (coreToCombo p t₁ t₂ (coreRowEquiv p t₁ t₂ ht₁ ht₂ idx) + (0, Pi.single j0 1)) := by
    rw [hrow0, hrow1, ← map_sub]
    congr 1; rw [Equiv.apply_symm_apply]
    ext k
    · simp only [Prod.fst_sub, Pi.sub_apply, Pi.zero_apply, zero_sub, Prod.fst_add, Pi.add_apply,
        coreToCombo_fst, uv, add_zero]
      by_cases hk : k = i0
      · subst hk; simp
      · simp [hk]
    · simp only [Prod.snd_sub, Pi.sub_apply, Pi.zero_apply, sub_zero, Prod.snd_add, Pi.add_apply,
        coreToCombo_snd, uv]
      split_ifs <;> simp
  let H := ghCoreMatrixWith p t₁ t₂ (standardGenTuple p) ht₁ ht₂
  let H' : Matrix (Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂))
      (Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂)) (ZMod p) :=
    Matrix.of fun r s ↦ H r s + (if r = idx then 1 else 0) + 0
  let z0 : Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂) :=
    ⟨0, by rw [alpha1_add_p_mul_alpha2 p t₁ t₂ ht₁ ht₂]; exact pow_pos hp.pos _⟩
  have hidx_ne : idx ≠ z0 := by
    intro h0
    have huv0 := congrArg (coreRowEquiv p t₁ t₂ ht₁ ht₂) h0
    simp only [idx, Equiv.apply_symm_apply, coreRowEquiv_zero p t₁ t₂ ht₁ ht₂ z0 rfl] at huv0
    have hi0 := congrFun (congrArg Prod.fst huv0) i0
    simp only [uv, Pi.single_eq_same, Prod.fst_zero, Pi.zero_apply, neg_eq_zero] at hi0
    exact prime_ne_zero_zmod_sq hi0
  have hH_norm := isNormalizedGenHadamard_ghCoreMatrixWith t₁ t₂
    (isValidGenTuple_standardGenTuple p) ht₁ ht₂
  have hH_gh : H.IsGenHadamard p (p ^ (2 * t₁ + t₂ - 2)) :=
    hH_norm.isGenHadamard.submatrix_equiv
      (finCongr (alpha1_add_p_mul_alpha2_eq p t₁ t₂ ht₁ ht₂))
      (finCongr (alpha1_add_p_mul_alpha2_eq p t₁ t₂ ht₁ ht₂))
  have hH'_gh : H'.IsGenHadamard p (p ^ (2 * t₁ + t₂ - 2)) :=
    hH_gh.add_row_col (fun r ↦ if r = idx then 1 else 0) 0
  have hrow_idx : Coding.mixedGrayMap p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)
      (genRow p t₁ t₂ ⟨0, by omega⟩ - p • genRow p t₁ t₂ ⟨1, by omega⟩) = H' idx := by
    rw [hw_eq, map_add, hsingle, Coding.mixedGrayMap_add_const_shift]
    ext s; simp [H', H, ghCoreMatrixWith_apply]
  have hrow_z0 : (0 : Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂) → ZMod p) = H' z0 := by
    ext s
    have hHz0 : H z0 s = 0 := by
      simp only [H, ghCoreMatrixWith_apply, coreRowEquiv_zero p t₁ t₂ ht₁ ht₂ z0 rfl,
        map_zero, Coding.mixedGrayMap_zero, Pi.zero_apply]
    simp [H', hHz0, Ne.symm hidx_ne]
  rw [← hammingDist_zero_right, hrow_idx, hrow_z0,
    Coding.hammingDist_row_of_isGenHadamard hp.pos hH'_gh hidx_ne]
  have hsub := alpha2_eq_sub p t₁ t₂ hp.pos ht₁ ht₂
  have hpow_le : p ^ (t₁ + t₂ - 2) ≤ p ^ (2 * t₁ + t₂ - 2) :=
    Nat.pow_le_pow_right hp.pos (by omega)
  have hadd_pow : alpha2 p t₁ t₂ + p ^ (t₁ + t₂ - 2) = p ^ (2 * t₁ + t₂ - 2) := by omega
  calc (p - 1) * p ^ (2 * t₁ + t₂ - 2)
      = (p - 1) * (alpha2 p t₁ t₂ + p ^ (t₁ + t₂ - 2)) := by rw [hadd_pow]
    _ = (p - 1) * p ^ (t₁ + t₂ - 2) + (p - 1) * alpha2 p t₁ t₂ := by ring

/-- Exact minimum Hamming distance of $H_2 = \Phi(\mathcal{H}_2)$ whenever $3 \le p$ or
$2 \le t_1$ ($p$ prime, $t_1, t_2 \ge 1$):
$d_{\mathrm{H}}(H_2) = (p - 1)\alpha_2(p, t_1, t_2) - p^{t_1 + t_2 - 2}$. -/
theorem hammingMinDist_ghRightLinearCode_eq {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (hcase : 3 ≤ p ∨ 2 ≤ t₁) :
    Set.hammingMinDist (ghRightLinearCode p t₁ t₂) =
      (p - 1) * alpha2 p t₁ t₂ - p ^ (t₁ + t₂ - 2) := by
  have hp : p.Prime := Fact.out
  apply le_antisymm _ (hammingMinDist_ghRightLinearCode_ge t₁ t₂ ht₁ ht₂)
  let r0 : Fin (t₁ + t₂) := ⟨0, by omega⟩
  let r1 : Fin (t₁ + t₂) := ⟨1, by omega⟩
  let w : MixedWord p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂) :=
    genRow p t₁ t₂ r0 - p • genRow p t₁ t₂ r1
  have hw_mem : w ∈ ghAdditiveCode p t₁ t₂ :=
    (ghAdditiveCode p t₁ t₂).sub_mem (genRow_mem_ghAdditiveCode p t₁ t₂ r0)
      ((ghAdditiveCode p t₁ t₂).nsmul_mem (genRow_mem_ghAdditiveCode p t₁ t₂ r1) p)
  have hw1 : w.1 = fun _ ↦ 1 := by
    ext col
    change (genRow p t₁ t₂ r0).1 col - p • (genRow p t₁ t₂ r1).1 col = 1
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul, sub_zero, genRow_def, genRowWith_fst]
    exact genMatrixLeftWith_row_zero p t₁ t₂ (standardGenTuple p) ht₁ ht₂ r0 rfl col
  have hw2_ne : w.2 ≠ 0 := by
    rcases hcase with hp3 | ht12
    · let k1 : Fin (p - 1) := ⟨1, by omega⟩
      let col := distinguishedRightCol p hp.two_le t₁ t₂ ht₁ ht₂ k1
      intro h0
      have hcol := congrFun h0 col
      change (genRow p t₁ t₂ r0).2 col - p • (genRow p t₁ t₂ r1).2 col = 0 at hcol
      rw [nsmul_eq_mul, genRow_def, genRow_def, genRowWith_snd, genRowWith_snd,
        genMatrixRightWith_distinguishedRightCol, genMatrixRightWith_distinguishedRightCol] at hcol
      have hr0_val : r0.val = 0 := rfl
      have hr1_val : r1.val = 1 := rfl
      simp only [hr0_val, ↓reduceIte, hr1_val, Nat.one_ne_zero, standardGenTuple_apply, k1] at hcol
      have hcast2 : ((1 + 1 : ℕ) : ZMod (p ^ 2)) = 2 := by norm_num
      rw [hcast2] at hcol
      have hneg : -(p : ZMod (p ^ 2)) = 0 := by
        calc -(p : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) - (p : ZMod (p ^ 2)) * 2 := by ring
          _ = 0 := hcol
      exact prime_ne_zero_zmod_sq (neg_eq_zero.mp hneg)
    · obtain ⟨col, hcol0, hcol1⟩ := exists_right_col_row0_p_row1_zero (p := p) t₁ t₂ ht12 ht₂
      intro h0
      have hcol := congrFun h0 col
      change (genRow p t₁ t₂ r0).2 col - p • (genRow p t₁ t₂ r1).2 col = 0 at hcol
      rw [nsmul_eq_mul, genRow_def, genRow_def, genRowWith_snd, genRowWith_snd,
        ← genMatrixRight_def] at hcol
      change genMatrixRight p t₁ t₂ ⟨0, by omega⟩ col -
        (p : ZMod (p ^ 2)) * genMatrixRight p t₁ t₂ ⟨1, by omega⟩ col = 0 at hcol
      rw [hcol0, hcol1, mul_zero, sub_zero] at hcol
      exact prime_ne_zero_zmod_sq hcol
  let c : Fin (0 + p * alpha2 p t₁ t₂) → ZMod p :=
    Coding.mixedGrayMap p 0 (alpha2 p t₁ t₂) (0, w.2)
  have hc_mem : c ∈ ghRightLinearCode p t₁ t₂ :=
    mixedGrayMap_mem_ghRightLinearCode p t₁ t₂ (snd_mem_ghRightAdditiveCode p t₁ t₂ hw_mem)
  have h0_mem : (0 : Fin (0 + p * alpha2 p t₁ t₂) → ZMod p) ∈ ghRightLinearCode p t₁ t₂ :=
    zero_mem_ghRightLinearCode p t₁ t₂
  have hc_ne : c ≠ 0 := fun h0 ↦ hw2_ne (congrArg Prod.snd
    (Coding.mixedGrayMap_injective p 0 (alpha2 p t₁ t₂)
      (h0.trans (Coding.mixedGrayMap_zero p 0 (alpha2 p t₁ t₂)).symm)))
  have hle0 := Set.hammingMinDist_le hc_mem h0_mem hc_ne
  have hle' : hammingDist c 0 ≤ Coding.vecHomogeneousWeight p (alpha2 p t₁ t₂) w.2 := by
    rw [hammingDist_zero_right, Coding.hammingNorm_mixedGrayMap (p := p),
      Coding.mixedHomogeneousWeight_def, hammingNorm_zero, zero_add]
  have hle := hle0.trans hle'
  have htot := hammingNorm_witness_sub (p := p) t₁ t₂ ht₁ ht₂
  rw [Coding.hammingNorm_mixedGrayMap (p := p), Coding.mixedHomogeneousWeight_def] at htot
  change hammingNorm w.1 + Coding.vecHomogeneousWeight p (alpha2 p t₁ t₂) w.2 = _ at htot
  have hleft_eq : hammingNorm w.1 = (p - 1) * p ^ (t₁ + t₂ - 2) + p ^ (t₁ + t₂ - 2) := by
    have : NeZero p := ⟨hp.ne_zero⟩
    have hone : (1 : ZMod p) ≠ 0 := one_ne_zero
    calc hammingNorm w.1
        = hammingNorm (fun _ : Fin (alpha1 p t₁ t₂) ↦ (1 : ZMod p)) := congrArg hammingNorm hw1
      _ = Fintype.card (Fin (alpha1 p t₁ t₂)) := by
          rw [hammingNorm, Finset.filter_true_of_mem (fun _ _ ↦ hone), Finset.card_univ]
      _ = (p - 1) * p ^ (t₁ + t₂ - 2) + p ^ (t₁ + t₂ - 2) := by
          have hp2 := hp.two_le
          rw [Fintype.card_fin, alpha1_def, show t₁ + t₂ - 1 = (t₁ + t₂ - 2) + 1 by omega,
            pow_succ']
          nth_rw 1 [show p = (p - 1) + 1 by omega]
          rw [add_mul, one_mul]
  have hwt2 : Coding.vecHomogeneousWeight p (alpha2 p t₁ t₂) w.2 =
      (p - 1) * alpha2 p t₁ t₂ - p ^ (t₁ + t₂ - 2) := by
    have hsum := hleft_eq ▸ htot
    dsimp only [w, r0, r1] at hsum
    exact Nat.eq_sub_of_add_eq (by linarith)
  exact hle.trans_eq hwt2

/-- Refutation of Remark 3.1 (`arXiv:2203.15657v1`, Section 3, `main.tex:471-473`) for all
primes $p$ and $t_1, t_2 \ge 1$ with $3 \le p$ or $2 \le t_1$: $d_{\mathrm{H}}(H_2) \neq
(p - 1)\alpha_2$. -/
theorem not_hammingMinDist_ghRightLinearCode_eq_remark2 {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (hcase : 3 ≤ p ∨ 2 ≤ t₁) :
    Set.hammingMinDist (ghRightLinearCode p t₁ t₂) ≠ (p - 1) * alpha2 p t₁ t₂ := by
  have hp : p.Prime := Fact.out
  rw [hammingMinDist_ghRightLinearCode_eq t₁ t₂ ht₁ ht₂ hcase]
  have hpow_pos : 0 < p ^ (t₁ + t₂ - 2) := pow_pos hp.pos _
  have ha2_pos : 0 < alpha2 p t₁ t₂ := alpha2_pos p t₁ t₂ hp.two_le ht₁ ht₂
  have hp2 := hp.two_le
  have hp1 : 1 ≤ p - 1 := by omega
  have hprod_pos : 0 < (p - 1) * alpha2 p t₁ t₂ := Nat.mul_pos hp1 ha2_pos
  exact ne_of_lt (Nat.sub_lt hprod_pos hpow_pos)

private lemma genMatrixRight_two_one_row_zero_and_one (t₂ : ℕ) (ht₂ : 1 ≤ t₂)
    (col : Fin (alpha2 2 1 t₂)) :
    genMatrixRightWith 2 1 t₂ (standardGenTuple 2) ⟨0, by omega⟩ col =
        (2 : ZMod 4) * genMatrixRightWith 2 1 t₂ (standardGenTuple 2) ⟨1, by omega⟩ col ∧
      (genMatrixRightWith 2 1 t₂ (standardGenTuple 2) ⟨1, by omega⟩ col).val % 2 = 1 := by
  induction t₂, ht₂ using Nat.le_induction with
  | base =>
    simp only [genMatrixRightWith_one_one, baseRightMatrix_apply, ↓reduceIte,
      Nat.one_ne_zero, standardGenTuple_apply]
    have hlt := (finCongr (alpha2_one_one 2) col).isLt
    simp only [Nat.reduceSubDiff] at hlt
    have h0 : (finCongr (alpha2_one_one 2) col).val = 0 := Nat.lt_one_iff.mp hlt
    simp only [h0, zero_add, Nat.cast_one, mul_one]
    exact ⟨rfl, by decide⟩
  | succ t₂ ht₂ ih =>
    let col' := finCongr (alpha2_succ_right 2 1 t₂ le_rfl ht₂) col
    obtain ⟨⟨b, c⟩, hcol'⟩ := (stepTwoRightEquiv 2 (alpha2 2 1 t₂)).surjective col'
    have hcol : col = finCongr (alpha2_succ_right 2 1 t₂ le_rfl ht₂).symm
        (stepTwoRightEquiv 2 (alpha2 2 1 t₂) (b, c)) := by
      have hsymm := congrArg (finCongr (alpha2_succ_right 2 1 t₂ le_rfl ht₂)).symm hcol'
      simpa [col'] using hsymm.symm
    rw [hcol,
      genMatrixRightWith_stepTwo_row 2 1 t₂ (standardGenTuple 2) le_rfl ht₂ ⟨0, by omega⟩ b c,
      genMatrixRightWith_stepTwo_row 2 1 t₂ (standardGenTuple 2) le_rfl ht₂ ⟨1, by omega⟩ b c]
    exact ih c

private lemma zmod4_val_mod_two_add_two_mul (a b : ZMod 4) (ha : a.val % 2 = 1) :
    (a + 2 * b).val % 2 = 1 := by
  revert a b; decide

private lemma zmod4_eq_two_of_even_ne_zero (a : ZMod 4) (ha : a.val % 2 = 0) (ha0 : a ≠ 0) :
    a = 2 := by
  revert a; decide

private lemma zmod4_two_mul_of_odd (b : ZMod 4) (hb : b.val % 2 = 1) : (2 : ZMod 4) * b = 2 := by
  revert b; decide

private lemma zmod4_mul_odd_val_mod_two (a b : ZMod 4) (ha : a.val % 2 = 1) (hb : b.val % 2 = 1) :
    (a * b).val % 2 = 1 := by
  revert a b; decide

/-- In the single remaining binary boundary case $(p, t_1) = (2, 1)$ ($t_2 \ge 1$), Remark 3.1
(`main.tex:471-473`) holds: $d_{\mathrm{H}}(H_2) = (2 - 1)\alpha_2(2, 1, t_2)$. -/
theorem hammingMinDist_ghRightLinearCode_two_one (t₂ : ℕ) (ht₂ : 1 ≤ t₂) :
    Set.hammingMinDist (ghRightLinearCode 2 1 t₂) = (2 - 1) * alpha2 2 1 t₂ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply le_antisymm
  · let w₁ := genRow 2 1 t₂ ⟨1, by omega⟩
    have hw₁_odd : ∀ col : Fin (alpha2 2 1 t₂), (w₁.2 col).val % 2 = 1 := fun col ↦ by
      dsimp only [w₁]; rw [genRow_def, genRowWith_snd]
      exact (genMatrixRight_two_one_row_zero_and_one t₂ ht₂ col).2
    have hw₁_wt : Coding.vecHomogeneousWeight 2 (alpha2 2 1 t₂) w₁.2 = (2 - 1) * alpha2 2 1 t₂ := by
      rw [Coding.vecHomogeneousWeight_def]
      have hterm : ∀ col : Fin (alpha2 2 1 t₂),
          Coding.homogeneousWeight 2 (w₁.2 col) = 2 - 1 := fun col ↦ by
        have hodd := hw₁_odd col
        have hne : w₁.2 col ≠ 0 := fun h0 ↦ by simp [h0] at hodd
        simp [Coding.homogeneousWeight_def, hne, hodd]
      simp_rw [hterm, sum_fin_const_left, Nat.mul_comm]
    have hw₁_ne : w₁.2 ≠ 0 := fun h0 ↦ by
      have ha2 : 0 < alpha2 2 1 t₂ := alpha2_pos 2 1 t₂ le_rfl le_rfl ht₂
      rw [h0, Coding.vecHomogeneousWeight_zero] at hw₁_wt; omega
    let c := Coding.mixedGrayMap 2 0 (alpha2 2 1 t₂) (0, w₁.2)
    have hc_mem : c ∈ ghRightLinearCode 2 1 t₂ :=
      mixedGrayMap_mem_ghRightLinearCode 2 1 t₂
        (snd_mem_ghRightAdditiveCode 2 1 t₂ (genRow_mem_ghAdditiveCode 2 1 t₂ ⟨1, by omega⟩))
    have hc_ne : c ≠ 0 := fun h0 ↦ hw₁_ne (congrArg Prod.snd
      (Coding.mixedGrayMap_injective 2 0 (alpha2 2 1 t₂)
        (h0.trans (Coding.mixedGrayMap_zero 2 0 _).symm)))
    have hle := Set.hammingMinDist_le hc_mem (zero_mem_ghRightLinearCode 2 1 t₂) hc_ne
    have hdist : hammingDist c 0 = (2 - 1) * alpha2 2 1 t₂ := by
      rw [hammingDist_zero_right, Coding.hammingNorm_mixedGrayMap,
        Coding.mixedHomogeneousWeight_def, hammingNorm_zero, zero_add]
      exact hw₁_wt
    exact hle.trans_eq hdist
  · rw [ghRightLinearCode_eq_image_rightLiftedCode,
      Coding.hammingMinDist_image_mixedGrayMap (p := 2) (rightLiftedCode 2 1 t₂)
        (rightLiftedCode_nontrivial (p := 2) 1 t₂ le_rfl ht₂)]
    obtain ⟨z₀, hz₀, w₀, hw₀, hz₀_ne⟩ := rightLiftedCode_nontrivial (p := 2) 1 t₂ le_rfl ht₂
    refine le_csInf ⟨Coding.mixedHomogeneousWeight 2 0 (alpha2 2 1 t₂) (z₀ - w₀),
      z₀ - w₀, (rightLiftedCode 2 1 t₂).sub_mem hz₀ hw₀, sub_ne_zero.mpr hz₀_ne, rfl⟩ ?_
    rintro d ⟨z, hz, hz_ne, rfl⟩
    rw [rightLiftedCode, AddSubgroup.mem_map] at hz
    obtain ⟨u₂, hu₂, rfl⟩ := hz
    rw [ghRightAdditiveCode_def, AddSubgroup.mem_map] at hu₂
    obtain ⟨w, hw_mem, rfl⟩ := hu₂
    have hu2_ne : w.2 ≠ 0 := fun h0 ↦ hz_ne (Prod.ext rfl h0)
    rw [ghAdditiveCode_def,
      ← range_rowComboHomWith 1 t₂ (standardGenTuple 2) le_rfl ht₂] at hw_mem
    obtain ⟨cd, rfl⟩ := hw_mem
    let c₁ : ZMod 4 := cd.1 0 + ((cd.2 ⟨0, by omega⟩).val : ZMod 4) * 2
    let d_tail : Fin (t₂ - 1) → ZMod 2 := fun j ↦ cd.2 ⟨j.val + 1, by omega⟩
    let cd' : (Fin 1 → ZMod 4) × (Fin t₂ → ZMod 2) :=
      (fun _ ↦ c₁, fun j ↦ if hj : j.val = 0 then 0 else d_tail ⟨j.val - 1, by omega⟩)
    let w' := rowComboHomWith 1 t₂ (standardGenTuple 2) le_rfl ht₂ cd'
    have hw'_snd : w'.2 = (rowComboHomWith 1 t₂ (standardGenTuple 2) le_rfl ht₂ cd).2 := by
      ext col
      rw [rowComboHomWith_snd, rowComboHomWith_snd, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Finset.sum_singleton]
      let e : Fin ((t₂ - 1) + 1) ≃ Fin t₂ := finCongr (by omega)
      rw [← Equiv.sum_comp e, ← Equiv.sum_comp e, Fin.sum_univ_succ, Fin.sum_univ_succ]
      have he0 : e 0 = ⟨0, by omega⟩ := Fin.ext rfl
      have hrow0 := (genMatrixRight_two_one_row_zero_and_one t₂ ht₂ col).1
      have hrest : (∑ j : Fin (t₂ - 1), ((cd'.2 (e j.succ)).val : ZMod 4) *
          genMatrixRightWith 2 1 t₂ (standardGenTuple 2)
            (if (e j.succ).val = 0 then ⟨0, by omega⟩ else ⟨1 + (e j.succ).val, by omega⟩) col) =
          ∑ j : Fin (t₂ - 1), ((cd.2 (e j.succ)).val : ZMod 4) *
            genMatrixRightWith 2 1 t₂ (standardGenTuple 2)
              (if (e j.succ).val = 0 then ⟨0, by omega⟩ else ⟨1 + (e j.succ).val, by omega⟩)
              col :=
        Finset.sum_congr rfl fun j _ ↦ by
          have hej : e j.succ = ⟨j.val + 1, by omega⟩ := Fin.ext rfl
          simp [cd', d_tail, hej]
      rw [he0, hrest]
      simp only [cd', Fin.val_zero, zero_add, ↓reduceDIte, ↓reduceIte, ZMod.val_zero, Nat.cast_zero,
        zero_mul, c₁]
      rw [hrow0]; ring
    have hwt0 : Coding.mixedHomogeneousWeight 2 0 (alpha2 2 1 t₂) (0, w'.2) =
        Coding.vecHomogeneousWeight 2 (alpha2 2 1 t₂) w'.2 := by
      simp [Coding.mixedHomogeneousWeight_def]
    change (2 - 1) * alpha2 2 1 t₂ ≤ Coding.mixedHomogeneousWeight 2 0 (alpha2 2 1 t₂)
      (0, (rowComboHomWith 1 t₂ (standardGenTuple 2) le_rfl ht₂ cd).2)
    rw [← hw'_snd, hwt0]
    by_cases hc₁_odd : c₁.val % 2 = 1
    · rw [Coding.vecHomogeneousWeight_def]
      have hcol_wt : ∀ col : Fin (alpha2 2 1 t₂),
          Coding.homogeneousWeight 2 (w'.2 col) = 2 - 1 := by
        intro col
        have hodd1 := (genMatrixRight_two_one_row_zero_and_one t₂ ht₂ col).2
        have hdiv : ∀ j : Fin t₂, ∃ z : ZMod 2,
            genMatrixRightWith 2 1 t₂ (standardGenTuple 2)
              (if j.val = 0 then ⟨0, by omega⟩ else ⟨1 + j.val, by omega⟩) col =
              (2 : ZMod 4) * (z.val : ZMod 4) := fun j ↦
          genMatrixRightWith_order_p_row_dvd 1 t₂ (standardGenTuple 2) le_rfl ht₂ _
            (by split_ifs with hj <;> [left; right] <;> simp; omega) col
        choose z hz using hdiv
        have htail_two : ∑ j : Fin t₂, ((cd'.2 j).val : ZMod 4) *
            genMatrixRightWith 2 1 t₂ (standardGenTuple 2)
              (if j.val = 0 then ⟨0, by omega⟩ else ⟨1 + j.val, by omega⟩) col =
            (2 : ZMod 4) * ∑ j : Fin t₂, ((cd'.2 j).val : ZMod 4) * (z j).val := by
          simp_rw [hz]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        have hw'_col : w'.2 col =
            c₁ * genMatrixRightWith 2 1 t₂ (standardGenTuple 2) ⟨1, by omega⟩ col +
            (2 : ZMod 4) * ∑ j : Fin t₂, ((cd'.2 j).val : ZMod 4) * (z j).val := by
          rw [rowComboHomWith_snd, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            htail_two]
          rfl
        have hfirst_odd :
            (c₁ * genMatrixRightWith 2 1 t₂ (standardGenTuple 2) ⟨1, by omega⟩ col).val % 2 = 1 :=
          zmod4_mul_odd_val_mod_two c₁ _ hc₁_odd hodd1
        have hmod : (w'.2 col).val % 2 = 1 := by
          rw [hw'_col]; exact zmod4_val_mod_two_add_two_mul _ _ hfirst_odd
        have hne : w'.2 col ≠ 0 := fun h0 ↦ by simp [h0] at hmod
        simp [Coding.homogeneousWeight_def, hne, hmod]
      simp_rw [hcol_wt, sum_fin_const_left, Nat.mul_comm]
      exact le_rfl
    · have hc₁_even : c₁.val % 2 = 0 := by omega
      by_cases htail : d_tail = 0
      · have hsum0 : ∀ col : Fin (alpha2 2 1 t₂), (∑ j : Fin t₂, ((cd'.2 j).val : ZMod 4) *
            genMatrixRightWith 2 1 t₂ (standardGenTuple 2)
              (if j.val = 0 then ⟨0, by omega⟩ else ⟨1 + j.val, by omega⟩) col) = 0 := fun col ↦
          Finset.sum_eq_zero fun j _ ↦ by by_cases hj : j.val = 0 <;> simp [cd', htail, hj]
        have hc₁_ne : c₁ ≠ 0 := by
          intro hc0; apply hu2_ne; rw [← hw'_snd]; ext col
          rw [rowComboHomWith_snd, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            hsum0, add_zero]
          have hc1' : cd'.1 0 = 0 := hc0
          rw [hc1', zero_mul]; rfl
        have hc₁_two : c₁ = 2 := zmod4_eq_two_of_even_ne_zero c₁ hc₁_even hc₁_ne
        rw [Coding.vecHomogeneousWeight_def]
        have hcol_wt : ∀ col : Fin (alpha2 2 1 t₂), Coding.homogeneousWeight 2 (w'.2 col) = 2 := by
          intro col
          have hodd1 := (genMatrixRight_two_one_row_zero_and_one t₂ ht₂ col).2
          have hval2 : w'.2 col = 2 := by
            rw [rowComboHomWith_snd, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
              hsum0, add_zero]
            have hc1' : cd'.1 0 = 2 := hc₁_two
            rw [hc1']
            exact zmod4_two_mul_of_odd _ hodd1
          rw [hval2, Coding.homogeneousWeight_def]; decide
        simp_rw [hcol_wt, sum_fin_const_left]
        omega
      · have hleft_eq : w'.1 = leftRowCombo 2 1 t₂ ht₂ (0, d_tail) := by
          rw [rowComboHomWith_fst_eq_leftRowCombo]
          have hcast0 : ((c₁.val : ZMod 2)) = 0 := by
            rw [← ZMod.natCast_mod, hc₁_even, Nat.cast_zero]
          ext col; simp [cd', hcast0]
        have hnorm1 : hammingNorm w'.1 = 2 ^ (t₂ - 1) := by
          have hne_uv : ((0 : Fin 1 → ZMod 2), d_tail) ≠ 0 := fun h0 ↦ htail (congrArg Prod.snd h0)
          have hcnt := count_leftRowCombo (p := 2) 1 t₂ le_rfl ht₂ (0, d_tail) hne_uv 1
          rw [← hleft_eq] at hcnt
          have hfilt : (Finset.univ.filter fun col : Fin (alpha1 2 1 t₂) ↦ w'.1 col ≠ 0) =
              Finset.univ.filter fun col : Fin (alpha1 2 1 t₂) ↦ w'.1 col = 1 := by
            ext col; simp only [mem_filter, mem_univ, true_and]
            have hle2 : (w'.1 col).val < 2 := (w'.1 col).isLt
            refine ⟨fun hne ↦ ZMod.val_injective 2 ?_, fun h1 ↦ by rw [h1]; exact one_ne_zero⟩
            have hne0 : (w'.1 col).val ≠ 0 := fun hv ↦ hne (ZMod.val_injective 2 hv)
            change (w'.1 col).val = 1
            omega
          rw [hammingNorm, hfilt, hcnt, show 1 + t₂ - 2 = t₂ - 1 by omega]
        have hw'_mem : w' ∈ ghAdditiveCode 2 1 t₂ := by
          rw [ghAdditiveCode_def, ← range_rowComboHomWith 1 t₂ (standardGenTuple 2) le_rfl ht₂]
          exact ⟨cd', rfl⟩
        have hw'_ne : w' ≠ 0 := fun h0 ↦ hu2_ne (by rw [← hw'_snd, h0, Prod.snd_zero])
        let c' := Coding.mixedGrayMap 2 (alpha1 2 1 t₂) (alpha2 2 1 t₂) w'
        have hc'_mem : c' ∈ ghLinearCode 2 1 t₂ := by
          rw [ghLinearCode_def, ghLinearCodeWith_def, ghAdditiveCodeWith_standard]
          exact ⟨w', hw'_mem, rfl⟩
        have hc'_ne : c' ≠ 0 := fun h0 ↦ hw'_ne (Coding.mixedGrayMap_injective 2 _ _
          (h0.trans (Coding.mixedGrayMap_zero 2 _ _).symm))
        have hle := Set.hammingMinDist_le hc'_mem (zero_mem_ghLinearCode 2 1 t₂) hc'_ne
        rw [ghLinearCode_minDist_decomp 1 t₂ le_rfl ht₂, hammingDist_zero_right,
          Coding.hammingNorm_mixedGrayMap, Coding.mixedHomogeneousWeight_def, hnorm1,
          show 1 + t₂ - 2 = t₂ - 1 by omega] at hle
        simp only [Nat.reduceSubDiff, one_mul] at hle ⊢
        omega

end RightPuncturedCode

end Papers.arxiv_2203_15657
