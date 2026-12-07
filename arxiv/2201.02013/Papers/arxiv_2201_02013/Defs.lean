module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wentu Song, Kui Cai, and Tuan Thanh Nguyen, "List-decodable Codes for Single-deletion
Single-substitution with List-size Two", arXiv:2201.02013 (v2), https://arxiv.org/abs/2201.02013.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.InformationTheory.Coding.VarshamovTenengolts

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Song–Cai–Nguyen List-Decodable Codes: Definitions, Structural Lemmas, and Worked Examples

This module formalizes the core definitions, preliminary remarks, universal coordinate-comparison
and tail-weight-difference identities, syndrome-equality bridge, and worked `n = 16` examples from
Wentu Song, Kui Cai, and Tuan Thanh Nguyen, *List-decodable Codes for Single-deletion
Single-substitution with List-size Two* (`arXiv:2201.02013v2`).

## Main declarations

* `Papers.arxiv_2201_02013.vtSyndrome_eq_sum_tail`: summation rearrangement for $j$th-order VT
  syndromes $f_j(x) = \sum_{i=0}^{n-1} \bigl(\sum_{\ell=i}^{n-1} x_\ell\bigr) (i + 1)^{j - 1}$.
* `Papers.arxiv_2201_02013.songCaiNguyenCode`: the family of binary codes
  $\mathscr{C}_n(c_0, c_1, c_2)$ of non-constant words $x \in \mathbb{F}_2^n \setminus \{0^n, 1^n\}$
  satisfying $\mathrm{wt}(x) \equiv c_0 \pmod{4}$, $f_1(x) \equiv c_1 \pmod{2n}$, and
  $f_2(x) \equiv c_2 \pmod{2n^2}$.
* `Papers.arxiv_2201_02013.remark1_delSub_of_mem_delSubBall`: any word in the $(1, 1)$
  deletion–substitution error ball of a non-constant binary word arises from one deletion and one
  distinct substitution whose bit values are determined by $\mathrm{wt}(x) \bmod 4$ and
  $\mathrm{wt}(y)$.
* `Papers.arxiv_2201_02013.remark2_six_cases`: exhaustive partition of $(d_1, e_1, d_2, e_2)$ with
  $d_1 \le d_2$, $d_1 \neq e_1$, and $d_2 \neq e_2$ into Cases (i)–(vi).
* `Papers.arxiv_2201_02013.remark3_wt_and_deleted_bits`: if $x, x' \in \mathscr{C}_n(c_0, c_1, c_2)$
  satisfy $E(x, d_1, e_1) = E(x', d_2, e_2)$ with $d_1 \neq e_1$ and $d_2 \neq e_2$, then
  $x_{d_1} = x'_{d_2}$, $x_{e_1} = x'_{e_2}$, and $\mathrm{wt}(x) = \mathrm{wt}(x')$.
* `Papers.arxiv_2201_02013.delSub_eq_delSub_coord_of_le`,
  `Papers.arxiv_2201_02013.tailWeightDiff_delSub_of_le`: universal coordinate comparison and
  three-branch tail-weight-difference formula for $E(x, d_1, e_1) = E(x', d_2, e_2)$ with
  $d_1 \le d_2$.
* `Papers.arxiv_2201_02013.vtSyndrome_eq_of_tailWeightDiff_zero_and_bound`,
  `Papers.arxiv_2201_02013.eq_of_songCaiNguyenCode_of_two_signBlocks`: exact equality of
  $(f_1, f_2)$ and of codewords under $u_0 = 0$, $\lvert u_i \rvert \le 2$, and two constant-sign
  blocks.
* `Papers.arxiv_2201_02013.example1_case1`, `Papers.arxiv_2201_02013.example2_case2`,
  `Papers.arxiv_2201_02013.example3_case3`: formal verification of the three worked $n = 16$
  examples in Section IV.

## Source correspondence

* Compiled TeX source of `arXiv:2201.02013v2`
  (`List-decodable_Codes_for_Single-deletion_Single-substitution_with_List-size_Two_-_Full.tex`):
  * Equations (1)–(2): `Papers.arxiv_2201_02013.vtSyndrome_eq_sum_tail`.
  * Remark 1: `Papers.arxiv_2201_02013.remark1_delSub_of_mem_delSubBall`.
  * Definition 1: `Papers.arxiv_2201_02013.songCaiNguyenCode`.
  * Remark 2: `Papers.arxiv_2201_02013.remark2_six_cases`.
  * Remark 3: `Papers.arxiv_2201_02013.remark3_wt_and_deleted_bits`.
  * Coordinate-comparison and tail-weight equations in Section IV-A–E:
    `Papers.arxiv_2201_02013.delSub_eq_delSub_coord_of_le`,
    `Papers.arxiv_2201_02013.tailWeightDiff_delSub_of_le`,
    `Papers.arxiv_2201_02013.eq_of_songCaiNguyenCode_of_two_signBlocks`.
  * Section IV worked examples: `Papers.arxiv_2201_02013.example1_case1`,
    `Papers.arxiv_2201_02013.example2_case2`, `Papers.arxiv_2201_02013.example3_case3`.
-/

@[expose] public section

namespace Papers.arxiv_2201_02013

open TauCeti

/-! ### Syndrome rearrangement and code definition -/

/-- Rearrangement identity for the $j$th-order VT syndrome ($j \ge 1$):
$f_j(x) = \sum_{i=0}^{n-1} \bigl(\sum_{\ell=i}^{n-1} x_\ell\bigr)(i + 1)^{j - 1}$. -/
theorem vtSyndrome_eq_sum_tail {n : ℕ} (j : ℕ) (x : Fin n → ZMod 2) :
    vtSyndrome j x =
      ∑ i : Fin n, (∑ ℓ : Fin n, if i ≤ ℓ then (x ℓ).val else 0) * (i.val + 1) ^ (j - 1) := by
  rw [vtSyndrome_def]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
  split_ifs <;> ring

/-- The Song–Cai–Nguyen list-decodable code $\mathscr{C}_n(c_0, c_1, c_2)$ of non-constant binary
words of length $n$ with $\mathrm{wt}(x) \equiv c_0 \pmod{4}$, $f_1(x) \equiv c_1 \pmod{2n}$,
and $f_2(x) \equiv c_2 \pmod{2n^2}$. -/
def songCaiNguyenCode (n : ℕ) (c₀ : ZMod 4) (c₁ : ZMod (2 * n)) (c₂ : ZMod (2 * n ^ 2)) :
    Set (Fin n → ZMod 2) :=
  {x | x ≠ Function.const _ 0 ∧ x ≠ Function.const _ 1 ∧
    (hammingNorm x : ZMod 4) = c₀ ∧
    (vtSyndrome 1 x : ZMod (2 * n)) = c₁ ∧
    (vtSyndrome 2 x : ZMod (2 * n ^ 2)) = c₂}

theorem songCaiNguyenCode_def (n : ℕ) (c₀ : ZMod 4) (c₁ : ZMod (2 * n)) (c₂ : ZMod (2 * n ^ 2)) :
    songCaiNguyenCode n c₀ c₁ c₂ =
      {x | x ≠ Function.const _ 0 ∧ x ≠ Function.const _ 1 ∧
        (hammingNorm x : ZMod 4) = c₀ ∧
        (vtSyndrome 1 x : ZMod (2 * n)) = c₁ ∧
        (vtSyndrome 2 x : ZMod (2 * n ^ 2)) = c₂} :=
  rfl

@[simp, grind =]
theorem mem_songCaiNguyenCode_iff {n : ℕ} {c₀ : ZMod 4} {c₁ : ZMod (2 * n)}
    {c₂ : ZMod (2 * n ^ 2)} {x : Fin n → ZMod 2} :
    x ∈ songCaiNguyenCode n c₀ c₁ c₂ ↔
      x ≠ Function.const _ 0 ∧ x ≠ Function.const _ 1 ∧
        (hammingNorm x : ZMod 4) = c₀ ∧
        (vtSyndrome 1 x : ZMod (2 * n)) = c₁ ∧
        (vtSyndrome 2 x : ZMod (2 * n ^ 2)) = c₂ :=
  Iff.rfl

theorem ne_zero_of_mem_songCaiNguyenCode {n : ℕ} {c₀ : ZMod 4} {c₁ : ZMod (2 * n)}
    {c₂ : ZMod (2 * n ^ 2)} {x : Fin n → ZMod 2}
    (hx : x ∈ songCaiNguyenCode n c₀ c₁ c₂) : x ≠ Function.const _ 0 :=
  (mem_songCaiNguyenCode_iff.mp hx).1

theorem ne_one_of_mem_songCaiNguyenCode {n : ℕ} {c₀ : ZMod 4} {c₁ : ZMod (2 * n)}
    {c₂ : ZMod (2 * n ^ 2)} {x : Fin n → ZMod 2}
    (hx : x ∈ songCaiNguyenCode n c₀ c₁ c₂) : x ≠ Function.const _ 1 :=
  (mem_songCaiNguyenCode_iff.mp hx).2.1

theorem hammingNorm_modEq_of_mem_songCaiNguyenCode {n : ℕ} {c₀ : ZMod 4} {c₁ : ZMod (2 * n)}
    {c₂ : ZMod (2 * n ^ 2)} {x : Fin n → ZMod 2}
    (hx : x ∈ songCaiNguyenCode n c₀ c₁ c₂) : (hammingNorm x : ZMod 4) = c₀ :=
  (mem_songCaiNguyenCode_iff.mp hx).2.2.1

theorem vtSyndrome_one_modEq_of_mem_songCaiNguyenCode {n : ℕ} {c₀ : ZMod 4}
    {c₁ : ZMod (2 * n)} {c₂ : ZMod (2 * n ^ 2)} {x : Fin n → ZMod 2}
    (hx : x ∈ songCaiNguyenCode n c₀ c₁ c₂) : (vtSyndrome 1 x : ZMod (2 * n)) = c₁ :=
  (mem_songCaiNguyenCode_iff.mp hx).2.2.2.1

theorem vtSyndrome_two_modEq_of_mem_songCaiNguyenCode {n : ℕ} {c₀ : ZMod 4}
    {c₁ : ZMod (2 * n)} {c₂ : ZMod (2 * n ^ 2)} {x : Fin n → ZMod 2}
    (hx : x ∈ songCaiNguyenCode n c₀ c₁ c₂) : (vtSyndrome 2 x : ZMod (2 * n ^ 2)) = c₂ :=
  (mem_songCaiNguyenCode_iff.mp hx).2.2.2.2

/-- Every non-constant binary word has block length at least $2$. -/
theorem two_le_length_of_nonconst {n : ℕ} {x : Fin n → ZMod 2}
    (hx₀ : x ≠ Function.const _ 0) (hx₁ : x ≠ Function.const _ 1) : 2 ≤ n := by
  by_contra hlt
  have hle1 : n ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with rfl | rfl
  · exact hx₀ (funext fun i ↦ Fin.elim0 i)
  · have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hz2 (x 0) with h0 | h1
    · exact hx₀ (funext fun i ↦ by fin_cases i; exact h0)
    · exact hx₁ (funext fun i ↦ by fin_cases i; exact h1)

theorem two_le_length_of_mem_songCaiNguyenCode {n : ℕ} {c₀ : ZMod 4} {c₁ : ZMod (2 * n)}
    {c₂ : ZMod (2 * n ^ 2)} {x : Fin n → ZMod 2}
    (hx : x ∈ songCaiNguyenCode n c₀ c₁ c₂) : 2 ≤ n :=
  two_le_length_of_nonconst
    (ne_zero_of_mem_songCaiNguyenCode hx) (ne_one_of_mem_songCaiNguyenCode hx)

/-! ### Preliminary remarks on error balls, weight determination, and case splitting -/

/-- **Remark 1** (Section II): If $x \in \mathbb{F}_2^n \setminus \{1^n, 0^n\}$ and
$y \in \mathscr{B}_{1, 1}(x)$, then $y = E(x, d, e)$ for some distinct $d \neq e$, and the bit
pair $(x_d, x_e)$ is uniquely determined by $\mathrm{wt}(x) \bmod 4$ and $\mathrm{wt}(y)$. -/
theorem remark1_delSub_of_mem_delSubBall {n : ℕ} {x : Fin n → ZMod 2}
    (hx₀ : x ≠ Function.const _ 0) (hx₁ : x ≠ Function.const _ 1)
    {y : Fin (n - 1) → ZMod 2} (hy : y ∈ delSubBall x 1 1) :
    ∃ d e : Fin n, d ≠ e ∧ y = delSub x d e ∧
      decodeDelSubBits (hammingNorm x : ZMod 4) (hammingNorm y) = (x d, x e) := by
  obtain ⟨d, e, hne, rfl⟩ := exists_delSub_of_mem_delSubBall_of_nonconst hx₀ hx₁ hy
  exact ⟨d, e, hne, rfl, decodeDelSubBits_spec x hne⟩

/-- **Remark 2** (Section IV): Any indices $d_1, e_1, d_2, e_2$ with $d_1 \le d_2$,
$d_1 \neq e_1$, and $d_2 \neq e_2$ fall into one of the six cases (i)–(vi). -/
theorem remark2_six_cases {n : ℕ} {d₁ e₁ d₂ e₂ : Fin n}
    (hne₁ : d₁ ≠ e₁) (hne₂ : d₂ ≠ e₂) (hd : d₁ ≤ d₂) :
    (e₁ < d₁ ∧ e₂ < d₁) ∨
    ((e₁ < d₁ ∧ d₁ ≤ e₂ ∧ e₂ < d₂) ∨ (e₂ < d₁ ∧ d₁ < e₁ ∧ e₁ ≤ d₂)) ∨
    ((e₁ < d₁ ∧ d₂ < e₂) ∨ (e₂ < d₁ ∧ d₂ < e₁)) ∨
    ((d₁ < e₁ ∧ e₁ ≤ d₂) ∧ (d₁ ≤ e₂ ∧ e₂ < d₂)) ∨
    ((d₁ < e₁ ∧ e₁ ≤ d₂ ∧ d₂ < e₂) ∨ (d₁ ≤ e₂ ∧ e₂ < d₂ ∧ d₂ < e₁)) ∨
    (d₂ < e₁ ∧ d₂ < e₂) := by
  have h1 : d₁.val ≠ e₁.val := Fin.val_ne_of_ne hne₁
  have h2 : d₂.val ≠ e₂.val := Fin.val_ne_of_ne hne₂
  have h3 : d₁.val ≤ d₂.val := Fin.le_def.mp hd
  simp only [Fin.lt_def, Fin.le_def]
  omega

/-- **Remark 3** (Section IV): If $x, x' \in \mathscr{C}_n(c_0, c_1, c_2)$ and
$E(x, d_1, e_1) = E(x', d_2, e_2)$ with $d_1 \neq e_1$ and $d_2 \neq e_2$, then
$x_{d_1} = x'_{d_2}$, $x_{e_1} = x'_{e_2}$, and $\mathrm{wt}(x) = \mathrm{wt}(x')$. -/
theorem remark3_wt_and_deleted_bits {n : ℕ}
    {c₀ : ZMod 4} {c₁ : ZMod (2 * n)} {c₂ : ZMod (2 * n ^ 2)}
    {x x' : Fin n → ZMod 2}
    (hx : x ∈ songCaiNguyenCode n c₀ c₁ c₂)
    (hx' : x' ∈ songCaiNguyenCode n c₀ c₁ c₂)
    {d₁ e₁ d₂ e₂ : Fin n} (hne₁ : d₁ ≠ e₁) (hne₂ : d₂ ≠ e₂)
    (hE : delSub x d₁ e₁ = delSub x' d₂ e₂) :
    x d₁ = x' d₂ ∧ x e₁ = x' e₂ ∧ hammingNorm x = hammingNorm x' :=
  eq_of_delSub_eq_of_hammingNorm_modEq
    ((hammingNorm_modEq_of_mem_songCaiNguyenCode hx).trans
      (hammingNorm_modEq_of_mem_songCaiNguyenCode hx').symm)
    hne₁ hne₂ hE

/-! ### Universal coordinate comparison and tail-weight-difference identities -/

/-- Universal coordinate comparison for $E(x, d_1, e_1) = E(x', d_2, e_2)$ with $d_1 \le d_2$:
expresses $x_i$ in terms of $x'$ away from the substituted indices. -/
theorem delSub_eq_delSub_coord_of_le {m : ℕ} {x x' : Fin (m + 1) → ZMod 2}
    {d₁ e₁ d₂ e₂ : Fin (m + 1)} (hd : d₁ ≤ d₂) (hE : delSub x d₁ e₁ = delSub x' d₂ e₂) :
    (∀ i : Fin (m + 1), i < d₁ → i ≠ e₁ → i ≠ e₂ → x i = x' i) ∧
    (∀ i : Fin (m + 1), d₁ < i → i ≤ d₂ → i ≠ e₁ → (i.val - 1 : ℕ) ≠ e₂.val →
      x i = x' ⟨i.val - 1, by omega⟩) ∧
    (∀ i : Fin (m + 1), d₂ < i → i ≠ e₁ → i ≠ e₂ → x i = x' i) := by
  have hE' : ∀ j : Fin m, flipAt x e₁ (d₁.succAbove j) = flipAt x' e₂ (d₂.succAbove j) := by
    intro j
    have hj := congrFun hE j
    simpa only [delSub_apply, Fin.deleteIdx_succ] using hj
  refine ⟨fun i hi1 hie1 hie2 ↦ ?_, fun i hi1 hi2 hie1 hie2 ↦ ?_, fun i hi2 hie1 hie2 ↦ ?_⟩
  · let j : Fin m := ⟨i.val, by omega⟩
    have hj1 : d₁.succAbove j = i := by
      have hlt : j.castSucc < d₁ := hi1
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      exact Fin.ext rfl
    have hj2 : d₂.succAbove j = i := by
      have hlt : j.castSucc < d₂ := hi1.trans_le hd
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      exact Fin.ext rfl
    have hEq := hE' j
    rw [hj1, hj2, flipAt_apply_ne _ hie1, flipAt_apply_ne _ hie2] at hEq
    exact hEq
  · have hi1_val : d₁.val < i.val := Fin.lt_def.mp hi1
    have hi2_val : i.val ≤ d₂.val := Fin.le_def.mp hi2
    have hi_lt : i.val < m + 1 := i.isLt
    let j : Fin m := ⟨i.val - 1, by omega⟩
    have hj1 : d₁.succAbove j = i := by
      have hle : d₁ ≤ j.castSucc := Fin.le_def.mpr (by rw [Fin.val_castSucc]; dsimp only [j]; omega)
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      exact Fin.ext (by rw [Fin.val_succ]; dsimp only [j]; omega)
    have hj2 : d₂.succAbove j = ⟨i.val - 1, by omega⟩ := by
      have hlt : j.castSucc < d₂ := Fin.lt_def.mpr (by rw [Fin.val_castSucc]; dsimp only [j]; omega)
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      exact Fin.ext rfl
    have hEq := hE' j
    have hj2_ne : (⟨i.val - 1, by omega⟩ : Fin (m + 1)) ≠ e₂ := Fin.ne_of_val_ne hie2
    rw [hj1, hj2, flipAt_apply_ne _ hie1, flipAt_apply_ne _ hj2_ne] at hEq
    exact hEq
  · have hd1_lt_val : d₁.val < i.val := Fin.lt_def.mp (hd.trans_lt hi2)
    have hd2_lt_val : d₂.val < i.val := Fin.lt_def.mp hi2
    have hi_lt : i.val < m + 1 := i.isLt
    let j : Fin m := ⟨i.val - 1, by omega⟩
    have hj1 : d₁.succAbove j = i := by
      have hle : d₁ ≤ j.castSucc := Fin.le_def.mpr (by rw [Fin.val_castSucc]; dsimp only [j]; omega)
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      exact Fin.ext (by rw [Fin.val_succ]; dsimp only [j]; omega)
    have hj2 : d₂.succAbove j = i := by
      have hle : d₂ ≤ j.castSucc := Fin.le_def.mpr (by rw [Fin.val_castSucc]; dsimp only [j]; omega)
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      exact Fin.ext (by rw [Fin.val_succ]; dsimp only [j]; omega)
    have hEq := hE' j
    rw [hj1, hj2, flipAt_apply_ne _ hie1, flipAt_apply_ne _ hie2] at hEq
    exact hEq

private lemma int_zmod_two_val_add_one (a : ZMod 2) :
    ((a + 1 : ZMod 2).val : ℤ) = 1 - (a.val : ℤ) := by
  fin_cases a <;> decide

private lemma sum_ite_le_flipAt {n : ℕ} (z : Fin n → ZMod 2) (e i : Fin n) :
    (∑ k : Fin n, if i ≤ k then ((flipAt z e k).val : ℤ) else 0) =
      (∑ k : Fin n, if i ≤ k then ((z k).val : ℤ) else 0) +
        (if i ≤ e then 1 - 2 * ((z e).val : ℤ) else 0) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ e)]
  have hcongr : (∑ k ∈ Finset.univ.erase e, if i ≤ k then ((flipAt z e k).val : ℤ) else 0) =
      ∑ k ∈ Finset.univ.erase e, if i ≤ k then ((z k).val : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [flipAt_apply_ne _ (Finset.ne_of_mem_erase hk)]
  rw [hcongr, flipAt_apply_self, int_zmod_two_val_add_one]
  split_ifs <;> ring

private lemma sum_ite_le_succAbove_aux {m : ℕ} (z : Fin (m + 1) → ZMod 2) (d i : Fin (m + 1)) :
    (∑ k : Fin (m + 1), if i ≤ k then ((z k).val : ℤ) else 0) =
      (∑ j : Fin m, if (if i ≤ d then i.val ≤ j.val else i.val ≤ j.val + 1)
        then ((z (d.succAbove j)).val : ℤ) else 0) +
      (if i ≤ d then ((z d).val : ℤ) else 0) := by
  have hsplit := Fin.sum_univ_succAbove
    (fun k : Fin (m + 1) ↦ if i ≤ k then ((z k).val : ℤ) else 0) d
  rw [hsplit, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : i ≤ d.succAbove j ↔ if i ≤ d then i.val ≤ j.val else i.val ≤ j.val + 1 := by
    split_ifs with hid
    · constructor
      · intro h
        by_contra hlt
        rw [not_le] at hlt
        have h1 : j.castSucc < d := (Fin.lt_def.mpr hlt).trans_le hid
        rw [Fin.succAbove_of_castSucc_lt _ _ h1] at h
        exact absurd h (not_le_of_gt (Fin.lt_def.mpr hlt))
      · intro h
        by_cases hjd : j.castSucc < d
        · rw [Fin.succAbove_of_castSucc_lt _ _ hjd]
          exact Fin.le_def.mpr h
        · rw [not_lt] at hjd
          rw [Fin.succAbove_of_le_castSucc _ _ hjd]
          exact Fin.le_def.mpr (by simp; omega)
    · rw [not_le] at hid
      constructor
      · intro h
        have hle : d.succAbove j ≤ j.succ := by
          by_cases hjd : j.castSucc < d
          · rw [Fin.succAbove_of_castSucc_lt _ _ hjd]
            exact (Fin.castSucc_lt_succ (i := j)).le
          · rw [not_lt] at hjd
            rw [Fin.succAbove_of_le_castSucc _ _ hjd]
        exact Fin.le_def.mp (h.trans hle)
      · intro h
        have hlt : d < j.succ := hid.trans_le (Fin.le_def.mpr h)
        have hle : d ≤ j.castSucc := Fin.le_castSucc_iff.mpr hlt
        rw [Fin.succAbove_of_le_castSucc _ _ hle]
        exact Fin.le_def.mpr h
  simp only [hiff]

private lemma sum_ite_le_eq_delSub {m : ℕ} (z : Fin (m + 1) → ZMod 2)
    {d e : Fin (m + 1)} (hne : d ≠ e) (i : Fin (m + 1)) :
    (∑ k : Fin (m + 1), if i ≤ k then ((z k).val : ℤ) else 0) =
      (∑ j : Fin m, if (if i ≤ d then i.val ≤ j.val else i.val ≤ j.val + 1)
        then ((delSub z d e j).val : ℤ) else 0) +
      (if i ≤ d then ((z d).val : ℤ) else 0) -
      (if i ≤ e then 1 - 2 * ((z e).val : ℤ) else 0) := by
  have h1 := sum_ite_le_flipAt z e i
  have h2 := sum_ite_le_succAbove_aux (flipAt z e) d i
  rw [flipAt_apply_ne z hne] at h2
  have hsub : (∑ j : Fin m, if (if i ≤ d then i.val ≤ j.val else i.val ≤ j.val + 1)
        then ((flipAt z e (d.succAbove j)).val : ℤ) else 0) =
      ∑ j : Fin m, if (if i ≤ d then i.val ≤ j.val else i.val ≤ j.val + 1)
        then ((delSub z d e j).val : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [delSub_apply, Fin.deleteIdx_succ]
  omega

/-- Universal three-branch formula for the tail-weight difference $u_i(x, x')$ whenever
$E(x, d_1, e_1) = E(x', d_2, e_2)$ with $d_1 \le d_2$, $d_1 \neq e_1$, $d_2 \neq e_2$, and
$\mathrm{wt}(x) \equiv \mathrm{wt}(x') \pmod{4}$. -/
theorem tailWeightDiff_delSub_of_le {m : ℕ} {x x' : Fin (m + 1) → ZMod 2}
    {d₁ e₁ d₂ e₂ : Fin (m + 1)} (hne₁ : d₁ ≠ e₁) (hne₂ : d₂ ≠ e₂)
    (hd : d₁ ≤ d₂) (hE : delSub x d₁ e₁ = delSub x' d₂ e₂)
    (hwt : (hammingNorm x : ZMod 4) = (hammingNorm x' : ZMod 4)) :
    let s : ℤ := ((x' e₂).val : ℤ)
    let c : ℤ := ((x' d₂).val : ℤ)
    (∀ i : Fin (m + 1), i ≤ d₁ →
      tailWeightDiff x x' i =
        ((if i ≤ e₁ then (1 : ℤ) else 0) - (if i ≤ e₂ then (1 : ℤ) else 0)) * (2 * s - 1)) ∧
    (∀ i : Fin (m + 1), d₁ < i → i ≤ d₂ →
      tailWeightDiff x x' i =
        ((x i).val : ℤ) - c +
          ((if i < e₁ then (1 : ℤ) else 0) - (if i ≤ e₂ then (1 : ℤ) else 0)) * (2 * s - 1)) ∧
    (∀ i : Fin (m + 1), d₂ < i →
      tailWeightDiff x x' i =
        ((if i ≤ e₁ then (1 : ℤ) else 0) - (if i ≤ e₂ then (1 : ℤ) else 0)) * (2 * s - 1)) := by
  intro s c
  obtain ⟨hxd, hxe, _⟩ := eq_of_delSub_eq_of_hammingNorm_modEq hwt hne₁ hne₂ hE
  have hxd_eq : ((x d₁).val : ℤ) = c := congrArg (fun z : ZMod 2 ↦ (z.val : ℤ)) hxd
  have hxe_eq : ((x e₁).val : ℤ) = s := congrArg (fun z : ZMod 2 ↦ (z.val : ℤ)) hxe
  have htail_sub : ∀ i : Fin (m + 1),
      tailWeightDiff x x' i =
        (∑ k : Fin (m + 1), if i ≤ k then ((x k).val : ℤ) else 0) -
        (∑ k : Fin (m + 1), if i ≤ k then ((x' k).val : ℤ) else 0) := by
    intro i
    rw [tailWeightDiff_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  refine ⟨fun i hi1 ↦ ?_, fun i hi1 hi2 ↦ ?_, fun i hi2 ↦ ?_⟩
  · have hi2 : i ≤ d₂ := hi1.trans hd
    rw [htail_sub, sum_ite_le_eq_delSub x hne₁ i, sum_ite_le_eq_delSub x' hne₂ i]
    simp only [hi1, ↓reduceIte, hi2, hE, hxd_eq, hxe_eq]
    split_ifs <;> ring
  · have hnot1 : ¬ (i ≤ d₁) := not_le_of_gt hi1
    rw [htail_sub, sum_ite_le_eq_delSub x hne₁ i, sum_ite_le_eq_delSub x' hne₂ i]
    simp only [hnot1, ↓reduceIte, hi2, hE, hxe_eq]
    have hi_le_val : i.val ≤ d₂.val := Fin.le_def.mp hi2
    have hi_lt_val : i.val < m + 1 := i.isLt
    have hd1_lt_val : d₁.val < i.val := Fin.lt_def.mp hi1
    let j₀ : Fin m := ⟨i.val - 1, by omega⟩
    have hj₀_val : j₀.val = i.val - 1 := rfl
    have hj₀_d1 : d₁.succAbove j₀ = i := by
      have hle : d₁ ≤ j₀.castSucc :=
        Fin.le_def.mpr (by rw [Fin.val_castSucc]; dsimp only [j₀]; omega)
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      exact Fin.ext (by rw [Fin.val_succ]; dsimp only [j₀]; omega)
    have hdiff_sum :
        (∑ j : Fin m, if i.val ≤ j.val + 1 then ((delSub x' d₂ e₂ j).val : ℤ) else 0) -
        (∑ j : Fin m, if i.val ≤ j.val then ((delSub x' d₂ e₂ j).val : ℤ) else 0) =
          ((x i).val : ℤ) + (if i = e₁ then 1 - 2 * s else 0) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
      · have h1 : i.val ≤ j₀.val + 1 := by omega
        have h2 : ¬ (i.val ≤ j₀.val) := by omega
        have hj₀_eq : delSub x' d₂ e₂ j₀ = flipAt x e₁ i := by
          rw [← hE, delSub_apply, Fin.deleteIdx_succ, hj₀_d1]
        simp only [h1, ↓reduceIte, h2, sub_zero, hj₀_eq, flipAt_apply]
        split_ifs with hie
        · subst hie
          rw [int_zmod_two_val_add_one, hxe_eq]
          ring
        · ring
      · intro j _ hjj₀
        have hne_val : j.val ≠ j₀.val := Fin.val_ne_of_ne hjj₀
        have hiff : i.val ≤ j.val + 1 ↔ i.val ≤ j.val := by omega
        by_cases hle : i.val ≤ j.val
        · have hle1 : i.val ≤ j.val + 1 := hiff.mpr hle
          simp only [hle, hle1, ↓reduceIte, sub_self]
        · have hle1 : ¬ (i.val ≤ j.val + 1) := fun h ↦ hle (hiff.mp h)
          simp only [hle, hle1, ↓reduceIte, sub_self]
      · intro hmem
        exact absurd (Finset.mem_univ j₀) hmem
    have hlt_le : (if i = e₁ then 1 - 2 * s else 0) - (if i ≤ e₁ then 1 - 2 * s else 0) =
        -(if i < e₁ then 1 - 2 * s else 0) := by
      by_cases h1 : i < e₁
      · have h2 : i ≠ e₁ := h1.ne
        have h3 : i ≤ e₁ := h1.le
        simp only [h1, h2, h3, ↓reduceIte, zero_sub]
      · by_cases h2 : i = e₁
        · subst h2
          simp
        · have h3 : ¬ (i ≤ e₁) := fun h ↦ h1 (lt_of_le_of_ne h h2)
          simp only [h1, h2, h3, ↓reduceIte, sub_self, neg_zero]
    have hfin : (if i ≤ e₂ then 1 - 2 * s else 0) - (if i < e₁ then 1 - 2 * s else 0) =
        ((if i < e₁ then (1 : ℤ) else 0) - (if i ≤ e₂ then (1 : ℤ) else 0)) * (2 * s - 1) := by
      split_ifs <;> ring
    linarith
  · have hnot1 : ¬ (i ≤ d₁) := not_le_of_gt (hd.trans_lt hi2)
    have hnot2 : ¬ (i ≤ d₂) := not_le_of_gt hi2
    rw [htail_sub, sum_ite_le_eq_delSub x hne₁ i, sum_ite_le_eq_delSub x' hne₂ i]
    simp only [hnot1, ↓reduceIte, hnot2, hE, hxe_eq]
    split_ifs <;> ring

/-! ### Syndrome equality and two-sign-block equality bridge -/

private lemma abs_vtSyndrome_sub_lt {n : ℕ} (hn : 0 < n) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 2)
    {x x' : Fin n → ZMod 2} (hu0 : tailWeightDiff x x' ⟨0, hn⟩ = 0)
    (hub : ∀ i : Fin n, |tailWeightDiff x x' i| ≤ 2) :
    |(vtSyndrome j x : ℤ) - (vtSyndrome j x' : ℤ)| < 2 * (n : ℤ) ^ j := by
  rw [vtSyndrome_sub_vtSyndrome_eq]
  let i₀ : Fin n := ⟨0, hn⟩
  let g : Fin n → ℤ := fun i ↦ if i = i₀ then 0 else 2 * ((i.val + 1 : ℤ) ^ (j - 1))
  have hterm : ∀ i : Fin n,
      |tailWeightDiff x x' i * ((i.val + 1 : ℤ) ^ (j - 1))| ≤ g i := by
    intro i
    dsimp only [g]
    split_ifs with hi
    · rw [hi, hu0, zero_mul, abs_zero]
    · rw [abs_mul]
      have hpos : (0 : ℤ) ≤ (i.val + 1 : ℤ) ^ (j - 1) := by positivity
      rw [abs_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_right (hub i) hpos
  have hsum_abs :
      |∑ i : Fin n, tailWeightDiff x x' i * ((i.val + 1 : ℤ) ^ (j - 1))| ≤ ∑ i : Fin n, g i :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)
  have hg_add : (∑ i : Fin n, g i) + 2 = ∑ i : Fin n, (2 : ℤ) * ((i.val + 1 : ℤ) ^ (j - 1)) := by
    have hpt : ∀ i : Fin n,
        g i + (if i = i₀ then (2 : ℤ) else 0) = 2 * ((i.val + 1 : ℤ) ^ (j - 1)) := by
      intro i
      dsimp only [g]
      split_ifs with hi
      · rw [hi]
        simp [i₀]
      · ring
    have hsum_eq : (∑ i : Fin n, (g i + if i = i₀ then (2 : ℤ) else 0)) =
        ∑ i : Fin n, (2 : ℤ) * ((i.val + 1 : ℤ) ^ (j - 1)) :=
      Finset.sum_congr rfl fun i _ ↦ hpt i
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      at hsum_eq
    exact hsum_eq
  have hfull : (∑ i : Fin n, (2 : ℤ) * ((i.val + 1 : ℤ) ^ (j - 1))) ≤ 2 * (n : ℤ) ^ j := by
    rcases lt_or_eq_of_le hj2 with hj_lt | rfl
    · have hj_eq : j = 1 := by omega
      subst hj_eq
      simp only [Nat.sub_self, pow_zero, mul_one, pow_one]
      have hconst : (∑ _ : Fin n, (2 : ℤ)) = 2 * (n : ℤ) := by
        simp [mul_comm]
      exact hconst.le
    · simp only [Nat.reduceSub, pow_one]
      calc (∑ i : Fin n, (2 : ℤ) * (i.val + 1 : ℤ))
        _ ≤ ∑ _ : Fin n, (2 : ℤ) * (n : ℤ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi_lt : (i.val : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr i.isLt
            linarith
        _ = 2 * (n : ℤ) ^ 2 := by
            simp
            ring
  linarith

/-- If two binary words of length $n > 0$ satisfy $u_0(x, x') = 0$,
$\lvert u_i(x, x') \rvert \le 2$, $f_1(x) \equiv f_1(x') \pmod{2n}$, and
$f_2(x) \equiv f_2(x') \pmod{2n^2}$, then $f_1(x) = f_1(x')$ and $f_2(x) = f_2(x')$
in $\mathbb{N}$. -/
theorem vtSyndrome_eq_of_tailWeightDiff_zero_and_bound {n : ℕ} (hn : 0 < n)
    {x x' : Fin n → ZMod 2}
    (hu0 : tailWeightDiff x x' ⟨0, hn⟩ = 0)
    (hub : ∀ i : Fin n, |tailWeightDiff x x' i| ≤ 2)
    (hf1 : (vtSyndrome 1 x : ZMod (2 * n)) = (vtSyndrome 1 x' : ZMod (2 * n)))
    (hf2 : (vtSyndrome 2 x : ZMod (2 * n ^ 2)) = (vtSyndrome 2 x' : ZMod (2 * n ^ 2))) :
    vtSyndrome 1 x = vtSyndrome 1 x' ∧ vtSyndrome 2 x = vtSyndrome 2 x' := by
  have hcongr_eq : ∀ (j N : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 2) (hN : N = 2 * n ^ j)
      (hmod : (vtSyndrome j x : ZMod N) = (vtSyndrome j x' : ZMod N)),
      vtSyndrome j x = vtSyndrome j x' := by
    intro j N hj1 hj2 hN hmod
    subst hN
    have habs := abs_vtSyndrome_sub_lt hn j hj1 hj2 hu0 hub
    rw [← sub_eq_zero] at hmod
    have hcast : (((vtSyndrome j x : ℤ) - (vtSyndrome j x' : ℤ) : ℤ) : ZMod (2 * n ^ j)) = 0 := by
      push_cast
      exact hmod
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
    push_cast at hk
    rw [hk, abs_mul] at habs
    have hpos : (0 : ℤ) ≤ 2 * (n : ℤ) ^ j := by positivity
    rw [abs_of_nonneg hpos] at habs
    have hk0 : k = 0 := by
      by_contra hkne
      have h1 : 1 ≤ |k| := Int.one_le_abs hkne
      have hmul : 2 * (n : ℤ) ^ j * 1 ≤ 2 * (n : ℤ) ^ j * |k| :=
        Int.mul_le_mul_of_nonneg_left h1 hpos
      omega
    have hsub0 : (vtSyndrome j x : ℤ) - (vtSyndrome j x' : ℤ) = 0 := by
      simp only [hk, hk0, mul_zero]
    omega
  exact ⟨hcongr_eq 1 (2 * n) le_rfl (by decide) (by ring) hf1,
    hcongr_eq 2 (2 * n ^ 2) (by decide) le_rfl rfl hf2⟩

/-- Combined code-equality criterion: if $x, x' \in \mathscr{C}_n(c_0, c_1, c_2)$ satisfy
$u_0(x, x') = 0$, $\lvert u_i(x, x') \rvert \le 2$ for all $i$, and $u_i(x, x')$ has constant sign
on $\{i < p_1\}$ and on $\{p_1 \le i\}$ for some $p_1 \le n$, then $x = x'$. -/
theorem eq_of_songCaiNguyenCode_of_two_signBlocks {n : ℕ}
    {c₀ : ZMod 4} {c₁ : ZMod (2 * n)} {c₂ : ZMod (2 * n ^ 2)}
    {x x' : Fin n → ZMod 2}
    (hx : x ∈ songCaiNguyenCode n c₀ c₁ c₂)
    (hx' : x' ∈ songCaiNguyenCode n c₀ c₁ c₂)
    (hu0 : ∀ hn : 0 < n, tailWeightDiff x x' ⟨0, hn⟩ = 0)
    (hub : ∀ i : Fin n, |tailWeightDiff x x' i| ≤ 2)
    (p₁ : ℕ) (hp₁ : p₁ ≤ n)
    (hb1 : (∀ i : Fin n, i.val < p₁ → 0 ≤ tailWeightDiff x x' i) ∨
      (∀ i : Fin n, i.val < p₁ → tailWeightDiff x x' i ≤ 0))
    (hb2 : (∀ i : Fin n, p₁ ≤ i.val → 0 ≤ tailWeightDiff x x' i) ∨
      (∀ i : Fin n, p₁ ≤ i.val → tailWeightDiff x x' i ≤ 0)) :
    x = x' := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) (two_le_length_of_mem_songCaiNguyenCode hx)
  obtain ⟨hf1, hf2⟩ := vtSyndrome_eq_of_tailWeightDiff_zero_and_bound hn (hu0 hn) hub
    ((vtSyndrome_one_modEq_of_mem_songCaiNguyenCode hx).trans
      (vtSyndrome_one_modEq_of_mem_songCaiNguyenCode hx').symm)
    ((vtSyndrome_two_modEq_of_mem_songCaiNguyenCode hx).trans
      (vtSyndrome_two_modEq_of_mem_songCaiNguyenCode hx').symm)
  exact eq_of_vtSyndrome_eq_of_two_signBlocks hf1 hf2 p₁ hp₁ hb1 hb2

/-! ### Worked $n = 16$ examples from Section IV -/

/-- **Worked Example 1 (Case (i))**: $n = 16$, $d_1 = 9$, $e_1 = 5$, $d_2 = 13$, $e_2 = 1$
($1$-indexed $d_1 = 10, e_1 = 6, d_2 = 14, e_2 = 2$), verifying $y = E(x, d_1, e_1) =
E(x', d_2, e_2)$ and the sign change of $u_i(x, x')$ across $p_1 = 6$. -/
theorem example1_case1 :
    let x : Fin 16 → ZMod 2 := ![1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0]
    let y : Fin 15 → ZMod 2 := ![1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0]
    let x' : Fin 16 → ZMod 2 := ![1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0]
    delSub x 9 5 = y ∧ delSub x' 13 1 = y ∧
      (∀ i : Fin 16, i.val < 6 → tailWeightDiff x x' i ≤ 0) ∧
      (∀ i : Fin 16, 6 ≤ i.val → 0 ≤ tailWeightDiff x x' i) := by
  decide

/-- **Worked Example 2 (Case (ii))**: $n = 16$, $d_1 = 4$, $e_1 = 1$, $d_2 = 13$, $e_2 = 8$
($1$-indexed $d_1 = 5, e_1 = 2, d_2 = 14, e_2 = 9$), verifying $y = E(x, d_1, e_1) =
E(x', d_2, e_2)$ and $0 \le u_i(x, x') \le 2$ for all $i$. -/
theorem example2_case2 :
    let x : Fin 16 → ZMod 2 := ![1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0]
    let y : Fin 15 → ZMod 2 := ![1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0]
    let x' : Fin 16 → ZMod 2 := ![1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0]
    delSub x 4 1 = y ∧ delSub x' 13 8 = y ∧
      ∀ i : Fin 16, 0 ≤ tailWeightDiff x x' i ∧ tailWeightDiff x x' i ≤ 2 := by
  decide

/-- **Worked Example 3 (Case (iii))**: $n = 16$, $d_1 = 4$, $e_1 = 14$, $d_2 = 9$, $e_2 = 1$
($1$-indexed $d_1 = 5, e_1 = 15, d_2 = 10, e_2 = 2$), verifying $y = E(x, d_1, e_1) =
E(x', d_2, e_2)$ and $0 \le u_i(x, x') \le 2$ for all $i$. -/
theorem example3_case3 :
    let x : Fin 16 → ZMod 2 := ![1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1]
    let y : Fin 15 → ZMod 2 := ![1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1]
    let x' : Fin 16 → ZMod 2 := ![1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1]
    delSub x 4 14 = y ∧ delSub x' 9 1 = y ∧
      ∀ i : Fin 16, 0 ≤ tailWeightDiff x x' i ∧ tailWeightDiff x x' i ≤ 2 := by
  decide

end Papers.arxiv_2201_02013
