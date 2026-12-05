module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Arithmetic functions
   and fixed points of powers of permutations", arXiv:2206.04021,
   https://arxiv.org/abs/2206.04021, DOI: https://doi.org/10.1007/s00013-023-01855-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2206_04021.ConcreteCycles

/-!
# Triangular Numbers and Nathanson's Five Test Permutations

This module extracts and formalizes the triangular numbers $t_j = \sum_{i=1}^j i = j(j+1)/2$,
the triangular block decomposition of `ℕ+`, and Nathanson's five explicit test permutations
$\sigma_0, \sigma_1, \sigma_2, \sigma_3, \sigma_4$ on `ℕ+` from Section 1 of Melvyn B. Nathanson,
*Arithmetic functions and fixed points of powers of permutations* (`arXiv:2206.04021`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- Triangular numbers and block decomposition:
  `Papers.arxiv_2206_04021.triangularNumber`, `Papers.arxiv_2206_04021.triangularNumber_def`,
  `Papers.arxiv_2206_04021.triangularNumber_zero`,
  `Papers.arxiv_2206_04021.triangularNumber_one`,
  `Papers.arxiv_2206_04021.two_mul_triangularNumber`,
  `Papers.arxiv_2206_04021.triangularNumber_succ`,
  `Papers.arxiv_2206_04021.triangularNumber_eq_choose`,
  `Papers.arxiv_2206_04021.triangularNumber_eq_sum_Icc`,
  `Papers.arxiv_2206_04021.triangularNumber_strictMono`,
  `Papers.arxiv_2206_04021.triBlockIndex`, `Papers.arxiv_2206_04021.triBlockOffset`,
  `Papers.arxiv_2206_04021.triBlockIndex_def`, `Papers.arxiv_2206_04021.triBlockOffset_def`,
  `Papers.arxiv_2206_04021.triangularNumber_pred_lt_self`,
  `Papers.arxiv_2206_04021.le_triangularNumber_triBlockIndex`,
  `Papers.arxiv_2206_04021.eq_triangularNumber_add_triBlockOffset`,
  `Papers.arxiv_2206_04021.triBlockOffset_lt_triBlockIndex`,
  `Papers.arxiv_2206_04021.triBlock_unique`,
  `Papers.arxiv_2206_04021.triBlockIndex_add_offset`,
  `Papers.arxiv_2206_04021.triBlockOffset_add_offset`.
- Test permutation $\sigma_0$: `Papers.arxiv_2206_04021.nathansonSigma0`,
  `Papers.arxiv_2206_04021.nathansonSigma0_def`,
  `Papers.arxiv_2206_04021.nathansonSigma0_apply_eq_natFinCycle`,
  `Papers.arxiv_2206_04021.nathansonSigma0_apply_of_mem`,
  `Papers.arxiv_2206_04021.nathansonSigma0_pow_apply_block`,
  `Papers.arxiv_2206_04021.minimalPeriod_nathansonSigma0`,
  `Papers.arxiv_2206_04021.sameCycle_nathansonSigma0_iff`.
- Test permutation $\sigma_1$: `Papers.arxiv_2206_04021.nathansonSigma1`,
  `Papers.arxiv_2206_04021.nathansonSigma1_def`,
  `Papers.arxiv_2206_04021.nathansonSigma1_apply_odd`,
  `Papers.arxiv_2206_04021.nathansonSigma1_apply_even`,
  `Papers.arxiv_2206_04021.nathansonSigma1_apply_eq_natFinCycle`,
  `Papers.arxiv_2206_04021.nathansonSigma1_sq`,
  `Papers.arxiv_2206_04021.nathansonSigma1_apply_ne`,
  `Papers.arxiv_2206_04021.minimalPeriod_nathansonSigma1`,
  `Papers.arxiv_2206_04021.sameCycle_nathansonSigma1_iff`.
- Test permutation $\sigma_2$: `Papers.arxiv_2206_04021.nathansonSigma2`,
  `Papers.arxiv_2206_04021.nathansonSigma2_def`,
  `Papers.arxiv_2206_04021.nathansonSigma2_apply_le_four`,
  `Papers.arxiv_2206_04021.nathansonSigma2_apply_five_le`,
  `Papers.arxiv_2206_04021.nathansonSigma2_pow_apply_le_four`,
  `Papers.arxiv_2206_04021.nathansonSigma2_pow_apply_five_le`,
  `Papers.arxiv_2206_04021.minimalPeriod_nathansonSigma2`,
  `Papers.arxiv_2206_04021.sameCycle_nathansonSigma2_iff`.
- Test permutation $\sigma_3$: `Papers.arxiv_2206_04021.nathansonSigma3`,
  `Papers.arxiv_2206_04021.nathansonSigma3_def`,
  `Papers.arxiv_2206_04021.nathansonSigma3_apply_eq_natFinCycle_two`,
  `Papers.arxiv_2206_04021.nathansonSigma3_apply_eq_natFinCycle_four`,
  `Papers.arxiv_2206_04021.nathansonSigma3_apply_mod_zero`,
  `Papers.arxiv_2206_04021.nathansonSigma3_apply_mod_one`,
  `Papers.arxiv_2206_04021.nathansonSigma3_apply_mod_two`,
  `Papers.arxiv_2206_04021.nathansonSigma3_apply_mod_three`,
  `Papers.arxiv_2206_04021.nathansonSigma3_apply_mod_four`,
  `Papers.arxiv_2206_04021.nathansonSigma3_apply_mod_five`,
  `Papers.arxiv_2206_04021.minimalPeriod_nathansonSigma3`,
  `Papers.arxiv_2206_04021.sameCycle_nathansonSigma3_iff`.
- Test permutation $\sigma_4$: `Papers.arxiv_2206_04021.nathansonSigma4`,
  `Papers.arxiv_2206_04021.nathansonSigma4_def`,
  `Papers.arxiv_2206_04021.nathansonSigma4_apply_of_dvd_three`,
  `Papers.arxiv_2206_04021.nathansonSigma4_apply_of_not_dvd_three`,
  `Papers.arxiv_2206_04021.minimalPeriod_nathansonSigma4`,
  `Papers.arxiv_2206_04021.sameCycle_nathansonSigma4_iff`.

## Source correspondence

- `main.tex` (Section 1, lines 363–378):
  `Papers.arxiv_2206_04021.triangularNumber`, `Papers.arxiv_2206_04021.triBlockIndex`,
  `Papers.arxiv_2206_04021.triBlockOffset`,
  `Papers.arxiv_2206_04021.nathansonSigma0` ($\sigma_0$),
  `Papers.arxiv_2206_04021.nathansonSigma1` ($\sigma_1$),
  `Papers.arxiv_2206_04021.nathansonSigma2` ($\sigma_2$),
  `Papers.arxiv_2206_04021.nathansonSigma3` ($\sigma_3$), and
  `Papers.arxiv_2206_04021.nathansonSigma4` ($\sigma_4$).
-/

public section

namespace Papers.arxiv_2206_04021

open Equiv Equiv.Perm

section TriangularNumbers

/-- The `j`-th triangular number $t_j = j(j+1)/2$. -/
def triangularNumber (j : ℕ) : ℕ := j * (j + 1) / 2

/-- Unfolding formula for `Papers.arxiv_2206_04021.triangularNumber`. -/
lemma triangularNumber_def (j : ℕ) : triangularNumber j = j * (j + 1) / 2 := by rfl

/-- Zeroth triangular number `t_0 = 0`. -/
@[simp] theorem triangularNumber_zero : triangularNumber 0 = 0 := by rfl

/-- First triangular number `t_1 = 1`. -/
@[simp] theorem triangularNumber_one : triangularNumber 1 = 1 := by rfl

/-- Exact identity `2 * t_j = j * (j + 1)` for `Papers.arxiv_2206_04021.triangularNumber`. -/
theorem two_mul_triangularNumber (j : ℕ) : 2 * triangularNumber j = j * (j + 1) := by
  obtain ⟨r, hr⟩ := Nat.even_mul_succ_self j
  rw [triangularNumber_def, hr, show r + r = 2 * r by omega, Nat.mul_div_cancel_left _ Nat.two_pos]

/-- Recurrence `t_{j+1} = t_j + j + 1` for `Papers.arxiv_2206_04021.triangularNumber`. -/
theorem triangularNumber_succ (j : ℕ) :
    triangularNumber (j + 1) = triangularNumber j + (j + 1) := by
  apply Nat.mul_left_cancel Nat.two_pos
  rw [Nat.mul_add, two_mul_triangularNumber, two_mul_triangularNumber]; ring

/-- Binomial representation `t_j = (j + 1).choose 2` for
`Papers.arxiv_2206_04021.triangularNumber`. -/
theorem triangularNumber_eq_choose (j : ℕ) : triangularNumber j = (j + 1).choose 2 := by
  rw [triangularNumber_def, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

/-- Finite-sum formula $t_j = \sum_{i=1}^j i$ for `Papers.arxiv_2206_04021.triangularNumber`. -/
theorem triangularNumber_eq_sum_Icc (j : ℕ) :
    triangularNumber j = ∑ i ∈ Finset.Icc 1 j, i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [triangularNumber_succ, Finset.sum_Icc_succ_top (Nat.succ_pos j), ih]

/-- `Papers.arxiv_2206_04021.triangularNumber` is strictly increasing on `ℕ`. -/
theorem triangularNumber_strictMono : StrictMono triangularNumber :=
  strictMono_nat_of_lt_succ fun j ↦ by rw [triangularNumber_succ]; omega

/-- Block index `j : ℕ+` of `n : ℕ+` in the triangular partition (`t_{j-1} < n ≤ t_j`). -/
def triBlockIndex (n : ℕ+) : ℕ+ :=
  (Nat.find (p := fun k : ℕ ↦ (n : ℕ) ≤ triangularNumber (k + 1))
    ⟨(n : ℕ), by have h2 := two_mul_triangularNumber ((n : ℕ) + 1); nlinarith [n.pos]⟩).succPNat

/-- Offset `r : ℕ` of `n : ℕ+` inside its triangular block (`n = t_{j-1} + 1 + r`). -/
def triBlockOffset (n : ℕ+) : ℕ :=
  (n : ℕ) - (triangularNumber ((triBlockIndex n : ℕ) - 1) + 1)

/-- Unfolding formula for `Papers.arxiv_2206_04021.triBlockIndex`. -/
lemma triBlockIndex_def (n : ℕ+) : triBlockIndex n =
    (Nat.find (p := fun k : ℕ ↦ (n : ℕ) ≤ triangularNumber (k + 1))
      ⟨(n : ℕ), by
        have h2 := two_mul_triangularNumber ((n : ℕ) + 1); nlinarith [n.pos]⟩).succPNat := by rfl

/-- Unfolding formula for `Papers.arxiv_2206_04021.triBlockOffset`. -/
lemma triBlockOffset_def (n : ℕ+) :
    triBlockOffset n = (n : ℕ) - (triangularNumber ((triBlockIndex n : ℕ) - 1) + 1) := by rfl

/-- Strict lower bound `t_{j-1} < n` for `j = Papers.arxiv_2206_04021.triBlockIndex n`. -/
theorem triangularNumber_pred_lt_self (n : ℕ+) :
    triangularNumber ((triBlockIndex n : ℕ) - 1) < (n : ℕ) := by
  have hex : ∃ k : ℕ, (n : ℕ) ≤ triangularNumber (k + 1) :=
    ⟨(n : ℕ), by have h2 := two_mul_triangularNumber ((n : ℕ) + 1); nlinarith [n.pos]⟩
  rw [triBlockIndex_def, Nat.succPNat_coe, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hk0 | hkpos
  · rw [hk0, triangularNumber_zero]; exact n.pos
  · have hmin := Nat.find_min hex (Nat.sub_lt hkpos Nat.one_pos)
    rw [Nat.sub_add_cancel hkpos] at hmin; exact lt_of_not_ge hmin

/-- Upper bound `n ≤ t_j` for `j = Papers.arxiv_2206_04021.triBlockIndex n`. -/
theorem le_triangularNumber_triBlockIndex (n : ℕ+) :
    (n : ℕ) ≤ triangularNumber (triBlockIndex n) := by
  rw [triBlockIndex_def, Nat.succPNat_coe, Nat.succ_eq_add_one]
  exact Nat.find_spec (p := fun k : ℕ ↦ (n : ℕ) ≤ triangularNumber (k + 1)) _

/-- Block decomposition `n = t_{j-1} + 1 + r` for `j = Papers.arxiv_2206_04021.triBlockIndex n`
and `r = Papers.arxiv_2206_04021.triBlockOffset n`. -/
theorem eq_triangularNumber_add_triBlockOffset (n : ℕ+) :
    (n : ℕ) = triangularNumber ((triBlockIndex n : ℕ) - 1) + 1 + triBlockOffset n := by
  have hlt := triangularNumber_pred_lt_self n; rw [triBlockOffset_def]; omega

/-- Strict offset bound `triBlockOffset n < triBlockIndex n` for
`Papers.arxiv_2206_04021.triBlockOffset`. -/
theorem triBlockOffset_lt_triBlockIndex (n : ℕ+) : triBlockOffset n < (triBlockIndex n : ℕ) := by
  have hle := le_triangularNumber_triBlockIndex n
  have heq := eq_triangularNumber_add_triBlockOffset n
  have hj : (triBlockIndex n : ℕ) = ((triBlockIndex n : ℕ) - 1) + 1 := by
    have := (triBlockIndex n).pos; omega
  have hsucc : triangularNumber (triBlockIndex n) =
      triangularNumber ((triBlockIndex n : ℕ) - 1) + (triBlockIndex n : ℕ) := by
    conv_lhs => rw [hj, triangularNumber_succ]
    omega
  omega

/-- Uniqueness of the triangular block decomposition `(j, r)` with `r < j` and
`n = t_{j-1} + 1 + r` for `Papers.arxiv_2206_04021.triBlockIndex` and
`Papers.arxiv_2206_04021.triBlockOffset`. -/
theorem triBlock_unique {n j : ℕ+} {r : ℕ} (hr : r < j)
    (hn : (n : ℕ) = triangularNumber ((j : ℕ) - 1) + 1 + r) :
    triBlockIndex n = j ∧ triBlockOffset n = r := by
  have hj : (j : ℕ) = ((j : ℕ) - 1) + 1 := by have := j.pos; omega
  have hsucc : (n : ℕ) ≤ triangularNumber j := by
    conv_rhs => rw [hj, triangularNumber_succ]
    omega
  have hj_eq : triBlockIndex n = j := by
    apply PNat.coe_inj.mp
    rcases lt_trichotomy (triBlockIndex n : ℕ) (j : ℕ) with hlt | heq | hgt
    · have := le_triangularNumber_triBlockIndex n
      have := triangularNumber_strictMono.monotone (by omega : (triBlockIndex n : ℕ) ≤ (j : ℕ) - 1)
      omega
    · exact heq
    · have := triangularNumber_pred_lt_self n
      have := triangularNumber_strictMono.monotone (by omega : (j : ℕ) ≤ (triBlockIndex n : ℕ) - 1)
      omega
  refine ⟨hj_eq, ?_⟩
  have heq := eq_triangularNumber_add_triBlockOffset n; rw [hj_eq] at heq; omega

/-- Evaluation of `Papers.arxiv_2206_04021.triBlockIndex` on `t_{j-1} + 1 + r` with `r < j`. -/
theorem triBlockIndex_add_offset (j : ℕ+) {r : ℕ} (hr : r < j) :
    triBlockIndex (triangularNumber ((j : ℕ) - 1) + r).succPNat = j :=
  (triBlock_unique hr (by rw [Nat.succPNat_coe, Nat.succ_eq_add_one]; omega)).1

/-- Evaluation of `Papers.arxiv_2206_04021.triBlockOffset` on `t_{j-1} + 1 + r` with `r < j`. -/
theorem triBlockOffset_add_offset (j : ℕ+) {r : ℕ} (hr : r < j) :
    triBlockOffset (triangularNumber ((j : ℕ) - 1) + r).succPNat = r :=
  (triBlock_unique hr (by rw [Nat.succPNat_coe, Nat.succ_eq_add_one]; omega)).2

end TriangularNumbers

section Sigma0

/-- Nathanson's permutation $\sigma_0 = \prod_{j=1}^\infty \gamma_{t_{j-1}+1, j}$ on `ℕ+`,
having exactly one cycle of every finite length `ℓ : ℕ+`. -/
def nathansonSigma0 : Perm ℕ+ where
  toFun n := natFinCycle (triangularNumber ((triBlockIndex n : ℕ) - 1)).succPNat (triBlockIndex n) n
  invFun n :=
    (natFinCycle (triangularNumber ((triBlockIndex n : ℕ) - 1)).succPNat (triBlockIndex n))⁻¹ n
  left_inv n := by
    dsimp only; set j := triBlockIndex n; set a := (triangularNumber ((j : ℕ) - 1)).succPNat
    have ha : (a : ℕ) = triangularNumber ((j : ℕ) - 1) + 1 := Nat.succPNat_coe _
    have heq : (n : ℕ) = triangularNumber ((j : ℕ) - 1) + 1 + triBlockOffset n :=
      eq_triangularNumber_add_triBlockOffset n
    have hoff : triBlockOffset n < (j : ℕ) := triBlockOffset_lt_triBlockIndex n
    have hm_mem := natFinCycle_mem_iff.mpr (by rw [ha]; omega : (a : ℕ) ≤ n ∧ (n : ℕ) < (a : ℕ) + j)
    set m := natFinCycle a j n
    rw [(triBlock_unique (n := m) (j := j) (r := (m : ℕ) - (a : ℕ)) (by omega)
      (by rw [ha] at hm_mem ⊢; omega)).1]
    exact (natFinCycle a j).symm_apply_apply n
  right_inv n := by
    dsimp only; set j := triBlockIndex n; set a := (triangularNumber ((j : ℕ) - 1)).succPNat
    have ha : (a : ℕ) = triangularNumber ((j : ℕ) - 1) + 1 := Nat.succPNat_coe _
    have heq : (n : ℕ) = triangularNumber ((j : ℕ) - 1) + 1 + triBlockOffset n :=
      eq_triangularNumber_add_triBlockOffset n
    have hoff : triBlockOffset n < (j : ℕ) := triBlockOffset_lt_triBlockIndex n
    have hm_mem := natFinCycle_symm_mem_iff.mpr
      (by rw [ha]; omega : (a : ℕ) ≤ n ∧ (n : ℕ) < (a : ℕ) + j)
    set m := (natFinCycle a j)⁻¹ n
    have hm_idx : triBlockIndex m = j := (triBlock_unique (n := m) (j := j)
      (r := (m : ℕ) - (a : ℕ)) (by omega) (by rw [ha] at hm_mem ⊢; omega)).1
    change natFinCycle
      (triangularNumber ((triBlockIndex m : ℕ) - 1)).succPNat (triBlockIndex m) m = n
    rw [hm_idx]; exact (natFinCycle a j).apply_symm_apply n

/-- Unfolding formula for `Papers.arxiv_2206_04021.nathansonSigma0`. -/
lemma nathansonSigma0_def (n : ℕ+) : nathansonSigma0 n =
    natFinCycle (triangularNumber ((triBlockIndex n : ℕ) - 1)).succPNat (triBlockIndex n) n := by
  rfl

/-- Application formula expressing `Papers.arxiv_2206_04021.nathansonSigma0 n` as a single
`Papers.arxiv_2206_04021.natFinCycle` on the triangular block of `n`. -/
theorem nathansonSigma0_apply_eq_natFinCycle (n : ℕ+) : nathansonSigma0 n =
    natFinCycle (triangularNumber ((triBlockIndex n : ℕ) - 1)).succPNat (triBlockIndex n) n := by
  rfl

/-- Evaluation of `Papers.arxiv_2206_04021.nathansonSigma0` on the `j`-th triangular block
`[t_{j-1} + 1, t_j]`. -/
theorem nathansonSigma0_apply_of_mem {j n : ℕ+}
    (hlo : triangularNumber ((j : ℕ) - 1) + 1 ≤ (n : ℕ)) (hhi : (n : ℕ) ≤ triangularNumber j) :
    nathansonSigma0 n = natFinCycle (triangularNumber ((j : ℕ) - 1)).succPNat j n := by
  have hj : (j : ℕ) = ((j : ℕ) - 1) + 1 := by have := j.pos; omega
  have hj_succ : triangularNumber j = triangularNumber ((j : ℕ) - 1) + (j : ℕ) := by
    conv_lhs => rw [hj, triangularNumber_succ]
    omega
  rw [nathansonSigma0_apply_eq_natFinCycle,
    (triBlock_unique (n := n) (j := j) (r := (n : ℕ) - (triangularNumber ((j : ℕ) - 1) + 1))
      (by omega) (by omega)).1]

private lemma triBlockIndex_mem_iff (j m : ℕ+) :
    ((triangularNumber ((j : ℕ) - 1)).succPNat : ℕ) ≤ m ∧
      (m : ℕ) < ((triangularNumber ((j : ℕ) - 1)).succPNat : ℕ) + j ↔ triBlockIndex m = j := by
  have ha : ((triangularNumber ((j : ℕ) - 1)).succPNat : ℕ) = triangularNumber ((j : ℕ) - 1) + 1 :=
    Nat.succPNat_coe _
  have hj : (j : ℕ) = ((j : ℕ) - 1) + 1 := by have := j.pos; omega
  have hj_succ : triangularNumber j = triangularNumber ((j : ℕ) - 1) + (j : ℕ) := by
    conv_lhs => rw [hj, triangularNumber_succ]
    omega
  rw [ha]
  exact ⟨fun ⟨h1, h2⟩ ↦ (triBlock_unique (r := (m : ℕ) - (triangularNumber ((j : ℕ) - 1) + 1))
      (by omega) (by omega)).1,
    fun h ↦ by subst h; have := eq_triangularNumber_add_triBlockOffset m
               have := triBlockOffset_lt_triBlockIndex m; omega⟩

/-- Power evaluation of `Papers.arxiv_2206_04021.nathansonSigma0` within the triangular block of
`n`. -/
theorem nathansonSigma0_pow_apply_block (k : ℕ) (n : ℕ+) :
    ((nathansonSigma0 ^ k) n : ℕ) =
      triangularNumber ((triBlockIndex n : ℕ) - 1) + 1 +
        (triBlockOffset n + k) % (triBlockIndex n : ℕ) := by
  set j := triBlockIndex n; set a := (triangularNumber ((j : ℕ) - 1)).succPNat
  let S : Set ℕ+ := {y | (a : ℕ) ≤ y ∧ (y : ℕ) < (a : ℕ) + j}
  have hmem := (triBlockIndex_mem_iff j n).mpr rfl
  have heq : ∀ y ∈ S, nathansonSigma0 y = natFinCycle a j y := fun y hy ↦ by
    rw [nathansonSigma0_apply_eq_natFinCycle, (triBlockIndex_mem_iff j y).mp hy]
  have hpow : (nathansonSigma0 ^ k) n = (natFinCycle a j ^ k) n := by
    simpa [zpow_natCast] using (zpow_mem_and_eq_of_invariant nathansonSigma0 (natFinCycle a j) S
      (fun _ hy ↦ natFinCycle_mem_iff.mpr hy) (fun _ hy ↦ natFinCycle_symm_mem_iff.mpr hy)
      heq hmem k).2
  have ha : (a : ℕ) = triangularNumber ((j : ℕ) - 1) + 1 := Nat.succPNat_coe _
  have heq_n : (n : ℕ) = triangularNumber ((j : ℕ) - 1) + 1 + triBlockOffset n :=
    eq_triangularNumber_add_triBlockOffset n
  rw [hpow, natFinCycle_pow_apply_of_mem a j k hmem.1 hmem.2, ha]
  rw [show (n : ℕ) - (triangularNumber ((j : ℕ) - 1) + 1) = triBlockOffset n by omega]

/-- Every `n : ℕ+` has minimal period `Papers.arxiv_2206_04021.triBlockIndex n` under
`Papers.arxiv_2206_04021.nathansonSigma0`. -/
theorem minimalPeriod_nathansonSigma0 (n : ℕ+) :
    Function.minimalPeriod nathansonSigma0 n = triBlockIndex n :=
  natFinCycle_block_minimalPeriod ((triBlockIndex_mem_iff _ n).mpr rfl) fun y h1 h2 ↦ by
    rw [nathansonSigma0_apply_eq_natFinCycle, (triBlockIndex_mem_iff _ y).mp ⟨h1, h2⟩]

/-- Two points `m, n : ℕ+` lie in the same cycle of `Papers.arxiv_2206_04021.nathansonSigma0` iff
they have the same `Papers.arxiv_2206_04021.triBlockIndex`. -/
theorem sameCycle_nathansonSigma0_iff (m n : ℕ+) :
    nathansonSigma0.SameCycle m n ↔ triBlockIndex m = triBlockIndex n := by
  rw [natFinCycle_block_sameCycle ((triBlockIndex_mem_iff _ m).mpr rfl) fun y h1 h2 ↦ by
      rw [nathansonSigma0_apply_eq_natFinCycle, (triBlockIndex_mem_iff _ y).mp ⟨h1, h2⟩],
    triBlockIndex_mem_iff, eq_comm]

end Sigma0

section Sigma1

/-- Nathanson's permutation $\sigma_1 = \prod_{j=0}^\infty \gamma_{2j+1, 2}$ on `ℕ+`:
`(1,2)(3,4)(5,6)\cdots`. -/
def nathansonSigma1 : Perm ℕ+ :=
  let f : ℕ+ → ℕ+ := fun n ↦ if Odd (n : ℕ) then n + 1 else ((n : ℕ) - 1).toPNat'
  have hinv : ∀ n : ℕ+, f (f n) = n := fun n ↦ by
    dsimp only [f]; have hn0 := n.pos
    by_cases h : Odd (n : ℕ)
    · have hnot : ¬ Odd ((n + 1 : ℕ+) : ℕ) := by
        rw [PNat.add_coe, PNat.one_coe, Nat.odd_add_one]; exact not_not.mpr h
      rw [ite_eq_left h, ite_eq_right hnot]
      exact PNat.coe_inj.mp (by rw [Nat.toPNat'_coe, PNat.add_coe, PNat.one_coe,
        ite_eq_left (by omega)]; omega)
    · have hev := Nat.not_odd_iff_even.mp h
      have hsub : (((n : ℕ) - 1).toPNat' : ℕ) = (n : ℕ) - 1 := by
        rw [Nat.toPNat'_coe, ite_eq_left (by rcases hev with ⟨k, hk⟩; omega)]
      have hodd : Odd (((n : ℕ) - 1).toPNat' : ℕ) := by
        rw [hsub]; rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      rw [ite_eq_right h, ite_eq_left hodd]
      exact PNat.coe_inj.mp (by rw [PNat.add_coe, PNat.one_coe, hsub]; omega)
  ⟨f, f, hinv, hinv⟩

/-- Unfolding formula for `Papers.arxiv_2206_04021.nathansonSigma1`. -/
lemma nathansonSigma1_def (n : ℕ+) :
    nathansonSigma1 n = if Odd (n : ℕ) then n + 1 else ((n : ℕ) - 1).toPNat' := by rfl

/-- Evaluation of `Papers.arxiv_2206_04021.nathansonSigma1` at an odd `n : ℕ+`. -/
theorem nathansonSigma1_apply_odd {n : ℕ+} (hn : Odd (n : ℕ)) :
    nathansonSigma1 n = n + 1 := by rw [nathansonSigma1_def, ite_eq_left hn]

/-- Evaluation of `Papers.arxiv_2206_04021.nathansonSigma1` at an even `n : ℕ+`. -/
theorem nathansonSigma1_apply_even {n : ℕ+} (hn : Even (n : ℕ)) :
    (nathansonSigma1 n : ℕ) = (n : ℕ) - 1 := by
  have hpos := n.pos
  rw [nathansonSigma1_def, ite_eq_right (Nat.not_odd_iff_even.mpr hn), Nat.toPNat'_coe,
    ite_eq_left (by rcases hn with ⟨k, hk⟩; omega)]

/-- Application formula expressing `Papers.arxiv_2206_04021.nathansonSigma1 n` as a `2`-cycle
`Papers.arxiv_2206_04021.natFinCycle`. -/
theorem nathansonSigma1_apply_eq_natFinCycle (n : ℕ+) :
    nathansonSigma1 n = natFinCycle (2 * (((n : ℕ) - 1) / 2)).succPNat 2 n := by
  have hpos := n.pos; set a := (2 * (((n : ℕ) - 1) / 2)).succPNat
  have ha : (a : ℕ) = 2 * (((n : ℕ) - 1) / 2) + 1 := Nat.succPNat_coe _
  rw [natFinCycle_apply_of_mem (by rw [ha]; omega)
    (by change (n : ℕ) < (a : ℕ) + 2; rw [ha]; omega)]
  by_cases hodd : Odd (n : ℕ)
  · rcases hodd with ⟨j, hj⟩
    rw [ite_eq_left (by change (n : ℕ) + 1 < (a : ℕ) + 2; rw [ha]; omega),
      nathansonSigma1_apply_odd ⟨j, hj⟩]
  · have hev := Nat.not_odd_iff_even.mp hodd; rcases hev with ⟨j, hj⟩
    rw [ite_eq_right (by change ¬ ((n : ℕ) + 1 < (a : ℕ) + 2); rw [ha]; omega)]
    exact PNat.coe_inj.mp (by rw [nathansonSigma1_apply_even ⟨j, hj⟩, ha]; omega)

/-- `Papers.arxiv_2206_04021.nathansonSigma1` is an involution: `(nathansonSigma1 ^ 2) n = n`. -/
theorem nathansonSigma1_sq (n : ℕ+) : (nathansonSigma1 ^ 2) n = n := by
  rw [pow_two, mul_apply]; exact nathansonSigma1.left_inv n

/-- `Papers.arxiv_2206_04021.nathansonSigma1` has no fixed points. -/
theorem nathansonSigma1_apply_ne (n : ℕ+) : nathansonSigma1 n ≠ n := by
  intro heq; have hval := congrArg PNat.val heq
  by_cases hodd : Odd (n : ℕ)
  · rw [nathansonSigma1_apply_odd hodd, PNat.add_coe, PNat.one_coe] at hval; omega
  · have hev := Nat.not_odd_iff_even.mp hodd; rcases hev with ⟨k, hk⟩; have hpos := n.pos
    rw [nathansonSigma1_apply_even ⟨k, hk⟩] at hval; omega

/-- Every `n : ℕ+` has minimal period `2` under `Papers.arxiv_2206_04021.nathansonSigma1`. -/
theorem minimalPeriod_nathansonSigma1 (n : ℕ+) :
    Function.minimalPeriod nathansonSigma1 n = 2 := by
  have hp : Function.IsPeriodicPt nathansonSigma1 2 n := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow, nathansonSigma1_sq]
  refine le_antisymm (hp.minimalPeriod_le Nat.two_pos) ?_
  have hpos := hp.minimalPeriod_pos Nat.two_pos; by_contra hlt
  exact nathansonSigma1_apply_ne n (Function.minimalPeriod_eq_one_iff_isFixedPt.mp (by omega))

private lemma two_block_mem_iff (q : ℕ) (y : ℕ+) :
    ((2 * q).succPNat : ℕ) ≤ y ∧ (y : ℕ) < ((2 * q).succPNat : ℕ) + (2 : ℕ+) ↔
      ((y : ℕ) - 1) / 2 = q := by
  have ha : ((2 * q).succPNat : ℕ) = 2 * q + 1 := Nat.succPNat_coe _
  have := y.pos; change (2 * q).succPNat.val ≤ (y : ℕ) ∧ (y : ℕ) < _ + 2 ↔ _
  rw [ha]; constructor <;> intro hy <;> omega

/-- Two points `m, n : ℕ+` lie in the same cycle of `Papers.arxiv_2206_04021.nathansonSigma1` iff
`(m - 1) / 2 = (n - 1) / 2`. -/
theorem sameCycle_nathansonSigma1_iff (m n : ℕ+) :
    nathansonSigma1.SameCycle m n ↔ ((m : ℕ) - 1) / 2 = ((n : ℕ) - 1) / 2 := by
  rw [natFinCycle_block_sameCycle ((two_block_mem_iff _ m).mpr rfl) fun y h1 h2 ↦ by
      rw [nathansonSigma1_apply_eq_natFinCycle, (two_block_mem_iff _ y).mp ⟨h1, h2⟩],
    two_block_mem_iff, eq_comm]

end Sigma1

section Sigma2

/-- Nathanson's permutation $\sigma_2 = \gamma_{1,4} \prod_{j=2}^\infty \gamma_{2j+1, 2}$ on
`ℕ+`: `(1,2,3,4)(5,6)(7,8)\cdots`. -/
def nathansonSigma2 : Perm ℕ+ where
  toFun n := if (n : ℕ) ≤ 4 then natFinCycle 1 4 n else nathansonSigma1 n
  invFun n := if (n : ℕ) ≤ 4 then (natFinCycle 1 4)⁻¹ n else nathansonSigma1⁻¹ n
  left_inv n := by
    dsimp only; by_cases hn : (n : ℕ) ≤ 4
    · have hm' := natFinCycle_mem_iff.mpr (⟨n.pos, Nat.lt_succ_of_le hn⟩ :
        ((1 : ℕ+) : ℕ) ≤ n ∧ (n : ℕ) < ((1 : ℕ+) : ℕ) + (4 : ℕ+))
      change (1 : ℕ) ≤ _ ∧ (_ : ℕ) < 1 + 4 at hm'
      rw [ite_eq_left hn, ite_eq_left (by omega : (natFinCycle 1 4 n : ℕ) ≤ 4)]
      exact (natFinCycle 1 4).symm_apply_apply n
    · have h5' : 5 ≤ (nathansonSigma1 n : ℕ) := by
        by_cases hodd : Odd (n : ℕ)
        · rw [nathansonSigma1_apply_odd hodd, PNat.add_coe, PNat.one_coe]; omega
        · have hev := Nat.not_odd_iff_even.mp hodd
          rw [nathansonSigma1_apply_even hev]; rcases hev with ⟨k, hk⟩; omega
      rw [ite_eq_right hn, ite_eq_right (by omega : ¬ (nathansonSigma1 n : ℕ) ≤ 4)]
      exact nathansonSigma1.symm_apply_apply n
  right_inv n := by
    dsimp only; by_cases hn : (n : ℕ) ≤ 4
    · have hm' := natFinCycle_symm_mem_iff.mpr (⟨n.pos, Nat.lt_succ_of_le hn⟩ :
        ((1 : ℕ+) : ℕ) ≤ n ∧ (n : ℕ) < ((1 : ℕ+) : ℕ) + (4 : ℕ+))
      change (1 : ℕ) ≤ _ ∧ (_ : ℕ) < 1 + 4 at hm'
      rw [ite_eq_left hn, ite_eq_left (by omega : ((natFinCycle 1 4)⁻¹ n : ℕ) ≤ 4)]
      exact (natFinCycle 1 4).apply_symm_apply n
    · have hinv_eq : nathansonSigma1⁻¹ n = nathansonSigma1 n := by
        rw [Perm.inv_def, Equiv.symm_apply_eq]
        simpa [pow_two, mul_apply] using (nathansonSigma1_sq n).symm
      have h5' : 5 ≤ (nathansonSigma1⁻¹ n : ℕ) := by
        rw [hinv_eq]; by_cases hodd : Odd (n : ℕ)
        · rw [nathansonSigma1_apply_odd hodd, PNat.add_coe, PNat.one_coe]; omega
        · have hev := Nat.not_odd_iff_even.mp hodd
          rw [nathansonSigma1_apply_even hev]; rcases hev with ⟨k, hk⟩; omega
      rw [ite_eq_right hn, ite_eq_right (by omega : ¬ (nathansonSigma1⁻¹ n : ℕ) ≤ 4)]
      exact nathansonSigma1.apply_symm_apply n

/-- Unfolding formula for `Papers.arxiv_2206_04021.nathansonSigma2`. -/
lemma nathansonSigma2_def (n : ℕ+) :
    nathansonSigma2 n = if (n : ℕ) ≤ 4 then natFinCycle 1 4 n else nathansonSigma1 n := by rfl

/-- Evaluation of `Papers.arxiv_2206_04021.nathansonSigma2` for `n ≤ 4`. -/
theorem nathansonSigma2_apply_le_four {n : ℕ+} (hn : (n : ℕ) ≤ 4) :
    nathansonSigma2 n = natFinCycle 1 4 n := by rw [nathansonSigma2_def, ite_eq_left hn]

/-- Evaluation of `Papers.arxiv_2206_04021.nathansonSigma2` for `5 ≤ n`. -/
theorem nathansonSigma2_apply_five_le {n : ℕ+} (hn : 5 ≤ (n : ℕ)) :
    nathansonSigma2 n = nathansonSigma1 n := by rw [nathansonSigma2_def, ite_eq_right (by omega)]

private lemma nathansonSigma2_five_le_inv :
    (∀ y ∈ ({m : ℕ+ | 5 ≤ (m : ℕ)} : Set ℕ+),
      nathansonSigma1 y ∈ ({m : ℕ+ | 5 ≤ (m : ℕ)} : Set ℕ+)) ∧
    (∀ y ∈ ({m : ℕ+ | 5 ≤ (m : ℕ)} : Set ℕ+),
      nathansonSigma1⁻¹ y ∈ ({m : ℕ+ | 5 ≤ (m : ℕ)} : Set ℕ+)) := by
  have hfwd : ∀ y : ℕ+, 5 ≤ (y : ℕ) → 5 ≤ (nathansonSigma1 y : ℕ) := fun y hy ↦ by
    by_cases hodd : Odd (y : ℕ)
    · rw [nathansonSigma1_apply_odd hodd, PNat.add_coe, PNat.one_coe]; omega
    · have hev := Nat.not_odd_iff_even.mp hodd
      rw [nathansonSigma1_apply_even hev]; rcases hev with ⟨k, hk⟩; omega
  refine ⟨hfwd, fun y hy ↦ ?_⟩
  have hinv_eq : nathansonSigma1⁻¹ y = nathansonSigma1 y := by
    rw [Perm.inv_def, Equiv.symm_apply_eq]
    simpa [pow_two, mul_apply] using (nathansonSigma1_sq y).symm
  rw [hinv_eq]; exact hfwd y hy

/-- Power evaluation of `Papers.arxiv_2206_04021.nathansonSigma2` for `n ≤ 4`. -/
theorem nathansonSigma2_pow_apply_le_four (k : ℕ) {n : ℕ+} (hn : (n : ℕ) ≤ 4) :
    (nathansonSigma2 ^ k) n = (natFinCycle 1 4 ^ k) n := by
  let S : Set ℕ+ := {m | ((1 : ℕ+) : ℕ) ≤ m ∧ (m : ℕ) < ((1 : ℕ+) : ℕ) + (4 : ℕ+)}
  simpa [zpow_natCast] using (zpow_mem_and_eq_of_invariant nathansonSigma2 (natFinCycle 1 4) S
    (fun _ hy ↦ natFinCycle_mem_iff.mpr hy) (fun _ hy ↦ natFinCycle_symm_mem_iff.mpr hy)
    (fun _ hy ↦ nathansonSigma2_apply_le_four
      (by change (1 : ℕ) ≤ _ ∧ (_ : ℕ) < 1 + 4 at hy; omega))
    (⟨n.pos, Nat.lt_succ_of_le hn⟩ : n ∈ S) k).2

/-- Power evaluation of `Papers.arxiv_2206_04021.nathansonSigma2` for `5 ≤ n`. -/
theorem nathansonSigma2_pow_apply_five_le (k : ℕ) {n : ℕ+} (hn : 5 ≤ (n : ℕ)) :
    (nathansonSigma2 ^ k) n = (nathansonSigma1 ^ k) n := by
  have hinv := nathansonSigma2_five_le_inv
  simpa [zpow_natCast] using (zpow_mem_and_eq_of_invariant nathansonSigma2 nathansonSigma1
    {m | 5 ≤ (m : ℕ)} hinv.1 hinv.2 (fun _ hy ↦ nathansonSigma2_apply_five_le hy) hn k).2

/-- Minimal period of `n : ℕ+` under `Papers.arxiv_2206_04021.nathansonSigma2` is `4` for `n ≤ 4`
and `2` for `5 ≤ n`. -/
theorem minimalPeriod_nathansonSigma2 (n : ℕ+) :
    Function.minimalPeriod nathansonSigma2 n = if (n : ℕ) ≤ 4 then 4 else 2 := by
  by_cases hn : (n : ℕ) ≤ 4
  · rw [ite_eq_left hn]
    exact natFinCycle_block_minimalPeriod (⟨n.pos, Nat.lt_succ_of_le hn⟩ :
      ((1 : ℕ+) : ℕ) ≤ n ∧ (n : ℕ) < ((1 : ℕ+) : ℕ) + (4 : ℕ+))
      (fun _ _ hlt ↦ nathansonSigma2_apply_le_four (by change (_ : ℕ) < 1 + 4 at hlt; omega))
  · rw [ite_eq_right hn]; have hinv := nathansonSigma2_five_le_inv
    rw [minimalPeriod_eq_of_invariant nathansonSigma2 nathansonSigma1
      {m | 5 ≤ (m : ℕ)} hinv.1 hinv.2 (fun _ hy ↦ nathansonSigma2_apply_five_le hy)
      (show 5 ≤ (n : ℕ) from by omega)]
    exact minimalPeriod_nathansonSigma1 n

/-- Cycle relation characterization for `Papers.arxiv_2206_04021.nathansonSigma2`. -/
theorem sameCycle_nathansonSigma2_iff (m n : ℕ+) :
    nathansonSigma2.SameCycle m n ↔ ((m : ℕ) ≤ 4 ∧ (n : ℕ) ≤ 4) ∨
      (5 ≤ (m : ℕ) ∧ 5 ≤ (n : ℕ) ∧ ((m : ℕ) - 1) / 2 = ((n : ℕ) - 1) / 2) := by
  by_cases hm : (m : ℕ) ≤ 4
  · rw [natFinCycle_block_sameCycle (⟨m.pos, Nat.lt_succ_of_le hm⟩ :
        ((1 : ℕ+) : ℕ) ≤ m ∧ (m : ℕ) < ((1 : ℕ+) : ℕ) + (4 : ℕ+))
      (fun _ _ hlt ↦ nathansonSigma2_apply_le_four (by change (_ : ℕ) < 1 + 4 at hlt; omega))]
    change (1 : ℕ) ≤ n ∧ (n : ℕ) < 1 + 4 ↔ _; have := n.pos; omega
  · have hm5 : 5 ≤ (m : ℕ) := by omega
    have hinv := nathansonSigma2_five_le_inv
    rw [sameCycle_iff_of_invariant nathansonSigma2 nathansonSigma1 {y | 5 ≤ (y : ℕ)} hinv.1 hinv.2
      (fun _ hy ↦ nathansonSigma2_apply_five_le hy) hm5, sameCycle_nathansonSigma1_iff]
    exact ⟨fun ⟨hn5, hd⟩ ↦ Or.inr ⟨hm5, hn5, hd⟩, by
      rintro (⟨h4, _⟩ | ⟨_, hn5, hd⟩)
      · omega
      · exact ⟨hn5, hd⟩⟩

end Sigma2

section Sigma3

/-- Nathanson's permutation $\sigma_3 = \prod_{j=0}^\infty \gamma_{6j+1,2} \prod_{j=0}^\infty
\gamma_{6j+3,4}$ on `ℕ+`: `(1,2)(3,4,5,6)(7,8)(9,10,11,12)\cdots`. -/
def nathansonSigma3 : Perm ℕ+ where
  toFun n :=
    if ((n : ℕ) - 1) % 6 < 2 then natFinCycle (6 * (((n : ℕ) - 1) / 6)).succPNat 2 n
    else natFinCycle (6 * (((n : ℕ) - 1) / 6) + 2).succPNat 4 n
  invFun n :=
    if ((n : ℕ) - 1) % 6 < 2 then (natFinCycle (6 * (((n : ℕ) - 1) / 6)).succPNat 2)⁻¹ n
    else (natFinCycle (6 * (((n : ℕ) - 1) / 6) + 2).succPNat 4)⁻¹ n
  left_inv n := by
    dsimp only; have hpos := n.pos; set q := ((n : ℕ) - 1) / 6
    by_cases hpar : ((n : ℕ) - 1) % 6 < 2
    · set a := (6 * q).succPNat; have ha : (a : ℕ) = 6 * q + 1 := Nat.succPNat_coe _
      have hm' := natFinCycle_mem_iff.mpr (⟨by rw [ha]; omega,
        by change (n : ℕ) < (a : ℕ) + 2; rw [ha]; omega⟩ :
          (a : ℕ) ≤ n ∧ (n : ℕ) < (a : ℕ) + (2 : ℕ+))
      change (a : ℕ) ≤ _ ∧ (_ : ℕ) < (a : ℕ) + 2 at hm'; set m := natFinCycle a 2 n
      rw [ite_eq_left hpar, ite_eq_left (by rw [ha] at hm'; omega : ((m : ℕ) - 1) % 6 < 2),
        show ((m : ℕ) - 1) / 6 = q from by rw [ha] at hm'; omega]
      exact (natFinCycle a 2).symm_apply_apply n
    · set a := (6 * q + 2).succPNat; have ha : (a : ℕ) = 6 * q + 3 := Nat.succPNat_coe _
      have hmod6 : ((n : ℕ) - 1) % 6 < 6 := Nat.mod_lt _ (by omega)
      have hm' := natFinCycle_mem_iff.mpr (⟨by rw [ha]; omega,
        by change (n : ℕ) < (a : ℕ) + 4; rw [ha]; omega⟩ :
          (a : ℕ) ≤ n ∧ (n : ℕ) < (a : ℕ) + (4 : ℕ+))
      change (a : ℕ) ≤ _ ∧ (_ : ℕ) < (a : ℕ) + 4 at hm'; set m := natFinCycle a 4 n
      rw [ite_eq_right hpar, ite_eq_right (by rw [ha] at hm'; omega : ¬ ((m : ℕ) - 1) % 6 < 2),
        show ((m : ℕ) - 1) / 6 = q from by rw [ha] at hm'; omega]
      exact (natFinCycle a 4).symm_apply_apply n
  right_inv n := by
    dsimp only; have hpos := n.pos; set q := ((n : ℕ) - 1) / 6
    by_cases hpar : ((n : ℕ) - 1) % 6 < 2
    · set a := (6 * q).succPNat; have ha : (a : ℕ) = 6 * q + 1 := Nat.succPNat_coe _
      have hm' := natFinCycle_symm_mem_iff.mpr (⟨by rw [ha]; omega,
        by change (n : ℕ) < (a : ℕ) + 2; rw [ha]; omega⟩ :
          (a : ℕ) ≤ n ∧ (n : ℕ) < (a : ℕ) + (2 : ℕ+))
      change (a : ℕ) ≤ _ ∧ (_ : ℕ) < (a : ℕ) + 2 at hm'; set m := (natFinCycle a 2)⁻¹ n
      rw [ite_eq_left hpar, ite_eq_left (by rw [ha] at hm'; omega : ((m : ℕ) - 1) % 6 < 2),
        show ((m : ℕ) - 1) / 6 = q from by rw [ha] at hm'; omega]
      exact (natFinCycle a 2).apply_symm_apply n
    · set a := (6 * q + 2).succPNat; have ha : (a : ℕ) = 6 * q + 3 := Nat.succPNat_coe _
      have hmod6 : ((n : ℕ) - 1) % 6 < 6 := Nat.mod_lt _ (by omega)
      have hm' := natFinCycle_symm_mem_iff.mpr (⟨by rw [ha]; omega,
        by change (n : ℕ) < (a : ℕ) + 4; rw [ha]; omega⟩ :
          (a : ℕ) ≤ n ∧ (n : ℕ) < (a : ℕ) + (4 : ℕ+))
      change (a : ℕ) ≤ _ ∧ (_ : ℕ) < (a : ℕ) + 4 at hm'; set m := (natFinCycle a 4)⁻¹ n
      rw [ite_eq_right hpar, ite_eq_right (by rw [ha] at hm'; omega : ¬ ((m : ℕ) - 1) % 6 < 2),
        show ((m : ℕ) - 1) / 6 = q from by rw [ha] at hm'; omega]
      exact (natFinCycle a 4).apply_symm_apply n

/-- Unfolding formula for `Papers.arxiv_2206_04021.nathansonSigma3`. -/
lemma nathansonSigma3_def (n : ℕ+) : nathansonSigma3 n =
    if ((n : ℕ) - 1) % 6 < 2 then natFinCycle (6 * (((n : ℕ) - 1) / 6)).succPNat 2 n
    else natFinCycle (6 * (((n : ℕ) - 1) / 6) + 2).succPNat 4 n := by rfl

/-- Evaluation of `Papers.arxiv_2206_04021.nathansonSigma3` on the `2`-cycle blocks
`((n - 1) % 6 < 2)`. -/
theorem nathansonSigma3_apply_eq_natFinCycle_two {n : ℕ+} (hn : ((n : ℕ) - 1) % 6 < 2) :
    nathansonSigma3 n = natFinCycle (6 * (((n : ℕ) - 1) / 6)).succPNat 2 n := by
  rw [nathansonSigma3_def, ite_eq_left hn]

/-- Evaluation of `Papers.arxiv_2206_04021.nathansonSigma3` on the `4`-cycle blocks
`(2 ≤ (n - 1) % 6)`. -/
theorem nathansonSigma3_apply_eq_natFinCycle_four {n : ℕ+} (hn : 2 ≤ ((n : ℕ) - 1) % 6) :
    nathansonSigma3 n = natFinCycle (6 * (((n : ℕ) - 1) / 6) + 2).succPNat 4 n := by
  rw [nathansonSigma3_def, ite_eq_right (by omega)]

/-- Pointwise evaluation of `Papers.arxiv_2206_04021.nathansonSigma3` when `(n - 1) % 6 = 0`. -/
theorem nathansonSigma3_apply_mod_zero {n : ℕ+} (hn : ((n : ℕ) - 1) % 6 = 0) :
    nathansonSigma3 n = n + 1 := by
  have hpos := n.pos
  have ha : ((6 * (((n : ℕ) - 1) / 6)).succPNat : ℕ) = 6 * _ + 1 := Nat.succPNat_coe _
  rw [nathansonSigma3_apply_eq_natFinCycle_two (by omega),
    natFinCycle_apply_of_mem (by rw [ha]; omega) (by change (n : ℕ) < _ + 2; rw [ha]; omega),
    ite_eq_left (by change (n : ℕ) + 1 < _ + 2; rw [ha]; omega)]

/-- Pointwise evaluation of `Papers.arxiv_2206_04021.nathansonSigma3` when `(n - 1) % 6 = 1`. -/
theorem nathansonSigma3_apply_mod_one {n : ℕ+} (hn : ((n : ℕ) - 1) % 6 = 1) :
    (nathansonSigma3 n : ℕ) = (n : ℕ) - 1 := by
  have hpos := n.pos
  have ha : ((6 * (((n : ℕ) - 1) / 6)).succPNat : ℕ) = 6 * _ + 1 := Nat.succPNat_coe _
  rw [nathansonSigma3_apply_eq_natFinCycle_two (by omega),
    natFinCycle_apply_of_mem (by rw [ha]; omega) (by change (n : ℕ) < _ + 2; rw [ha]; omega),
    ite_eq_right (by change ¬ ((n : ℕ) + 1 < _ + 2); rw [ha]; omega), ha]; omega

private lemma nathansonSigma3_apply_mod_two_to_four {n : ℕ+}
    (h2 : 2 ≤ ((n : ℕ) - 1) % 6) (h4 : ((n : ℕ) - 1) % 6 ≤ 4) : nathansonSigma3 n = n + 1 := by
  have hpos := n.pos
  have ha : ((6 * (((n : ℕ) - 1) / 6) + 2).succPNat : ℕ) = 6 * _ + 3 := Nat.succPNat_coe _
  rw [nathansonSigma3_apply_eq_natFinCycle_four h2,
    natFinCycle_apply_of_mem (by rw [ha]; omega) (by change (n : ℕ) < _ + 4; rw [ha]; omega),
    ite_eq_left (by change (n : ℕ) + 1 < _ + 4; rw [ha]; omega)]

/-- Pointwise evaluation of `Papers.arxiv_2206_04021.nathansonSigma3` when `(n - 1) % 6 = 2`. -/
theorem nathansonSigma3_apply_mod_two {n : ℕ+} (hn : ((n : ℕ) - 1) % 6 = 2) :
    nathansonSigma3 n = n + 1 := nathansonSigma3_apply_mod_two_to_four (by omega) (by omega)

/-- Pointwise evaluation of `Papers.arxiv_2206_04021.nathansonSigma3` when `(n - 1) % 6 = 3`. -/
theorem nathansonSigma3_apply_mod_three {n : ℕ+} (hn : ((n : ℕ) - 1) % 6 = 3) :
    nathansonSigma3 n = n + 1 := nathansonSigma3_apply_mod_two_to_four (by omega) (by omega)

/-- Pointwise evaluation of `Papers.arxiv_2206_04021.nathansonSigma3` when `(n - 1) % 6 = 4`. -/
theorem nathansonSigma3_apply_mod_four {n : ℕ+} (hn : ((n : ℕ) - 1) % 6 = 4) :
    nathansonSigma3 n = n + 1 := nathansonSigma3_apply_mod_two_to_four (by omega) (by omega)

/-- Pointwise evaluation of `Papers.arxiv_2206_04021.nathansonSigma3` when `(n - 1) % 6 = 5`. -/
theorem nathansonSigma3_apply_mod_five {n : ℕ+} (hn : ((n : ℕ) - 1) % 6 = 5) :
    (nathansonSigma3 n : ℕ) = (n : ℕ) - 3 := by
  have hpos := n.pos
  have ha : ((6 * (((n : ℕ) - 1) / 6) + 2).succPNat : ℕ) = 6 * _ + 3 := Nat.succPNat_coe _
  rw [nathansonSigma3_apply_eq_natFinCycle_four (by omega),
    natFinCycle_apply_of_mem (by rw [ha]; omega) (by change (n : ℕ) < _ + 4; rw [ha]; omega),
    ite_eq_right (by change ¬ ((n : ℕ) + 1 < _ + 4); rw [ha]; omega), ha]; omega

private lemma six_two_block_mem_iff_nat (q : ℕ) (y : ℕ+) :
    ((6 * q).succPNat : ℕ) ≤ y ∧ (y : ℕ) < ((6 * q).succPNat : ℕ) + (2 : ℕ+) ↔
      ((y : ℕ) - 1) / 6 = q ∧ ((y : ℕ) - 1) % 6 < 2 := by
  have ha : ((6 * q).succPNat : ℕ) = 6 * q + 1 := Nat.succPNat_coe _
  have := y.pos; change (6 * q).succPNat.val ≤ (y : ℕ) ∧ (y : ℕ) < _ + 2 ↔ _
  rw [ha]; constructor <;> intro hy <;> omega

private lemma six_four_block_mem_iff_nat (q : ℕ) (y : ℕ+) :
    ((6 * q + 2).succPNat : ℕ) ≤ y ∧ (y : ℕ) < ((6 * q + 2).succPNat : ℕ) + (4 : ℕ+) ↔
      ((y : ℕ) - 1) / 6 = q ∧ 2 ≤ ((y : ℕ) - 1) % 6 := by
  have ha : ((6 * q + 2).succPNat : ℕ) = 6 * q + 3 := Nat.succPNat_coe _
  have := y.pos; have hmod : ((y : ℕ) - 1) % 6 < 6 := Nat.mod_lt _ (by omega)
  change (6 * q + 2).succPNat.val ≤ (y : ℕ) ∧ (y : ℕ) < _ + 4 ↔ _
  rw [ha]; constructor <;> intro hy <;> omega

/-- Minimal period of `n : ℕ+` under `Papers.arxiv_2206_04021.nathansonSigma3` is `2` if
`(n - 1) % 6 < 2` and `4` otherwise. -/
theorem minimalPeriod_nathansonSigma3 (n : ℕ+) :
    Function.minimalPeriod nathansonSigma3 n = if ((n : ℕ) - 1) % 6 < 2 then 2 else 4 := by
  by_cases hpar : ((n : ℕ) - 1) % 6 < 2
  · rw [ite_eq_left hpar]
    exact natFinCycle_block_minimalPeriod ((six_two_block_mem_iff_nat _ n).mpr ⟨rfl, hpar⟩)
      fun y h1 h2 ↦ by
        have hy := (six_two_block_mem_iff_nat _ y).mp ⟨h1, h2⟩
        rw [nathansonSigma3_apply_eq_natFinCycle_two hy.2, hy.1]
  · rw [ite_eq_right hpar]
    exact natFinCycle_block_minimalPeriod ((six_four_block_mem_iff_nat _ n).mpr ⟨rfl, by omega⟩)
      fun y h1 h2 ↦ by
        have hy := (six_four_block_mem_iff_nat _ y).mp ⟨h1, h2⟩
        rw [nathansonSigma3_apply_eq_natFinCycle_four hy.2, hy.1]

/-- Cycle relation characterization for `Papers.arxiv_2206_04021.nathansonSigma3`. -/
theorem sameCycle_nathansonSigma3_iff (m n : ℕ+) :
    nathansonSigma3.SameCycle m n ↔ ((m : ℕ) - 1) / 6 = ((n : ℕ) - 1) / 6 ∧
      (((m : ℕ) - 1) % 6 < 2 ↔ ((n : ℕ) - 1) % 6 < 2) := by
  by_cases hpar : ((m : ℕ) - 1) % 6 < 2
  · rw [natFinCycle_block_sameCycle ((six_two_block_mem_iff_nat _ m).mpr ⟨rfl, hpar⟩)
      fun y h1 h2 ↦ by
        have hy := (six_two_block_mem_iff_nat _ y).mp ⟨h1, h2⟩
        rw [nathansonSigma3_apply_eq_natFinCycle_two hy.2, hy.1], six_two_block_mem_iff_nat]
    exact ⟨fun ⟨hq, hp⟩ ↦ ⟨hq.symm, iff_of_true hpar hp⟩, fun ⟨hq, hiff⟩ ↦ ⟨hq.symm, hiff.mp hpar⟩⟩
  · rw [natFinCycle_block_sameCycle ((six_four_block_mem_iff_nat _ m).mpr ⟨rfl, by omega⟩)
      fun y h1 h2 ↦ by
        have hy := (six_four_block_mem_iff_nat _ y).mp ⟨h1, h2⟩
        rw [nathansonSigma3_apply_eq_natFinCycle_four hy.2, hy.1], six_four_block_mem_iff_nat]
    exact ⟨fun ⟨hq, hp⟩ ↦ ⟨hq.symm, iff_of_false hpar (by omega)⟩, fun ⟨hq, hiff⟩ ↦
      ⟨hq.symm, by have : ¬ ((n : ℕ) - 1) % 6 < 2 := fun h ↦ hpar (hiff.mpr h); omega⟩⟩

end Sigma3

section Sigma4

/-- Nathanson's permutation $\sigma_4 = \Gamma_{3,3} \prod_{i=0}^\infty \gamma_{3i+1, 2}$ on `ℕ+`:
`(\dots, 15, 9, 3, 6, 12, 18, \dots)(1,2)(4,5)(7,8)(10,11)\cdots`. -/
def nathansonSigma4 : Perm ℕ+ where
  toFun n :=
    if 3 ∣ (n : ℕ) then natInfCycle 3 3 n
    else natFinCycle (3 * (((n : ℕ) - 1) / 3)).succPNat 2 n
  invFun n :=
    if 3 ∣ (n : ℕ) then (natInfCycle 3 3)⁻¹ n
    else (natFinCycle (3 * (((n : ℕ) - 1) / 3)).succPNat 2)⁻¹ n
  left_inv n := by
    dsimp only; have hpos := n.pos
    by_cases h3 : 3 ∣ (n : ℕ)
    · have hmem : n ∈ Set.range (natInfCycleSeq 3 3) := by
        rw [mem_range_natInfCycleSeq_iff]; rcases h3 with ⟨k, hk⟩
        change 3 ≤ (n : ℕ) ∧ 3 ∣ (n : ℕ) - 3; exact ⟨by omega, ⟨k - 1, by omega⟩⟩
      obtain ⟨i, rfl⟩ := hmem
      have hi3 : 3 ∣ (natInfCycleSeq 3 3 (i + 1) : ℕ) := by
        have hm' := (mem_range_natInfCycleSeq_iff 3 3 (natInfCycleSeq 3 3 (i + 1))).mp ⟨i + 1, rfl⟩
        change 3 ≤ _ ∧ 3 ∣ _ - 3 at hm'; rcases hm'.2 with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
      rw [ite_eq_left h3, natInfCycle_apply_seq, ite_eq_left hi3, natInfCycle_symm_apply_seq,
        add_sub_cancel_right]
    · set q := ((n : ℕ) - 1) / 3; set a := (3 * q).succPNat
      have ha : (a : ℕ) = 3 * q + 1 := Nat.succPNat_coe _
      have hm' := natFinCycle_mem_iff.mpr (⟨by rw [ha]; omega,
        by change (n : ℕ) < (a : ℕ) + 2; rw [ha]; omega⟩ :
          (a : ℕ) ≤ n ∧ (n : ℕ) < (a : ℕ) + (2 : ℕ+))
      change (a : ℕ) ≤ _ ∧ (_ : ℕ) < (a : ℕ) + 2 at hm'; set m := natFinCycle a 2 n
      rw [ite_eq_right h3, ite_eq_right (by rw [ha] at hm'; omega : ¬ 3 ∣ (m : ℕ)),
        show ((m : ℕ) - 1) / 3 = q from by rw [ha] at hm'; omega]
      exact (natFinCycle a 2).symm_apply_apply n
  right_inv n := by
    dsimp only; have hpos := n.pos
    by_cases h3 : 3 ∣ (n : ℕ)
    · have hmem : n ∈ Set.range (natInfCycleSeq 3 3) := by
        rw [mem_range_natInfCycleSeq_iff]; rcases h3 with ⟨k, hk⟩
        change 3 ≤ (n : ℕ) ∧ 3 ∣ (n : ℕ) - 3; exact ⟨by omega, ⟨k - 1, by omega⟩⟩
      obtain ⟨i, rfl⟩ := hmem
      have hi3 : 3 ∣ (natInfCycleSeq 3 3 (i - 1) : ℕ) := by
        have hm' := (mem_range_natInfCycleSeq_iff 3 3 (natInfCycleSeq 3 3 (i - 1))).mp ⟨i - 1, rfl⟩
        change 3 ≤ _ ∧ 3 ∣ _ - 3 at hm'; rcases hm'.2 with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
      rw [ite_eq_left h3, natInfCycle_symm_apply_seq, ite_eq_left hi3, natInfCycle_apply_seq,
        sub_add_cancel]
    · set q := ((n : ℕ) - 1) / 3; set a := (3 * q).succPNat
      have ha : (a : ℕ) = 3 * q + 1 := Nat.succPNat_coe _
      have hm' := natFinCycle_symm_mem_iff.mpr (⟨by rw [ha]; omega,
        by change (n : ℕ) < (a : ℕ) + 2; rw [ha]; omega⟩ :
          (a : ℕ) ≤ n ∧ (n : ℕ) < (a : ℕ) + (2 : ℕ+))
      change (a : ℕ) ≤ _ ∧ (_ : ℕ) < (a : ℕ) + 2 at hm'; set m := (natFinCycle a 2)⁻¹ n
      rw [ite_eq_right h3, ite_eq_right (by rw [ha] at hm'; omega : ¬ 3 ∣ (m : ℕ)),
        show ((m : ℕ) - 1) / 3 = q from by rw [ha] at hm'; omega]
      exact (natFinCycle a 2).apply_symm_apply n

/-- Unfolding formula for `Papers.arxiv_2206_04021.nathansonSigma4`. -/
lemma nathansonSigma4_def (n : ℕ+) :
    nathansonSigma4 n =
      if 3 ∣ (n : ℕ) then natInfCycle 3 3 n
      else natFinCycle (3 * (((n : ℕ) - 1) / 3)).succPNat 2 n := by rfl

/-- Evaluation of `Papers.arxiv_2206_04021.nathansonSigma4` on multiples of `3`. -/
theorem nathansonSigma4_apply_of_dvd_three {n : ℕ+} (hn : 3 ∣ (n : ℕ)) :
    nathansonSigma4 n = natInfCycle 3 3 n := by rw [nathansonSigma4_def, ite_eq_left hn]

/-- Evaluation of `Papers.arxiv_2206_04021.nathansonSigma4` away from multiples of `3`. -/
theorem nathansonSigma4_apply_of_not_dvd_three {n : ℕ+} (hn : ¬ 3 ∣ (n : ℕ)) :
    nathansonSigma4 n = natFinCycle (3 * (((n : ℕ) - 1) / 3)).succPNat 2 n := by
  rw [nathansonSigma4_def, ite_eq_right hn]

private lemma dvd_three_iff_mem_range_natInfCycleSeq (n : ℕ+) :
    3 ∣ (n : ℕ) ↔ n ∈ Set.range (natInfCycleSeq 3 3) := by
  rw [mem_range_natInfCycleSeq_iff]; change 3 ∣ (n : ℕ) ↔ 3 ≤ (n : ℕ) ∧ 3 ∣ ((n : ℕ) - 3)
  exact ⟨fun ⟨k, hk⟩ ↦ have := n.pos; ⟨by omega, ⟨k - 1, by omega⟩⟩,
    fun ⟨_, k, hk⟩ ↦ ⟨k + 1, by omega⟩⟩

private lemma nathansonSigma4_dvd_three_inv :
    (∀ y ∈ ({m : ℕ+ | 3 ∣ (m : ℕ)} : Set ℕ+),
      natInfCycle 3 3 y ∈ ({m : ℕ+ | 3 ∣ (m : ℕ)} : Set ℕ+)) ∧
    (∀ y ∈ ({m : ℕ+ | 3 ∣ (m : ℕ)} : Set ℕ+),
      (natInfCycle 3 3)⁻¹ y ∈ ({m : ℕ+ | 3 ∣ (m : ℕ)} : Set ℕ+)) := by
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩ <;>
    obtain ⟨i, rfl⟩ := (dvd_three_iff_mem_range_natInfCycleSeq y).mp hy
  · change 3 ∣ (natInfCycle 3 3 (natInfCycleSeq 3 3 i) : ℕ)
    rw [natInfCycle_apply_seq]; exact (dvd_three_iff_mem_range_natInfCycleSeq _).mpr ⟨i + 1, rfl⟩
  · change 3 ∣ ((natInfCycle 3 3)⁻¹ (natInfCycleSeq 3 3 i) : ℕ)
    rw [natInfCycle_symm_apply_seq]
    exact (dvd_three_iff_mem_range_natInfCycleSeq _).mpr ⟨i - 1, rfl⟩

private lemma three_two_block_mem_iff_nat (q : ℕ) (y : ℕ+) :
    ((3 * q).succPNat : ℕ) ≤ y ∧ (y : ℕ) < ((3 * q).succPNat : ℕ) + (2 : ℕ+) ↔
      ¬ 3 ∣ (y : ℕ) ∧ ((y : ℕ) - 1) / 3 = q := by
  have ha : ((3 * q).succPNat : ℕ) = 3 * q + 1 := Nat.succPNat_coe _
  have := y.pos; change (3 * q).succPNat.val ≤ (y : ℕ) ∧ (y : ℕ) < _ + 2 ↔ _
  rw [ha]; constructor <;> intro hy <;> omega

/-- Minimal period of `n : ℕ+` under `Papers.arxiv_2206_04021.nathansonSigma4` is `0` if `3 ∣ n`
and `2` otherwise. -/
theorem minimalPeriod_nathansonSigma4 (n : ℕ+) :
    Function.minimalPeriod nathansonSigma4 n = if 3 ∣ (n : ℕ) then 0 else 2 := by
  by_cases h3 : 3 ∣ (n : ℕ)
  · rw [ite_eq_left h3]; have hinv := nathansonSigma4_dvd_three_inv
    rw [minimalPeriod_eq_of_invariant nathansonSigma4 (natInfCycle 3 3)
      {m | 3 ∣ (m : ℕ)} hinv.1 hinv.2 (fun _ hy ↦ nathansonSigma4_apply_of_dvd_three hy) h3]
    exact minimalPeriod_natInfCycle_of_mem ((dvd_three_iff_mem_range_natInfCycleSeq n).mp h3)
  · rw [ite_eq_right h3]
    exact natFinCycle_block_minimalPeriod ((three_two_block_mem_iff_nat _ n).mpr ⟨h3, rfl⟩)
      fun y h1 h2 ↦ by
        have hy := (three_two_block_mem_iff_nat _ y).mp ⟨h1, h2⟩
        rw [nathansonSigma4_apply_of_not_dvd_three hy.1, hy.2]

/-- Cycle relation characterization for `Papers.arxiv_2206_04021.nathansonSigma4`. -/
theorem sameCycle_nathansonSigma4_iff (m n : ℕ+) :
    nathansonSigma4.SameCycle m n ↔ (3 ∣ (m : ℕ) ∧ 3 ∣ (n : ℕ)) ∨
      (¬ 3 ∣ (m : ℕ) ∧ ¬ 3 ∣ (n : ℕ) ∧ ((m : ℕ) - 1) / 3 = ((n : ℕ) - 1) / 3) := by
  by_cases h3 : 3 ∣ (m : ℕ)
  · have hinv := nathansonSigma4_dvd_three_inv
    rw [sameCycle_iff_of_invariant nathansonSigma4 (natInfCycle 3 3) {y | 3 ∣ (y : ℕ)} hinv.1 hinv.2
      (fun _ hy ↦ nathansonSigma4_apply_of_dvd_three hy) h3, sameCycle_natInfCycle_iff]
    exact ⟨fun ⟨hn3, _⟩ ↦ Or.inl ⟨h3, hn3⟩, by
      rintro (⟨_, hn3⟩ | ⟨hmnot, _, _⟩)
      · exact ⟨hn3, Or.inr ⟨(dvd_three_iff_mem_range_natInfCycleSeq m).mp h3,
          (dvd_three_iff_mem_range_natInfCycleSeq n).mp hn3⟩⟩
      · exact absurd h3 hmnot⟩
  · rw [natFinCycle_block_sameCycle ((three_two_block_mem_iff_nat _ m).mpr ⟨h3, rfl⟩)
      fun y h1 h2 ↦ by
        have hy := (three_two_block_mem_iff_nat _ y).mp ⟨h1, h2⟩
        rw [nathansonSigma4_apply_of_not_dvd_three hy.1, hy.2], three_two_block_mem_iff_nat]
    exact ⟨fun ⟨hnnot, hdiv⟩ ↦ Or.inr ⟨h3, hnnot, hdiv.symm⟩, by
      rintro (⟨hm3, _⟩ | ⟨_, hnnot, hdiv⟩)
      · exact absurd hm3 h3
      · exact ⟨hnnot, hdiv.symm⟩⟩

end Sigma4

end Papers.arxiv_2206_04021
