module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nathan Fox, "Connecting Slow Solutions to
Nested Recurrences with Linear Recurrent Sequences", arXiv:2203.09340 (v2),
https://arxiv.org/abs/2203.09340. Original paper copyright (c) 2022 Nathan Fox, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2203_09340.AsymptoticsBase
public import Papers.arxiv_2203_09340.FiniteTrees
public import Papers.arxiv_2203_09340.Zeckendorf

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Subtree Leaf Counts and Generalized Zeckendorf Value Formulas

Lean 4 formalization of Subsection 4.2 (`TreeStuff.tex`, lines 756–1100) of Nathan Fox,
*Connecting Slow Solutions to Nested Recurrences with Linear Recurrent Sequences*
(`arXiv:2203.09340v2`), under standard Lean axioms.

## Main declarations

* `finiteSubtreeLeafCount`, `finiteSubtreeLeafCount_eq_subtreeAt_leafCount`,
  `finiteSubtreeLeafCount_eq_subtreeCountFormula`: combinatorial leaf count `L(j, t)` of the
  subtree of `T_j` at its `t`-th special node and Subsection 4.2 identities.
* `msdDigit`, `successiveNonzeroPairs`, `zeckValueFormula`,
  `aZeckRank_add_one_eq_zeckValueFormula`, `aZeckRep_eq_zeckValueFormula`: value formula for
  `a`-Zeckendorf representations.
* `appendZerosWord`, `appendZerosVal`, `isSolution_appendZerosVal`, `appendZerosVal_rec`:
  linear recurrence for words extended by `n` trailing zeroes.

## Formalization Notes

*  (`TreeStuff.tex`, line 1016, `arXiv:2203.09340v2`): prints `0 ≤ j ≤ t`
  instead of `0 ≤ t ≤ j` (`erratum_corNsatrec_counterexample`); repaired to `t ≤ j`.
-/

public section

namespace Papers.arxiv_2203_09340

section SubtreeLeafCount

/-- Number of leaves `L(j, t)` in `finiteSpine a j t` (subtree of `T_j` at `t`-th special node). -/
def finiteSubtreeLeafCount (a : LinearRecSpec) (j t : ℕ) : ℕ := (finiteSpine a j t).numLeaves
/-- Definitional characterization of `finiteSubtreeLeafCount`. -/
theorem finiteSubtreeLeafCount_def (a : LinearRecSpec) (j t : ℕ) :
    finiteSubtreeLeafCount a j t = (finiteSpine a j t).numLeaves := by rfl
/-- The total leaf count of `finiteTree a j` equals `finiteSubtreeLeafCount a j j`. -/
@[simp] theorem numLeaves_finiteTree (a : LinearRecSpec) (j : ℕ) :
    (finiteTree a j).numLeaves = finiteSubtreeLeafCount a j j := by
  rw [finiteTree_def, finiteSubtreeLeafCount_def]
/-- Every subtree `finiteSpine a j t` has at least one leaf. -/
theorem one_le_finiteSubtreeLeafCount (a : LinearRecSpec) (j t : ℕ) :
    1 ≤ finiteSubtreeLeafCount a j t := by
  rw [finiteSubtreeLeafCount_def]; exact (finiteSpine a j t).one_le_numLeaves
/-- Following `j - t` leftmost edges from the root of `finiteTree a j` is a valid path. -/
theorem isPath_finiteTree_replicate_zero (a : LinearRecSpec) (j t : ℕ) :
    IsPath (finiteTree a j) (List.replicate (j - t) 0) := by
  rw [isPath_def, finiteTree_def, subtreeAt?_finiteSpine_replicate_zero a j (Nat.sub_le j t)]; rfl
/-- For `t ≤ j`, `subtreeAt (finiteTree a j) (List.replicate (j - t) 0)` is `finiteSpine a j t`. -/
theorem subtreeAt_finiteTree_replicate_zero (a : LinearRecSpec) {j t : ℕ} (htj : t ≤ j)
    (hp : IsPath (finiteTree a j) (List.replicate (j - t) 0)) :
    subtreeAt (finiteTree a j) (List.replicate (j - t) 0) hp = finiteSpine a j t := by
  have hsub : subtreeAt? (finiteTree a j) (List.replicate (j - t) 0) = some (finiteSpine a j t) :=
    by rw [finiteTree_def, subtreeAt?_finiteSpine_replicate_zero a j (Nat.sub_le j t),
        Nat.sub_sub_self htj]
  exact Option.some.inj ((Option.some_get hp).trans hsub)
/-- Subtree-address bridge: the `t`-th special subtree of `T_j` has `L(j, t)` leaves. -/
theorem finiteSubtreeLeafCount_eq_subtreeAt_leafCount (a : LinearRecSpec) {j t : ℕ}
    (htj : t ≤ j) (hp : IsPath (finiteTree a j) (List.replicate (j - t) 0)) :
    (subtreeAt (finiteTree a j) (List.replicate (j - t) 0) hp).numLeaves =
      finiteSubtreeLeafCount a j t := by
  rw [subtreeAt_finiteTree_replicate_zero a htj hp, finiteSubtreeLeafCount_def]
/-- The subtree of `T_j` rooted at its `0`-th special node is a single leaf of leaf count `1`. -/
@[simp] theorem finiteSubtreeLeafCount_zero_right (a : LinearRecSpec) (j : ℕ) :
    finiteSubtreeLeafCount a j 0 = 1 := by
  rw [finiteSubtreeLeafCount_def, finiteSpine_zero, OrderedTree.numLeaves_leaf]

private theorem sum_replicate_nat (n c : ℕ) : (List.replicate n c).sum = n * c := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

/-- Upward step along the special spine: `L(j, t + 1) = L(j, t) + (Λ_{j-t} - 1) L(t, t)`. -/
theorem finiteSubtreeLeafCount_succ (a : LinearRecSpec) (j t : ℕ) :
    finiteSubtreeLeafCount a j (t + 1) =
      finiteSubtreeLeafCount a j t + (a.bigLambda (j - t) - 1) * finiteSubtreeLeafCount a t t := by
  rw [finiteSubtreeLeafCount_def, finiteSubtreeLeafCount_def, finiteSubtreeLeafCount_def,
    finiteSpine_succ, OrderedTree.numLeaves_node_of_ne_nil () (List.cons_ne_nil _ _),
    List.map_cons, List.sum_cons, List.map_replicate, sum_replicate_nat]
/-- For `t ≤ j`, `finiteSubtreeLeafCount a j t` equals `subtreeCountFormula a j t`. -/
theorem finiteSubtreeLeafCount_eq_subtreeCountFormula (a : LinearRecSpec) {j t : ℕ}
    (htj : t ≤ j) : finiteSubtreeLeafCount a j t = subtreeCountFormula a j t := by
  induction j using Nat.strong_induction_on generalizing t with
  | ind j ih => induction t with
    | zero => rw [finiteSubtreeLeafCount_zero_right, subtreeCountFormula_zero_right]
    | succ t iht =>
      have hlt : t < j := Nat.lt_of_succ_le htj
      rw [finiteSubtreeLeafCount_succ, iht hlt.le, ih t hlt le_rfl, subtreeCountFormula_rec a hlt]
/-- Self-diagonal leaf count in `ℕ`: `T_j` has `(a_{j+1} - a_j) / (Λ - 1)` leaves. -/
theorem finiteSubtreeLeafCount_self (a : LinearRecSpec) (j : ℕ) :
    finiteSubtreeLeafCount a j j = (a.seq (j + 1 : ℕ) - a.seq j) / (a.totalLambda - 1) := by
  rw [finiteSubtreeLeafCount_eq_subtreeCountFormula a le_rfl, subtreeCountFormula_self]
/-- Self-diagonal leaf count in `ℚ`: `(L(j, j) : ℚ) = (a_{j+1} - a_j) / (Λ - 1)`. -/
theorem finiteSubtreeLeafCount_self_cast (a : LinearRecSpec) (j : ℕ) :
    (finiteSubtreeLeafCount a j j : ℚ) =
      ((a.seq (j + 1 : ℕ) : ℚ) - (a.seq j : ℚ)) / ((a.totalLambda : ℚ) - 1) := by
  rw [finiteSubtreeLeafCount_eq_subtreeCountFormula a le_rfl,
    subtreeCountFormula_cast_eq a le_rfl, subtreeCountFormulaRat_self]
/-- Exact divisibility `Λ - 1 ∣ a_{j+1} - a_j` witnessed combinatorially by `L(j, j)`. -/
theorem totalLambda_sub_one_dvd_seq_succ_sub_seq (a : LinearRecSpec) (j : ℕ) :
    (a.totalLambda - 1) ∣ (a.seq (j + 1 : ℕ) - a.seq j) := by
  refine ⟨finiteSubtreeLeafCount a j j, Nat.cast_injective (R := ℚ) ?_⟩
  have h2 := a.two_le_totalLambda
  have hle : a.seq j ≤ a.seq (j + 1 : ℕ) := a.seq_strictMono_nat.monotone (Nat.le_add_right j 1)
  have hden : (a.totalLambda : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (a.totalLambda : ℚ) := by exact_mod_cast h2
    linarith
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ a.totalLambda), Nat.cast_one, Nat.cast_sub hle,
    finiteSubtreeLeafCount_self_cast, mul_div_cancel₀ _ hden]
/-- Downward recurrence for `finiteSubtreeLeafCount` in `ℕ` when `t < j`. -/
theorem finiteSubtreeLeafCount_rec (a : LinearRecSpec) {j t : ℕ} (htj : t < j) :
    finiteSubtreeLeafCount a j t = finiteSubtreeLeafCount a j (t + 1) -
      (a.bigLambda (j - t) - 1) * ((a.seq (t + 1 : ℕ) - a.seq t) / (a.totalLambda - 1)) := by
  have hrec := subtreeCountFormula_rec a htj
  rw [← finiteSubtreeLeafCount_eq_subtreeCountFormula a htj.le,
    ← finiteSubtreeLeafCount_eq_subtreeCountFormula a htj, subtreeCountFormula_self] at hrec
  rw [← hrec, Nat.add_sub_cancel]
/-- Closed-form rational formula for `finiteSubtreeLeafCount a j t` when `t ≤ j`. -/
theorem finiteSubtreeLeafCount_cast_eq (a : LinearRecSpec) {j t : ℕ} (htj : t ≤ j) :
    (finiteSubtreeLeafCount a j t : ℚ) =
      ((a.seq (j + 1 : ℕ) : ℚ) + ((a.bigLambda (j - t) : ℚ) - 1) * (a.seq t : ℚ) -
          ∑ i ∈ Finset.Icc 1 (j - t), (a.coeff i : ℚ) * (a.seq ((j + 1 : ℤ) - i) : ℚ)) /
        ((a.totalLambda : ℚ) - 1) := by
  rw [finiteSubtreeLeafCount_eq_subtreeCountFormula a htj,
    subtreeCountFormula_cast_eq a htj, subtreeCountFormulaRat_def]
/-- Far-left stabilization: if `t ≤ j` and `a.order ≤ j - t`, then `L(j, t) = a_t`. -/
theorem finiteSubtreeLeafCount_eq_seq_of_order_le (a : LinearRecSpec) {j t : ℕ}
    (htj : t ≤ j) (hord : a.order ≤ j - t) : finiteSubtreeLeafCount a j t = a.seq t := by
  rw [finiteSubtreeLeafCount_eq_subtreeCountFormula a htj,
    subtreeCountFormula_eq_seq_of_order_le a htj hord]
/-- Two-variable linear recurrence satisfied by `finiteSubtreeLeafCount a j t` (`1 ≤ t ≤ j`). -/
theorem finiteSubtreeLeafCount_sat_rec (a : LinearRecSpec) {j t : ℕ} (ht : 1 ≤ t) (htj : t ≤ j) :
    finiteSubtreeLeafCount a j t =
      (∑ i ∈ Finset.Icc 1 t, a.coeff i * finiteSubtreeLeafCount a (j - i) (t - i)) +
        ∑ i ∈ Finset.Icc (t + 1) j, a.coeff i := by
  rw [finiteSubtreeLeafCount_eq_subtreeCountFormula a htj, subtreeCountFormula_sat_rec a ht htj]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ congrArg (a.coeff i * ·)
    (finiteSubtreeLeafCount_eq_subtreeCountFormula a (Nat.sub_le_sub_right htj i)).symm)
/-- For `t ≤ j`, `n ↦ (L(j + n, t + n) : ℚ)` satisfies `a.toLinearRecurrence`. -/
theorem isSolution_finiteSubtreeLeafCount_shift (a : LinearRecSpec) {j t : ℕ} (htj : t ≤ j) :
    a.toLinearRecurrence.IsSolution
      (fun n : ℕ ↦ (finiteSubtreeLeafCount a (j + n) (t + n) : ℚ)) := by
  have hfn : (fun n : ℕ ↦ (finiteSubtreeLeafCount a (j + n) (t + n) : ℚ)) =
      fun n : ℕ ↦ (subtreeCountFormula a (j + n) (t + n) : ℚ) := funext fun n ↦ congrArg Nat.cast
    (finiteSubtreeLeafCount_eq_subtreeCountFormula a (Nat.add_le_add_right htj n))
  rw [hfn]; exact isSolution_subtreeCountFormula_shift a htj

private theorem nat_rec_of_isSolution {a : LinearRecSpec} {u : ℕ → ℕ}
    (hu : a.toLinearRecurrence.IsSolution (fun n ↦ (u n : ℚ))) {n : ℕ} (hn : a.order ≤ n) :
    u n = ∑ i ∈ Finset.Icc 1 a.order, a.coeff i * u (n - i) := by
  apply Nat.cast_injective (R := ℚ); have hm := hu (n - a.order)
  change (u (n - a.order + a.order) : ℚ) =
    ∑ j : Fin a.order, (a.coeff (a.order - j) : ℚ) * (u (n - a.order + j) : ℚ) at hm
  rw [Nat.sub_add_cancel hn] at hm; rw [hm, Nat.cast_sum]
  refine Finset.sum_bij (s := (Finset.univ : Finset (Fin a.order))) (t := Finset.Icc 1 a.order)
    (fun j _ ↦ a.order - (j : ℕ))
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt j.isLt, Nat.sub_le _ _⟩)
    (fun _ _ _ _ h ↦ by ext; omega)
    (fun i hi ↦ by obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi; exact
      ⟨⟨a.order - i, by omega⟩, Finset.mem_univ _, by simp only; omega⟩)
    fun j _ ↦ by
      have := j.isLt; rw [Nat.cast_mul, show n - a.order + j = n - (a.order - j) by omega]

/-- Natural-number recurrence for `finiteSubtreeLeafCount a (j + n) (t + n)` (`t ≤ j`, `k ≤ n`). -/
theorem finiteSubtreeLeafCount_shift_rec (a : LinearRecSpec) {j t n : ℕ}
    (htj : t ≤ j) (hn : a.order ≤ n) :
    finiteSubtreeLeafCount a (j + n) (t + n) =
      ∑ i ∈ Finset.Icc 1 a.order,
        a.coeff i * finiteSubtreeLeafCount a (j + n - i) (t + n - i) := by
  refine (nat_rec_of_isSolution (isSolution_finiteSubtreeLeafCount_shift a htj) hn).trans
    (Finset.sum_congr rfl fun i hi ↦ ?_)
  have := (Finset.mem_Icc.mp hi).2
  rw [show j + (n - i) = j + n - i by omega, show t + (n - i) = t + n - i by omega]
/-- Counterexample to `0 ≤ j ≤ t` in  at `a = conolly`, `j = 0`, `t = 2`. -/
theorem erratum_corNsatrec_counterexample :
    let a := LinearRecSpec.conolly
    (0 : ℕ) ≤ 0 ∧ (0 : ℕ) ≤ 2 ∧ (∀ n : ℕ, (finiteTree a (0 + n)).height < 2 + n) ∧
      (∀ (n : ℕ) (p : List ℕ) (hp : IsPath (finiteTree a (0 + n)) p),
        (subtreeAt (finiteTree a (0 + n)) p hp).height < 2 + n) ∧
      subtreeCountFormulaRat a 0 2 = -2 := by
  intro a
  refine ⟨le_rfl, by omega, fun n ↦ by rw [height_finiteTree]; omega, fun n p hp ↦ ?_, ?_⟩
  · rw [height_subtreeAt_of_isPerfectTree (isPerfectTree_finiteTree a (0 + n)) hp,
      height_finiteTree]; omega
  · have htot : a.totalLambda = 2 := by decide
    have ha1 : a.seq (1 : ℕ) = 2 := by rw [Nat.cast_one, a.seq_one_eq_totalLambda, htot]
    have ha2 : a.seq (2 : ℕ) = 4 := by
      have ho : a.order = 1 := rfl; have hc1 : a.coeff 1 = 2 := rfl
      rw [a.seq_nat_rec (by omega), ho, Finset.Icc_self, Finset.sum_singleton, hc1,
        show ((2 : ℕ) : ℤ) - (1 : ℕ) = ((1 : ℕ) : ℤ) by omega, ha1]
    rw [subtreeCountFormulaRat_def, Nat.zero_add, ha1, show (0 : ℕ) - 2 = 0 by omega,
      a.bigLambda_zero, ha2, Finset.Icc_eq_empty (by omega), Finset.sum_empty, htot]
    norm_num

end SubtreeLeafCount

section ZeckValueFormula

/-- Digit `d_i` (`0`-indexed from the LSD right end) of an MSD-first digit list `d`. -/
def msdDigit (d : List ℕ) (i : ℕ) : ℕ :=
  if h : i < d.length then d[d.length - 1 - i]'(by omega) else 0
/-- Definitional characterization of `msdDigit`. -/
theorem msdDigit_def (d : List ℕ) (i : ℕ) :
    msdDigit d i = if h : i < d.length then d[d.length - 1 - i]'(by omega) else 0 := by rfl
/-- `msdDigit` of the empty list is identically `0`. -/
theorem msdDigit_nil (i : ℕ) : msdDigit [] i = 0 := by rfl
/-- Inside `i < d.length`, `msdDigit d i` reads `d[d.length - 1 - i]`. -/
theorem msdDigit_of_lt {d : List ℕ} {i : ℕ} (hi : i < d.length) :
    msdDigit d i = d[d.length - 1 - i]'(by omega) := by rw [msdDigit_def]; simp [hi]
/-- Outside `d.length ≤ i`, `msdDigit d i` vanishes. -/
@[simp] theorem msdDigit_of_length_le {d : List ℕ} {i : ℕ} (hi : d.length ≤ i) :
    msdDigit d i = 0 := by rw [msdDigit_def]; simp only [not_lt.mpr hi, ↓reduceDIte]
/-- Reading `msdDigit (c :: t)` at `t.length` returns the head digit `c`. -/
@[simp] theorem msdDigit_cons_length (c : ℕ) (t : List ℕ) :
    msdDigit (c :: t) t.length = c := by rw [msdDigit_of_lt (by simp)]; simp
/-- Reading `msdDigit (c :: t)` at `i < t.length` delegates to the tail `t`. -/
@[simp] theorem msdDigit_cons_of_lt (c : ℕ) {t : List ℕ} {i : ℕ} (hi : i < t.length) :
    msdDigit (c :: t) i = msdDigit t i := by
  rw [msdDigit_of_lt (by simp; omega), msdDigit_of_lt hi]
  have aux : ∀ k (hk : k < (c :: t).length), k = (t.length - 1 - i) + 1 →
      (c :: t)[k]'hk = t[t.length - 1 - i] := by rintro _ _ rfl; rfl
  exact aux _ _ (by simp; omega)
/-- Reading `msdDigit d (d.length - 1)` on a nonempty list `d` recovers its MSD entry `d[0]`. -/
theorem msdDigit_length_sub_one {d : List ℕ} (hd : 0 < d.length) :
    msdDigit d (d.length - 1) = d[0]'hd := by rw [msdDigit_of_lt (by omega)]; simp
/-- Appending `n` trailing zeroes shifts `msdDigit` indices upward by `n`. -/
theorem msdDigit_append_replicate_zero (d : List ℕ) (n i : ℕ) :
    msdDigit (d ++ List.replicate n 0) i = if i < n then 0 else msdDigit d (i - n) := by
  by_cases hin : i < n
  · rw [msdDigit_of_lt (by simp; omega)]; simp only [hin, ↓reduceIte]
    rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
  · simp only [hin, ↓reduceIte]; by_cases hid : i - n < d.length
    · rw [msdDigit_of_lt (by simp; omega), msdDigit_of_lt hid,
        List.getElem_append_left (by simp; omega)]
      congr 1; simp; omega
    · rw [msdDigit_of_length_le (by simp; omega), msdDigit_of_length_le (by omega)]
/-- Finite set `P` of pairs `(i, j)` (`i < j`) of successive nonzero indices of `msdDigit d`. -/
def successiveNonzeroPairs (d : List ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range d.length) ×ˢ (Finset.range d.length)).filter fun p ↦
    p.1 < p.2 ∧ msdDigit d p.1 ≠ 0 ∧ msdDigit d p.2 ≠ 0 ∧
      ∀ q ∈ Finset.Ioo p.1 p.2, msdDigit d q = 0
/-- Definitional characterization of `successiveNonzeroPairs`. -/
theorem successiveNonzeroPairs_def (d : List ℕ) :
    successiveNonzeroPairs d =
      ((Finset.range d.length) ×ˢ (Finset.range d.length)).filter fun p ↦
        p.1 < p.2 ∧ msdDigit d p.1 ≠ 0 ∧ msdDigit d p.2 ≠ 0 ∧
          ∀ q ∈ Finset.Ioo p.1 p.2, msdDigit d q = 0 := by rfl
/-- Membership in `successiveNonzeroPairs d` characterizes successive nonzero digit indices. -/
@[simp] theorem mem_successiveNonzeroPairs {d : List ℕ} {p : ℕ × ℕ} :
    p ∈ successiveNonzeroPairs d ↔ p.1 < p.2 ∧ msdDigit d p.1 ≠ 0 ∧ msdDigit d p.2 ≠ 0 ∧
      ∀ q, p.1 < q → q < p.2 → msdDigit d q = 0 := by
  rw [successiveNonzeroPairs_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_range]
  refine ⟨fun ⟨_, hp12, h1, h2, hmid⟩ ↦
    ⟨hp12, h1, h2, fun q hq1 hq2 ↦ hmid q (Finset.mem_Ioo.mpr ⟨hq1, hq2⟩)⟩, ?_⟩
  rintro ⟨hp12, h1, h2, hmid⟩
  have hl1 : p.1 < d.length := by by_contra hge; exact h1 (msdDigit_of_length_le (not_lt.mp hge))
  have hl2 : p.2 < d.length := by by_contra hge; exact h2 (msdDigit_of_length_le (not_lt.mp hge))
  exact ⟨⟨hl1, hl2⟩, hp12, h1, h2,
    fun q hq ↦ hmid q (Finset.mem_Ioo.mp hq).1 (Finset.mem_Ioo.mp hq).2⟩
/-- Leaf-count value formula `a_M + ∑_{d_i ≠ 0} (d_i - 1) L(i, i) + ∑_{(i, j) ∈ P} L(j, i)`. -/
def zeckValueFormula (a : LinearRecSpec) (d : List ℕ) : ℕ :=
  a.seq (d.length - 1 : ℕ) +
    (∑ i ∈ (Finset.range d.length).filter (fun i ↦ msdDigit d i ≠ 0),
      (msdDigit d i - 1) * finiteSubtreeLeafCount a i i) +
    ∑ p ∈ successiveNonzeroPairs d, finiteSubtreeLeafCount a p.2 p.1
/-- Definitional characterization of `zeckValueFormula`. -/
theorem zeckValueFormula_def (a : LinearRecSpec) (d : List ℕ) :
    zeckValueFormula a d = a.seq (d.length - 1 : ℕ) +
      (∑ i ∈ (Finset.range d.length).filter (fun i ↦ msdDigit d i ≠ 0),
        (msdDigit d i - 1) * finiteSubtreeLeafCount a i i) +
      ∑ p ∈ successiveNonzeroPairs d, finiteSubtreeLeafCount a p.2 p.1 := by rfl

private def tailFinset (a : LinearRecSpec) (j : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | t + 1 => (tailFinset a j t).image (0 :: ·) ∪
      (Finset.Ico 1 (a.bigLambda (j - t))).biUnion fun l ↦ (tailFinset a t t).image (l :: ·)
private abbrev branchFinset (a : LinearRecSpec) (B t : ℕ) : Finset (List ℕ) :=
  (Finset.Ico 1 B).biUnion fun m ↦ (tailFinset a t t).image (m :: ·)
private theorem disjoint_image_cons {l₁ l₂ : ℕ} (hne : l₁ ≠ l₂) (s₁ s₂ : Finset (List ℕ)) :
    Disjoint (s₁.image (l₁ :: ·)) (s₂.image (l₂ :: ·)) := by
  rw [Finset.disjoint_left]; intro _ h1 h2
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
  exact hne (List.cons.inj heq).1.symm
private theorem disjoint_biUnion_image_cons (k : ℕ) (s u : Finset (List ℕ)) (I : Finset ℕ)
    (h : ∀ m ∈ I, k ≠ m) : Disjoint (s.image (k :: ·)) (I.biUnion fun m ↦ u.image (m :: ·)) := by
  rw [Finset.disjoint_left]; intro _ hx hy; obtain ⟨m, hm, hym⟩ := Finset.mem_biUnion.mp hy
  exact Finset.disjoint_left.mp (disjoint_image_cons (h m hm) s u) hx hym

private theorem mem_tailFinset_iff (a : LinearRecSpec) :
    ∀ {t j : ℕ}, t ≤ j → ∀ {q : List ℕ},
      q ∈ tailFinset a j t ↔ q.length = t ∧ IsAZeckTail a (j - t) q
  | 0, _, _, q => by
    simp only [tailFinset, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, by simp [h]⟩, fun ⟨h, _⟩ ↦ h⟩
  | _ + 1, _, _, [] => by simp [tailFinset]
  | t + 1, j, htj, l :: q => by
    rw [tailFinset, Finset.mem_union, List.length_cons, Nat.add_right_cancel_iff,
      isAZeckTail_cons, show j - (t + 1) + 1 = j - t by omega]
    rcases eq_or_ne l 0 with rfl | hl0
    · have hnot : 0 :: q ∉ branchFinset a (a.bigLambda (j - t)) t := by
        simp only [branchFinset, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image,
          List.cons.injEq, not_exists, not_and]; intro m hm1 _ _ _ hm0; omega
      simp only [hnot, or_false, Finset.mem_image, List.cons.injEq, true_and, exists_eq_right,
        ↓reduceIte, a.bigLambda_pos (by omega : 1 ≤ j - t),
        mem_tailFinset_iff a (Nat.le_of_succ_le htj)]
    · have hnot_left : l :: q ∉ (tailFinset a j t).image (0 :: ·) := by
        simp [Finset.mem_image, Ne.symm hl0]
      simp only [hnot_left, false_or, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image,
        List.cons.injEq, hl0, ↓reduceIte]
      refine ⟨?_, fun ⟨hqlen, hllt, htail⟩ ↦ ⟨l, ⟨Nat.pos_of_ne_zero hl0, hllt⟩, q,
        (mem_tailFinset_iff a le_rfl).mpr ⟨hqlen, by rwa [Nat.sub_self]⟩, rfl, rfl⟩⟩
      rintro ⟨m, ⟨_, hmlt⟩, r, hr, rfl, rfl⟩
      have hr' := (mem_tailFinset_iff a le_rfl).mp hr; rw [Nat.sub_self] at hr'
      exact ⟨hr'.1, hmlt, hr'.2⟩

private theorem card_biUnion_cons (I : Finset ℕ) (s : Finset (List ℕ)) :
    (I.biUnion fun m ↦ s.image (m :: ·)).card = I.card * s.card := by
  rw [Finset.card_biUnion fun _ _ _ _ hne ↦ disjoint_image_cons hne _ _]
  simp [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2)]
private theorem card_tailFinset (a : LinearRecSpec) :
    ∀ t j : ℕ, (tailFinset a j t).card = finiteSubtreeLeafCount a j t
  | 0, _ => by simp [tailFinset]
  | t + 1, j => by
    have hdisj := disjoint_biUnion_image_cons 0 (tailFinset a j t) (tailFinset a t t)
      (Finset.Ico 1 (a.bigLambda (j - t))) fun l hl ↦ by have := (Finset.mem_Ico.mp hl).1; omega
    rw [tailFinset, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2), card_biUnion_cons,
      Nat.card_Ico, card_tailFinset a t j, card_tailFinset a t t, finiteSubtreeLeafCount_succ]
private theorem list_lex_cons_iff {x y : ℕ} {xs ys : List ℕ} :
    List.Lex (· < ·) (x :: xs) (y :: ys) ↔ x < y ∨ (x = y ∧ List.Lex (· < ·) xs ys) :=
  ⟨fun h ↦ by cases h with | rel hxy => exact Or.inl hxy | cons hr => exact Or.inr ⟨rfl, hr⟩,
    by rintro (hxy | ⟨rfl, hr⟩); exacts [List.Lex.rel hxy, List.Lex.cons hr]⟩
private def tailLexRank (a : LinearRecSpec) (j t : ℕ) (q : List ℕ) : ℕ :=
  ((tailFinset a j t).filter (fun r ↦ List.Lex (· < ·) r q)).card
private theorem tailLexRank_zero (a : LinearRecSpec) (j : ℕ) : tailLexRank a j 0 [] = 0 := by
  rw [tailLexRank, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro _ _ hr; cases hr

private theorem card_filter_branchFinset (a : LinearRecSpec) {B t l : ℕ}
    (hl1 : 1 ≤ l) (hllt : l < B) (q : List ℕ) :
    ((branchFinset a B t).filter (fun r ↦ List.Lex (· < ·) r (l :: q))).card =
      (l - 1) * finiteSubtreeLeafCount a t t + tailLexRank a t t q := by
  let S₂ := ((tailFinset a t t).filter (fun r' ↦ List.Lex (· < ·) r' q)).image (l :: ·)
  have heq : (branchFinset a B t).filter (fun r ↦ List.Lex (· < ·) r (l :: q)) =
      branchFinset a l t ∪ S₂ := by
    ext r; simp only [branchFinset, S₂, Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_Ico, Finset.mem_image]
    refine ⟨?_, fun h ↦ h.elim (fun ⟨m, ⟨hm1, hml⟩, r', hr', he⟩ ↦
        he ▸ ⟨⟨m, ⟨hm1, lt_trans hml hllt⟩, r', hr', rfl⟩, List.Lex.rel hml⟩)
      fun ⟨r', ⟨hr', hl⟩, he⟩ ↦ he ▸ ⟨⟨l, ⟨hl1, hllt⟩, r', hr', rfl⟩, List.Lex.cons hl⟩⟩
    rintro ⟨⟨m, ⟨hm1, _⟩, r', hr', rfl⟩, hlex⟩
    exact (list_lex_cons_iff.mp hlex).elim (fun hml ↦ Or.inl ⟨m, ⟨hm1, hml⟩, r', hr', rfl⟩)
      fun ⟨he', hl⟩ ↦ Or.inr ⟨r', ⟨hr', hl⟩, he' ▸ rfl⟩
  have hdisj := (disjoint_biUnion_image_cons l
    ((tailFinset a t t).filter (fun r' ↦ List.Lex (· < ·) r' q)) (tailFinset a t t)
    (Finset.Ico 1 l) fun m hm ↦ by have := (Finset.mem_Ico.mp hm).2; omega).symm
  rw [heq, Finset.card_union_of_disjoint hdisj, card_biUnion_cons, Nat.card_Ico, card_tailFinset,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2), tailLexRank]
private theorem tailLexRank_succ_zero (a : LinearRecSpec) (j t : ℕ) (q : List ℕ) :
    tailLexRank a j (t + 1) (0 :: q) = tailLexRank a j t q := by
  have heq : (tailFinset a j (t + 1)).filter (fun r ↦ List.Lex (· < ·) r (0 :: q)) =
      ((tailFinset a j t).filter (fun r' ↦ List.Lex (· < ·) r' q)).image (0 :: ·) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_image]
    refine ⟨?_, fun ⟨r', ⟨hr', hlex'⟩, he⟩ ↦
      he ▸ ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hr')), List.Lex.cons hlex'⟩⟩
    rintro ⟨hr, hlex⟩; rcases Finset.mem_union.mp hr with hr0 | hrl
    · obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr0
      exact (list_lex_cons_iff.mp hlex).elim (fun h ↦ by omega) fun ⟨_, hl⟩ ↦ ⟨r', ⟨hr', hl⟩, rfl⟩
    · obtain ⟨l, hl, hrl'⟩ := Finset.mem_biUnion.mp hrl
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hrl'; have := (Finset.mem_Ico.mp hl).1
      rcases list_lex_cons_iff.mp hlex with _ | ⟨_, _⟩ <;> omega
  rw [tailLexRank, tailLexRank, heq,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2)]
private theorem tailLexRank_succ_pos (a : LinearRecSpec) {j t l : ℕ}
    (hl1 : 1 ≤ l) (hllt : l < a.bigLambda (j - t)) (q : List ℕ) :
    tailLexRank a j (t + 1) (l :: q) = finiteSubtreeLeafCount a j t +
      (l - 1) * finiteSubtreeLeafCount a t t + tailLexRank a t t q := by
  have heq : (tailFinset a j (t + 1)).filter (fun r ↦ List.Lex (· < ·) r (l :: q)) =
      (tailFinset a j t).image (0 :: ·) ∪
        (branchFinset a (a.bigLambda (j - t)) t).filter (fun r ↦ List.Lex (· < ·) r (l :: q)) := by
    rw [tailFinset, Finset.filter_union]; congr 1; rw [Finset.filter_eq_self]
    intro r hr; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hr; exact List.Lex.rel (by omega)
  have hdisj := Finset.disjoint_of_subset_right
    (Finset.filter_subset (fun r ↦ List.Lex (· < ·) r (l :: q)) _)
    (disjoint_biUnion_image_cons 0 (tailFinset a j t) (tailFinset a t t)
      (Finset.Ico 1 (a.bigLambda (j - t))) fun m hm ↦ by have := (Finset.mem_Ico.mp hm).1; omega)
  rw [tailLexRank, heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
    card_tailFinset, card_filter_branchFinset a hl1 hllt q, Nat.add_assoc]
private theorem drop_sub_succ_eq_msdDigit_cons {d : List ℕ} {t : ℕ} (ht : t < d.length) :
    d.drop (d.length - (t + 1)) = msdDigit d t :: d.drop (d.length - t) := by
  have hlt : d.length - (t + 1) < d.length := by omega
  rw [List.drop_eq_getElem_cons hlt, msdDigit_of_lt ht]
  have aux : ∀ k (hk : k < d.length), k = d.length - 1 - t →
      d[k]'hk = d[d.length - 1 - t] := by rintro _ _ rfl; rfl
  rw [aux _ hlt (by omega), show d.length - (t + 1) + 1 = d.length - t by omega]
private theorem filter_range_succ_of_ne_zero {d : List ℕ} {t : ℕ} (hnz : msdDigit d t ≠ 0) :
    (Finset.range (t + 1)).filter (fun i ↦ msdDigit d i ≠ 0) =
      insert t ((Finset.range t).filter (fun i ↦ msdDigit d i ≠ 0)) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
  exact ⟨fun ⟨hi, h⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (fun hlt ↦ Or.inr ⟨hlt, h⟩) Or.inl,
    fun h ↦ h.elim (fun hit ↦ ⟨hit ▸ Nat.lt_succ_self t, hit ▸ hnz⟩)
      fun ⟨hlt, h'⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, h'⟩⟩
private theorem filter_pairs_lt_succ_of_ne_zero {d : List ℕ} {t j : ℕ}
    (htj : t < j) (ht_nz : msdDigit d t ≠ 0) (hj_nz : msdDigit d j ≠ 0)
    (hzero : ∀ q, t < q → q < j → msdDigit d q = 0) :
    (successiveNonzeroPairs d).filter (fun p ↦ p.1 < t + 1) =
      insert (t, j) ((successiveNonzeroPairs d).filter (fun p ↦ p.1 < t)) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, mem_successiveNonzeroPairs, Finset.mem_insert, Prod.mk.injEq]
  refine ⟨fun ⟨hp, hx⟩ ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨hp, hlt⟩); exacts
    [⟨⟨htj, ht_nz, hj_nz, hzero⟩, Nat.lt_succ_self _⟩, ⟨hp, Nat.lt_succ_of_lt hlt⟩]⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
  · exact Or.inr ⟨hp, hlt⟩
  · refine Or.inl ⟨rfl, ?_⟩; rcases lt_trichotomy y j with hyj | rfl | hjy
    · exact absurd (hzero y hp.1 hyj) hp.2.2.1
    · rfl
    · exact absurd (hp.2.2.2 j htj hjy) hj_nz
private theorem tailLexRank_eq_partial_sums (a : LinearRecSpec) (d : List ℕ) :
    ∀ (t : ℕ) {j : ℕ}, t ≤ j → j < d.length → d.drop (d.length - t) ∈ tailFinset a j t →
      msdDigit d j ≠ 0 → (∀ q, t ≤ q → q < j → msdDigit d q = 0) →
      tailLexRank a j t (d.drop (d.length - t)) =
        (∑ i ∈ (Finset.range t).filter (fun i ↦ msdDigit d i ≠ 0),
          (msdDigit d i - 1) * finiteSubtreeLeafCount a i i) +
        ∑ p ∈ (successiveNonzeroPairs d).filter (fun p ↦ p.1 < t), finiteSubtreeLeafCount a p.2 p.1
  | 0, _, _, _, _, _, _ => by simp [tailLexRank_zero]
  | t + 1, j, htj, hjd, hmem, hj_nz, hzero => by
    have htd : t < d.length := by omega
    rw [drop_sub_succ_eq_msdDigit_cons htd] at hmem ⊢
    set l := msdDigit d t; set q' := d.drop (d.length - t)
    have hmem' := (mem_tailFinset_iff a htj).mp hmem
    rw [List.length_cons, Nat.add_right_cancel_iff, isAZeckTail_cons,
      show j - (t + 1) + 1 = j - t by omega] at hmem'
    rcases eq_or_ne l 0 with hl0 | hl_nz
    · simp only [hl0, ↓reduceIte] at hmem'
      have hq'_mem := (mem_tailFinset_iff a (Nat.le_of_succ_le htj)).mpr ⟨hmem'.1, hmem'.2.2⟩
      have hzero' : ∀ q, t ≤ q → q < j → msdDigit d q = 0 := fun q hqt hqj ↦
        (eq_or_lt_of_le hqt).elim (fun h ↦ h ▸ hl0) fun hgt ↦ hzero q hgt hqj
      have hfilt0 : (Finset.range (t + 1)).filter (fun i ↦ msdDigit d i ≠ 0) =
          (Finset.range t).filter (fun i ↦ msdDigit d i ≠ 0) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨hi, h⟩ ↦ ⟨(Nat.lt_succ_iff_lt_or_eq.mp hi).elim id
          fun he ↦ absurd (he ▸ hl0) h, h⟩, fun ⟨hi, h⟩ ↦ ⟨Nat.lt_succ_of_lt hi, h⟩⟩
      have hpairs0 : (successiveNonzeroPairs d).filter (fun p ↦ p.1 < t + 1) =
          (successiveNonzeroPairs d).filter (fun p ↦ p.1 < t) := by
        ext p; simp only [Finset.mem_filter, mem_successiveNonzeroPairs]
        exact and_congr_right fun hp ↦ ⟨fun hlt ↦ (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim id
          fun he ↦ absurd (he ▸ hl0) hp.2.1, Nat.lt_succ_of_lt⟩
      rw [show l = 0 from hl0, tailLexRank_succ_zero,
        tailLexRank_eq_partial_sums a d t (Nat.le_of_succ_le htj) hjd hq'_mem hj_nz hzero',
        hfilt0, hpairs0]
    · simp only [hl_nz, ↓reduceIte] at hmem'
      have hq'_mem : q' ∈ tailFinset a t t :=
        (mem_tailFinset_iff a le_rfl).mpr ⟨hmem'.1, by simpa using hmem'.2.2⟩
      rw [tailLexRank_succ_pos a (Nat.pos_of_ne_zero hl_nz) hmem'.2.1,
        tailLexRank_eq_partial_sums a d t le_rfl htd hq'_mem hl_nz (fun _ _ _ ↦ by omega),
        filter_range_succ_of_ne_zero hl_nz, Finset.sum_insert (by simp),
        filter_pairs_lt_succ_of_ne_zero (Nat.lt_of_succ_le htj) hl_nz hj_nz hzero,
        Finset.sum_insert (by simp)]
      dsimp only [l]; omega
/-- Every `a`-valid word `w` satisfies `aZeckRank a w + 1 = zeckValueFormula a w.digits`. -/
theorem aZeckRank_add_one_eq_zeckValueFormula (a : LinearRecSpec) (w : AZeckWord a) :
    aZeckRank a w + 1 = zeckValueFormula a w.digits := by
  obtain ⟨c₀, tail, hdig⟩ := List.exists_cons_of_ne_nil w.isAZeck.ne_nil
  set M := tail.length; have hlen : w.digits.length = M + 1 := by simp [hdig, M]
  obtain ⟨hc₀_pos, hc₀_lt, htail⟩ := (isAZeckWord_cons_iff a c₀ tail).mp (hdig ▸ w.isAZeck)
  let sameLen := (wordFinsetLe a (M + 1)).filter
    (fun u ↦ u.digits.length = M + 1 ∧ List.Lex (· < ·) u.digits w.digits)
  have hpart : (wordFinsetLe a w.digits.length).filter (· < w) = wordFinsetLe a M ∪ sameLen := by
    ext u; simp only [sameLen, Finset.mem_filter, mem_wordFinsetLe, Finset.mem_union,
      AZeckWord.lt_iff, hlen]; constructor
    · exact fun ⟨_, h⟩ ↦ h.elim (fun _ ↦ Or.inl (by omega)) fun ⟨he, hl⟩ ↦ Or.inr ⟨by omega, he, hl⟩
    · exact fun h ↦ h.elim (fun _ ↦ ⟨by omega, Or.inl (by omega)⟩)
        fun ⟨_, he, hl⟩ ↦ ⟨by omega, Or.inr ⟨he, hl⟩⟩
  have hdisj_len : Disjoint (wordFinsetLe a M) sameLen := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    have := mem_wordFinsetLe.mp hu1; have := (Finset.mem_filter.mp hu2).2.1; omega
  have himg : sameLen.image AZeckWord.digits =
      (branchFinset a a.totalLambda M).filter (fun d ↦ List.Lex (· < ·) d (c₀ :: tail)) := by
    ext d; simp only [sameLen, branchFinset, Finset.mem_image, Finset.mem_filter,
      mem_wordFinsetLe, Finset.mem_biUnion, Finset.mem_Ico, hdig]
    refine ⟨?_, fun ⟨⟨b, ⟨hb1, hbtot⟩, r, hr_mem, he⟩, hlex⟩ ↦ ?_⟩
    · rintro ⟨u, ⟨_, hulen, hlex⟩, rfl⟩
      obtain ⟨b, r, hbr⟩ := List.exists_cons_of_ne_nil u.isAZeck.ne_nil
      obtain ⟨hb1, hbtot, hr_tail⟩ := (isAZeckWord_cons_iff a b r).mp (hbr ▸ u.isAZeck)
      exact ⟨⟨b, ⟨hb1, hbtot⟩, r, (mem_tailFinset_iff a le_rfl).mpr
        ⟨by rw [hbr, List.length_cons] at hulen; omega, by rwa [Nat.sub_self]⟩, hbr.symm⟩, hlex⟩
    · subst he; have hr' := (mem_tailFinset_iff a le_rfl).mp hr_mem; rw [Nat.sub_self] at hr'
      exact ⟨⟨b :: r, (isAZeckWord_cons_iff a b r).mpr ⟨hb1, hbtot, hr'.2⟩⟩,
        ⟨by simp [hr'.1], by simp [hr'.1], hlex⟩, rfl⟩
  have hc₀_msd : msdDigit w.digits M = c₀ := by rw [hdig, msdDigit_cons_length]
  have hdrop : w.digits.drop (w.digits.length - M) = tail := by
    rw [hlen, Nat.add_sub_cancel_left, hdig, List.drop_succ_cons, List.drop_zero]
  have htail_eq := tailLexRank_eq_partial_sums a w.digits M le_rfl (by rw [hlen]; omega)
    (by rw [hdrop, mem_tailFinset_iff a le_rfl, Nat.sub_self]; exact ⟨rfl, htail⟩)
    (by rw [hc₀_msd]; omega) (fun _ _ _ ↦ by omega)
  rw [hdrop] at htail_eq
  have hpairs_all : (successiveNonzeroPairs w.digits).filter (fun p ↦ p.1 < M) =
      successiveNonzeroPairs w.digits := by
    ext p; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hp
    obtain ⟨_, _, hp2_nz, _⟩ := mem_successiveNonzeroPairs.mp hp
    have : p.2 < M + 1 := by
      by_contra hge; exact hp2_nz (msdDigit_of_length_le (by rw [hlen]; omega))
    omega
  rw [aZeckRank_def, hpart, Finset.card_union_of_disjoint hdisj_len, card_wordFinsetLe,
    ← Finset.card_image_of_injective sameLen (fun _ _ h ↦ AZeckWord.ext h), himg,
    card_filter_branchFinset a hc₀_pos hc₀_lt tail, htail_eq, hpairs_all, zeckValueFormula_def,
    hlen, Nat.add_sub_cancel, filter_range_succ_of_ne_zero (by rw [hc₀_msd]; omega),
    Finset.sum_insert (by simp), hc₀_msd]
  have := a.one_le_seq M; omega
/-- Expanded leaf-count evaluation formula for `aZeckRep a N` (`1 ≤ N`) over `Finset.Icc 0 M`. -/
theorem aZeckRep_eq_zeckValueFormula (a : LinearRecSpec) {N : ℕ} (hN : 1 ≤ N) :
    let d := (aZeckRep a N).digits; let M := d.length - 1
    N = a.seq M + (∑ i ∈ (Finset.Icc 0 M).filter (fun i ↦ msdDigit d i ≠ 0),
        (msdDigit d i - 1) * finiteSubtreeLeafCount a i i) +
      ∑ p ∈ successiveNonzeroPairs d, finiteSubtreeLeafCount a p.2 p.1 := by
  intro d M; have hpos : 0 < d.length := (aZeckRep a N).isAZeck.length_pos
  have hrange : Finset.Icc 0 M = Finset.range d.length := by
    ext i; simp only [Finset.mem_Icc, Nat.zero_le, true_and, Finset.mem_range, M]; omega
  have h := aZeckRank_add_one_eq_zeckValueFormula a (aZeckRep a N)
  rw [aZeckRank_aZeckRep, Nat.sub_add_cancel hN] at h; rwa [hrange, ← zeckValueFormula_def]
end ZeckValueFormula

section AppendZeros

/-- Appends `n` trailing zero digits to an `a`-valid word `w`. -/
def appendZerosWord (a : LinearRecSpec) (w : AZeckWord a) (n : ℕ) : AZeckWord a :=
  ⟨w.digits ++ List.replicate n 0, w.isAZeck.append_replicate_zero n⟩
/-- Definitional characterization of `appendZerosWord`. -/
theorem appendZerosWord_def (a : LinearRecSpec) (w : AZeckWord a) (n : ℕ) :
    appendZerosWord a w n =
      ⟨w.digits ++ List.replicate n 0, w.isAZeck.append_replicate_zero n⟩ := by rfl
/-- Digits of `appendZerosWord a w n` equal `w.digits ++ List.replicate n 0`. -/
@[simp] theorem digits_appendZerosWord (a : LinearRecSpec) (w : AZeckWord a) (n : ℕ) :
    (appendZerosWord a w n).digits = w.digits ++ List.replicate n 0 := by rfl
/-- Digit shift law for `appendZerosWord`: `0` for `i < n`, `msdDigit w.digits (i - n)` else. -/
theorem msdDigit_digits_appendZerosWord (a : LinearRecSpec) (w : AZeckWord a) (n i : ℕ) :
    msdDigit (appendZerosWord a w n).digits i = if i < n then 0 else msdDigit w.digits (i - n) := by
  rw [digits_appendZerosWord, msdDigit_append_replicate_zero]
/-- Positive integer `b_n` whose `a`-Zeckendorf representation is `appendZerosWord a w n`. -/
def appendZerosVal (a : LinearRecSpec) (w : AZeckWord a) (n : ℕ) : ℕ :=
  aZeckRank a (appendZerosWord a w n) + 1
/-- Definitional characterization of `appendZerosVal`. -/
theorem appendZerosVal_def (a : LinearRecSpec) (w : AZeckWord a) (n : ℕ) :
    appendZerosVal a w n = aZeckRank a (appendZerosWord a w n) + 1 := by rfl
/-- `appendZerosVal a w n` is always at least `1`. -/
theorem one_le_appendZerosVal (a : LinearRecSpec) (w : AZeckWord a) (n : ℕ) :
    1 ≤ appendZerosVal a w n := by rw [appendZerosVal_def]; exact Nat.le_add_left 1 _
/-- The `a`-Zeckendorf representation of `appendZerosVal a w n` is `appendZerosWord a w n`. -/
@[simp] theorem aZeckRep_appendZerosVal (a : LinearRecSpec) (w : AZeckWord a) (n : ℕ) :
    aZeckRep a (appendZerosVal a w n) = appendZerosWord a w n :=
  aZeckRep_eq_iff.mpr (by rw [appendZerosVal_def]; omega)
/-- Explicit decomposition of `appendZerosVal a w n` matching the shifted coefficients of `b_0`. -/
theorem appendZerosVal_eq (a : LinearRecSpec) (w : AZeckWord a) (n : ℕ) :
    appendZerosVal a w n = a.seq (w.digits.length - 1 + n : ℕ) +
      (∑ i ∈ (Finset.range w.digits.length).filter (fun i ↦ msdDigit w.digits i ≠ 0),
        (msdDigit w.digits i - 1) * finiteSubtreeLeafCount a (i + n) (i + n)) +
      ∑ p ∈ successiveNonzeroPairs w.digits, finiteSubtreeLeafCount a (p.2 + n) (p.1 + n) := by
  rw [appendZerosVal_def, aZeckRank_add_one_eq_zeckValueFormula, zeckValueFormula_def,
    digits_appendZerosWord]
  set d := w.digits; have hd_pos : 0 < d.length := w.isAZeck.length_pos
  have hadd : ∀ i, msdDigit (d ++ List.replicate n 0) (i + n) = msdDigit d i := fun i ↦ by
    rw [msdDigit_append_replicate_zero]; simp
  have hge_of_nz : ∀ k, msdDigit (d ++ List.replicate n 0) k ≠ 0 → n ≤ k := fun k hk ↦ by
    by_contra hlt; exact hk (by simp [msdDigit_append_replicate_zero, not_le.mp hlt])
  have hlen : (d ++ List.replicate n 0).length - 1 = d.length - 1 + n := by simp; omega
  have hsum1 :
      (∑ j ∈ (Finset.range (d ++ List.replicate n 0).length).filter
          (fun j ↦ msdDigit (d ++ List.replicate n 0) j ≠ 0),
          (msdDigit (d ++ List.replicate n 0) j - 1) * finiteSubtreeLeafCount a j j) =
        ∑ i ∈ (Finset.range d.length).filter (fun i ↦ msdDigit d i ≠ 0),
          (msdDigit d i - 1) * finiteSubtreeLeafCount a (i + n) (i + n) := by
    refine (Finset.sum_bij' (fun i _ ↦ i + n) (fun j _ ↦ j - n) ?_ ?_ (fun _ _ ↦ by omega)
      (fun _ hj ↦ Nat.sub_add_cancel (hge_of_nz _ (Finset.mem_filter.mp hj).2))
      (fun _ _ ↦ by rw [hadd])).symm
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      exact ⟨by simp; omega, by rw [hadd]; exact hi.2⟩
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      have hge := hge_of_nz j hj.2; refine ⟨by simp at hj; omega, ?_⟩
      simpa [msdDigit_append_replicate_zero, not_lt.mpr hge] using hj.2
  have hsum2 :
      (∑ q ∈ successiveNonzeroPairs (d ++ List.replicate n 0),
          finiteSubtreeLeafCount a q.2 q.1) =
        ∑ p ∈ successiveNonzeroPairs d, finiteSubtreeLeafCount a (p.2 + n) (p.1 + n) := by
    refine (Finset.sum_bij' (fun p _ ↦ (p.1 + n, p.2 + n)) (fun q _ ↦ (q.1 - n, q.2 - n))
      ?_ ?_ (fun p _ ↦ by ext <;> dsimp only <;> omega) ?_ (fun _ _ ↦ rfl)).symm
    · intro p hp; rw [mem_successiveNonzeroPairs] at hp ⊢
      refine ⟨by omega, by rw [hadd]; exact hp.2.1, by rw [hadd]; exact hp.2.2.1, fun q h1 h2 ↦ ?_⟩
      simp only [msdDigit_append_replicate_zero, not_lt.mpr (by omega : n ≤ q), ↓reduceIte]
      exact hp.2.2.2 (q - n) (by omega) (by omega)
    · rintro ⟨x, y⟩ hxy; rw [mem_successiveNonzeroPairs] at hxy ⊢
      have hx := hge_of_nz x hxy.2.1; have hy : n ≤ y := le_trans hx hxy.1.le
      exact ⟨by omega, by simpa [msdDigit_append_replicate_zero, not_lt.mpr hx] using hxy.2.1,
        by simpa [msdDigit_append_replicate_zero, not_lt.mpr hy] using hxy.2.2.1,
        fun q hq1 hq2 ↦ by simpa only [hadd] using hxy.2.2.2 (q + n) (by omega) (by omega)⟩
    · rintro ⟨x, y⟩ hxy; rw [mem_successiveNonzeroPairs] at hxy
      have := hge_of_nz x hxy.2.1; ext <;> dsimp only <;> omega
  rw [hlen, hsum1, hsum2]
private theorem isSolution_shift {E : LinearRecurrence ℚ} {u : ℕ → ℚ}
    (hu : E.IsSolution u) (M : ℕ) : E.IsSolution (fun n ↦ u (M + n)) :=
  fun n ↦ by simpa only [Nat.add_assoc] using hu (M + n)
/-- Appending `n` trailing zeroes to `w` yields a solution to `a.toLinearRecurrence`. -/
theorem isSolution_appendZerosVal (a : LinearRecSpec) (w : AZeckWord a) :
    a.toLinearRecurrence.IsSolution (fun n : ℕ ↦ (appendZerosVal a w n : ℚ)) := by
  let S := a.toLinearRecurrence.solSpace
  have hfn : (fun n : ℕ ↦ (appendZerosVal a w n : ℚ)) =
      (fun n ↦ a.seqRat (w.digits.length - 1 + n)) +
        (∑ i ∈ (Finset.range w.digits.length).filter (fun i ↦ msdDigit w.digits i ≠ 0),
          ((msdDigit w.digits i - 1 : ℕ) : ℚ) •
            fun n ↦ (finiteSubtreeLeafCount a (i + n) (i + n) : ℚ)) +
        ∑ p ∈ successiveNonzeroPairs w.digits,
          fun n ↦ (finiteSubtreeLeafCount a (p.2 + n) (p.1 + n) : ℚ) := by
    ext n; simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      appendZerosVal_eq, a.seqRat_def]; push_cast; rfl
  rw [hfn]
  exact S.add_mem (S.add_mem (isSolution_shift a.isSolution_seqRat _)
    (S.sum_mem fun _ _ ↦ S.smul_mem _ (isSolution_finiteSubtreeLeafCount_shift a le_rfl)))
    (S.sum_mem fun _ hp ↦
      isSolution_finiteSubtreeLeafCount_shift a (mem_successiveNonzeroPairs.mp hp).1.le)
/-- Natural-number linear recurrence for `appendZerosVal a w n` when `a.order ≤ n`. -/
theorem appendZerosVal_rec (a : LinearRecSpec) (w : AZeckWord a) {n : ℕ} (hn : a.order ≤ n) :
    appendZerosVal a w n = ∑ i ∈ Finset.Icc 1 a.order, a.coeff i * appendZerosVal a w (n - i) :=
  nat_rec_of_isSolution (isSolution_appendZerosVal a w) hn
end AppendZeros
end Papers.arxiv_2203_09340
end
