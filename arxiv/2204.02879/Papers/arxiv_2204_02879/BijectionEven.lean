module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhicong Lin, Huan Xiong, Sherry H.F. Yan,
   "Combinatorics of integer partitions with prescribed perimeter", arXiv:2204.02879,
   https://arxiv.org/abs/2204.02879, DOI: https://doi.org/10.1016/j.jcta.2023.105747. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02879.Word01Stats

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Bijective Equidistribution of `rep` and `even` and Remark 3 (`rep*` and `even*`)

This module formalizes the recursive bijection $\phi_d : \mathcal{H}_n \to \mathcal{H}_n$
(for $d \ge 1$) via 01-sequences (`tildePhiWord`, `tildePhiInvWord`, `tildePhi`, `phi`), gives the
bijective proof of Theorem `thm:bij` / `th:multi_even` at $d = 1$ (`phiEven`,
`rep_eq_evenCount_phiEven`, `sum_pow_rep_eq_sum_pow_evenCount_bijective`), and establishes
Section 4 Remark 3 (`repVal_eq_evenVal_phiEven`, `sum_pow_repVal_eq_sum_pow_evenVal_H`, and
Wilf's identity `sum_pow_repVal_eq_sum_pow_evenVal_partition` via `Nat.Partition.genFun`) under
standard Lean axioms.

## Main declarations

- `splitAtZeroCount`, `tildePhiWord`, `tildePhiInvWord`: general $d$-parameterized word maps and
  their mutual invertibility (`tildePhiInvWord_tildePhiWord`, `tildePhiWord_tildePhiInvWord`).
- `tildePhi`, `phi`, `phiEven`: equivalences on `LambdaSeq n` and
  `{ lam : SizedPartition // lam ∈ H n }`.
- `rep_eq_evenCount_phiEven`, `sum_pow_rep_eq_sum_pow_evenCount_bijective`: Theorem `thm:bij` and
  bijective proof of Theorem `th:multi_even`.
- `repVal_eq_evenVal_phiEven`, `sum_pow_repVal_eq_sum_pow_evenVal_H`,
  `sum_pow_repVal_eq_sum_pow_evenVal_partition`: Section 4 Remark 3 (`eq:lxy2` and Wilf's
  `eq:wilf`).

- `tildePhiWord_one_examples`, `fig_01rep_example`, `tildePhiInv_misprint_disproof`,
  `sum_pow_rep_H_five`, `sum_pow_evenCount_H_five`, `sum_pow_repVal_H_five`: concrete orbit,
  Figure `01rep` / `par:peri` / `par:peri2`, and `main.tex:525` counterexample checks.

## Source correspondence

Corresponds to Figure `par:peri` (`main.tex:188-261`), Section 2.3 (`main.tex:450-529`, Figure
`01rep`), Section 3.3 (`main.tex:753-812`, defining $\tilde\phi_d$ and $\phi_d$), and Section 4
Remark 3 (`main.tex:836-919`) of `arXiv:2204.02879`.

## Formalization Notes

- Proof of Theorem `thm:bij` (`main.tex:525`): for $w = 01 w_2 \cdots w_n$, the printed text
  applies $\tilde\phi$ instead of $\tilde\phi^{-1}$ to $0 w_2 \cdots w_n$. On `w = 01101`, the
  printed formula produces `00001` ($\tilde\phi(00001) = 01111 \ne 01101$), whereas
  `tildePhiInvWord 1` gives `00011` (`tildePhiInv_misprint_disproof`).
-/

public section

open scoped Finset PowerSeries.WithPiTopology

namespace Papers.arxiv_2204_02879

private theorem listLengthRec (P : List Bool → Prop) (w : List Bool)
    (step : ∀ w, (∀ w', w'.length < w.length → P w') → P w) : P w := by
  suffices h : ∀ n w, w.length ≤ n → P w from h w.length w le_rfl
  intro n
  induction n with
  | zero => intro w hw; exact step w fun w' hw' ↦ by omega
  | succ n ih => intro w hw; exact step w fun w' hw' ↦ ih w' (by omega)

/-! ### Splitting 01-sequences at the `k`-th `false` -/

/-- Splits a 01-sequence `w` right before its `k`-th `false` (`0`) entry. If `k = 0`, returns
`([], w)`; if `w` contains fewer than `k` `false` entries, returns `(w, [])`. -/
def splitAtZeroCount : ℕ → List Bool → List Bool × List Bool
  | 0, w => ([], w)
  | _ + 1, [] => ([], [])
  | k + 1, true :: w =>
    let p := splitAtZeroCount (k + 1) w
    (true :: p.1, p.2)
  | 1, false :: w => ([], false :: w)
  | k + 2, false :: w =>
    let p := splitAtZeroCount (k + 1) w
    (false :: p.1, p.2)

@[simp]
theorem splitAtZeroCount_zero (w : List Bool) : splitAtZeroCount 0 w = ([], w) := by
  cases w <;> rfl

@[simp]
theorem splitAtZeroCount_succ_nil (k : ℕ) : splitAtZeroCount (k + 1) [] = ([], []) := by rfl

theorem splitAtZeroCount_one_nil : splitAtZeroCount 1 [] = ([], []) := by rfl

@[simp]
theorem splitAtZeroCount_succ_true (k : ℕ) (w : List Bool) :
    splitAtZeroCount (k + 1) (true :: w) =
      (true :: (splitAtZeroCount (k + 1) w).1, (splitAtZeroCount (k + 1) w).2) := by rfl

theorem splitAtZeroCount_one_true (w : List Bool) :
    splitAtZeroCount 1 (true :: w) =
      (true :: (splitAtZeroCount 1 w).1, (splitAtZeroCount 1 w).2) := by rfl

@[simp]
theorem splitAtZeroCount_one_false (w : List Bool) :
    splitAtZeroCount 1 (false :: w) = ([], false :: w) := by rfl

@[simp]
theorem splitAtZeroCount_add_two_false (k : ℕ) (w : List Bool) :
    splitAtZeroCount (k + 2) (false :: w) =
      (false :: (splitAtZeroCount (k + 1) w).1, (splitAtZeroCount (k + 1) w).2) := by rfl

@[simp]
theorem splitAtZeroCount_append (k : ℕ) (w : List Bool) :
    (splitAtZeroCount k w).1 ++ (splitAtZeroCount k w).2 = w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    induction w with
    | nil => simp
    | cons b t ihw =>
      cases b with
      | true => simpa using ihw
      | false =>
        cases k with
        | zero => simp
        | succ k' => simpa using ih t

theorem splitAtZeroCount_snd_length_le (k : ℕ) (w : List Bool) :
    (splitAtZeroCount k w).2.length ≤ w.length := by
  have hlen : (splitAtZeroCount k w).1.length + (splitAtZeroCount k w).2.length = w.length := by
    rw [← List.length_append, splitAtZeroCount_append]
  omega

theorem splitAtZeroCount_fst_count_false_lt {k : ℕ} (hk : 1 ≤ k) (w : List Bool) :
    (splitAtZeroCount k w).1.count false < k := by
  induction k, hk using Nat.le_induction generalizing w with
  | base =>
    induction w with
    | nil => simp
    | cons b t ih =>
      cases b with
      | true => simpa using ih
      | false => simp
  | succ k hk ih =>
    induction w with
    | nil => simp
    | cons b t ihw =>
      cases b with
      | true => simpa using ihw
      | false =>
        rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
        have hlt := ih t
        simp only [splitAtZeroCount_add_two_false, List.count_cons_self]
        omega

theorem splitAtZeroCount_fst_count_false_le (k : ℕ) (w : List Bool) :
    (splitAtZeroCount k w).1.count false ≤ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact le_of_lt (splitAtZeroCount_fst_count_false_lt hk w)

theorem splitAtZeroCount_snd_head? {k : ℕ} (hk : 1 ≤ k) {w : List Bool}
    (hne : (splitAtZeroCount k w).2 ≠ []) :
    (splitAtZeroCount k w).2.head? = some false := by
  induction k, hk using Nat.le_induction generalizing w with
  | base =>
    induction w with
    | nil => simp at hne
    | cons b t ih =>
      cases b with
      | true => exact ih (by simpa using hne)
      | false => simp
  | succ k hk ih =>
    induction w with
    | nil => simp at hne
    | cons b t ihw =>
      cases b with
      | true => exact ihw (by simpa using hne)
      | false =>
        rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
        exact ih (by simpa using hne)

theorem splitAtZeroCount_fst_count_false_eq {k : ℕ} (hk : 1 ≤ k) {w : List Bool}
    (hne : (splitAtZeroCount k w).2 ≠ []) :
    (splitAtZeroCount k w).1.count false = k - 1 := by
  induction k, hk using Nat.le_induction generalizing w with
  | base =>
    have hlt := splitAtZeroCount_fst_count_false_lt (k := 1) le_rfl w
    omega
  | succ k hk ih =>
    induction w with
    | nil => simp at hne
    | cons b t ihw =>
      cases b with
      | true => simpa using ihw (by simpa using hne)
      | false =>
        rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
        have hih := ih (by simpa using hne)
        simp only [splitAtZeroCount_add_two_false, List.count_cons_self]
        omega

theorem splitAtZeroCount_snd_eq_nil_iff {k : ℕ} (hk : 1 ≤ k) {w : List Bool} :
    (splitAtZeroCount k w).2 = [] ↔ w.count false < k := by
  constructor
  · intro hnil
    have happ := splitAtZeroCount_append k w
    rw [hnil, List.append_nil] at happ
    rw [← happ]
    exact splitAtZeroCount_fst_count_false_lt hk w
  · intro hlt
    by_contra hne
    have hcnt := splitAtZeroCount_fst_count_false_eq hk hne
    rcases List.head?_eq_some_iff.mp (splitAtZeroCount_snd_head? hk hne) with ⟨r, hr⟩
    have hsum : w.count false =
        (splitAtZeroCount k w).1.count false + (splitAtZeroCount k w).2.count false := by
      rw [← List.count_append, splitAtZeroCount_append]
    rw [hr, List.count_cons_self, hcnt] at hsum
    omega

theorem splitAtZeroCount_eq_self_nil_of_count_false_lt {k : ℕ} (hk : 1 ≤ k) {w : List Bool}
    (hw : w.count false < k) : splitAtZeroCount k w = (w, []) := by
  have hnil := (splitAtZeroCount_snd_eq_nil_iff hk).mpr hw
  have happ := splitAtZeroCount_append k w
  rw [hnil, List.append_nil] at happ
  exact Prod.ext happ hnil

theorem splitAtZeroCount_append_of_count_false {k : ℕ} (hk : 1 ≤ k) {u v : List Bool}
    (hu : u.count false = k - 1) (hv : v.head? = some false) :
    splitAtZeroCount k (u ++ v) = (u, v) := by
  induction u generalizing k with
  | nil =>
    have hk1 : k = 1 := by simp only [List.count_nil] at hu; omega
    subst hk1
    rcases List.head?_eq_some_iff.mp hv with ⟨r, rfl⟩
    simp
  | cons b u' ih =>
    cases b with
    | true =>
      rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
      simp [ih hk (by simpa using hu)]
    | false =>
      simp only [List.count_cons_self] at hu
      have hk2 : 2 ≤ k := by omega
      rcases Nat.exists_eq_add_of_le' hk2 with ⟨m, rfl⟩
      simp [ih (k := m + 1) (by omega) (by omega)]

theorem splitAtZeroCount_one_fst_eq_replicate (w : List Bool) :
    (splitAtZeroCount 1 w).1 = List.replicate (splitAtZeroCount 1 w).1.length true := by
  have hlt := splitAtZeroCount_fst_count_false_lt (k := 1) le_rfl w
  have h0 : (splitAtZeroCount 1 w).1.count false = 0 := by omega
  refine List.eq_replicate_iff.mpr ⟨rfl, fun b hb ↦ ?_⟩
  cases b with
  | true => rfl
  | false => exact absurd (List.count_pos_iff.mpr hb) (by omega)

/-! ### Recursive word bijections `tildePhiWord` and `tildePhiInvWord` -/

/-- Recursive word bijection $\tilde\phi_d$ on 01-sequences (`main.tex:512-516, 766-770`). -/
def tildePhiWord (d : ℕ) : List Bool → List Bool
  | [] => []
  | [b] => [b]
  | [false, false] => [false, false]
  | [false, true] => [false, true]
  | false :: false :: c :: s =>
    match tildePhiWord d (false :: c :: s) with
    | b :: r => b :: true :: r
    | [] => []
  | false :: true :: c :: s =>
    let p := splitAtZeroCount d (c :: s)
    false :: false :: p.1 ++ tildePhiWord d p.2
  | true :: b :: t => true :: b :: t
termination_by w => w.length
decreasing_by
  · simp
  · exact Nat.lt_of_le_of_lt (splitAtZeroCount_snd_length_le d (c :: s)) (by simp)

/-- Explicit inverse $\tilde\phi_d^{-1}$ on 01-sequences (`main.tex:523-527, 793-797`). -/
def tildePhiInvWord (d : ℕ) : List Bool → List Bool
  | [] => []
  | [b] => [b]
  | [false, false] => [false, false]
  | [false, true] => [false, true]
  | false :: true :: c :: s =>
    match tildePhiInvWord d (false :: c :: s) with
    | b :: r => b :: false :: r
    | [] => []
  | false :: false :: c :: s =>
    let p := splitAtZeroCount d (c :: s)
    false :: true :: p.1 ++ tildePhiInvWord d p.2
  | true :: b :: t => true :: b :: t
termination_by w => w.length
decreasing_by
  · simp
  · exact Nat.lt_of_le_of_lt (splitAtZeroCount_snd_length_le d (c :: s)) (by simp)

@[simp]
theorem tildePhiWord_nil (d : ℕ) : tildePhiWord d [] = [] := by rw [tildePhiWord]

@[simp]
theorem tildePhiWord_singleton (d : ℕ) (b : Bool) : tildePhiWord d [b] = [b] := by
  rw [tildePhiWord]

@[simp]
theorem tildePhiWord_pair_false_false (d : ℕ) :
    tildePhiWord d [false, false] = [false, false] := by rw [tildePhiWord]

@[simp]
theorem tildePhiWord_pair_false_true (d : ℕ) :
    tildePhiWord d [false, true] = [false, true] := by rw [tildePhiWord]

@[simp]
theorem tildePhiWord_true_cons (d : ℕ) (t : List Bool) :
    tildePhiWord d (true :: t) = true :: t := by
  cases t <;> rw [tildePhiWord]

theorem tildePhiWord_false_false_cons (d : ℕ) (c : Bool) (s : List Bool) :
    tildePhiWord d (false :: false :: c :: s) =
      match tildePhiWord d (false :: c :: s) with
      | b :: r => b :: true :: r
      | [] => [] := by
  conv_lhs => rw [tildePhiWord]
  rfl

theorem tildePhiWord_false_true_cons (d : ℕ) (c : Bool) (s : List Bool) :
    tildePhiWord d (false :: true :: c :: s) =
      false :: false :: (splitAtZeroCount d (c :: s)).1 ++
        tildePhiWord d (splitAtZeroCount d (c :: s)).2 := by
  conv_lhs => rw [tildePhiWord]

theorem tildePhiWord_false_true_of_ne_nil (d : ℕ) {t : List Bool} (ht : t ≠ []) :
    tildePhiWord d (false :: true :: t) =
      false :: false :: (splitAtZeroCount d t).1 ++ tildePhiWord d (splitAtZeroCount d t).2 := by
  rcases t with _ | ⟨c, s⟩
  · exact absurd rfl ht
  · exact tildePhiWord_false_true_cons d c s

@[simp]
theorem tildePhiInvWord_nil (d : ℕ) : tildePhiInvWord d [] = [] := by rw [tildePhiInvWord]

@[simp]
theorem tildePhiInvWord_singleton (d : ℕ) (b : Bool) : tildePhiInvWord d [b] = [b] := by
  rw [tildePhiInvWord]

@[simp]
theorem tildePhiInvWord_pair_false_false (d : ℕ) :
    tildePhiInvWord d [false, false] = [false, false] := by rw [tildePhiInvWord]

@[simp]
theorem tildePhiInvWord_pair_false_true (d : ℕ) :
    tildePhiInvWord d [false, true] = [false, true] := by rw [tildePhiInvWord]

@[simp]
theorem tildePhiInvWord_true_cons (d : ℕ) (t : List Bool) :
    tildePhiInvWord d (true :: t) = true :: t := by
  cases t <;> rw [tildePhiInvWord]

theorem tildePhiInvWord_false_true_cons (d : ℕ) (c : Bool) (s : List Bool) :
    tildePhiInvWord d (false :: true :: c :: s) =
      match tildePhiInvWord d (false :: c :: s) with
      | b :: r => b :: false :: r
      | [] => [] := by
  conv_lhs => rw [tildePhiInvWord]
  rfl

theorem tildePhiInvWord_false_false_cons (d : ℕ) (c : Bool) (s : List Bool) :
    tildePhiInvWord d (false :: false :: c :: s) =
      false :: true :: (splitAtZeroCount d (c :: s)).1 ++
        tildePhiInvWord d (splitAtZeroCount d (c :: s)).2 := by
  conv_lhs => rw [tildePhiInvWord]

theorem tildePhiInvWord_false_false_of_ne_nil (d : ℕ) {t : List Bool} (ht : t ≠ []) :
    tildePhiInvWord d (false :: false :: t) =
      false :: true :: (splitAtZeroCount d t).1 ++
        tildePhiInvWord d (splitAtZeroCount d t).2 := by
  rcases t with _ | ⟨c, s⟩
  · exact absurd rfl ht
  · exact tildePhiInvWord_false_false_cons d c s

theorem tildePhiWord_length (d : ℕ) (w : List Bool) :
    (tildePhiWord d w).length = w.length := by
  refine listLengthRec (fun w ↦ (tildePhiWord d w).length = w.length) w fun w ih ↦ ?_
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨c, s⟩⟩⟩ <;> try (solve | simp)
  · rw [tildePhiWord_false_false_cons]
    have hlen := ih (false :: c :: s) (by simp)
    rcases hres : tildePhiWord d (false :: c :: s) with _ | ⟨b', r⟩
    · rw [hres] at hlen; simp at hlen
    · rw [hres] at hlen; simp at hlen ⊢; omega
  · rw [tildePhiWord_false_true_cons]
    have hlen2 := ih (splitAtZeroCount d (c :: s)).2
      (Nat.lt_of_le_of_lt (splitAtZeroCount_snd_length_le d (c :: s)) (by simp))
    have hsum :
        (splitAtZeroCount d (c :: s)).1.length + (splitAtZeroCount d (c :: s)).2.length =
          s.length + 1 := by
      rw [← List.length_append, splitAtZeroCount_append]; simp
    simp only [List.cons_append, List.length_cons, List.length_append, hlen2]
    omega

theorem tildePhiInvWord_length (d : ℕ) (w : List Bool) :
    (tildePhiInvWord d w).length = w.length := by
  refine listLengthRec (fun w ↦ (tildePhiInvWord d w).length = w.length) w fun w ih ↦ ?_
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨c, s⟩⟩⟩ <;> try (solve | simp)
  · rw [tildePhiInvWord_false_false_cons]
    have hlen2 := ih (splitAtZeroCount d (c :: s)).2
      (Nat.lt_of_le_of_lt (splitAtZeroCount_snd_length_le d (c :: s)) (by simp))
    have hsum :
        (splitAtZeroCount d (c :: s)).1.length + (splitAtZeroCount d (c :: s)).2.length =
          s.length + 1 := by
      rw [← List.length_append, splitAtZeroCount_append]; simp
    simp only [List.cons_append, List.length_cons, List.length_append, hlen2]
    omega
  · rw [tildePhiInvWord_false_true_cons]
    have hlen := ih (false :: c :: s) (by simp)
    rcases hres : tildePhiInvWord d (false :: c :: s) with _ | ⟨b', r⟩
    · rw [hres] at hlen; simp at hlen
    · rw [hres] at hlen; simp at hlen ⊢; omega

theorem tildePhiWord_head?_false (d : ℕ) {w : List Bool} (hw : w.head? = some false) :
    (tildePhiWord d w).head? = some false := by
  revert hw
  refine listLengthRec (fun w ↦ w.head? = some false → (tildePhiWord d w).head? = some false) w
    fun w ih hw ↦ ?_
  rcases List.head?_eq_some_iff.mp hw with ⟨t, rfl⟩
  rcases t with _ | ⟨_ | _, _ | ⟨c, s⟩⟩ <;> try (solve | simp)
  · rw [tildePhiWord_false_false_cons]
    have hih := ih (false :: c :: s) (by simp) rfl
    rcases hres : tildePhiWord d (false :: c :: s) with _ | ⟨b', r⟩
    · rw [hres] at hih; simp at hih
    · rw [hres] at hih; simpa using hih
  · rw [tildePhiWord_false_true_cons]; simp

theorem tildePhiInvWord_head?_false (d : ℕ) {w : List Bool} (hw : w.head? = some false) :
    (tildePhiInvWord d w).head? = some false := by
  revert hw
  refine listLengthRec (fun w ↦ w.head? = some false → (tildePhiInvWord d w).head? = some false) w
    fun w ih hw ↦ ?_
  rcases List.head?_eq_some_iff.mp hw with ⟨t, rfl⟩
  rcases t with _ | ⟨_ | _, _ | ⟨c, s⟩⟩ <;> try (solve | simp)
  · rw [tildePhiInvWord_false_false_cons]; simp
  · rw [tildePhiInvWord_false_true_cons]
    have hih := ih (false :: c :: s) (by simp) rfl
    rcases hres : tildePhiInvWord d (false :: c :: s) with _ | ⟨b', r⟩
    · rw [hres] at hih; simp at hih
    · rw [hres] at hih; simpa using hih

theorem tildePhiWord_false_false_eq {d : ℕ} {t r : List Bool} (ht : t ≠ [])
    (hr : tildePhiWord d (false :: t) = false :: r) :
    tildePhiWord d (false :: false :: t) = false :: true :: r := by
  rcases t with _ | ⟨c, s⟩
  · exact absurd rfl ht
  · rw [tildePhiWord_false_false_cons, hr]

theorem tildePhiInvWord_false_true_eq {d : ℕ} {t r : List Bool} (ht : t ≠ [])
    (hr : tildePhiInvWord d (false :: t) = false :: r) :
    tildePhiInvWord d (false :: true :: t) = false :: false :: r := by
  rcases t with _ | ⟨c, s⟩
  · exact absurd rfl ht
  · rw [tildePhiInvWord_false_true_cons, hr]

theorem tildePhiWord_getLast?_true (d : ℕ) {w : List Bool} (hw : w.head? = some false)
    (hlast : w.getLast? = some true) : (tildePhiWord d w).getLast? = some true := by
  revert hw hlast
  refine listLengthRec
    (fun w ↦ w.head? = some false → w.getLast? = some true →
      (tildePhiWord d w).getLast? = some true)
    w fun w ih hw hgl ↦ ?_
  rcases List.head?_eq_some_iff.mp hw with ⟨t, rfl⟩
  rcases t with _ | ⟨_ | _, _ | ⟨c, s⟩⟩
  · simp at hgl
  · simp at hgl
  · have hgl' : (false :: c :: s).getLast? = some true := by simpa using hgl
    have hih := ih (false :: c :: s) (by simp) rfl hgl'
    rcases List.head?_eq_some_iff.mp
        (tildePhiWord_head?_false d (w := false :: c :: s) rfl) with ⟨r, hr⟩
    rw [tildePhiWord_false_false_eq (List.cons_ne_nil c s) hr]
    rw [hr] at hih
    have hrne : r ≠ [] := fun h0 ↦ by rw [h0] at hih; simp at hih
    rw [List.getLast?_cons_of_ne_nil hrne] at hih
    rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_cons_of_ne_nil hrne]
    exact hih
  · simp [List.getLast?_cons_of_ne_nil]
  · rw [tildePhiWord_false_true_cons]
    have hgl' : (c :: s).getLast? = some true := by
      simpa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil c s)] using hgl
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp only [splitAtZeroCount_zero]
      have hne : tildePhiWord 0 (c :: s) ≠ [] := fun h0 ↦ by
        have hlen := tildePhiWord_length 0 (c :: s)
        rw [h0] at hlen; simp at hlen
      rw [List.getLast?_append_of_ne_nil _ hne]
      cases c with
      | true => simpa using hgl'
      | false => exact ih (false :: s) (by simp) rfl hgl'
    · rcases eq_or_ne (splitAtZeroCount d (c :: s)).2 [] with hv0 | hvne
      · have happ := splitAtZeroCount_append d (c :: s)
        rw [hv0, List.append_nil] at happ
        rw [hv0, tildePhiWord_nil, List.append_nil, happ,
          List.getLast?_cons_of_ne_nil (by simp),
          List.getLast?_cons_of_ne_nil (List.cons_ne_nil c s)]
        exact hgl'
      · have hvhd := splitAtZeroCount_snd_head? hd hvne
        have hvgl : (splitAtZeroCount d (c :: s)).2.getLast? = some true := by
          have happ := splitAtZeroCount_append d (c :: s)
          rw [← happ, List.getLast?_append_of_ne_nil _ hvne] at hgl'
          exact hgl'
        have hih := ih (splitAtZeroCount d (c :: s)).2
          (Nat.lt_of_le_of_lt (splitAtZeroCount_snd_length_le d (c :: s)) (by simp)) hvhd hvgl
        have hne2 : tildePhiWord d (splitAtZeroCount d (c :: s)).2 ≠ [] := fun h0 ↦ by
          have hlen := tildePhiWord_length d (splitAtZeroCount d (c :: s)).2
          rw [h0] at hlen; exact hvne (List.eq_nil_of_length_eq_zero hlen.symm)
        have hne_app :
            (splitAtZeroCount d (c :: s)).1 ++ tildePhiWord d (splitAtZeroCount d (c :: s)).2 ≠
              [] := List.append_ne_nil_of_right_ne_nil _ hne2
        rw [List.cons_append, List.cons_append,
          List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _),
          List.getLast?_cons_of_ne_nil hne_app, List.getLast?_append_of_ne_nil _ hne2]
        exact hih

theorem tildePhiInvWord_getLast?_true (d : ℕ) {w : List Bool} (hw : w.head? = some false)
    (hlast : w.getLast? = some true) : (tildePhiInvWord d w).getLast? = some true := by
  revert hw hlast
  refine listLengthRec
    (fun w ↦ w.head? = some false → w.getLast? = some true →
      (tildePhiInvWord d w).getLast? = some true)
    w fun w ih hw hgl ↦ ?_
  rcases List.head?_eq_some_iff.mp hw with ⟨t, rfl⟩
  rcases t with _ | ⟨_ | _, _ | ⟨c, s⟩⟩
  · simp at hgl
  · simp at hgl
  · rw [tildePhiInvWord_false_false_cons]
    have hgl' : (c :: s).getLast? = some true := by
      simpa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil c s)] using hgl
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp only [splitAtZeroCount_zero]
      have hne : tildePhiInvWord 0 (c :: s) ≠ [] := fun h0 ↦ by
        have hlen := tildePhiInvWord_length 0 (c :: s)
        rw [h0] at hlen; simp at hlen
      rw [List.getLast?_append_of_ne_nil _ hne]
      cases c with
      | true => simpa using hgl'
      | false => exact ih (false :: s) (by simp) rfl hgl'
    · rcases eq_or_ne (splitAtZeroCount d (c :: s)).2 [] with hv0 | hvne
      · have happ := splitAtZeroCount_append d (c :: s)
        rw [hv0, List.append_nil] at happ
        rw [hv0, tildePhiInvWord_nil, List.append_nil, happ,
          List.getLast?_cons_of_ne_nil (by simp),
          List.getLast?_cons_of_ne_nil (List.cons_ne_nil c s)]
        exact hgl'
      · have hvhd := splitAtZeroCount_snd_head? hd hvne
        have hvgl : (splitAtZeroCount d (c :: s)).2.getLast? = some true := by
          have happ := splitAtZeroCount_append d (c :: s)
          rw [← happ, List.getLast?_append_of_ne_nil _ hvne] at hgl'
          exact hgl'
        have hih := ih (splitAtZeroCount d (c :: s)).2
          (Nat.lt_of_le_of_lt (splitAtZeroCount_snd_length_le d (c :: s)) (by simp)) hvhd hvgl
        have hne2 : tildePhiInvWord d (splitAtZeroCount d (c :: s)).2 ≠ [] := fun h0 ↦ by
          have hlen := tildePhiInvWord_length d (splitAtZeroCount d (c :: s)).2
          rw [h0] at hlen; exact hvne (List.eq_nil_of_length_eq_zero hlen.symm)
        have hne_app :
            (splitAtZeroCount d (c :: s)).1 ++
                tildePhiInvWord d (splitAtZeroCount d (c :: s)).2 ≠
              [] := List.append_ne_nil_of_right_ne_nil _ hne2
        rw [List.cons_append, List.cons_append,
          List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _),
          List.getLast?_cons_of_ne_nil hne_app, List.getLast?_append_of_ne_nil _ hne2]
        exact hih
  · simp [List.getLast?_cons_of_ne_nil]
  · have hgl' : (false :: c :: s).getLast? = some true := by simpa using hgl
    have hih := ih (false :: c :: s) (by simp) rfl hgl'
    rcases List.head?_eq_some_iff.mp
        (tildePhiInvWord_head?_false d (w := false :: c :: s) rfl) with ⟨r, hr⟩
    rw [tildePhiInvWord_false_true_eq (List.cons_ne_nil c s) hr]
    rw [hr] at hih
    have hrne : r ≠ [] := fun h0 ↦ by rw [h0] at hih; simp at hih
    rw [List.getLast?_cons_of_ne_nil hrne] at hih
    rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_cons_of_ne_nil hrne]
    exact hih

theorem tildePhiInvWord_tildePhiWord {d : ℕ} (hd : 1 ≤ d) (w : List Bool) :
    tildePhiInvWord d (tildePhiWord d w) = w := by
  refine listLengthRec (fun w ↦ tildePhiInvWord d (tildePhiWord d w) = w) w fun w ih ↦ ?_
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨c, s⟩⟩⟩ <;> try simp
  · rcases List.head?_eq_some_iff.mp
        (tildePhiWord_head?_false d (w := false :: c :: s) rfl) with ⟨r, hr⟩
    have hrne : r ≠ [] := fun h0 ↦ by
      have hlen := tildePhiWord_length d (false :: c :: s)
      rw [hr, h0] at hlen; simp at hlen
    rw [tildePhiWord_false_false_eq (List.cons_ne_nil c s) hr]
    rcases List.exists_cons_of_ne_nil hrne with ⟨c', s', rfl⟩
    have hih := ih (false :: c :: s) (by simp)
    rw [hr] at hih
    rw [tildePhiInvWord_false_true_eq (List.cons_ne_nil c' s') hih]
  · rw [tildePhiWord_false_true_cons]
    set p := splitAtZeroCount d (c :: s)
    have htne : p.1 ++ tildePhiWord d p.2 ≠ [] := fun h0 ↦ by
      have hlen1 := congrArg List.length h0
      rw [List.length_append, tildePhiWord_length, ← List.length_append,
        splitAtZeroCount_append] at hlen1
      simp at hlen1
    rw [List.cons_append, List.cons_append, tildePhiInvWord_false_false_of_ne_nil d htne]
    rcases eq_or_ne p.2 [] with hv0 | hvne
    · have happ := splitAtZeroCount_append d (c :: s)
      rw [hv0, List.append_nil] at happ
      have hcnt : p.1.count false < d := by
        rw [happ]
        exact (splitAtZeroCount_snd_eq_nil_iff hd (w := c :: s)).mp hv0
      have hsp := splitAtZeroCount_eq_self_nil_of_count_false_lt hd hcnt
      rw [hv0, tildePhiWord_nil, List.append_nil, hsp]
      dsimp only [p]
      simp [happ]
    · have hcnt : p.1.count false = d - 1 := splitAtZeroCount_fst_count_false_eq hd hvne
      have hphd := tildePhiWord_head?_false d (splitAtZeroCount_snd_head? hd hvne)
      have hsp := splitAtZeroCount_append_of_count_false hd hcnt hphd
      have hih := ih p.2 (Nat.lt_of_le_of_lt (splitAtZeroCount_snd_length_le d (c :: s)) (by simp))
      rw [hsp, hih, List.cons_append, List.cons_append]
      dsimp only
      rw [splitAtZeroCount_append]

theorem tildePhiWord_tildePhiInvWord {d : ℕ} (hd : 1 ≤ d) (w : List Bool) :
    tildePhiWord d (tildePhiInvWord d w) = w := by
  refine listLengthRec (fun w ↦ tildePhiWord d (tildePhiInvWord d w) = w) w fun w ih ↦ ?_
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨c, s⟩⟩⟩ <;> try simp
  · rw [tildePhiInvWord_false_false_cons]
    set p := splitAtZeroCount d (c :: s)
    have htne : p.1 ++ tildePhiInvWord d p.2 ≠ [] := fun h0 ↦ by
      have hlen1 := congrArg List.length h0
      rw [List.length_append, tildePhiInvWord_length, ← List.length_append,
        splitAtZeroCount_append] at hlen1
      simp at hlen1
    rw [List.cons_append, List.cons_append, tildePhiWord_false_true_of_ne_nil d htne]
    rcases eq_or_ne p.2 [] with hv0 | hvne
    · have happ := splitAtZeroCount_append d (c :: s)
      rw [hv0, List.append_nil] at happ
      have hcnt : p.1.count false < d := by
        rw [happ]
        exact (splitAtZeroCount_snd_eq_nil_iff hd (w := c :: s)).mp hv0
      have hsp := splitAtZeroCount_eq_self_nil_of_count_false_lt hd hcnt
      rw [hv0, tildePhiInvWord_nil, List.append_nil, hsp]
      dsimp only [p]
      simp [happ]
    · have hcnt : p.1.count false = d - 1 := splitAtZeroCount_fst_count_false_eq hd hvne
      have hphd := tildePhiInvWord_head?_false d (splitAtZeroCount_snd_head? hd hvne)
      have hsp := splitAtZeroCount_append_of_count_false hd hcnt hphd
      have hih := ih p.2 (Nat.lt_of_le_of_lt (splitAtZeroCount_snd_length_le d (c :: s)) (by simp))
      rw [hsp, hih, List.cons_append, List.cons_append]
      dsimp only
      rw [splitAtZeroCount_append]
  · rcases List.head?_eq_some_iff.mp
        (tildePhiInvWord_head?_false d (w := false :: c :: s) rfl) with ⟨r, hr⟩
    have hrne : r ≠ [] := fun h0 ↦ by
      have hlen := tildePhiInvWord_length d (false :: c :: s)
      rw [hr, h0] at hlen; simp at hlen
    rw [tildePhiInvWord_false_true_eq (List.cons_ne_nil c s) hr]
    rcases List.exists_cons_of_ne_nil hrne with ⟨c', s', rfl⟩
    have hih := ih (false :: c :: s) (by simp)
    rw [hr] at hih
    rw [tildePhiWord_false_false_eq (List.cons_ne_nil c' s') hih]

/-! ### Equivalences `tildePhi`, `phi`, and `phiEven` -/

/-- The bijection $\tilde\phi_d : \Lambda_n \simeq \Lambda_n$ for $d \ge 1$. -/
def tildePhi (d n : ℕ) (hd : 1 ≤ d) : LambdaSeq n ≃ LambdaSeq n where
  toFun w :=
    ⟨tildePhiWord d w.1,
      (tildePhiWord_length d w.1).trans w.2.1,
      tildePhiWord_head?_false d w.2.2.1,
      tildePhiWord_getLast?_true d w.2.2.1 w.2.2.2⟩
  invFun w :=
    ⟨tildePhiInvWord d w.1,
      (tildePhiInvWord_length d w.1).trans w.2.1,
      tildePhiInvWord_head?_false d w.2.2.1,
      tildePhiInvWord_getLast?_true d w.2.2.1 w.2.2.2⟩
  left_inv w := Subtype.ext (tildePhiInvWord_tildePhiWord hd w.1)
  right_inv w := Subtype.ext (tildePhiWord_tildePhiInvWord hd w.1)

@[simp]
theorem tildePhi_apply_val (d n : ℕ) (hd : 1 ≤ d) (w : LambdaSeq n) :
    (tildePhi d n hd w).1 = tildePhiWord d w.1 := by rfl

@[simp]
theorem tildePhi_symm_apply_val (d n : ℕ) (hd : 1 ≤ d) (w : LambdaSeq n) :
    ((tildePhi d n hd).symm w).1 = tildePhiInvWord d w.1 := by rfl

/-- The bijection $\phi_d = w^{-1} \circ \tilde\phi_d \circ w : \mathcal{H}_n \simeq
\mathcal{H}_n$ for $d \ge 1$ (`main.tex:512, 764`). -/
def phi (d n : ℕ) (hd : 1 ≤ d) :
    { lam : SizedPartition // lam ∈ H n } ≃ { lam : SizedPartition // lam ∈ H n } :=
  ((equivLambdaSeq n).trans (tildePhi d n hd)).trans (equivLambdaSeq n).symm

theorem phi_def (d n : ℕ) (hd : 1 ≤ d) :
    phi d n hd = ((equivLambdaSeq n).trans (tildePhi d n hd)).trans (equivLambdaSeq n).symm := by
  rfl

@[simp]
theorem equivLambdaSeq_phi (d n : ℕ) (hd : 1 ≤ d)
    (lam : { lam : SizedPartition // lam ∈ H n }) :
    equivLambdaSeq n (phi d n hd lam) = tildePhi d n hd (equivLambdaSeq n lam) := by
  simp [phi_def]

@[simp]
theorem equivLambdaSeq_phi_symm (d n : ℕ) (hd : 1 ≤ d)
    (lam : { lam : SizedPartition // lam ∈ H n }) :
    equivLambdaSeq n ((phi d n hd).symm lam) = (tildePhi d n hd).symm (equivLambdaSeq n lam) := by
  simp [phi_def]

/-- The bijection $\phi = \phi_1 : \mathcal{H}_n \simeq \mathcal{H}_n$ of Theorem `thm:bij`. -/
def phiEven (n : ℕ) :
    { lam : SizedPartition // lam ∈ H n } ≃ { lam : SizedPartition // lam ∈ H n } :=
  phi 1 n le_rfl

theorem phiEven_def (n : ℕ) : phiEven n = phi 1 n le_rfl := by rfl

@[simp]
theorem equivLambdaSeq_phiEven (n : ℕ) (lam : { lam : SizedPartition // lam ∈ H n }) :
    equivLambdaSeq n (phiEven n lam) = tildePhi 1 n le_rfl (equivLambdaSeq n lam) := by
  simp [phiEven_def]

@[simp]
theorem equivLambdaSeq_phiEven_symm (n : ℕ) (lam : { lam : SizedPartition // lam ∈ H n }) :
    equivLambdaSeq n ((phiEven n).symm lam) =
      (tildePhi 1 n le_rfl).symm (equivLambdaSeq n lam) := by
  simp [phiEven_def]

/-! ### Theorem `thm:bij`: bijective equidistribution of `rep` and `even` -/

private theorem listBoolDifAll_one_eq_listBoolRep (w : List Bool) :
    listBoolDifAll 1 w = listBoolRep w := by
  induction w with
  | nil => simp
  | cons a t ih =>
    cases a with
    | false => simpa using ih
    | true =>
      cases t with
      | nil => simp
      | cons b s => cases b <;> simp [listBoolDifAll_cons_true, listBoolRep_cons_cons, ih]

private theorem seqDif_one_of_head? {w : List Bool} (hw : w.head? = some false) :
    seqDif 1 w = seqRep w := by
  rcases List.head?_eq_some_iff.mp hw with ⟨t, rfl⟩
  rw [seqDif_cons, listBoolDifAll_one_eq_listBoolRep, seqRep_eq_listBoolRep,
    listBoolRep_cons_false]

private theorem listBoolRep_replicate_true_append_false (r : ℕ) (v : List Bool) :
    listBoolRep (List.replicate (r + 1) true ++ false :: v) = r + listBoolRep (false :: v) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show List.replicate (r + 1 + 1) true ++ false :: v =
        true :: true :: (List.replicate r true ++ false :: v) by simp [List.replicate_succ]]
    rw [listBoolRep_cons_cons]
    simp only [and_self, ↓reduceIte]
    have h1 : true :: (List.replicate r true ++ false :: v) =
        List.replicate (r + 1) true ++ false :: v := by simp [List.replicate_succ]
    rw [h1, ih]
    omega

theorem seqRep_eq_seqEven_tildePhiWord_one {w : List Bool} (hw : w.head? = some false)
    (hlast : w.getLast? = some true) : seqRep w = seqEven (tildePhiWord 1 w) := by
  revert hw hlast
  refine listLengthRec
    (fun w ↦ w.head? = some false → w.getLast? = some true → seqRep w = seqEven (tildePhiWord 1 w))
    w fun w ih hw hgl ↦ ?_
  rcases List.head?_eq_some_iff.mp hw with ⟨t, rfl⟩
  rcases t with _ | ⟨_ | _, _ | ⟨c, s⟩⟩ <;> try (solve | simp at hgl)
  · have hgl' : (false :: c :: s).getLast? = some true := by simpa using hgl
    have hih := ih (false :: c :: s) (by simp) rfl hgl'
    rcases List.head?_eq_some_iff.mp
        (tildePhiWord_head?_false 1 (w := false :: c :: s) rfl) with ⟨r, hr⟩
    rw [tildePhiWord_false_false_eq (List.cons_ne_nil c s) hr]
    rw [hr] at hih
    have hlhs : seqRep (false :: false :: c :: s) = seqRep (false :: c :: s) := by
      rw [seqRep_eq_listBoolRep, seqRep_eq_listBoolRep, listBoolRep_cons_false]
    have hrhs : seqEven (false :: true :: r) = seqEven (false :: r) := by
      rw [← seqModCompl_one_of_head? rfl, ← seqModCompl_one_of_head? rfl]
      exact seqModCompl_false_true 1 r
    rw [hlhs, hrhs, hih]
  · rw [tildePhiWord_pair_false_true, ← seqDif_one_of_head? rfl, ← seqModCompl_one_of_head? rfl,
      seqDif_cons, listBoolDifAll_one_eq_listBoolRep, listBoolRep_singleton, seqModCompl_def]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    have := x.isLt
    simp only [List.length_cons, List.length_nil] at this
    omega
  · rw [tildePhiWord_false_true_cons]
    set p := splitAtZeroCount 1 (c :: s)
    have hrep_u : p.1 = List.replicate p.1.length true :=
      splitAtZeroCount_one_fst_eq_replicate (c :: s)
    rcases eq_or_ne p.2 [] with hv0 | hvne
    · have happ := splitAtZeroCount_append 1 (c :: s)
      rw [hv0, List.append_nil] at happ
      have hcnt : p.1.count false < 1 :=
        splitAtZeroCount_fst_count_false_lt (k := 1) le_rfl (c :: s)
      have hlhs : seqRep (false :: true :: c :: s) = p.1.count true := by
        rw [← happ, ← seqDif_one_of_head? rfl]
        exact seqDif_false_true_of_count_false_lt le_rfl hcnt
      have hrhs : seqEven (false :: false :: p.1 ++ tildePhiWord 1 p.2) = p.1.count true := by
        rw [hv0, tildePhiWord_nil, List.append_nil, ← seqModCompl_one_of_head? rfl]
        exact seqModCompl_false_false_of_count_false_lt le_rfl hcnt
      rw [hlhs, hrhs]
    · have hvhd : p.2.head? = some false := splitAtZeroCount_snd_head? le_rfl hvne
      have hvgl : p.2.getLast? = some true := by
        have happ := splitAtZeroCount_append 1 (c :: s)
        have hgl' : (c :: s).getLast? = some true := by
          simpa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil c s)] using hgl
        rw [← happ, List.getLast?_append_of_ne_nil _ hvne] at hgl'
        exact hgl'
      have hih := ih p.2 (Nat.lt_of_le_of_lt (splitAtZeroCount_snd_length_le 1 (c :: s)) (by simp))
        hvhd hvgl
      have hlhs : seqRep (false :: true :: c :: s) = p.1.length + seqRep p.2 := by
        have happ := splitAtZeroCount_append 1 (c :: s)
        rcases List.head?_eq_some_iff.mp hvhd with ⟨v', hv'⟩
        rw [← happ, hv', seqRep_eq_listBoolRep, seqRep_eq_listBoolRep, listBoolRep_cons_false,
          ← List.cons_append (a := true)]
        conv_lhs => rw [hrep_u, ← List.replicate_succ]
        rw [listBoolRep_replicate_true_append_false]
      have hrhs :
          seqEven (false :: false :: p.1 ++ tildePhiWord 1 p.2) =
            p.1.length + seqEven (tildePhiWord 1 p.2) := by
        have hlt : p.1.count false < 1 :=
          splitAtZeroCount_fst_count_false_lt (k := 1) le_rfl (c :: s)
        have hcnt0 : p.1.count false = 0 := by omega
        have hcnt2 : (false :: false :: p.1).count false = 1 + 1 := by simp [hcnt0]
        have hphd : (tildePhiWord 1 p.2).head? = some false := tildePhiWord_head?_false 1 hvhd
        rw [← seqModCompl_one_of_head? rfl, List.cons_append, List.cons_append,
          ← List.cons_append, ← List.cons_append,
          seqModCompl_append_of_count_false le_rfl hcnt2 hphd,
          seqModCompl_false_false_of_count_false_lt le_rfl hlt,
          seqModCompl_one_of_head? hphd]
        conv_lhs => rw [hrep_u, List.count_replicate]
        simp
      rw [hlhs, hrhs, hih]

theorem seqRep_eq_seqEven_tildePhi {n : ℕ} (w : LambdaSeq n) :
    seqRep w.1 = seqEven (tildePhi 1 n le_rfl w).1 :=
  seqRep_eq_seqEven_tildePhiWord_one w.2.2.1 w.2.2.2

/-- **Theorem `thm:bij` (`main.tex:457-460`)**: $\mathrm{rep}(\lambda) =
\mathrm{even}(\phi(\lambda))$ for every $\lambda \in \mathcal{H}_n$. -/
theorem rep_eq_evenCount_phiEven (n : ℕ) (lam : { lam : SizedPartition // lam ∈ H n }) :
    rep lam.1.2 = evenCount (phiEven n lam).1.2 := by
  rw [rep_eq_seqRep lam, evenCount_eq_seqEven (phiEven n lam), equivLambdaSeq_phiEven,
    tildePhi_apply_val]
  exact seqRep_eq_seqEven_tildePhiWord_one (equivLambdaSeq n lam).2.2.1
    (equivLambdaSeq n lam).2.2.2

/-- **Bijective proof of Theorem `th:multi_even` (`main.tex:181-186, 452-455`)**: for every `n` and
any commutative semiring `R`, $\sum_{\lambda \in \mathcal{H}_n} t^{\mathrm{rep}(\lambda)} =
\sum_{\lambda \in \mathcal{H}_n} t^{\mathrm{even}(\lambda)}$. -/
theorem sum_pow_rep_eq_sum_pow_evenCount_bijective {R : Type*} [CommSemiring R] {n : ℕ} (t : R) :
    ∑ lam ∈ H n, t ^ rep lam.2 = ∑ lam ∈ H n, t ^ evenCount lam.2 := by
  rw [← Finset.sum_coe_sort (H n), ← Finset.sum_coe_sort (H n)]
  exact Fintype.sum_equiv (phiEven n) _ _ fun lam ↦ by rw [rep_eq_evenCount_phiEven n lam]

/-! ### Section 4 Remark 3: `rep*`, `even*`, `eq:lxy2`, and Wilf's `eq:wilf` -/

private theorem wordToInc_replicate_true (c k : ℕ) :
    wordToInc c (List.replicate k true) = List.replicate k c := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

private theorem seqRepVal_false_true_replicate_true (r : ℕ) (hr : 1 ≤ r) :
    seqRepVal (false :: true :: List.replicate r true) = 1 := by
  rw [seqRepVal_def]
  have hwt : wordToInc 0 (false :: true :: List.replicate r true) = List.replicate (r + 1) 1 := by
    rw [wordToInc_cons_false, Nat.zero_add, wordToInc_cons_true, wordToInc_replicate_true,
      List.replicate_succ]
  have hfin : (List.replicate (r + 1) 1).toFinset = {1} := by
    ext a; simp [List.mem_replicate]
  have hcnt : (List.replicate (r + 1) 1).count 1 = r + 1 := by simp
  rw [hwt, hfin]
  simp [Finset.filter_singleton, hcnt, show 2 ≤ r + 1 from by omega]

private theorem seqEvenVal_false_false_replicate_true (r : ℕ) (hr : 1 ≤ r) :
    seqEvenVal (false :: false :: List.replicate r true) = 1 := by
  rw [seqEvenVal_def]
  have hwt : wordToInc 0 (false :: false :: List.replicate r true) = List.replicate r 2 := by
    rw [wordToInc_cons_false, wordToInc_cons_false, Nat.zero_add, wordToInc_replicate_true]
  have hfin : (List.replicate r 2).toFinset = {2} := by
    ext a; simp [List.mem_replicate, Nat.ne_of_gt hr]
  have hev : Even (2 : ℕ) := by decide
  rw [hwt, hfin]
  simp [Finset.filter_singleton, hev]

theorem seqRepVal_eq_seqEvenVal_tildePhiWord_one {w : List Bool} (hw : w.head? = some false)
    (hlast : w.getLast? = some true) : seqRepVal w = seqEvenVal (tildePhiWord 1 w) := by
  revert hw hlast
  refine listLengthRec
    (fun w ↦ w.head? = some false → w.getLast? = some true →
      seqRepVal w = seqEvenVal (tildePhiWord 1 w))
    w fun w ih hw hgl ↦ ?_
  rcases List.head?_eq_some_iff.mp hw with ⟨t, rfl⟩
  rcases t with _ | ⟨_ | _, _ | ⟨c, s⟩⟩ <;> try (solve | simp at hgl)
  · have hgl' : (false :: c :: s).getLast? = some true := by simpa using hgl
    have hih := ih (false :: c :: s) (by simp) rfl hgl'
    rcases List.head?_eq_some_iff.mp
        (tildePhiWord_head?_false 1 (w := false :: c :: s) rfl) with ⟨r, hr⟩
    rw [tildePhiWord_false_false_eq (List.cons_ne_nil c s) hr]
    rw [hr] at hih
    rw [seqRepVal_false_false, seqEvenVal_false_true, hih]
  · simp only [tildePhiWord_pair_false_true]
    have hwt : wordToInc 0 [false, true] = [1] := by simp
    rw [seqRepVal_def, seqEvenVal_def, hwt]
    simp [Finset.filter_singleton, show ¬ Even (1 : ℕ) from by decide]
  · rw [tildePhiWord_false_true_cons]
    set p := splitAtZeroCount 1 (c :: s)
    have hrep_u : p.1 = List.replicate p.1.length true :=
      splitAtZeroCount_one_fst_eq_replicate (c :: s)
    rcases eq_or_ne p.2 [] with hv0 | hvne
    · have happ : p.1 = c :: s := by
        have happ0 := splitAtZeroCount_append 1 (c :: s)
        rw [hv0, List.append_nil] at happ0
        exact happ0
      have hrpos : 1 ≤ p.1.length := by
        have hlen := congrArg List.length happ
        simp only [List.length_cons] at hlen
        omega
      rw [hv0, tildePhiWord_nil, List.append_nil]
      have hlhs : seqRepVal (false :: true :: c :: s) = 1 := by
        rw [← happ, hrep_u]
        exact seqRepVal_false_true_replicate_true p.1.length hrpos
      have hrhs : seqEvenVal (false :: false :: p.1) = 1 := by
        rw [hrep_u]
        exact seqEvenVal_false_false_replicate_true p.1.length hrpos
      rw [hlhs, hrhs]
    · have hvhd : p.2.head? = some false := splitAtZeroCount_snd_head? le_rfl hvne
      have hvgl : p.2.getLast? = some true := by
        have happ := splitAtZeroCount_append 1 (c :: s)
        have hgl' : (c :: s).getLast? = some true := by
          simpa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil c s)] using hgl
        rw [← happ, List.getLast?_append_of_ne_nil _ hvne] at hgl'
        exact hgl'
      have hih := ih p.2 (Nat.lt_of_le_of_lt (splitAtZeroCount_snd_length_le 1 (c :: s)) (by simp))
        hvhd hvgl
      have hphd : (tildePhiWord 1 p.2).head? = some false := tildePhiWord_head?_false 1 hvhd
      have hlhs :
          seqRepVal (false :: true :: c :: s) =
            (if 1 ≤ p.1.length then 1 else 0) + seqRepVal p.2 := by
        have happ := splitAtZeroCount_append 1 (c :: s)
        rw [← happ]
        conv_lhs => arg 1; arg 2; arg 2; arg 1; rw [hrep_u]
        simp only [← List.cons_append]
        exact seqRepVal_false_true_replicate_true_append p.1.length hvhd
      have hrhs :
          seqEvenVal (false :: false :: p.1 ++ tildePhiWord 1 p.2) =
            (if 1 ≤ p.1.length then 1 else 0) + seqEvenVal (tildePhiWord 1 p.2) := by
        let r := p.1.length
        have hr : p.1 = List.replicate r true := hrep_u
        calc seqEvenVal (false :: false :: p.1 ++ tildePhiWord 1 p.2)
            = seqEvenVal (false :: false :: List.replicate r true ++ tildePhiWord 1 p.2) := by
              rw [hr]
          _ = (if 1 ≤ r then 1 else 0) + seqEvenVal (tildePhiWord 1 p.2) :=
              seqEvenVal_false_false_replicate_true_append r hphd
      rw [hlhs, hrhs, hih]

/-- **Section 4 Remark 3 (`main.tex:919`)**: $\mathrm{rep}^*(\lambda) =
\mathrm{even}^*(\phi(\lambda))$ for every $\lambda \in \mathcal{H}_n$. -/
theorem repVal_eq_evenVal_phiEven (n : ℕ) (lam : { lam : SizedPartition // lam ∈ H n }) :
    repVal lam.1.2 = evenVal (phiEven n lam).1.2 := by
  rw [repVal_eq_seqRepVal lam, evenVal_eq_seqEvenVal (phiEven n lam), equivLambdaSeq_phiEven,
    tildePhi_apply_val]
  exact seqRepVal_eq_seqEvenVal_tildePhiWord_one (equivLambdaSeq n lam).2.2.1
    (equivLambdaSeq n lam).2.2.2

/-- **Section 4 Remark 3, `eq:lxy2` (`main.tex:846-848`)**: for every `n` and any commutative
semiring `R`, $\sum_{\lambda \in \mathcal{H}_n} t^{\mathrm{rep}^*(\lambda)} =
\sum_{\lambda \in \mathcal{H}_n} t^{\mathrm{even}^*(\lambda)}$. -/
theorem sum_pow_repVal_eq_sum_pow_evenVal_H {R : Type*} [CommSemiring R] (n : ℕ) (t : R) :
    ∑ lam ∈ H n, t ^ repVal lam.2 = ∑ lam ∈ H n, t ^ evenVal lam.2 := by
  rw [← Finset.sum_coe_sort (H n), ← Finset.sum_coe_sort (H n)]
  exact Fintype.sum_equiv (phiEven n) _ _ fun lam ↦ by rw [repVal_eq_evenVal_phiEven n lam]

private theorem prod_ite_X {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (∏ a ∈ s, if P a then (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) else 1) =
      (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) ^ (s.filter P).card := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

private theorem coeff_genFun_repVal (m : ℕ) :
    (Nat.Partition.genFun (fun _ c ↦
      if 2 ≤ c then (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) else 1)).coeff m =
      ∑ p : Nat.Partition m, (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) ^ repVal p := by
  rw [Nat.Partition.coeff_genFun]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finsupp.prod, Multiset.toFinsupp_support, repVal_def]
  have hcongr :
      (∏ a ∈ p.parts.toFinset,
          if 2 ≤ p.parts.toFinsupp a then (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) else 1) =
        ∏ a ∈ p.parts.toFinset,
          if 2 ≤ p.parts.count a then (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) else 1 := by
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    by_cases h : 2 ≤ p.parts.count a <;> simp [Multiset.toFinsupp_apply, h]
  rw [hcongr, prod_ite_X]

private theorem coeff_genFun_evenVal (m : ℕ) :
    (Nat.Partition.genFun (fun i _ ↦
      if Even i then (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) else 1)).coeff m =
      ∑ p : Nat.Partition m, (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) ^ evenVal p := by
  rw [Nat.Partition.coeff_genFun]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finsupp.prod, Multiset.toFinsupp_support, evenVal_def, prod_ite_X]

private theorem genFun_repVal_eq_genFun_evenVal :
    Nat.Partition.genFun
        (fun _ c ↦ if 2 ≤ c then (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) else 1) =
      Nat.Partition.genFun
        (fun i _ ↦ if Even i then (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) else 1) := by
  let S := MvPolynomial (Fin 1) ℤ
  let _ : TopologicalSpace S := ⊥
  have _ : DiscreteTopology S := ⟨rfl⟩
  let t₀ : S := MvPolynomial.X 0
  let fRep : ℕ → ℕ → S := fun _ c ↦ if 2 ≤ c then t₀ else 1
  let fEven : ℕ → ℕ → S := fun i _ ↦ if Even i then t₀ else 1
  rw [Nat.Partition.genFun_eq_tprod fRep, Nat.Partition.genFun_eq_tprod fEven]
  apply mul_right_cancel₀ (PowerSeries.WithPiTopology.tprod_one_sub_X_pow_ne_zero S)
  rw [← (Nat.Partition.multipliable_genFun fRep).tprod_mul
    (PowerSeries.WithPiTopology.multipliable_one_sub_X_pow S)]
  rw [← (Nat.Partition.multipliable_genFun fEven).tprod_mul
    (PowerSeries.WithPiTopology.multipliable_one_sub_X_pow S)]
  have hrep_fac : ∀ i : ℕ,
      (1 + ∑' j : ℕ,
          fRep (i + 1) (j + 1) • (PowerSeries.X : PowerSeries S) ^ ((i + 1) * (j + 1))) *
        (1 - (PowerSeries.X : PowerSeries S) ^ (i + 1)) =
        1 + PowerSeries.C (t₀ - 1) * (PowerSeries.X : PowerSeries S) ^ (2 * (i + 1)) := by
    intro i
    let y : PowerSeries S := (PowerSeries.X : PowerSeries S) ^ (i + 1)
    have hy0 : y.constantCoeff = 0 := by simp [y]
    have hsum_y : Summable fun j : ℕ ↦ y ^ j :=
      PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero hy0
    have hsum_shift : Summable fun j : ℕ ↦ y ^ (j + 1) := (summable_nat_add_iff 1).mpr hsum_y
    have hgeom : (∑' j : ℕ, y ^ j) * (1 - y) = 1 :=
      PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hy0
    have hpow_eq : ∀ j : ℕ, y ^ (j + 1) = (PowerSeries.X : PowerSeries S) ^ ((i + 1) * (j + 1)) :=
      fun j ↦ by simp [y, pow_mul]
    have hsum_rep : Summable fun j : ℕ ↦ fRep (i + 1) (j + 1) • y ^ (j + 1) := by
      simpa [← hpow_eq] using Nat.Partition.summable_genFun_term fRep i
    simp_rw [← hpow_eq]
    have hsplit_rep :
        1 + ∑' j : ℕ, fRep (i + 1) (j + 1) • y ^ (j + 1) =
          (1 - PowerSeries.C t₀) * (1 + y) + PowerSeries.C t₀ * ∑' j : ℕ, y ^ j := by
      have h1 : (∑' j : ℕ, fRep (i + 1) (j + 1) • y ^ (j + 1)) =
          y + PowerSeries.C t₀ * ∑' j : ℕ, y ^ (j + 2) := by
        rw [hsum_rep.tsum_eq_zero_add]
        have hf0 : fRep (i + 1) 1 = 1 := by simp [fRep]
        have hf_succ : ∀ j : ℕ,
            fRep (i + 1) (j + 2) • y ^ (j + 2) = PowerSeries.C t₀ * y ^ (j + 2) := fun j ↦ by
          simp [fRep, PowerSeries.smul_eq_C_mul]
        simp_rw [show (0 + 1 : ℕ) = 1 from rfl, hf0, one_smul, pow_one, hf_succ]
        rw [((summable_nat_add_iff 2).mpr hsum_y).tsum_mul_left (PowerSeries.C t₀)]
      have h2 : ∑' j : ℕ, y ^ j = 1 + y + ∑' j : ℕ, y ^ (j + 2) := by
        rw [hsum_y.tsum_eq_zero_add, hsum_shift.tsum_eq_zero_add]
        simp [pow_zero, pow_one, add_assoc]
      have hsub : (∑' j : ℕ, fRep (i + 1) (j + 1) • y ^ (j + 1)) =
          y + PowerSeries.C t₀ * ((∑' j : ℕ, y ^ j) - (1 + y)) := by
        rw [h1, h2]; ring
      rw [hsub]; ring
    have hy2 : y ^ 2 = (PowerSeries.X : PowerSeries S) ^ (2 * (i + 1)) := by
      simp [y, ← pow_mul, mul_comm]
    calc (1 + ∑' j : ℕ, fRep (i + 1) (j + 1) • y ^ (j + 1)) * (1 - y)
        = ((1 - PowerSeries.C t₀) * (1 + y) + PowerSeries.C t₀ * ∑' j : ℕ, y ^ j) * (1 - y) := by
          rw [hsplit_rep]
      _ = (1 - PowerSeries.C t₀) * (1 - y ^ 2) +
            PowerSeries.C t₀ * ((∑' j : ℕ, y ^ j) * (1 - y)) := by ring
      _ = 1 + PowerSeries.C (t₀ - 1) * (PowerSeries.X : PowerSeries S) ^ (2 * (i + 1)) := by
          rw [hgeom, map_sub, map_one, hy2]; ring
  have heven_fac : ∀ i : ℕ,
      (1 + ∑' j : ℕ,
          fEven (i + 1) (j + 1) • (PowerSeries.X : PowerSeries S) ^ ((i + 1) * (j + 1))) *
        (1 - (PowerSeries.X : PowerSeries S) ^ (i + 1)) =
        if Even (i + 1) then
          1 + PowerSeries.C (t₀ - 1) * (PowerSeries.X : PowerSeries S) ^ (i + 1)
        else 1 := by
    intro i
    let y : PowerSeries S := (PowerSeries.X : PowerSeries S) ^ (i + 1)
    have hy0 : y.constantCoeff = 0 := by simp [y]
    have hsum_y : Summable fun j : ℕ ↦ y ^ j :=
      PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero hy0
    have hgeom : (∑' j : ℕ, y ^ j) * (1 - y) = 1 :=
      PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hy0
    have hpow_eq : ∀ j : ℕ, y ^ (j + 1) = (PowerSeries.X : PowerSeries S) ^ ((i + 1) * (j + 1)) :=
      fun j ↦ by simp [y, pow_mul]
    simp_rw [← hpow_eq]
    by_cases hev : Even (i + 1)
    · have hf : ∀ j : ℕ, fEven (i + 1) (j + 1) = t₀ := fun _ ↦ by simp [fEven, hev]
      simp_rw [hf, PowerSeries.smul_eq_C_mul]
      have hsplit : 1 + ∑' j : ℕ, PowerSeries.C t₀ * y ^ (j + 1) =
          (1 - PowerSeries.C t₀) + PowerSeries.C t₀ * ∑' j : ℕ, y ^ j := by
        rw [((summable_nat_add_iff 1).mpr hsum_y).tsum_mul_left (PowerSeries.C t₀),
          hsum_y.tsum_eq_zero_add, pow_zero]
        ring
      rw [hsplit, ite_eq_left_iff.mpr fun h ↦ absurd hev h]
      calc ((1 - PowerSeries.C t₀) + PowerSeries.C t₀ * ∑' j : ℕ, y ^ j) * (1 - y)
          = (1 - PowerSeries.C t₀) * (1 - y) +
              PowerSeries.C t₀ * ((∑' j : ℕ, y ^ j) * (1 - y)) := by ring
        _ = 1 + PowerSeries.C (t₀ - 1) * y := by rw [hgeom, map_sub, map_one]; ring
    · have hf : ∀ j : ℕ, fEven (i + 1) (j + 1) = 1 := fun _ ↦ by simp [fEven, hev]
      simp_rw [hf, one_smul]
      have hsplit : 1 + ∑' j : ℕ, y ^ (j + 1) = ∑' j : ℕ, y ^ j := by
        rw [hsum_y.tsum_eq_zero_add, pow_zero]
      rw [hsplit, ite_eq_right_iff.mpr fun h ↦ absurd h hev]
      exact hgeom
  simp_rw [hrep_fac, heven_fac]
  symm
  refine tprod_eq_tprod_of_ne_one_bij (fun m ↦ 2 * m.1 + 1) ?_ ?_ ?_
  · intro a b hab; dsimp only at hab; exact Subtype.ext (by omega)
  · intro i hi
    rw [Function.mem_mulSupport] at hi
    have hev : Even (i + 1) := by
      by_contra hnot
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hi
      exact hi rfl
    rcases hev with ⟨k, hk⟩
    have hkpos : 1 ≤ k := by omega
    refine ⟨⟨k - 1, ?_⟩, ?_⟩
    · rw [Function.mem_mulSupport]
      have heq : 2 * (k - 1 + 1) = i + 1 := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, hk⟩ h] at hi
      simpa [heq] using hi
    · dsimp only; omega
  · intro m
    have hev : Even (2 * m.1 + 1 + 1) := ⟨m.1 + 1, by omega⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
    congr 2

/-- **Wilf's identity, `eq:wilf` (`main.tex:842-844`)**: for every `m : ℕ` and any commutative
semiring `R`, $\sum_{\lambda \in \mathcal{P}_m} t^{\mathrm{rep}^*(\lambda)} =
\sum_{\lambda \in \mathcal{P}_m} t^{\mathrm{even}^*(\lambda)}$. -/
theorem sum_pow_repVal_eq_sum_pow_evenVal_partition {R : Type*} [CommSemiring R] (m : ℕ) (t : R) :
    ∑ p : Nat.Partition m, t ^ repVal p = ∑ p : Nat.Partition m, t ^ evenVal p := by
  have hZ : ∑ p : Nat.Partition m, (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) ^ repVal p =
      ∑ p : Nat.Partition m, (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) ^ evenVal p := by
    rw [← coeff_genFun_repVal, ← coeff_genFun_evenVal, genFun_repVal_eq_genFun_evenVal]
  let emb : MvPolynomial (Fin 1) ℕ →+* MvPolynomial (Fin 1) ℤ :=
    MvPolynomial.map (Nat.castRingHom ℤ)
  have hemb_inj : Function.Injective emb :=
    MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
  have hN : ∑ p : Nat.Partition m, (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℕ) ^ repVal p =
      ∑ p : Nat.Partition m, (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℕ) ^ evenVal p := by
    refine hemb_inj ?_
    simpa [emb] using hZ
  let ev : MvPolynomial (Fin 1) ℕ →+* R :=
    MvPolynomial.eval₂Hom (Nat.castRingHom R) (fun _ ↦ t)
  simpa [ev] using congrArg ev hN

/-! ### Concrete verification examples (`main.tex:518-521`, `n = 5`) -/

/-- Orbit examples from `main.tex:518-521` under $\tilde\phi = \tilde\phi_1$. -/
theorem tildePhiWord_one_examples :
    tildePhiWord 1 [false, false, true] = [false, true, true] ∧
    tildePhiWord 1 [false, true, true] = [false, false, true] ∧
    tildePhiWord 1 [false, true, false, true] = [false, false, false, true] ∧
    tildePhiWord 1 [false, false, false, true] = [false, true, true, true] ∧
    tildePhiWord 1 [false, true, true, true] = [false, false, true, true] ∧
    tildePhiWord 1 [false, false, true, true] = [false, true, false, true] ∧
    tildePhiWord 1 [false, false, false, false, true] = [false, true, true, true, true] ∧
    tildePhiWord 1 [false, true, true, true, true] = [false, false, true, true, true] ∧
    tildePhiWord 1 [false, false, true, true, true] = [false, true, false, true, true] ∧
    tildePhiWord 1 [false, true, false, true, true] = [false, false, false, false, true] ∧
    tildePhiWord 1 [false, true, false, false, true] = [false, false, false, true, true] ∧
    tildePhiWord 1 [false, false, false, true, true] = [false, true, true, false, true] ∧
    tildePhiWord 1 [false, true, true, false, true] = [false, false, true, false, true] ∧
    tildePhiWord 1 [false, false, true, false, true] = [false, true, false, false, true] := by
  simp only [tildePhiWord_false_false_cons, tildePhiWord_false_true_cons,
    tildePhiWord_pair_false_true, splitAtZeroCount_one_true, splitAtZeroCount_one_false,
    splitAtZeroCount_one_nil, tildePhiWord_nil, List.append_nil, List.nil_append,
    List.cons_append, and_self]

private def equivFun4Bool : (Fin 4 → Bool) ≃ Bool × Bool × Bool × Bool where
  toFun f := (f 0, f 1, f 2, f 3)
  invFun x i := match i with
    | ⟨0, _⟩ => x.1
    | ⟨1, _⟩ => x.2.1
    | ⟨2, _⟩ => x.2.2.1
    | ⟨3, _⟩ => x.2.2.2
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨a, b, c, d⟩; rfl

/-- Concrete verification of `eq:lxy2` at `n = 5` (`main.tex:849-918`, Fig. `par:peri2`). -/
theorem sum_pow_repVal_H_five {R : Type*} [CommSemiring R] (t : R) :
    ∑ lam ∈ H 5, t ^ repVal lam.2 = 5 + 10 * t + t ^ 2 := by
  rw [← Finset.sum_coe_sort (H 5)]
  rw [Fintype.sum_equiv (equivLambdaSeq 5) _
      (fun w : LambdaSeq 5 ↦ t ^ seqRepVal w.1)
      fun lam ↦ by rw [repVal_eq_seqRepVal lam]]
  rw [Fintype.sum_equiv (lambdaSeqEquivFun 5 (by omega)) _
      (fun f : Fin 4 → Bool ↦ t ^ seqRepVal (false :: List.ofFn f ++ [true]))
      fun w ↦ by
        rw [← Equiv.symm_apply_apply (lambdaSeqEquivFun 5 (by omega)) w,
          lambdaSeqEquivFun_symm_apply_val, Equiv.symm_apply_apply]]
  rw [Fintype.sum_equiv equivFun4Bool _
      (fun x : Bool × Bool × Bool × Bool ↦
        t ^ seqRepVal [false, x.1, x.2.1, x.2.2.1, x.2.2.2, true])
      fun f ↦ by simp [equivFun4Bool, List.ofFn_succ]]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, seqRepVal_def, wordToInc_cons_false,
    wordToInc_cons_true, wordToInc_nil, Nat.zero_add]
  have h00 : ([5] : List ℕ).toFinset.filter (fun a ↦ 2 ≤ ([5] : List ℕ).count a) = ∅ := by decide
  have h01 : ([4, 4] : List ℕ).toFinset.filter (fun a ↦ 2 ≤ ([4, 4] : List ℕ).count a) = {4} := by
    decide
  have h02 : ([3, 4] : List ℕ).toFinset.filter (fun a ↦ 2 ≤ ([3, 4] : List ℕ).count a) = ∅ := by
    decide
  have h03 : ([3, 3, 3] : List ℕ).toFinset.filter (fun a ↦ 2 ≤ ([3, 3, 3] : List ℕ).count a) =
      {3} := by decide
  have h04 : ([2, 4] : List ℕ).toFinset.filter (fun a ↦ 2 ≤ ([2, 4] : List ℕ).count a) = ∅ := by
    decide
  have h05 : ([2, 3, 3] : List ℕ).toFinset.filter (fun a ↦ 2 ≤ ([2, 3, 3] : List ℕ).count a) =
      {3} := by decide
  have h06 : ([2, 2, 3] : List ℕ).toFinset.filter (fun a ↦ 2 ≤ ([2, 2, 3] : List ℕ).count a) =
      {2} := by decide
  have h07 : ([2, 2, 2, 2] : List ℕ).toFinset.filter
      (fun a ↦ 2 ≤ ([2, 2, 2, 2] : List ℕ).count a) = {2} := by decide
  have h08 : ([1, 4] : List ℕ).toFinset.filter (fun a ↦ 2 ≤ ([1, 4] : List ℕ).count a) = ∅ := by
    decide
  have h09 : ([1, 3, 3] : List ℕ).toFinset.filter (fun a ↦ 2 ≤ ([1, 3, 3] : List ℕ).count a) =
      {3} := by decide
  have h10 : ([1, 2, 3] : List ℕ).toFinset.filter (fun a ↦ 2 ≤ ([1, 2, 3] : List ℕ).count a) =
      ∅ := by decide
  have h11 : ([1, 2, 2, 2] : List ℕ).toFinset.filter
      (fun a ↦ 2 ≤ ([1, 2, 2, 2] : List ℕ).count a) = {2} := by decide
  have h12 : ([1, 1, 3] : List ℕ).toFinset.filter (fun a ↦ 2 ≤ ([1, 1, 3] : List ℕ).count a) =
      {1} := by decide
  have h13 : ([1, 1, 2, 2] : List ℕ).toFinset.filter
      (fun a ↦ 2 ≤ ([1, 1, 2, 2] : List ℕ).count a) = {1, 2} := by decide
  have h14 : ([1, 1, 1, 2] : List ℕ).toFinset.filter
      (fun a ↦ 2 ≤ ([1, 1, 1, 2] : List ℕ).count a) = {1} := by decide
  have h15 : ([1, 1, 1, 1, 1] : List ℕ).toFinset.filter
      (fun a ↦ 2 ≤ ([1, 1, 1, 1, 1] : List ℕ).count a) = {1} := by decide
  simp only [h00, h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14, h15,
    Finset.card_empty, Finset.card_singleton]
  have h2 : ({1, 2} : Finset ℕ).card = 2 := by decide
  rw [h2]
  ring

theorem sum_pow_evenVal_H_five {R : Type*} [CommSemiring R] (t : R) :
    ∑ lam ∈ H 5, t ^ evenVal lam.2 = 5 + 10 * t + t ^ 2 := by
  rw [← sum_pow_repVal_eq_sum_pow_evenVal_H 5 t]
  exact sum_pow_repVal_H_five t

/-- Figure `01rep` (`main.tex:493`): the partition $\lambda = (6, 3, 3, 1) \in \mathcal{H}_9$
maps to the 01-sequence `0100110001`. -/
theorem fig_01rep_example :
    let lam := ofPosSortedList [6, 3, 3, 1] (by decide)
    ∃ h : lam ∈ H 9,
      partsList lam.2 = [6, 3, 3, 1] ∧
      partsToWord (partsList lam.2) =
        [false, true, false, false, true, true, false, false, false, true] ∧
      (equivLambdaSeq 9 ⟨lam, h⟩).1 =
        [false, true, false, false, true, true, false, false, false, true] := by
  intro lam
  have hL : partsList lam.2 = [6, 3, 3, 1] :=
    partsList_ofPosSortedList [6, 3, 3, 1] (by decide) (by decide)
  have hmem : lam ∈ H 9 := by
    rw [mem_H_iff (by omega), perimeter_def, ← headD_partsList lam.2, ← length_partsList lam.2,
      hL]
    decide
  have hw : partsToWord (partsList lam.2) =
      [false, true, false, false, true, true, false, false, false, true] := by
    rw [hL, partsToWord_def]
    simp
  refine ⟨hmem, hL, hw, ?_⟩
  rw [equivLambdaSeq_apply_val]
  exact hw

/-- Counterexample to the misprint at `main.tex:525` in the proof of Theorem `thm:bij`: applying
$\tilde\phi$ instead of $\tilde\phi^{-1}$ to $0 w_2 \cdots w_n$ on `w = 01101` yields `00001`
(whose $\tilde\phi$-image is `01111 ≠ 01101`), whereas `tildePhiInvWord 1` gives `00011` with
`tildePhiWord 1 [false, false, false, true, true] = [false, true, true, false, true]`. -/
theorem tildePhiInv_misprint_disproof :
    let w := [false, true, true, false, true]
    let misprintedImg := match tildePhiWord 1 [false, true, false, true] with
      | b :: r => b :: false :: r
      | [] => []
    misprintedImg = [false, false, false, false, true] ∧
      tildePhiWord 1 misprintedImg ≠ w ∧
      tildePhiInvWord 1 w = [false, false, false, true, true] ∧
      tildePhiWord 1 [false, false, false, true, true] = w := by
  intro w misprintedImg
  have h1 : tildePhiWord 1 [false, true, false, true] = [false, false, false, true] :=
    tildePhiWord_one_examples.2.2.1
  have hmis : misprintedImg = [false, false, false, false, true] := by
    dsimp only [misprintedImg]
    rw [h1]
  have himg : tildePhiWord 1 misprintedImg = [false, true, true, true, true] := by
    rw [hmis]
    exact tildePhiWord_one_examples.2.2.2.2.2.2.1
  have hne : tildePhiWord 1 misprintedImg ≠ w := by
    rw [himg]
    decide
  have hgood : tildePhiWord 1 [false, false, false, true, true] = w :=
    tildePhiWord_one_examples.2.2.2.2.2.2.2.2.2.2.2.1
  have hinv : tildePhiInvWord 1 w = [false, false, false, true, true] := by
    rw [← hgood, tildePhiInvWord_tildePhiWord le_rfl]
  exact ⟨hmis, hne, hinv, hgood⟩

/-- Concrete verification of `eq:multi_even` at `n = 5` (`main.tex:258-261`, Fig. `par:peri`):
$\sum_{\lambda \in \mathcal{H}_5} t^{\mathrm{rep}(\lambda)} = 5 + 5t + 4t^2 + t^3 + t^4$. -/
theorem sum_pow_rep_H_five {R : Type*} [CommSemiring R] (t : R) :
    ∑ lam ∈ H 5, t ^ rep lam.2 = 5 + 5 * t + 4 * t ^ 2 + t ^ 3 + t ^ 4 := by
  rw [← Finset.sum_coe_sort (H 5)]
  rw [Fintype.sum_equiv (equivLambdaSeq 5) _
      (fun w : LambdaSeq 5 ↦ t ^ seqRep w.1)
      fun lam ↦ by rw [rep_eq_seqRep lam]]
  rw [Fintype.sum_equiv (lambdaSeqEquivFun 5 (by omega)) _
      (fun f : Fin 4 → Bool ↦ t ^ seqRep (false :: List.ofFn f ++ [true]))
      fun w ↦ by
        rw [← Equiv.symm_apply_apply (lambdaSeqEquivFun 5 (by omega)) w,
          lambdaSeqEquivFun_symm_apply_val, Equiv.symm_apply_apply]]
  rw [Fintype.sum_equiv equivFun4Bool _
      (fun x : Bool × Bool × Bool × Bool ↦
        t ^ seqRep [false, x.1, x.2.1, x.2.2.1, x.2.2.2, true])
      fun f ↦ by simp [equivFun4Bool, List.ofFn_succ]]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, seqRep_eq_listBoolRep,
    listBoolRep_cons_cons, listBoolRep_singleton]
  norm_num
  ring

theorem sum_pow_evenCount_H_five {R : Type*} [CommSemiring R] (t : R) :
    ∑ lam ∈ H 5, t ^ evenCount lam.2 = 5 + 5 * t + 4 * t ^ 2 + t ^ 3 + t ^ 4 := by
  rw [← sum_pow_rep_eq_sum_pow_evenCount_bijective t]
  exact sum_pow_rep_H_five t

end Papers.arxiv_2204_02879
