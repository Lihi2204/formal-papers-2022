module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2208_12543.XSLPMachineStream
import Papers.arxiv_2208_12543.XSLPMachineFwdCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithmic Universal Ordered Trees (Lemmas 11 & 12)

This module provides:
1. **`universalTree2`**: a degree-`≥ 2` variant of the Jurdziński–Lazić / Czerwiński et al.
   universal ordered tree `U_{n, k}` with no degree-1 internal nodes, exact depth `k`,
   `≤ 8 * 4 ^ k * n ^ 2` leaves, and Lemma 12 child allocation
   (`universalTree2_stronger_embedding`).
2. **Algorithmic Lemma 11 (`lem:universal-tree`)**: `computableInPL_universalTree` and
   `computableInPL_universalTree2`, emitting `encOrderedTree (universalTree n k)` and
   `encOrderedTree (universalTree2 n k)` in deterministic `O(k + log n)` space via an explicit
   DFS stack of `≤ 2 * k + log₂ n + 2` 3-bit frames.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

public section

/-! ### Degree-`≥ 2` universal ordered tree `universalTree2` -/

/-- Recursive children of the degree-`≥ 2` universal ordered tree `universalTree2 n k`:
identical to `universalTreeChildren n k` except that the `n = 1` base case duplicates the
single child so every internal node has at least `2` children. -/
@[expose] def universalTree2Children (n k : ℕ) : List OrderedTree :=
  if k ≤ 1 ∨ n = 0 then []
  else if n = 1 then
    [.node (universalTree2Children 1 (k - 1)), .node (universalTree2Children 1 (k - 1))]
  else
    universalTree2Children (n / 2) k ++
    [.node (universalTree2Children n (k - 1))] ++
    universalTree2Children (n / 2) k
termination_by (k, n)
decreasing_by
  · left; omega
  · right; exact Nat.div_lt_self (by omega) (by norm_num)
  · left; omega

/-- The degree-`≥ 2` universal ordered tree `U^{(2)}_{n, k}`: depth `k`, no degree-1 internal
nodes, `≤ 8 * 4 ^ k * n ^ 2` leaves, embedding `U_{n, k}`. -/
@[expose] def universalTree2 (n k : ℕ) : OrderedTree :=
  .node (universalTree2Children n k)

theorem universalTree2_eq (n k : ℕ) :
    universalTree2 n k = (.node (universalTree2Children n k)) := rfl

theorem universalTree2Children_eq_nil_of_le_one {n k : ℕ} (hk : k ≤ 1) :
    universalTree2Children n k = [] := by
  conv_lhs => unfold universalTree2Children
  simp [hk]

theorem universalTree2Children_eq_nil_of_zero {k : ℕ} :
    universalTree2Children 0 k = [] := by
  conv_lhs => unfold universalTree2Children
  simp

theorem universalTree2Children_one {k : ℕ} (hk : 2 ≤ k) :
    universalTree2Children 1 k = [universalTree2 1 (k - 1), universalTree2 1 (k - 1)] := by
  conv_lhs => unfold universalTree2Children
  have h1 : ¬ (k ≤ 1) := by omega
  simp [h1, universalTree2]

theorem universalTree2Children_step {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    universalTree2Children n k =
      universalTree2Children (n / 2) k ++ [universalTree2 n (k - 1)] ++
        universalTree2Children (n / 2) k := by
  conv_lhs => unfold universalTree2Children
  have h1 : ¬ (k ≤ 1 ∨ n = 0) := by omega
  have h2 : n ≠ 1 := by omega
  simp [h1, h2, universalTree2]

/-- Every internal node of `universalTree2 n k` (`n ≥ 1, k ≥ 2`) has `3 * 2 ^ Nat.log2 n - 1 ≥ 2`
children. -/
theorem universalTree2Children_length {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    (universalTree2Children n k).length = 3 * 2 ^ Nat.log2 n - 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; rw [universalTree2Children_one hk]; simp
    · have hn2 : 2 ≤ n := by omega
      have hdiv_pos : 1 ≤ n / 2 := by omega
      have hdiv_lt : n / 2 < n := Nat.div_lt_self (by omega) (by norm_num)
      rw [universalTree2Children_step hn2 hk, List.length_append, List.length_append,
        List.length_singleton, ih (n / 2) hdiv_lt hdiv_pos]
      have hlog : Nat.log2 n = Nat.log2 (n / 2) + 1 := by
        rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.log_div_base]
        have : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
        omega
      have hpow : 2 ^ Nat.log2 n = 2 * 2 ^ Nat.log2 (n / 2) := by rw [hlog, pow_succ]; ring
      have hpos : 1 ≤ 2 ^ Nat.log2 (n / 2) := Nat.two_pow_pos _
      omega

theorem two_le_universalTree2Children_length {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    2 ≤ (universalTree2Children n k).length := by
  rw [universalTree2Children_length hn hk]
  have : 1 ≤ 2 ^ Nat.log2 n := Nat.two_pow_pos _
  omega

/-- Parameter `n'` of the `j`-th child of `universalTree2 n k` (for `n ≥ 1, k ≥ 2`), depending
only on `n` and `j`. -/
@[expose] def utree2ChildParam (n j : ℕ) : ℕ :=
  if h : n ≤ 1 then 1
  else
    let half := 3 * 2 ^ Nat.log2 (n / 2) - 1
    if j < half then utree2ChildParam (n / 2) j
    else if j = half then n
    else utree2ChildParam (n / 2) (j - half - 1)
termination_by n
decreasing_by
  all_goals exact Nat.div_lt_self (by omega) (by norm_num)

theorem utree2ChildParam_spec {n k j : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hj : j < (universalTree2Children n k).length) :
    (universalTree2Children n k)[j] = universalTree2 (utree2ChildParam n j) (k - 1) ∧
    1 ≤ utree2ChildParam n j ∧ utree2ChildParam n j ≤ n := by
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      have hlen : (universalTree2Children 1 k).length = 2 := by
        rw [universalTree2Children_one hk]; rfl
      have hpar : utree2ChildParam 1 j = 1 := by unfold utree2ChildParam; simp
      rw [hpar]
      refine ⟨?_, le_rfl, le_rfl⟩
      have h01 : j = 0 ∨ j = 1 := by omega
      rcases h01 with rfl | rfl <;> simp [universalTree2Children_one hk]
    · have hn2 : 2 ≤ n := by omega
      have hdiv_pos : 1 ≤ n / 2 := by omega
      have hdiv_lt : n / 2 < n := Nat.div_lt_self (by omega) (by norm_num)
      have hstep := universalTree2Children_step hn2 hk
      set half := 3 * 2 ^ Nat.log2 (n / 2) - 1
      have hhalf_eq : (universalTree2Children (n / 2) k).length = half :=
        universalTree2Children_length hdiv_pos hk
      have hlen_tot : (universalTree2Children n k).length = half + 1 + half := by
        rw [hstep, List.length_append, List.length_append, List.length_singleton, hhalf_eq]
      have hpar_eq : utree2ChildParam n j =
          if j < half then utree2ChildParam (n / 2) j
          else if j = half then n
          else utree2ChildParam (n / 2) (j - half - 1) := by
        conv_lhs => unfold utree2ChildParam
        simp [show ¬ n ≤ 1 by omega, half]
      rw [hpar_eq]
      by_cases hjL : j < half
      · simp only [hjL, ↓reduceIte]
        have ⟨h1, h2, h3⟩ := ih (n / 2) hdiv_lt hdiv_pos (j := j) (by rw [hhalf_eq]; exact hjL)
        refine ⟨?_, h2, h3.trans (Nat.div_le_self n 2)⟩
        have hget : (universalTree2Children n k)[j] =
            (universalTree2Children (n / 2) k)[j]'(by omega) := by
          simp only [hstep, List.append_assoc]
          exact List.getElem_append_left (by omega)
        exact hget.trans h1
      · simp only [hjL, ↓reduceIte]
        by_cases hjM : j = half
        · simp only [hjM, ↓reduceIte]
          refine ⟨?_, hn, le_rfl⟩
          simp only [hstep, List.append_assoc]
          rw [List.getElem_append_right (by omega)]
          simp [hhalf_eq]
        · simp only [hjM, ↓reduceIte]
          have ⟨h1, h2, h3⟩ := ih (n / 2) hdiv_lt hdiv_pos (j := j - half - 1) (by omega)
          refine ⟨?_, h2, h3.trans (Nat.div_le_self n 2)⟩
          have hget : (universalTree2Children n k)[j] =
              (universalTree2Children (n / 2) k)[j - half - 1]'(by omega) := by
            simp only [hstep]
            rw [List.getElem_append_right (by simp [hhalf_eq]; omega)]
            congr 1; simp [hhalf_eq]; omega
          exact hget.trans h1

/-- Depth of `universalTree2 n k` equals `k` for all `n ≥ 1, k ≥ 1`. -/
theorem universalTree2_depth {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (universalTree2 n k).depth = k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [universalTree2, universalTree2Children_eq_nil_of_le_one,
      OrderedTree.depth_nil]
    · have hk2 : 2 ≤ k + 1 := by omega
      have hne : (universalTree2Children n (k + 1)).length ≥ 2 :=
        two_le_universalTree2Children_length hn hk2
      have hle : (universalTree2 n (k + 1)).depth ≤ k + 1 := by
        rw [universalTree2, OrderedTree.depth_node_le_iff (by omega)]
        intro c hc
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        obtain ⟨heq, h1, _⟩ := utree2ChildParam_spec hn hk2 hj
        rw [heq, Nat.add_sub_cancel, ih h1 (by omega)]
      have hge : k + 1 ≤ (universalTree2 n (k + 1)).depth := by
        have hmem : (universalTree2Children n (k + 1))[0]'(by omega) ∈
            universalTree2Children n (k + 1) := List.getElem_mem _
        have hlt := OrderedTree.depth_lt_of_mem_children hmem
        obtain ⟨heq, h1, _⟩ := utree2ChildParam_spec hn hk2 (by omega : 0 < _)
        rw [heq, Nat.add_sub_cancel, ih h1 (by omega)] at hlt
        change _ < (universalTree2 n (k + 1)).depth at hlt
        omega
      omega

theorem universalTree2_numLeaves_le_mul {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (universalTree2 n k).numLeaves ≤ 2 ^ (k - 1) * (OrderedTree.universalTree n k).numLeaves := by
  induction k generalizing n with
  | zero => omega
  | succ k ihk =>
    by_cases hk0 : k = 0
    · subst hk0
      simp [universalTree2, universalTree2Children_eq_nil_of_le_one,
        OrderedTree.universalTree_eq, OrderedTree.universalTreeChildren_eq_nil_of_le_one,
        OrderedTree.numLeaves_nil]
    · have hk2 : 2 ≤ k + 1 := by omega
      induction n using Nat.strong_induction_on with
      | ind n ihn =>
        by_cases hn1 : n = 1
        · subst hn1
          have h1 := OrderedTree.universalTreeChildren_one hk2
          have h2 := universalTree2Children_one hk2
          have hl1 : (OrderedTree.universalTree 1 (k + 1)).numLeaves =
              (OrderedTree.universalTree 1 k).numLeaves := by
            rw [OrderedTree.universalTree_eq,
              OrderedTree.numLeaves_node_of_ne_nil (by rw [h1]; simp), h1]
            simp
          have hl2 : (universalTree2 1 (k + 1)).numLeaves =
              2 * (universalTree2 1 k).numLeaves := by
            rw [universalTree2, OrderedTree.numLeaves_node_of_ne_nil (by rw [h2]; simp), h2]
            simp; omega
          rw [hl1, hl2, Nat.add_sub_cancel]
          have hih := ihk le_rfl (by omega)
          have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            ring
          rw [hpow, mul_assoc]
          exact Nat.mul_le_mul_left 2 hih
        · have hn2 : 2 ≤ n := by omega
          have hdiv_lt : n / 2 < n := Nat.div_lt_self (by omega) (by norm_num)
          have hdiv_pos : 1 ≤ n / 2 := by omega
          have hne1 : OrderedTree.universalTreeChildren n (k + 1) ≠ [] := by
            rw [OrderedTree.universalTreeChildren_step hn2 hk2]; simp
          have hne1' : OrderedTree.universalTreeChildren (n / 2) (k + 1) ≠ [] := by
            have := OrderedTree.universalTree_depth hdiv_pos (by omega : 1 ≤ k + 1)
            intro hnil
            rw [OrderedTree.universalTree_eq, hnil] at this
            simp [OrderedTree.depth_nil] at this
            omega
          have hne2 : universalTree2Children n (k + 1) ≠ [] := by
            rw [universalTree2Children_step hn2 hk2]; simp
          have hne2' : universalTree2Children (n / 2) (k + 1) ≠ [] := by
            have := two_le_universalTree2Children_length hdiv_pos hk2
            intro hnil; simp [hnil] at this
          have hstep1 : (OrderedTree.universalTree n (k + 1)).numLeaves =
              2 * (OrderedTree.universalTree (n / 2) (k + 1)).numLeaves +
                (OrderedTree.universalTree n k).numLeaves := by
            rw [OrderedTree.universalTree_eq, OrderedTree.numLeaves_node_of_ne_nil hne1,
              OrderedTree.universalTreeChildren_step hn2 hk2]
            simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
              List.sum_cons, List.sum_nil, add_zero, Nat.add_sub_cancel]
            have hh : (OrderedTree.universalTree (n / 2) (k + 1)).numLeaves =
                ((OrderedTree.universalTreeChildren (n / 2) (k + 1)).map
                  OrderedTree.numLeaves).sum :=
              OrderedTree.numLeaves_node_of_ne_nil hne1'
            rw [← hh]; ring
          have hstep2 : (universalTree2 n (k + 1)).numLeaves =
              2 * (universalTree2 (n / 2) (k + 1)).numLeaves +
                (universalTree2 n k).numLeaves := by
            rw [universalTree2, OrderedTree.numLeaves_node_of_ne_nil hne2,
              universalTree2Children_step hn2 hk2]
            simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
              List.sum_cons, List.sum_nil, add_zero, Nat.add_sub_cancel]
            have hh : (universalTree2 (n / 2) (k + 1)).numLeaves =
                ((universalTree2Children (n / 2) (k + 1)).map OrderedTree.numLeaves).sum :=
              OrderedTree.numLeaves_node_of_ne_nil hne2'
            rw [← hh]; ring
          rw [hstep1, hstep2, Nat.add_sub_cancel]
          have hA := ihn (n / 2) hdiv_lt hdiv_pos
          rw [Nat.add_sub_cancel] at hA
          have hB := ihk hn (by omega)
          have hpow_le : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          have hB' : (universalTree2 n k).numLeaves ≤
              2 ^ k * (OrderedTree.universalTree n k).numLeaves :=
            hB.trans (Nat.mul_le_mul_right _ hpow_le)
          calc 2 * (universalTree2 (n / 2) (k + 1)).numLeaves + (universalTree2 n k).numLeaves
              ≤ 2 * (2 ^ k * (OrderedTree.universalTree (n / 2) (k + 1)).numLeaves) +
                  2 ^ k * (OrderedTree.universalTree n k).numLeaves :=
                Nat.add_le_add (Nat.mul_le_mul_left 2 hA) hB'
            _ = 2 ^ k * (2 * (OrderedTree.universalTree (n / 2) (k + 1)).numLeaves +
                  (OrderedTree.universalTree n k).numLeaves) := by ring

/-- Leaf-count upper bound for `universalTree2 n k`: at most `8 * 4 ^ k * n ^ 2`. -/
theorem universalTree2_numLeaves_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (universalTree2 n k).numLeaves ≤ 8 * 4 ^ k * n ^ 2 := by
  have h1 := universalTree2_numLeaves_le_mul hn hk
  have h2 := OrderedTree.universalTree_numLeaves_le_two_pow_mul_sq hn hk
  have hpow : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ k * 2 ^ k = 4 ^ k := by
    rw [← mul_pow]; norm_num
  calc (universalTree2 n k).numLeaves
      ≤ 2 ^ (k - 1) * (OrderedTree.universalTree n k).numLeaves := h1
    _ ≤ 2 ^ k * (8 * 2 ^ k * n ^ 2) := Nat.mul_le_mul hpow h2
    _ = 8 * (2 ^ k * 2 ^ k) * n ^ 2 := by ring
    _ = 8 * 4 ^ k * n ^ 2 := by rw [h4]

private theorem split_list_around_half_ut2 {n : ℕ} {ns : List ℕ}
    (hsum : ns.sum ≤ n) :
    ns.sum ≤ n / 2 ∨
    ∃ (l r : List ℕ) (m : ℕ), ns = l ++ [m] ++ r ∧
      l.sum ≤ n / 2 ∧ m ≤ n ∧ r.sum ≤ n / 2 := by
  by_cases hle : ns.sum ≤ n / 2
  · exact Or.inl hle
  · right
    suffices hgen : ∀ (ys : List ℕ) (acc : ℕ), acc ≤ n / 2 → acc + ys.sum > n / 2 →
        acc + ys.sum ≤ n →
        ∃ (l r : List ℕ) (m : ℕ), ys = l ++ [m] ++ r ∧
          acc + l.sum ≤ n / 2 ∧ m ≤ n ∧ r.sum ≤ n / 2 by
      obtain ⟨l, r, m, heq, hl, hm, hr⟩ := hgen ns 0 (Nat.zero_le _)
        (by omega) (by simpa using hsum)
      exact ⟨l, r, m, heq, by simpa using hl, hm, hr⟩
    intro ys
    induction ys with
    | nil => intro acc h1 h2 _; simp at h2; omega
    | cons y ys' ihy =>
      intro acc hacc hgt hle'
      by_cases hstep : acc + y ≤ n / 2
      · obtain ⟨l, r, m, heq, hl, hm, hr⟩ := ihy (acc + y) hstep
          (by simp only [List.sum_cons] at hgt; omega)
          (by simp only [List.sum_cons] at hle'; omega)
        refine ⟨y :: l, r, m, by simp [heq], ?_, hm, hr⟩
        simp only [List.sum_cons]; omega
      · refine ⟨[], ys', y, by simp, by simpa using hacc, ?_, ?_⟩
        · simp only [List.sum_cons] at hle'; omega
        · simp only [List.sum_cons] at hle'; omega

/-- **Lemma 12 (`lem:stronger-embedding`) for `universalTree2`**: for `n ≥ 1, k ≥ 2` and any
list `ns` of positive integers with `ns.sum ≤ n`, there is a strictly monotone index map into
the children of `universalTree2 n k` whose target subtrees have size parameter `n'_i ≥ ns[i]`. -/
theorem universalTree2_stronger_embedding {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (ns : List ℕ) (hpos : ∀ x ∈ ns, 1 ≤ x) (hsum : ns.sum ≤ n) :
    ∃ (f : Fin ns.length → Fin (universalTree2Children n k).length), StrictMono f ∧
      ∀ i : Fin ns.length, ∃ n' : ℕ, ns[i.1] ≤ n' ∧ n' ≤ n ∧
        (universalTree2Children n k)[(f i).1] = universalTree2 n' (k - 1) := by
  induction n using Nat.strong_induction_on generalizing ns with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      have hch1 := universalTree2Children_one hk
      have hlen1 : (universalTree2Children 1 k).length = 2 := by rw [hch1]; rfl
      cases ns with
      | nil => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      | cons x xs =>
        have hx1 : 1 ≤ x := hpos x (List.mem_cons_self ..)
        cases xs with
        | nil =>
          refine ⟨fun _ => ⟨0, by omega⟩, fun i j hij => ?_, fun i => ⟨1, ?_, le_rfl, ?_⟩⟩
          · have hi : i.1 < 1 := i.2
            have hj : j.1 < 1 := j.2
            have hlt : i.1 < j.1 := hij
            omega
          · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
            have hi : i.1 = 0 := by have := i.2; change i.1 < 1 at this; omega
            simp only [hi, List.getElem_cons_zero]
            exact hsum
          · simp [hch1]
        | cons y ys =>
          have hy1 : 1 ≤ y := hpos y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          simp only [List.sum_cons] at hsum
          omega
    · have hn2 : 2 ≤ n := by omega
      have hdiv_lt : n / 2 < n := Nat.div_lt_self (by omega) (by norm_num)
      have hdiv_pos : 1 ≤ n / 2 := by omega
      have hstep := universalTree2Children_step hn2 hk
      set L := universalTree2Children (n / 2) k
      set M := universalTree2 n (k - 1)
      have hlen_step : (universalTree2Children n k).length = L.length + 1 + L.length := by
        rw [hstep]; simp only [L, List.length_append, List.length_singleton]
      rcases split_list_around_half_ut2 hsum with hle | ⟨l, r, m, hns_eq, hl, hm, hr⟩
      · obtain ⟨f, hmono, hf⟩ := ih (n / 2) hdiv_lt hdiv_pos ns hpos hle
        refine ⟨fun i => ⟨(f i).1, by
            rw [hlen_step]; have hlt : (f i).1 < L.length := (f i).2; omega⟩,
          fun i j hij => hmono hij, fun i => ?_⟩
        obtain ⟨n', h1, h2, h3⟩ := hf i
        refine ⟨n', h1, h2.trans (Nat.div_le_self n 2), ?_⟩
        have hidx : (universalTree2Children n k)[(f i).1]'(by
              rw [hlen_step]; have hlt : (f i).1 < L.length := (f i).2; omega) =
            L[(f i).1]'(f i).2 := by
          simp only [hstep, L, List.append_assoc]
          exact List.getElem_append_left (f i).2
        exact hidx.trans h3
      · have hl_pos : ∀ x ∈ l, 1 ≤ x := fun x hx =>
          hpos x (by rw [hns_eq]; simp [hx])
        have hr_pos : ∀ x ∈ r, 1 ≤ x := fun x hx =>
          hpos x (by rw [hns_eq]; simp [hx])
        obtain ⟨fl, hmonol, hfl⟩ := ih (n / 2) hdiv_lt hdiv_pos l hl_pos hl
        obtain ⟨fr, hmonor, hfr⟩ := ih (n / 2) hdiv_lt hdiv_pos r hr_pos hr
        have hns_len : ns.length = l.length + 1 + r.length := by
          rw [hns_eq]; simp only [List.length_append, List.length_singleton]
        let f : Fin ns.length → Fin (universalTree2Children n k).length := fun i =>
          if h1 : i.1 < l.length then
            ⟨(fl ⟨i.1, h1⟩).1, by
              rw [hlen_step]; have hlt : (fl ⟨i.1, h1⟩).1 < L.length := (fl ⟨i.1, h1⟩).2; omega⟩
          else if h2 : i.1 = l.length then
            ⟨L.length, by rw [hlen_step]; omega⟩
          else
            ⟨L.length + 1 + (fr ⟨i.1 - (l.length + 1), by omega⟩).1, by
              rw [hlen_step]
              have hlt : (fr ⟨i.1 - (l.length + 1), by omega⟩).1 < L.length :=
                (fr ⟨i.1 - (l.length + 1), by omega⟩).2
              omega⟩
        refine ⟨f, ?_, ?_⟩
        · intro i j hij
          dsimp only [f]
          split_ifs with hi1 hj1 hj2 hj1' hj2' hj1'' hj2''
          · exact hmonol (show (⟨i.1, hi1⟩ : Fin l.length) < ⟨j.1, hj1⟩ from hij)
          · exact (fl ⟨i.1, hi1⟩).2
          · change (fl ⟨i.1, hi1⟩).1 < L.length + 1 + (fr _).1
            have hlt : (fl ⟨i.1, hi1⟩).1 < L.length := (fl ⟨i.1, hi1⟩).2
            omega
          · omega
          · omega
          · change L.length < L.length + 1 + (fr _).1; omega
          · omega
          · omega
          · have hlt : (⟨i.1 - (l.length + 1), by omega⟩ : Fin r.length) <
                ⟨j.1 - (l.length + 1), by omega⟩ := by
              change i.1 - (l.length + 1) < j.1 - (l.length + 1); omega
            have := hmonor hlt
            change L.length + 1 + (fr _).1 < L.length + 1 + (fr _).1
            omega
        · intro i
          dsimp only [f]
          split_ifs with h1 h2
          · obtain ⟨n', hn1', hn2', h3⟩ := hfl ⟨i.1, h1⟩
            refine ⟨n', ?_, hn2'.trans (Nat.div_le_self n 2), ?_⟩
            · have hns_i : ns[i.1] = l[i.1]'h1 := by
                simp only [hns_eq, List.append_assoc]
                exact List.getElem_append_left h1
              rw [hns_i]; exact hn1'
            · have hidx : (universalTree2Children n k)[(fl ⟨i.1, h1⟩).1]'(by
                  rw [hlen_step]; have hlt : (fl ⟨i.1, h1⟩).1 < L.length := (fl ⟨i.1, h1⟩).2
                  omega) =
                  L[(fl ⟨i.1, h1⟩).1]'(fl ⟨i.1, h1⟩).2 := by
                simp only [hstep, L, List.append_assoc]
                exact List.getElem_append_left (fl ⟨i.1, h1⟩).2
              exact hidx.trans h3
          · refine ⟨n, ?_, le_rfl, ?_⟩
            · have hns_i : ns[i.1] = m := by
                simp only [hns_eq, List.append_assoc]
                rw [List.getElem_append_right (by omega : l.length ≤ i.1)]
                simp [h2]
              rw [hns_i]; exact hm
            · simp only [hstep, L, M, List.append_assoc]
              rw [List.getElem_append_right le_rfl]
              simp
          · set j : Fin r.length := ⟨i.1 - (l.length + 1), by omega⟩
            obtain ⟨n', hn1', hn2', h3⟩ := hfr j
            refine ⟨n', ?_, hn2'.trans (Nat.div_le_self n 2), ?_⟩
            · have hns_i : ns[i.1] = r[j.1]'j.2 := by
                simp only [hns_eq]
                rw [List.getElem_append_right
                  (by simp only [List.length_append, List.length_singleton]; omega)]
                simp [j]
              rw [hns_i]; exact hn1'
            · simp only [hstep, L]
              rw [List.getElem_append_right
                (by simp only [List.length_append, List.length_singleton]; omega)]
              have heq_idx : L.length + 1 + (fr j).1 - (L ++ [M]).length = (fr j).1 := by
                simp only [List.length_append, List.length_singleton]; omega
              simpa [heq_idx] using h3

/-- **Universality of `universalTree2`**: every ordered tree of depth `≤ k` with `≤ n` leaves
embeds into `universalTree2 n k`. -/
theorem universalTree2_universal {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {T : OrderedTree} (hd : T.depth ≤ k) (hl : T.numLeaves ≤ n) :
    T.Embeds (universalTree2 n k) := by
  induction k generalizing n T with
  | zero => omega
  | succ k ih =>
    cases T with
    | node cs =>
      cases cs with
      | nil =>
        exact .node Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      | cons c cs' =>
        by_cases hk0 : k = 0
        · subst hk0
          have hc_pos := OrderedTree.one_le_depth c
          have hlt := OrderedTree.depth_lt_of_mem_children
            (c := c) (cs := c :: cs') (List.mem_cons_self ..)
          omega
        · have hk2 : 2 ≤ k + 1 := by omega
          let ns : List ℕ := (c :: cs').map OrderedTree.numLeaves
          have hpos : ∀ x ∈ ns, 1 ≤ x := by
            intro x hx
            obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
            exact OrderedTree.one_le_numLeaves t
          have hsum : ns.sum ≤ n := by
            rwa [← OrderedTree.numLeaves_node_of_ne_nil (List.cons_ne_nil c cs')]
          obtain ⟨f, hmono, hf⟩ := universalTree2_stronger_embedding hn hk2 ns hpos hsum
          have hlen_ns : ns.length = (c :: cs').length := List.length_map _
          refine .node (fun i => f ⟨i.1, by omega⟩) (fun i j hij => hmono hij) fun i => ?_
          obtain ⟨n', hn1', _, heq⟩ := hf ⟨i.1, by omega⟩
          have hget_ns : ns[i.1]'(by omega) = (c :: cs')[i.1].numLeaves :=
            List.getElem_map _
          rw [hget_ns] at hn1'
          have hsub_pos : 1 ≤ n' := (OrderedTree.one_le_numLeaves _).trans hn1'
          have hsub_d : ((c :: cs')[i.1]).depth ≤ k := by
            have hlt := OrderedTree.depth_lt_of_mem_children (List.getElem_mem i.2)
            omega
          rw [heq, Nat.add_sub_cancel]
          exact ih hsub_pos (by omega) hsub_d hn1'

/-! ### `O(k + log n)`-space DFS streaming of `universalTree` and `universalTree2` (Lemma 11) -/

/-- Recursive children of `universalTree` (`isTwo = false`) or `universalTree2` (`isTwo = true`)
indexed by `(h, k)` where `h = Nat.log2 n` (`n ≥ 1`). -/
private def utreeChByLog (isTwo : Bool) : ℕ → ℕ → List OrderedTree
  | _, 0 => []
  | _, 1 => []
  | 0, k + 2 =>
    if isTwo then
      [.node (utreeChByLog isTwo 0 (k + 1)), .node (utreeChByLog isTwo 0 (k + 1))]
    else
      [.node (utreeChByLog isTwo 0 (k + 1))]
  | h + 1, k + 2 =>
    utreeChByLog isTwo h (k + 2) ++
    [.node (utreeChByLog isTwo (h + 1) (k + 1))] ++
    utreeChByLog isTwo h (k + 2)

private theorem nat_log2_div2 {n : ℕ} (hn : 2 ≤ n) :
    Nat.log2 n = Nat.log2 (n / 2) + 1 := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.log_div_base]
  have : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  omega

private theorem utreeChByLog_false_eq {n k : ℕ} (hn : 1 ≤ n) :
    utreeChByLog false (Nat.log2 n) k = OrderedTree.universalTreeChildren n k := by
  induction k generalizing n with
  | zero => simp [utreeChByLog, OrderedTree.universalTreeChildren_eq_nil_of_le_one]
  | succ k ihk =>
    cases k with
    | zero => simp [utreeChByLog, OrderedTree.universalTreeChildren_eq_nil_of_le_one]
    | succ k' =>
      induction n using Nat.strong_induction_on with
      | ind n ihn =>
        by_cases hn1 : n = 1
        · subst hn1
          rw [OrderedTree.universalTreeChildren_one (by omega)]
          simp [utreeChByLog, OrderedTree.universalTree_eq, ← ihk le_rfl]
        · have hn2 : 2 ≤ n := by omega
          have hdiv_lt : n / 2 < n := Nat.div_lt_self (by omega) (by norm_num)
          have hdiv_pos : 1 ≤ n / 2 := by omega
          rw [nat_log2_div2 hn2, OrderedTree.universalTreeChildren_step hn2 (by omega)]
          simp only [utreeChByLog, Nat.add_sub_cancel, OrderedTree.universalTree_eq]
          rw [ihn (n / 2) hdiv_lt hdiv_pos, ← nat_log2_div2 hn2, ihk hn]

private theorem utreeChByLog_true_eq {n k : ℕ} (hn : 1 ≤ n) :
    utreeChByLog true (Nat.log2 n) k = universalTree2Children n k := by
  induction k generalizing n with
  | zero => simp [utreeChByLog, universalTree2Children_eq_nil_of_le_one]
  | succ k ihk =>
    cases k with
    | zero => simp [utreeChByLog, universalTree2Children_eq_nil_of_le_one]
    | succ k' =>
      induction n using Nat.strong_induction_on with
      | ind n ihn =>
        by_cases hn1 : n = 1
        · subst hn1
          rw [universalTree2Children_one (by omega)]
          simp [utreeChByLog, universalTree2, ← ihk le_rfl]
        · have hn2 : 2 ≤ n := by omega
          have hdiv_lt : n / 2 < n := Nat.div_lt_self (by omega) (by norm_num)
          have hdiv_pos : 1 ≤ n / 2 := by omega
          rw [nat_log2_div2 hn2, universalTree2Children_step hn2 (by omega)]
          simp only [utreeChByLog, Nat.add_sub_cancel, universalTree2]
          rw [ihn (n / 2) hdiv_lt hdiv_pos, ← nat_log2_div2 hn2, ihk hn]

private abbrev UTPayload := (ℕ × ℕ) × (ℕ × List Bool)
private abbrev UTReg := Option UTPayload

private def encUTPayload : UTPayload ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encUnary encBits)

private def encUTReg : UTReg ↪ List Bool := encOption encUTPayload

private def mkUTReg (mode h d : ℕ) (stk : List Bool) : UTReg := some ((mode, h), (d, stk))

private def utreeStep (isTwo : Bool) : UTReg × (ℕ × ℕ) → AROSMCmd UTReg
  | (none, (n, initK)) =>
    if n = 0 ∨ initK = 0 ∨ initK = 1 then
      .det (some true) (mkUTReg 2 0 0 [false, false, false])
    else
      .det none (mkUTReg 0 (Nat.size n - 1) 0 [])
  | (some ((mode, h), (d, stk)), (_, initK)) =>
    if mode = 0 then
      .det (some true) (mkUTReg 1 h d ([false, false, false] ++ stk))
    else if mode = 1 then
      if initK = 0 ∨ d + 1 = initK then
        .det none (mkUTReg 2 h d stk)
      else if h = 0 then
        if isTwo then
          .det none (mkUTReg 0 0 (d + 1) ([false, true, false] ++ stk))
        else
          .det none (mkUTReg 0 0 (d + 1) ([false, false, true] ++ stk))
      else
        .det none (mkUTReg 1 (h - 1) d ([false, true, true] ++ stk))
    else if mode = 2 then
      if stk[2]?.isSome then
        let b0 := stk[0]?.getD false
        let b1 := stk[1]?.getD false
        let b2 := stk[2]?.getD false
        let rest := stk.drop 3
        if !b0 && !b1 && !b2 then
          .det (some false) (mkUTReg 2 h d rest)
        else if !b0 && !b1 && b2 then
          .det none (mkUTReg 2 h (d - 1) rest)
        else if !b0 && b1 && !b2 then
          .det none (mkUTReg 0 0 d ([false, false, true] ++ rest))
        else if !b0 && b1 && b2 then
          .det none (mkUTReg 0 (h + 1) (d + 1) ([true, false, false] ++ rest))
        else if b0 && !b1 && !b2 then
          .det none (mkUTReg 1 (h - 1) (d - 1) ([true, false, true] ++ rest))
        else if b0 && !b1 && b2 then
          .det none (mkUTReg 2 (h + 1) d rest)
        else .halt 0
      else .halt 0
    else .halt 0

private theorem logSpace_utreeStep (isTwo : Bool) :
    ComputableInLogSpace (utreeStep isTwo)
      (encPair encUTReg (encPair encUnary encNat)) (encAROSMCmd encUTReg) := by
  let encA := encPair encUTReg (encPair encUnary encNat)
  let d0 : UTPayload := ((0, 0), (0, []))
  have hR : ComputableInLogSpace (fun p : UTReg × (ℕ × ℕ) => p.1) encA encUTReg :=
    ComputableInLogSpace.fst encUTReg _
  have hIn : ComputableInLogSpace (fun p : UTReg × (ℕ × ℕ) => p.2) encA (encPair encUnary encNat) :=
    ComputableInLogSpace.snd encUTReg _
  have hn : ComputableInLogSpace (fun p : UTReg × (ℕ × ℕ) => p.2.1) encA encUnary :=
    (ComputableInLogSpace.fst encUnary encNat).comp hIn
  have hk : ComputableInLogSpace (fun p : UTReg × (ℕ × ℕ) => p.2.2) encA encNat :=
    (ComputableInLogSpace.snd encUnary encNat).comp hIn
  have hisSome : ComputableInLogSpace (fun p : UTReg × (ℕ × ℕ) => p.1.isSome) encA encBool :=
    (logSpace_optionIsSome encUTPayload).comp hR
  have hpay : ComputableInLogSpace (fun p : UTReg × (ℕ × ℕ) => p.1.getD d0) encA encUTPayload :=
    (ComputableInLogSpace.optionGetD d0).comp hR
  have hpL := (ComputableInLogSpace.fst (encPair encUnary encUnary)
    (encPair encUnary encBits)).comp hpay
  have hpR := (ComputableInLogSpace.snd (encPair encUnary encUnary)
    (encPair encUnary encBits)).comp hpay
  have hmode : ComputableInLogSpace (fun p : UTReg × (ℕ × ℕ) => (p.1.getD d0).1.1) encA encUnary :=
    (ComputableInLogSpace.fst encUnary encUnary).comp hpL
  have hh : ComputableInLogSpace (fun p : UTReg × (ℕ × ℕ) => (p.1.getD d0).1.2) encA encUnary :=
    (ComputableInLogSpace.snd encUnary encUnary).comp hpL
  have hd : ComputableInLogSpace (fun p : UTReg × (ℕ × ℕ) => (p.1.getD d0).2.1) encA encUnary :=
    (ComputableInLogSpace.fst encUnary encBits).comp hpR
  have hstk : ComputableInLogSpace (fun p : UTReg × (ℕ × ℕ) => (p.1.getD d0).2.2) encA encBits :=
    (ComputableInLogSpace.snd encUnary encBits).comp hpR
  have cU (m : ℕ) : ComputableInLogSpace (fun _ : UTReg × (ℕ × ℕ) => m) encA encUnary :=
    ComputableInLogSpace.const (encMid := encUnary) m
  have cN (m : ℕ) : ComputableInLogSpace (fun _ : UTReg × (ℕ × ℕ) => m) encA encNat :=
    ComputableInLogSpace.const (encMid := encNat) m
  have cB (w : List Bool) : ComputableInLogSpace (fun _ : UTReg × (ℕ × ℕ) => w) encA encBits :=
    ComputableInLogSpace.const (encMid := encBits) w
  have cNone : ComputableInLogSpace (fun _ : UTReg × (ℕ × ℕ) => (none : Option Bool))
      encA (encOption encBool) := ComputableInLogSpace.const _
  have cSomeT : ComputableInLogSpace (fun _ : UTReg × (ℕ × ℕ) => some true)
      encA (encOption encBool) := ComputableInLogSpace.const _
  have cSomeF : ComputableInLogSpace (fun _ : UTReg × (ℕ × ℕ) => some false)
      encA (encOption encBool) := ComputableInLogSpace.const _
  have mkR {fm fh fd : UTReg × (ℕ × ℕ) → ℕ} {fs : UTReg × (ℕ × ℕ) → List Bool}
      (h1 : ComputableInLogSpace fm encA encUnary) (h2 : ComputableInLogSpace fh encA encUnary)
      (h3 : ComputableInLogSpace fd encA encUnary) (h4 : ComputableInLogSpace fs encA encBits) :
      ComputableInLogSpace (fun p => mkUTReg (fm p) (fh p) (fd p) (fs p)) encA encUTReg :=
    ComputableInLogSpace.optionSome.comp
      (ComputableInLogSpace.pair (ComputableInLogSpace.pair h1 h2)
        (ComputableInLogSpace.pair h3 h4))
  have bNot {f : UTReg × (ℕ × ℕ) → Bool} (hf : ComputableInLogSpace f encA encBool) :
      ComputableInLogSpace (fun p => !f p) encA encBool :=
    (ComputableInLogSpace.ite hf (ComputableInLogSpace.const (encMid := encBool) false)
      (ComputableInLogSpace.const (encMid := encBool) true)).congr_fun fun p => by
        cases f p <;> rfl
  have bOr {f g : UTReg × (ℕ × ℕ) → Bool} (hf : ComputableInLogSpace f encA encBool)
      (hg : ComputableInLogSpace g encA encBool) :
      ComputableInLogSpace (fun p => f p || g p) encA encBool :=
    (ComputableInLogSpace.ite hf (ComputableInLogSpace.const (encMid := encBool) true)
      hg).congr_fun fun p => by cases f p <;> rfl
  have hHalt0 : ComputableInLogSpace (fun _ : UTReg × (ℕ × ℕ) => (AROSMCmd.halt 0 : AROSMCmd UTReg))
      encA (encAROSMCmd encUTReg) := logSpace_cmdHalt (cN 0)
  -- `none` branch
  have htriv : ComputableInLogSpace
      (fun p : UTReg × (ℕ × ℕ) => decide (p.2.1 = 0 ∨ p.2.2 = 0 ∨ p.2.2 = 1)) encA encBool :=
    (bOr (ComputableInLogSpace.unaryEq hn (cU 0))
      (bOr (ComputableInLogSpace.equal hk (cN 0))
        (ComputableInLogSpace.equal hk (cN 1)))).congr_fun fun p => by simp
  have hBrNone : ComputableInLogSpace (fun p : UTReg × (ℕ × ℕ) =>
      if p.2.1 = 0 ∨ p.2.2 = 0 ∨ p.2.2 = 1 then
        AROSMCmd.det (some true) (mkUTReg 2 0 0 [false, false, false])
      else
        AROSMCmd.det none (mkUTReg 0 (Nat.size p.2.1 - 1) 0 [])) encA (encAROSMCmd encUTReg) :=
    (ComputableInLogSpace.ite htriv
      (logSpace_cmdDet cSomeT (mkR (cU 2) (cU 0) (cU 0) (cB [false, false, false])))
      (logSpace_cmdDet cNone (mkR (cU 0)
        (ComputableInLogSpace.unarySub (ComputableInLogSpace.unarySize hn) (cU 1))
        (cU 0) (cB [])))).congr_fun fun p => by
      by_cases h : p.2.1 = 0 ∨ p.2.2 = 0 ∨ p.2.2 = 1 <;> simp [h]
  -- `mode = 0` branch
  have hBr0 : ComputableInLogSpace (fun p : UTReg × (ℕ × ℕ) =>
      AROSMCmd.det (some true)
        (mkUTReg 1 (p.1.getD d0).1.2 (p.1.getD d0).2.1
          ([false, false, false] ++ (p.1.getD d0).2.2))) encA (encAROSMCmd encUTReg) :=
    logSpace_cmdDet cSomeT
      (mkR (cU 1) hh hd (ComputableInLogSpace.bitsAppend (cB [false, false, false]) hstk))
  -- `mode = 1` branch
  have hleafK : ComputableInLogSpace (fun p : UTReg × (ℕ × ℕ) =>
      decide (p.2.2 = 0 ∨ (p.1.getD d0).2.1 + 1 = p.2.2)) encA encBool :=
    (bOr (ComputableInLogSpace.equal hk (cN 0))
      (ComputableInLogSpace.equal
        (ComputableInLogSpace.unaryToBinary (ComputableInLogSpace.unaryAdd hd (cU 1)))
        hk)).congr_fun fun p => by simp
  have hBr1H0 : ComputableInLogSpace (fun p : UTReg × (ℕ × ℕ) =>
      if isTwo then
        AROSMCmd.det none (mkUTReg 0 0 ((p.1.getD d0).2.1 + 1)
          ([false, true, false] ++ (p.1.getD d0).2.2))
      else
        AROSMCmd.det none (mkUTReg 0 0 ((p.1.getD d0).2.1 + 1)
          ([false, false, true] ++ (p.1.getD d0).2.2))) encA (encAROSMCmd encUTReg) := by
    cases isTwo
    · exact logSpace_cmdDet cNone (mkR (cU 0) (cU 0) (ComputableInLogSpace.unaryAdd hd (cU 1))
        (ComputableInLogSpace.bitsAppend (cB [false, false, true]) hstk))
    · exact logSpace_cmdDet cNone (mkR (cU 0) (cU 0) (ComputableInLogSpace.unaryAdd hd (cU 1))
        (ComputableInLogSpace.bitsAppend (cB [false, true, false]) hstk))
  have hBr1 : ComputableInLogSpace (fun p : UTReg × (ℕ × ℕ) =>
      if p.2.2 = 0 ∨ (p.1.getD d0).2.1 + 1 = p.2.2 then
        AROSMCmd.det none (mkUTReg 2 (p.1.getD d0).1.2 (p.1.getD d0).2.1 (p.1.getD d0).2.2)
      else if (p.1.getD d0).1.2 = 0 then
        if isTwo then
          AROSMCmd.det none (mkUTReg 0 0 ((p.1.getD d0).2.1 + 1)
            ([false, true, false] ++ (p.1.getD d0).2.2))
        else
          AROSMCmd.det none (mkUTReg 0 0 ((p.1.getD d0).2.1 + 1)
            ([false, false, true] ++ (p.1.getD d0).2.2))
      else
        AROSMCmd.det none (mkUTReg 1 ((p.1.getD d0).1.2 - 1) (p.1.getD d0).2.1
          ([false, true, true] ++ (p.1.getD d0).2.2))) encA (encAROSMCmd encUTReg) :=
    (ComputableInLogSpace.ite hleafK
      (logSpace_cmdDet cNone (mkR (cU 2) hh hd hstk))
      (ComputableInLogSpace.ite (ComputableInLogSpace.unaryEq hh (cU 0))
        hBr1H0
        (logSpace_cmdDet cNone (mkR (cU 1) (ComputableInLogSpace.unarySub hh (cU 1)) hd
          (ComputableInLogSpace.bitsAppend (cB [false, true, true]) hstk))))).congr_fun fun p => by
      by_cases h1 : p.2.2 = 0 ∨ (p.1.getD d0).2.1 + 1 = p.2.2 <;>
        by_cases h2 : (p.1.getD d0).1.2 = 0 <;> simp [h1, h2]
  -- `mode = 2` branch
  have hget (idx : ℕ) : ComputableInLogSpace (fun p : UTReg × (ℕ × ℕ) => (p.1.getD d0).2.2[idx]?)
      encA (encOption encBool) :=
    computableInLogSpace_bitsGetElem?.comp (ComputableInLogSpace.pair hstk (cN idx))
  have hhas3 : ComputableInLogSpace (fun p : UTReg × (ℕ × ℕ) => (p.1.getD d0).2.2[2]?.isSome)
      encA encBool := (logSpace_optionIsSome encBool).comp (hget 2)
  have hb0 : ComputableInLogSpace (fun p : UTReg × (ℕ × ℕ) => (p.1.getD d0).2.2[0]?.getD false)
      encA encBool := (ComputableInLogSpace.optionGetD false).comp (hget 0)
  have hb1 : ComputableInLogSpace (fun p : UTReg × (ℕ × ℕ) => (p.1.getD d0).2.2[1]?.getD false)
      encA encBool := (ComputableInLogSpace.optionGetD false).comp (hget 1)
  have hb2 : ComputableInLogSpace (fun p : UTReg × (ℕ × ℕ) => (p.1.getD d0).2.2[2]?.getD false)
      encA encBool := (ComputableInLogSpace.optionGetD false).comp (hget 2)
  have hrest : ComputableInLogSpace (fun p : UTReg × (ℕ × ℕ) => (p.1.getD d0).2.2.drop 3)
      encA encBits := ComputableInLogSpace.bitsDrop' hstk (cU 3)
  have hc000 := logSpace_boolAnd (logSpace_boolAnd (bNot hb0) (bNot hb1)) (bNot hb2)
  have hc001 := logSpace_boolAnd (logSpace_boolAnd (bNot hb0) (bNot hb1)) hb2
  have hc010 := logSpace_boolAnd (logSpace_boolAnd (bNot hb0) hb1) (bNot hb2)
  have hc011 := logSpace_boolAnd (logSpace_boolAnd (bNot hb0) hb1) hb2
  have hc100 := logSpace_boolAnd (logSpace_boolAnd hb0 (bNot hb1)) (bNot hb2)
  have hc101 := logSpace_boolAnd (logSpace_boolAnd hb0 (bNot hb1)) hb2
  have hBr2Inner :=
    ComputableInLogSpace.ite hc000
      (logSpace_cmdDet cSomeF (mkR (cU 2) hh hd hrest))
      (ComputableInLogSpace.ite hc001
        (logSpace_cmdDet cNone (mkR (cU 2) hh (ComputableInLogSpace.unarySub hd (cU 1)) hrest))
        (ComputableInLogSpace.ite hc010
          (logSpace_cmdDet cNone (mkR (cU 0) (cU 0) hd
            (ComputableInLogSpace.bitsAppend (cB [false, false, true]) hrest)))
          (ComputableInLogSpace.ite hc011
            (logSpace_cmdDet cNone (mkR (cU 0) (ComputableInLogSpace.unaryAdd hh (cU 1))
              (ComputableInLogSpace.unaryAdd hd (cU 1))
              (ComputableInLogSpace.bitsAppend (cB [true, false, false]) hrest)))
            (ComputableInLogSpace.ite hc100
              (logSpace_cmdDet cNone (mkR (cU 1) (ComputableInLogSpace.unarySub hh (cU 1))
                (ComputableInLogSpace.unarySub hd (cU 1))
                (ComputableInLogSpace.bitsAppend (cB [true, false, true]) hrest)))
              (ComputableInLogSpace.ite hc101
                (logSpace_cmdDet cNone (mkR (cU 2) (ComputableInLogSpace.unaryAdd hh (cU 1))
                  hd hrest))
                hHalt0)))))
  have hBr2 := ComputableInLogSpace.ite hhas3 hBr2Inner hHalt0
  have hBrSome :=
    ComputableInLogSpace.ite (ComputableInLogSpace.unaryEq hmode (cU 0)) hBr0
      (ComputableInLogSpace.ite (ComputableInLogSpace.unaryEq hmode (cU 1)) hBr1
        (ComputableInLogSpace.ite (ComputableInLogSpace.unaryEq hmode (cU 2)) hBr2 hHalt0))
  refine (ComputableInLogSpace.ite hisSome hBrSome hBrNone).congr_fun fun p => ?_
  rcases p with ⟨r, ⟨n, initK⟩⟩
  cases r with
  | none => simp [utreeStep, Option.isSome]
  | some pay =>
    rcases pay with ⟨⟨mode, h⟩, ⟨d, stk⟩⟩
    simp only [utreeStep, Option.isSome, Option.getD_some, ↓reduceIte, decide_eq_true_eq]

private def utRegBound (H K : ℕ) (r : UTReg) : Prop :=
  match r with
  | none => True
  | some ((mode, h), (d, stk)) =>
    mode ≤ 2 ∧ h ≤ H ∧ d ≤ K ∧ stk.length ≤ 3 * (H + 2 * K + 1)

private theorem nat_size_sub_one_eq_log2 {n : ℕ} (hn : 0 < n) :
    Nat.size n - 1 = Nat.log2 n := by
  have hpos : 1 ≤ Nat.size n := Nat.size_pos.2 hn
  have hle : Nat.size n ≤ Nat.log2 n + 1 := Nat.size_le.2 Nat.lt_log2_self
  have hge : Nat.log2 n < Nat.size n := (Nat.log2_lt hn.ne').2 (Nat.lt_size_self n)
  omega

private def utCast {ρ : Type} {step : ρ → AROSMCmd ρ} {r : ρ} {stk₁ stk₂ : List Bool}
    (hs : stk₁ = stk₂) (T : TypedProgTree step r stk₁) : TypedProgTree step r stk₂ :=
  hs ▸ T

private theorem utCast_detOnly {ρ : Type} {step : ρ → AROSMCmd ρ} {r : ρ} {stk₁ stk₂ : List Bool}
    (hs : stk₁ = stk₂) (T : TypedProgTree step r stk₁) :
    (utCast hs T).DetOnly ↔ T.DetOnly := by subst hs; rfl

private theorem utCast_detOutput {ρ : Type} {step : ρ → AROSMCmd ρ} {r : ρ} {stk₁ stk₂ : List Bool}
    (hs : stk₁ = stk₂) (T : TypedProgTree step r stk₁) :
    (utCast hs T).detOutput = T.detOutput := by subst hs; rfl

private theorem utCast_allRegs {ρ : Type} {step : ρ → AROSMCmd ρ} {r : ρ} {stk₁ stk₂ : List Bool}
    {P : ρ → Prop} (hs : stk₁ = stk₂) (T : TypedProgTree step r stk₁) :
    (utCast hs T).AllRegs P ↔ T.AllRegs P := by subst hs; rfl

private theorem utree_enc_bound {isTwo : Bool} {n initK : ℕ} {r : UTReg}
    (hr : utRegBound (Nat.log2 n) initK r) :
    (encUTReg r).length ≤ 16 * initK + 12 * Nat.log2 n + 40 ∧
    (encCmdBits encUTReg (utreeStep isTwo (r, (n, initK)))).length ≤
      36 * initK + 28 * Nat.log2 n + 100 := by
  have hlen_mk : ∀ m h d (s : List Bool),
      (encUTReg (mkUTReg m h d s)).length = 4 * m + 2 * h + 2 * d + s.length + 5 := by
    intro m h d s
    simp only [mkUTReg, encUTReg, encUTPayload, encOption_some, List.length_cons,
      length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
    omega
  have hpl : ∀ o : Option Bool, (encPush o).length = 2 := by
    intro o; cases o with | none => rfl | some x => cases x <;> rfl
  have hsz_le : Nat.size n - 1 ≤ Nat.log2 n := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [nat_size_sub_one_eq_log2 (by omega)]
  cases r with
  | none =>
    refine ⟨by simp [encUTReg, encOption_none], ?_⟩
    simp only [utreeStep]
    split_ifs <;>
      simp only [encCmdBits_det, List.length_append, List.length_cons, List.length_nil,
        length_frame, hpl, hlen_mk] <;> omega
  | some pay =>
    rcases pay with ⟨⟨mode, h⟩, ⟨d, stk⟩⟩
    obtain ⟨hm, hh, hd, hs⟩ := hr
    refine ⟨by rw [show some ((mode, h), (d, stk)) = mkUTReg mode h d stk from rfl, hlen_mk]; omega,
      ?_⟩
    simp only [utreeStep]
    by_cases hm0 : mode = 0
    · simp only [hm0, ↓reduceIte, encCmdBits_det, List.length_append, List.length_cons,
        List.length_nil, length_frame, hpl, hlen_mk]; omega
    · simp only [hm0, ↓reduceIte]
      by_cases hm1 : mode = 1
      · simp only [hm1, ↓reduceIte]
        split_ifs <;>
          simp only [encCmdBits_det, List.length_append, List.length_cons, List.length_nil,
            length_frame, hpl, hlen_mk] <;> omega
      · simp only [hm1, ↓reduceIte]
        by_cases hm2 : mode = 2
        · simp only [hm2, ↓reduceIte]
          by_cases hs3 : stk[2]?.isSome
          · simp only [hs3, ↓reduceIte]
            have hdrop : (stk.drop 3).length = stk.length - 3 := List.length_drop ..
            have hbits0 : (Nat.bits 0).length = 0 := rfl
            split_ifs <;>
              simp only [encCmdBits_halt, encCmdBits_det,
                List.length_append, List.length_cons, List.length_nil,
                length_frame, hpl, hlen_mk, hdrop, encNat_apply, hbits0] <;> omega
          · simp [hs3, encCmdBits_halt, encNat_apply]
        · simp [hm2, encCmdBits_halt, encNat_apply]

/-- Combined CPS trace for `utreeStep isTwo`: starting at `TREE (h, d, stk)` or `CH (h, d, stk)`
with `curK = initK - d ≥ 1`, produces a deterministic `TypedProgTree` appending the exact
balanced-parenthesis encoding of `.node (utreeChByLog isTwo h curK)` (or its children) and
landing at `RET (h, d, stk)` with all registers bounded by `utRegBound H initK`. -/
private theorem utree_cps (isTwo : Bool) (n initK : ℕ) (H : ℕ) :
    ∀ (curK h : ℕ), 1 ≤ curK → curK ≤ initK → h ≤ H →
      (∀ (stk out : List Bool), stk.length + 3 * (h + 2 * curK) ≤ 3 * (H + 2 * initK + 1) →
        ∀ (Tcont : TypedProgTree (fun r => utreeStep isTwo (r, (n, initK)))
            (mkUTReg 2 h (initK - curK) stk)
            (out ++ (utreeChByLog isTwo h curK).flatMap encOrderedTreeAux)),
          Tcont.DetOnly → Tcont.AllRegs (utRegBound H initK) →
          ∃ T : TypedProgTree (fun r => utreeStep isTwo (r, (n, initK)))
              (mkUTReg 1 h (initK - curK) stk) out,
            T.DetOnly ∧ T.detOutput = Tcont.detOutput ∧ T.AllRegs (utRegBound H initK)) ∧
      (∀ (stk out : List Bool), stk.length + 3 * (h + 2 * curK + 1) ≤ 3 * (H + 2 * initK + 1) →
        ∀ (Tcont : TypedProgTree (fun r => utreeStep isTwo (r, (n, initK)))
            (mkUTReg 2 h (initK - curK) stk)
            (out ++ encOrderedTreeAux (.node (utreeChByLog isTwo h curK)))),
          Tcont.DetOnly → Tcont.AllRegs (utRegBound H initK) →
          ∃ T : TypedProgTree (fun r => utreeStep isTwo (r, (n, initK)))
              (mkUTReg 0 h (initK - curK) stk) out,
            T.DetOnly ∧ T.detOutput = Tcont.detOutput ∧ T.AllRegs (utRegBound H initK)) := by
  intro curK
  induction curK with
  | zero => intro h h1; omega
  | succ curK' ihK =>
    have htree_of_ch : ∀ (h : ℕ) (hH : h ≤ H), (∀ (stk out : List Bool),
          stk.length + 3 * (h + 2 * (curK' + 1)) ≤ 3 * (H + 2 * initK + 1) →
          ∀ (Tcont : TypedProgTree (fun r => utreeStep isTwo (r, (n, initK)))
              (mkUTReg 2 h (initK - (curK' + 1)) stk)
              (out ++ (utreeChByLog isTwo h (curK' + 1)).flatMap encOrderedTreeAux)),
            Tcont.DetOnly → Tcont.AllRegs (utRegBound H initK) →
            ∃ T : TypedProgTree (fun r => utreeStep isTwo (r, (n, initK)))
                (mkUTReg 1 h (initK - (curK' + 1)) stk) out,
              T.DetOnly ∧ T.detOutput = Tcont.detOutput ∧ T.AllRegs (utRegBound H initK)) →
        ∀ (stk out : List Bool),
          stk.length + 3 * (h + 2 * (curK' + 1) + 1) ≤ 3 * (H + 2 * initK + 1) →
          ∀ (Tcont : TypedProgTree (fun r => utreeStep isTwo (r, (n, initK)))
              (mkUTReg 2 h (initK - (curK' + 1)) stk)
              (out ++ encOrderedTreeAux (.node (utreeChByLog isTwo h (curK' + 1))))),
            Tcont.DetOnly → Tcont.AllRegs (utRegBound H initK) →
            ∃ T : TypedProgTree (fun r => utreeStep isTwo (r, (n, initK)))
                (mkUTReg 0 h (initK - (curK' + 1)) stk) out,
              T.DetOnly ∧ T.detOutput = Tcont.detOutput ∧ T.AllRegs (utRegBound H initK) := by
      intro h hH hch stk out hstk Tcont hdet hregs
      have hcmd_close : utreeStep isTwo (mkUTReg 2 h (initK - (curK' + 1))
            ([false, false, false] ++ stk), (n, initK)) =
          .det (some false) (mkUTReg 2 h (initK - (curK' + 1)) stk) := by
        simp [utreeStep, mkUTReg]
      have hout_eq : out ++ encOrderedTreeAux (.node (utreeChByLog isTwo h (curK' + 1))) =
          (out ++ (some true).toList) ++
            (utreeChByLog isTwo h (curK' + 1)).flatMap encOrderedTreeAux ++
            (some false).toList := by
        simp [encOrderedTreeAux_node, List.append_assoc]
      let Tcont' := utCast hout_eq Tcont
      let Tret : TypedProgTree (fun r => utreeStep isTwo (r, (n, initK)))
          (mkUTReg 2 h (initK - (curK' + 1)) ([false, false, false] ++ stk))
          ((out ++ (some true).toList) ++
            (utreeChByLog isTwo h (curK' + 1)).flatMap encOrderedTreeAux) :=
        .det hcmd_close Tcont'
      have hret_det : Tret.DetOnly := (utCast_detOnly hout_eq Tcont).mpr hdet
      have hret_out : Tret.detOutput = Tcont.detOutput := utCast_detOutput hout_eq Tcont
      have hret_reg : Tret.AllRegs (utRegBound H initK) :=
        ⟨⟨by omega, hH, by omega, by simp; omega⟩, (utCast_allRegs hout_eq Tcont).mpr hregs⟩
      obtain ⟨T1, t1, t2, t3⟩ := hch ([false, false, false] ++ stk) (out ++ (some true).toList)
        (by simp; omega) Tret hret_det hret_reg
      have hcmd_open : utreeStep isTwo (mkUTReg 0 h (initK - (curK' + 1)) stk, (n, initK)) =
          .det (some true) (mkUTReg 1 h (initK - (curK' + 1)) ([false, false, false] ++ stk)) := by
        simp [utreeStep, mkUTReg]
      exact ⟨.det hcmd_open T1, t1, t2.trans hret_out, ⟨⟨by omega, hH, by omega, by omega⟩, t3⟩⟩
    intro h _ hK hH
    suffices hch : ∀ (stk out : List Bool),
        stk.length + 3 * (h + 2 * (curK' + 1)) ≤ 3 * (H + 2 * initK + 1) →
        ∀ (Tcont : TypedProgTree (fun r => utreeStep isTwo (r, (n, initK)))
            (mkUTReg 2 h (initK - (curK' + 1)) stk)
            (out ++ (utreeChByLog isTwo h (curK' + 1)).flatMap encOrderedTreeAux)),
          Tcont.DetOnly → Tcont.AllRegs (utRegBound H initK) →
          ∃ T : TypedProgTree (fun r => utreeStep isTwo (r, (n, initK)))
              (mkUTReg 1 h (initK - (curK' + 1)) stk) out,
            T.DetOnly ∧ T.detOutput = Tcont.detOutput ∧ T.AllRegs (utRegBound H initK) from
      ⟨hch, htree_of_ch h hH hch⟩
    cases curK' with
    | zero =>
      intro stk out hstk Tcont hdet hregs
      have hcmd : utreeStep isTwo (mkUTReg 1 h (initK - 1) stk, (n, initK)) =
          .det none (mkUTReg 2 h (initK - 1) stk) := by
        have : initK - 1 + 1 = initK := by omega
        simp [utreeStep, mkUTReg, this]
      have hout_eq : out ++ (utreeChByLog isTwo h 1).flatMap encOrderedTreeAux =
          out ++ none.toList := by simp [utreeChByLog]
      let Tcont' := utCast hout_eq Tcont
      exact ⟨.det hcmd Tcont', (utCast_detOnly hout_eq Tcont).mpr hdet,
        utCast_detOutput hout_eq Tcont,
        ⟨⟨by omega, hH, by omega, by omega⟩, (utCast_allRegs hout_eq Tcont).mpr hregs⟩⟩
    | succ k2 =>
      -- `curK = k2 + 2 ≥ 2`; induct on `h`
      induction h with
      | zero =>
        intro stk out hstk Tcont hdet hregs
        have hd_succ : initK - (k2 + 2) + 1 = initK - (k2 + 1) := by omega
        have hd_pred : initK - (k2 + 1) - 1 = initK - (k2 + 2) := by omega
        have hcmd_pop1 : utreeStep isTwo (mkUTReg 2 0 (initK - (k2 + 1))
              ([false, false, true] ++ stk), (n, initK)) =
            .det none (mkUTReg 2 0 (initK - (k2 + 2)) stk) := by
          simp [utreeStep, mkUTReg, hd_pred]
        cases isTwo with
        | false =>
          have hout_eq : out ++ (utreeChByLog false 0 (k2 + 2)).flatMap encOrderedTreeAux =
              (out ++ none.toList) ++
                encOrderedTreeAux (.node (utreeChByLog false 0 (k2 + 1))) ++ none.toList := by
            simp [utreeChByLog]
          let Tcont' := utCast hout_eq Tcont
          let Tpop : TypedProgTree (fun r => utreeStep false (r, (n, initK)))
              (mkUTReg 2 0 (initK - (k2 + 1)) ([false, false, true] ++ stk))
              ((out ++ none.toList) ++
                encOrderedTreeAux (.node (utreeChByLog false 0 (k2 + 1)))) :=
            .det hcmd_pop1 Tcont'
          have hp_det : Tpop.DetOnly := (utCast_detOnly hout_eq Tcont).mpr hdet
          have hp_out : Tpop.detOutput = Tcont.detOutput := utCast_detOutput hout_eq Tcont
          have hp_reg : Tpop.AllRegs (utRegBound H initK) :=
            ⟨⟨by omega, by omega, by omega, by simp; omega⟩,
              (utCast_allRegs hout_eq Tcont).mpr hregs⟩
          obtain ⟨Tsub, s1, s2, s3⟩ := (ihK 0 (by omega) (by omega) (Nat.zero_le _)).2
            ([false, false, true] ++ stk) (out ++ none.toList) (by simp; omega) Tpop hp_det hp_reg
          have hcmd_enter : utreeStep false (mkUTReg 1 0 (initK - (k2 + 2)) stk, (n, initK)) =
              .det none (mkUTReg 0 0 (initK - (k2 + 1)) ([false, false, true] ++ stk)) := by
            simp [utreeStep, mkUTReg, hd_succ]; omega
          exact ⟨.det hcmd_enter Tsub, s1, s2.trans hp_out,
            ⟨⟨by omega, by omega, by omega, by omega⟩, s3⟩⟩
        | true =>
          set E := encOrderedTreeAux (.node (utreeChByLog true 0 (k2 + 1)))
          have hout_eq : out ++ (utreeChByLog true 0 (k2 + 2)).flatMap encOrderedTreeAux =
              ((out ++ none.toList ++ E) ++ none.toList ++ E) ++ none.toList := by
            simp [utreeChByLog, E, List.append_assoc]
          let Tcont' := utCast hout_eq Tcont
          let Tpop : TypedProgTree (fun r => utreeStep true (r, (n, initK)))
              (mkUTReg 2 0 (initK - (k2 + 1)) ([false, false, true] ++ stk))
              ((out ++ none.toList ++ E) ++ none.toList ++ E) :=
            .det hcmd_pop1 Tcont'
          have hp_det : Tpop.DetOnly := (utCast_detOnly hout_eq Tcont).mpr hdet
          have hp_out : Tpop.detOutput = Tcont.detOutput := utCast_detOutput hout_eq Tcont
          have hp_reg : Tpop.AllRegs (utRegBound H initK) :=
            ⟨⟨by omega, by omega, by omega, by simp; omega⟩,
              (utCast_allRegs hout_eq Tcont).mpr hregs⟩
          obtain ⟨Tsub2, b1, b2, b3⟩ := (ihK 0 (by omega) (by omega) (Nat.zero_le _)).2
            ([false, false, true] ++ stk) ((out ++ none.toList ++ E) ++ none.toList)
            (by simp; omega) Tpop hp_det hp_reg
          have hcmd_mid : utreeStep true (mkUTReg 2 0 (initK - (k2 + 1))
                ([false, true, false] ++ stk), (n, initK)) =
              .det none (mkUTReg 0 0 (initK - (k2 + 1)) ([false, false, true] ++ stk)) := by
            simp [utreeStep, mkUTReg]
          let Tmid : TypedProgTree (fun r => utreeStep true (r, (n, initK)))
              (mkUTReg 2 0 (initK - (k2 + 1)) ([false, true, false] ++ stk))
              (out ++ none.toList ++ E) :=
            .det hcmd_mid Tsub2
          obtain ⟨Tsub1, a1, a2, a3⟩ := (ihK 0 (by omega) (by omega) (Nat.zero_le _)).2
            ([false, true, false] ++ stk) (out ++ none.toList) (by simp; omega) Tmid b1
            ⟨⟨by omega, by omega, by omega, by simp; omega⟩, b3⟩
          have hcmd_enter : utreeStep true (mkUTReg 1 0 (initK - (k2 + 2)) stk, (n, initK)) =
              .det none (mkUTReg 0 0 (initK - (k2 + 1)) ([false, true, false] ++ stk)) := by
            simp [utreeStep, mkUTReg, hd_succ]; omega
          exact ⟨.det hcmd_enter Tsub1, a1, a2.trans (b2.trans hp_out),
            ⟨⟨by omega, by omega, by omega, by omega⟩, a3⟩⟩
      | succ h' ihH =>
        intro stk out hstk Tcont hdet hregs
        have hne_leaf : ¬ (initK = 0 ∨ initK - (k2 + 2) + 1 = initK) := by omega
        have hd_succ : initK - (k2 + 2) + 1 = initK - (k2 + 1) := by omega
        have hd_pred : initK - (k2 + 1) - 1 = initK - (k2 + 2) := by omega
        set EL := (utreeChByLog isTwo h' (k2 + 2)).flatMap encOrderedTreeAux
        set EM := encOrderedTreeAux (.node (utreeChByLog isTwo (h' + 1) (k2 + 1)))
        have hout_eq : out ++ (utreeChByLog isTwo (h' + 1) (k2 + 2)).flatMap encOrderedTreeAux =
            ((((out ++ none.toList ++ EL) ++ none.toList ++ EM) ++ none.toList ++ EL) ++
              none.toList) := by
          simp [utreeChByLog, EL, EM, List.append_assoc]
        let Tcont' := utCast hout_eq Tcont
        have hcmd_r : utreeStep isTwo (mkUTReg 2 h' (initK - (k2 + 2))
              ([true, false, true] ++ stk), (n, initK)) =
            .det none (mkUTReg 2 (h' + 1) (initK - (k2 + 2)) stk) := by
          simp [utreeStep, mkUTReg]
        let TretR : TypedProgTree (fun r => utreeStep isTwo (r, (n, initK)))
            (mkUTReg 2 h' (initK - (k2 + 2)) ([true, false, true] ++ stk))
            (((out ++ none.toList ++ EL) ++ none.toList ++ EM) ++ none.toList ++ EL) :=
          .det hcmd_r Tcont'
        have hr_det : TretR.DetOnly := (utCast_detOnly hout_eq Tcont).mpr hdet
        have hr_out : TretR.detOutput = Tcont.detOutput := utCast_detOutput hout_eq Tcont
        have hr_reg : TretR.AllRegs (utRegBound H initK) :=
          ⟨⟨by omega, by omega, by omega, by simp; omega⟩, (utCast_allRegs hout_eq Tcont).mpr hregs⟩
        obtain ⟨TR, r1, r2, r3⟩ := ihH (by omega) ([true, false, true] ++ stk)
          (((out ++ none.toList ++ EL) ++ none.toList ++ EM) ++ none.toList)
          (by simp; omega) TretR hr_det hr_reg
        have hcmd_m : utreeStep isTwo (mkUTReg 2 (h' + 1) (initK - (k2 + 1))
              ([true, false, false] ++ stk), (n, initK)) =
            .det none (mkUTReg 1 h' (initK - (k2 + 2)) ([true, false, true] ++ stk)) := by
          simp [utreeStep, mkUTReg, hd_pred]
        let TretM : TypedProgTree (fun r => utreeStep isTwo (r, (n, initK)))
            (mkUTReg 2 (h' + 1) (initK - (k2 + 1)) ([true, false, false] ++ stk))
            ((out ++ none.toList ++ EL) ++ none.toList ++ EM) :=
          .det hcmd_m TR
        obtain ⟨TM, m1, m2, m3⟩ := (ihK (h' + 1) (by omega) (by omega) hH).2
          ([true, false, false] ++ stk) ((out ++ none.toList ++ EL) ++ none.toList)
          (by simp; omega) TretM r1 ⟨⟨by omega, hH, by omega, by simp; omega⟩, r3⟩
        have hcmd_l : utreeStep isTwo (mkUTReg 2 h' (initK - (k2 + 2))
              ([false, true, true] ++ stk), (n, initK)) =
            .det none (mkUTReg 0 (h' + 1) (initK - (k2 + 1)) ([true, false, false] ++ stk)) := by
          simp [utreeStep, mkUTReg, hd_succ]
        let TretL : TypedProgTree (fun r => utreeStep isTwo (r, (n, initK)))
            (mkUTReg 2 h' (initK - (k2 + 2)) ([false, true, true] ++ stk))
            (out ++ none.toList ++ EL) :=
          .det hcmd_l TM
        obtain ⟨TL, l1, l2, l3⟩ := ihH (by omega) ([false, true, true] ++ stk)
          (out ++ none.toList) (by simp; omega) TretL m1
          ⟨⟨by omega, by omega, by omega, by simp; omega⟩, m3⟩
        have hcmd_enter : utreeStep isTwo (mkUTReg 1 (h' + 1) (initK - (k2 + 2)) stk, (n, initK)) =
            .det none (mkUTReg 1 h' (initK - (k2 + 2)) ([false, true, true] ++ stk)) := by
          simp [utreeStep, mkUTReg, hne_leaf]
        exact ⟨.det hcmd_enter TL, l1, l2.trans (m2.trans (r2.trans hr_out)),
          ⟨⟨by omega, hH, by omega, by omega⟩, l3⟩⟩

private theorem computableInPL_utree_aux (isTwo : Bool) :
    ComputableInPL
      (fun p : ℕ × ℕ => if isTwo then universalTree2 p.1 p.2 else OrderedTree.universalTree p.1 p.2)
      (encPair encUnary encNat) encOrderedTree Prod.snd := by
  let F : ℕ → ℕ := fun k => 36 * k + 100
  have hF : ComputableNat F :=
    ((ComputableNat.const 36).mul ComputableNat.id).add (ComputableNat.const 100)
  refine computableInPL_of_stream_typed (r₀ := (none : UTReg))
    (encOption_none (enc := encUTPayload)) (logSpace_utreeStep isTwo) (c := 28) hF ?_
  rintro ⟨n, initK⟩
  have hlog_le : Nat.log2 n ≤ Nat.log2 (encPair encUnary encNat (n, initK)).length := by
    have hlen : n ≤ (encPair encUnary encNat (n, initK)).length := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right hlen
  have hreg_to_B : ∀ r : UTReg, utRegBound (Nat.log2 n) initK r →
      (encUTReg r).length ≤
        F initK + 28 * (Nat.log2 (encPair encUnary encNat (n, initK)).length + 1) ∧
      (encCmdBits encUTReg (utreeStep isTwo (r, (n, initK)))).length ≤
        F initK + 28 * (Nat.log2 (encPair encUnary encNat (n, initK)).length + 1) := by
    intro r hr
    obtain ⟨h1, h2⟩ := utree_enc_bound (isTwo := isTwo) hr
    dsimp only [F]; omega
  have hall_mono : ∀ {r sk} (V : TypedProgTree (fun x => utreeStep isTwo (x, (n, initK))) r sk),
      V.DetOnly → V.AllRegs (utRegBound (Nat.log2 n) initK) →
      V.AllRegs fun x =>
        (encUTReg x).length ≤
          F initK + 28 * (Nat.log2 (encPair encUnary encNat (n, initK)).length + 1) ∧
        (encCmdBits encUTReg (utreeStep isTwo (x, (n, initK)))).length ≤
          F initK + 28 * (Nat.log2 (encPair encUnary encNat (n, initK)).length + 1) := by
    intro r sk V
    induction V with
    | halt _ => intro _ h; exact hreg_to_B _ h
    | det _ ch ih => intro hd ⟨h1, h2⟩; exact ⟨hreg_to_B _ h1, ih hd h2⟩
    | exist _ _ _ _ => intro hd; exact False.elim hd
    | univ _ _ _ _ _ => intro hd; exact False.elim hd
  by_cases htriv : n = 0 ∨ initK = 0 ∨ initK = 1
  · have hcmd0 : utreeStep isTwo (none, (n, initK)) =
        .det (some true) (mkUTReg 2 0 0 [false, false, false]) := by
      simp [utreeStep, htriv]
    have hcmd1 : utreeStep isTwo (mkUTReg 2 0 0 [false, false, false], (n, initK)) =
        .det (some false) (mkUTReg 2 0 0 []) := by
      simp [utreeStep, mkUTReg]
    have hcmd2 : utreeStep isTwo (mkUTReg 2 0 0 [], (n, initK)) = .halt 0 := by
      simp [utreeStep, mkUTReg]
    let T : TypedProgTree (fun x => utreeStep isTwo (x, (n, initK))) none [] :=
      .det hcmd0 (.det hcmd1 (.halt hcmd2))
    refine ⟨T, trivial, ?_, hall_mono T trivial
      ⟨trivial, ⟨by omega, by omega, by omega, by simp⟩, ⟨by omega, by omega, by omega, by simp⟩⟩⟩
    have htree_nil : (if isTwo then universalTree2 n initK else OrderedTree.universalTree n initK) =
        .node [] := by
      rcases htriv with rfl | rfl | rfl
      · cases isTwo
        · simp [OrderedTree.universalTree_eq, OrderedTree.universalTreeChildren_eq_nil_of_zero]
        · simp [universalTree2, universalTree2Children_eq_nil_of_zero]
      · cases isTwo <;> simp [universalTree2, universalTree2Children_eq_nil_of_le_one,
          OrderedTree.universalTree_eq, OrderedTree.universalTreeChildren_eq_nil_of_le_one]
      · cases isTwo <;> simp [universalTree2, universalTree2Children_eq_nil_of_le_one,
          OrderedTree.universalTree_eq, OrderedTree.universalTreeChildren_eq_nil_of_le_one]
    rw [htree_nil]
    change [true, false] = encOrderedTreeAux (.node [])
    simp [encOrderedTreeAux_node]
  · have hn1 : 1 ≤ n := by omega
    have hk2 : 2 ≤ initK := by omega
    have hsz : Nat.size n - 1 = Nat.log2 n := nat_size_sub_one_eq_log2 (by omega)
    have hcmd_halt : utreeStep isTwo (mkUTReg 2 (Nat.log2 n) (initK - initK) [], (n, initK)) =
        .halt 0 := by simp [utreeStep, mkUTReg]
    let Thalt : TypedProgTree (fun x => utreeStep isTwo (x, (n, initK)))
        (mkUTReg 2 (Nat.log2 n) (initK - initK) [])
        (([] ++ none.toList) ++
          encOrderedTreeAux (.node (utreeChByLog isTwo (Nat.log2 n) initK))) :=
      .halt hcmd_halt
    obtain ⟨T0, d1, d2, d3⟩ := (utree_cps isTwo n initK (Nat.log2 n) initK (Nat.log2 n)
      (by omega) le_rfl le_rfl).2 [] ([] ++ none.toList) (by simp) Thalt trivial
      ⟨by omega, le_rfl, by omega, by simp⟩
    have hcmd0 : utreeStep isTwo (none, (n, initK)) =
        .det none (mkUTReg 0 (Nat.log2 n) (initK - initK) []) := by
      simp [utreeStep, htriv, hsz]
    let T : TypedProgTree (fun x => utreeStep isTwo (x, (n, initK))) none [] := .det hcmd0 T0
    refine ⟨T, d1, ?_, hall_mono T d1 ⟨trivial, d3⟩⟩
    change T0.detOutput = encOrderedTree _
    rw [d2]
    change ([] ++ none.toList) ++
        encOrderedTreeAux (.node (utreeChByLog isTwo (Nat.log2 n) initK)) =
      encOrderedTreeAux _
    simp only [Option.toList_none, List.append_nil, List.nil_append]
    cases isTwo
    · simp only [Bool.false_eq_true, ↓reduceIte, utreeChByLog_false_eq hn1,
        OrderedTree.universalTree_eq]
    · simp only [↓reduceIte, utreeChByLog_true_eq hn1, universalTree2]

/-- **Algorithmic Lemma 11 (`lem:universal-tree`, `arXiv:2208.12543` lines 560–575)**:
the universal ordered tree `U_{n, k}` is computable in deterministic `O(k + log n)` space
(hence `ComputableInPL` on `(n, k)` encoded via `encPair encUnary encNat` parameterized by `k`). -/
theorem computableInPL_universalTree :
    ComputableInPL (fun p : ℕ × ℕ => OrderedTree.universalTree p.1 p.2)
      (encPair encUnary encNat) encOrderedTree Prod.snd :=
  computableInPL_utree_aux false

/-- **Algorithmic Lemma 11 for the degree-`≥ 2` universal tree `universalTree2`**:
`universalTree2 n k` is computable in deterministic `O(k + log n)` space (`ComputableInPL`
on `(n, k)` encoded via `encPair encUnary encNat` parameterized by `k`). -/
theorem computableInPL_universalTree2 :
    ComputableInPL (fun p : ℕ × ℕ => universalTree2 p.1 p.2)
      (encPair encUnary encNat) encOrderedTree Prod.snd :=
  computableInPL_utree_aux true

end

end Papers.arxiv_2208_12543
