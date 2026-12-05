module

public import PaperLib.RepresentationTheory.Weingarten.JoinCut
public import Papers.arxiv_2203_08714.PartitionTree

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Dołęga, Jonathan Novak, "Procesi's
   Conjecture on the Formanek-Weingarten Function is False", arXiv:2203.08714,
   https://arxiv.org/abs/2203.08714, DOI: https://doi.org/10.5802/crmath.391. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Integer-Trie Join--Cut Certification and Kernel Ordering Infrastructure

Kernel-verifiable integer-trie representation of exact rational values `M_α(1/d)` for
`α : k.Partition` (`0 ≤ k ≤ d`), cleared-denominator join--cut row verification without rational
GCD reductions, and chain-based dictionary monotonicity / failure-set extraction:

1. **Prefix trie (`PartTrie`) and sorted insertion (`insertSorted`)**: fast `List ℕ → ℤ` lookup
   along ascending part lists, permutation and sortedness invariance under `insertSorted`.
2. **Base-case `k = 0` and level-`k + 1` join--cut certification**:
   `monotoneWalkSeries_zero_eq_one`, `joinCutRowOk`, and `joinCutLevel_sound` bridging
   `(ascPartsTree (k + 1)).all (joinCutRowOk ...)` to `((t.getInt (ascParts α) : ℚ) / D : ℝ) =
   α.monotoneWalkSeries (1 / d)`.
3. **Chain monotonicity and consecutive failure extraction**: `adjGtCheck`, `adjFailKeys`,
   `adjFailCount`, proving universal dictionary decrease and exact failure-set characterization from
   linear scans over `(ascPartsTree d).toList`.

## Main declarations

- `Papers.arxiv_2203_08714.PartTrie`, `Papers.arxiv_2203_08714.PartTrie.getInt`,
  `Papers.arxiv_2203_08714.insertSorted`.
- `Papers.arxiv_2203_08714.monotoneWalkSeries_zero_eq_one`,
  `Papers.arxiv_2203_08714.joinCutRowOk`,
  `Papers.arxiv_2203_08714.joinCutLevel_sound`.
- `Papers.arxiv_2203_08714.adjGtCheck`, `Papers.arxiv_2203_08714.adjFailKeys`,
  `Papers.arxiv_2203_08714.adjFailCount`,
  `Papers.arxiv_2203_08714.pairwise_gt_of_adjGtCheck`,
  `Papers.arxiv_2203_08714.mem_adjFailKeys_iff`.

## Source correspondence

`main.tex` (`arXiv:2203.08714`):
- Section 2 and Section 3 (, lines 210--230 and 301--343):
  computational verification harness for `M_α(1/d)` values, monotonicity on `d ≤ 12`, failure sets
  `G_d` for `13 ≤ d ≤ 20`, and monotone interval checks at `d = 20`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2203_08714

/-! ### 1. Integer prefix trie and sorted part insertion -/

/-- Prefix trie mapping ascending part lists `List ℕ` to integer numerators `ℤ`. -/
inductive PartTrie where
  /-- Empty subtrie returning `0`. -/
  | empty : PartTrie
  /-- Leaf node holding numerator `val` with no children. -/
  | leaf (val : ℤ) : PartTrie
  /-- Branch node holding numerator `val` and child tries keyed by next part. -/
  | node (val : ℤ) (children : List (ℕ × PartTrie)) : PartTrie
  deriving Repr

namespace PartTrie

/-- Association lookup in `List (ℕ × PartTrie)` returning `.empty` when absent. -/
@[expose] def assocLookup (a : ℕ) : List (ℕ × PartTrie) → PartTrie
  | [] => .empty
  | (k, t) :: xs => if Nat.beq k a then t else assocLookup a xs

/-- Lookup the integer numerator stored at key `l : List ℕ` (`0` if absent). -/
@[expose] def getInt : PartTrie → List ℕ → ℤ
  | .empty, _ => 0
  | .leaf v, [] => v
  | .leaf _, _ :: _ => 0
  | .node v _, [] => v
  | .node _ cs, k :: ks => (assocLookup k cs).getInt ks

end PartTrie

/-- Insert `x : ℕ` into a list keeping nondecreasing order. -/
@[expose] def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if Nat.ble x y then x :: y :: ys else y :: insertSorted x ys

private lemma insertSorted_perm (x : ℕ) : ∀ l : List ℕ, (insertSorted x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    simp only [insertSorted, Nat.ble_eq]
    split_ifs
    · exact List.Perm.refl _
    · exact ((insertSorted_perm x ys).cons y).trans (List.Perm.swap x y ys)

private lemma coe_insertSorted (x : ℕ) (l : List ℕ) :
    (insertSorted x l : Multiset ℕ) = x ::ₘ (l : Multiset ℕ) :=
  Multiset.coe_eq_coe.mpr (insertSorted_perm x l)

private lemma insertSorted_pairwise {x : ℕ} :
    ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → (insertSorted x l).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, hl => by
    simp only [insertSorted, Nat.ble_eq]
    rw [List.pairwise_cons] at hl
    split_ifs with hxy
    · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, List.pairwise_cons.mpr hl⟩
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact hxy
      · exact le_trans hxy (hl.1 z hzs)
    · have hlt : y < x := by omega
      refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, insertSorted_pairwise hl.2⟩
      have hmem : z ∈ x :: ys := (insertSorted_perm x ys).subset hz
      rcases List.mem_cons.mp hmem with rfl | hzs
      · exact hlt.le
      · exact hl.1 z hzs

private lemma ascParts_eq_of_parts_eq_coe {d : ℕ} (β : d.Partition) {l : List ℕ}
    (hparts : β.parts = (l : Multiset ℕ)) (hsort : l.Pairwise (· ≤ ·)) : ascParts β = l := by
  have hp : (ascParts β).Perm l :=
    Multiset.coe_eq_coe.mp ((coe_ascParts β).trans hparts)
  exact hp.eq_of_pairwise' (ascParts_sorted β) hsort

/-! ### 2. Base case `k = 0` and join--cut row certification -/

/-- Every partition of `0` has constant monotone-walk generating series `1`. -/
theorem monotoneWalkSeries_zero_eq_one (β : (0 : ℕ).Partition) (x : ℝ) :
    β.monotoneWalkSeries x = 1 := by
  have hβ : β = Nat.Partition.indiscrete 0 := Subsingleton.elim _ _
  have h1 : (1 : Equiv.Perm (Fin 0)).partition.parts = β.parts := by
    rw [hβ, Equiv.Perm.parts_partition_of_isEmpty]; simp
  have hcnt0 : β.monotoneWalkCount 0 = 1 := by
    rw [Nat.Partition.monotoneWalkCount_eq_of_parts_eq h1 0, Equiv.Perm.monotoneWalkCount_zero]
    simp
  have hcnt_succ : ∀ r : ℕ, β.monotoneWalkCount (r + 1) = 0 := fun r ↦ by
    rw [Nat.Partition.monotoneWalkCount_eq_of_parts_eq h1 (r + 1),
      Equiv.Perm.monotoneWalkCount_eq_card_tuple, Fintype.card_eq_zero_iff]
    refine ⟨fun f ↦ ?_⟩
    have hsw : ((f.1 0).1).IsSwap := Equiv.Perm.mem_transpositionSet_iff.mp (f.1 0).2
    have hlt := Equiv.Perm.stanleyBianeLabel_lt_of_isSwap hsw
    omega
  rw [Nat.Partition.monotoneWalkSeries_def, tsum_eq_single 0]
  · simp [hcnt0]
  · intro r hr
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 :=
      ⟨r - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hr)).symm⟩
    simp [hcnt_succ m]

/-- Tail-recursive accumulator for the join sum over `origRest` at smallest part `c₀`. -/
@[expose] def joinSumTrieGo (t : PartTrie) (c₀ : ℕ) (origRest : List ℕ) : List ℕ → ℤ → ℤ
  | [], acc => acc
  | p :: ps, acc =>
    joinSumTrieGo t c₀ origRest ps
      (acc + (p : ℤ) * t.getInt (insertSorted (c₀ + p) (origRest.erase p)))

/-- Tail-recursive accumulator for the `c₀ - 1` cut terms over `m = 0 .. c₀ - 2`. -/
@[expose] def cutSumTrieGo (t : PartTrie) (c₀ : ℕ) (rest : List ℕ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | m + 1, acc =>
    cutSumTrieGo t c₀ rest m
      (acc + t.getInt (insertSorted (m + 1) (insertSorted (c₀ - (m + 1)) rest)))

/-- Cleared-denominator join--cut row check at `(d, D_cur, D_prev)` for ascending list `l`. -/
@[expose] def joinCutRowOk (d D_cur D_prev : ℕ) (t_cur t_prev : PartTrie) : List ℕ → Bool
  | [] => false
  | c₀ :: rest =>
    let joinS := joinSumTrieGo t_cur c₀ rest rest 0
    let cutS := cutSumTrieGo t_cur c₀ rest (c₀ - 1) 0
    let lhs := (D_prev : ℤ) * ((d : ℤ) * t_cur.getInt (c₀ :: rest) - (joinS + cutS))
    let rhs := if Nat.beq c₀ 1 then (d : ℤ) * (D_cur : ℤ) * t_prev.getInt rest else 0
    lhs == rhs

private lemma joinSumTrieGo_eq (t : PartTrie) (c₀ : ℕ) (origRest : List ℕ) :
    ∀ (l : List ℕ) (acc : ℤ), joinSumTrieGo t c₀ origRest l acc =
      acc + (l.map fun (p : ℕ) ↦
        (p : ℤ) * t.getInt (insertSorted (c₀ + p) (origRest.erase p))).sum
  | [], acc => by simp [joinSumTrieGo]
  | p :: ps, acc => by
    rw [joinSumTrieGo, joinSumTrieGo_eq t c₀ origRest ps, List.map_cons, List.sum_cons]; ring

private lemma cutSumTrieGo_eq (t : PartTrie) (c₀ : ℕ) (rest : List ℕ) :
    ∀ (n : ℕ) (acc : ℤ), cutSumTrieGo t c₀ rest n acc =
      acc + ∑ i : Fin n,
        t.getInt (insertSorted (i.val + 1) (insertSorted (c₀ - (i.val + 1)) rest))
  | 0, acc => by simp [cutSumTrieGo]
  | m + 1, acc => by
    rw [cutSumTrieGo, cutSumTrieGo_eq t c₀ rest m, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

private lemma ascParts_head_ne_nil {k : ℕ} (α : (k + 1).Partition) : ascParts α ≠ [] := by
  intro h
  have hs := ascParts_sum α
  rw [h, List.sum_nil] at hs
  omega

/-- **Join--cut level certification soundness:** if `t_prev` certifies `k.Partition` at `q = 1/d`
with denominator `D_prev > 0` and `(ascPartsTree (k + 1)).all (joinCutRowOk d D_cur D_prev t_cur
t_prev) = true` (`k + 1 ≤ d`, `D_cur > 0`), then `t_cur` certifies `(k + 1).Partition` at
`q = 1/d` with denominator `D_cur`. -/
theorem joinCutLevel_sound {d k D_cur D_prev : ℕ} (hd : 1 ≤ d) (hk : k + 1 ≤ d)
    (hDc : 0 < D_cur) (hDp : 0 < D_prev) (t_cur t_prev : PartTrie)
    (hprev : ∀ β : k.Partition,
      ((t_prev.getInt (ascParts β) : ℚ) / (D_prev : ℚ) : ℝ) = β.monotoneWalkSeries (1 / (d : ℝ)))
    (hok : (ascPartsTree (k + 1)).all (joinCutRowOk d D_cur D_prev t_cur t_prev) = true) :
    ∀ α : (k + 1).Partition,
      ((t_cur.getInt (ascParts α) : ℚ) / (D_cur : ℚ) : ℝ) =
        α.monotoneWalkSeries (1 / (d : ℝ)) := by
  let q : ℚ := 1 / (d : ℚ)
  have hqR : (q : ℝ) = 1 / (d : ℝ) := by simp [q]
  have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hq_bound : |(q : ℝ)| * (k : ℝ) < 1 := by
    rw [hqR, one_div, abs_of_pos (inv_pos.mpr hd_posR), inv_mul_eq_div, div_lt_one hd_posR]
    exact_mod_cast (by omega : k < d)
  let cOf : (k + 1).Partition → ℕ := fun α ↦ (ascParts α).head (ascParts_head_ne_nil α)
  have hcOf : ∀ α : (k + 1).Partition, cOf α ∈ α.parts := fun α ↦
    mem_ascParts.mp (List.head_mem (ascParts_head_ne_nil α))
  let f : (k + 1).Partition → ℚ := fun α ↦ (t_cur.getInt (ascParts α) : ℚ) / (D_cur : ℚ)
  let prev : k.Partition → ℚ := fun β ↦ (t_prev.getInt (ascParts β) : ℚ) / (D_prev : ℚ)
  have hall_row : ∀ α : (k + 1).Partition,
      joinCutRowOk d D_cur D_prev t_cur t_prev (ascParts α) = true := fun α ↦ by
    rw [BTree.all_eq_all_toList, List.all_eq_true] at hok
    exact hok (ascParts α) (ascParts_mem_toList_ascPartsTree α)
  have hf_eq : ∀ α : (k + 1).Partition,
      f α - q * α.joinCutNeighborSum f (hcOf α) =
        if h1 : cOf α = 1 then
          prev (α.eraseOne (Eq.mp (congrArg (· ∈ α.parts) h1) (hcOf α)))
        else 0 := fun α ↦ by
    have hrow := hall_row α
    have hcons : cOf α :: (ascParts α).tail = ascParts α :=
      List.cons_head_tail (ascParts_head_ne_nil α)
    set c₀ := cOf α
    set rest := (ascParts α).tail
    have hparts : α.parts = ↑(c₀ :: rest) := by rw [hcons, coe_ascParts]
    have hsort_cons : (c₀ :: rest).Pairwise (· ≤ ·) := hcons ▸ ascParts_sorted α
    have hsort_rest : rest.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort_cons).2
    have hjc := α.joinCutNeighborSum_of_parts_eq_coe_cons f hparts
    have hj_asc : ∀ j : Fin rest.length,
        ascParts (α.joinErase (hcOf α) (by
          rw [hparts, ← Multiset.cons_coe, Multiset.erase_cons_head]
          exact Multiset.mem_coe.mpr (List.get_mem rest j))) =
          insertSorted (c₀ + rest.get j) (rest.erase (rest.get j)) := fun j ↦ by
      refine ascParts_eq_of_parts_eq_coe _ ?_ ?_
      · rw [Nat.Partition.parts_joinErase, hparts, ← Multiset.cons_coe, Multiset.erase_cons_head,
          Multiset.coe_erase, coe_insertSorted]
      · exact insertSorted_pairwise (hsort_rest.sublist List.erase_sublist)
    have hc_asc : ∀ s : Fin (c₀ - 1),
        ascParts (α.cutErase (hcOf α) (Nat.succ_pos s.val) (by have := s.isLt; omega)) =
          insertSorted (s.val + 1) (insertSorted (c₀ - (s.val + 1)) rest) := fun s ↦ by
      refine ascParts_eq_of_parts_eq_coe _ ?_ ?_
      · rw [Nat.Partition.parts_cutErase, hparts, ← Multiset.cons_coe, Multiset.erase_cons_head,
          coe_insertSorted, coe_insertSorted]
      · exact insertSorted_pairwise (insertSorted_pairwise hsort_rest)
    have hsum_j :
        (∑ j : Fin rest.length, ((rest.get j : ℕ) : ℚ) *
          f (α.joinErase (hcOf α) (by
            rw [hparts, ← Multiset.cons_coe, Multiset.erase_cons_head]
            exact Multiset.mem_coe.mpr (List.get_mem rest j)))) =
          (joinSumTrieGo t_cur c₀ rest rest 0 : ℚ) / (D_cur : ℚ) := by
      have hterm : ∀ j : Fin rest.length,
          ((rest.get j : ℕ) : ℚ) *
            f (α.joinErase (hcOf α) (by
              rw [hparts, ← Multiset.cons_coe, Multiset.erase_cons_head]
              exact Multiset.mem_coe.mpr (List.get_mem rest j))) =
            (((rest.get j : ℕ) : ℚ) *
              (t_cur.getInt (insertSorted (c₀ + rest.get j) (rest.erase (rest.get j))) : ℚ)) /
              (D_cur : ℚ) := fun j ↦ by
        simp only [f, hj_asc j]; ring
      have hofFn : (rest.map fun (p : ℕ) ↦
          (p : ℤ) * t_cur.getInt (insertSorted (c₀ + p) (rest.erase p))) =
          List.ofFn fun j : Fin rest.length ↦
            ((rest.get j : ℤ) *
              t_cur.getInt (insertSorted (c₀ + rest.get j) (rest.erase (rest.get j)))) :=
        List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      have hjZ := joinSumTrieGo_eq t_cur c₀ rest rest 0
      rw [zero_add, hofFn, List.sum_ofFn] at hjZ
      have hjQ : (joinSumTrieGo t_cur c₀ rest rest 0 : ℚ) =
          ∑ j : Fin rest.length, ((rest.get j : ℕ) : ℚ) *
            (t_cur.getInt (insertSorted (c₀ + rest.get j) (rest.erase (rest.get j))) : ℚ) := by
        have hc := congrArg (Int.cast : ℤ → ℚ) hjZ
        simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hc
      simp_rw [hterm, ← Finset.sum_div, hjQ]
    have hsum_c :
        (∑ s : Fin (c₀ - 1),
          f (α.cutErase (hcOf α) (Nat.succ_pos s.val) (by have := s.isLt; omega))) =
          (cutSumTrieGo t_cur c₀ rest (c₀ - 1) 0 : ℚ) / (D_cur : ℚ) := by
      have hterm : ∀ s : Fin (c₀ - 1),
          f (α.cutErase (hcOf α) (Nat.succ_pos s.val) (by have := s.isLt; omega)) =
            (t_cur.getInt (insertSorted (s.val + 1)
              (insertSorted (c₀ - (s.val + 1)) rest)) : ℚ) / (D_cur : ℚ) := fun s ↦ by
        simp only [f, hc_asc s]
      have hcQ : (cutSumTrieGo t_cur c₀ rest (c₀ - 1) 0 : ℚ) =
          ∑ s : Fin (c₀ - 1),
            (t_cur.getInt (insertSorted (s.val + 1)
              (insertSorted (c₀ - (s.val + 1)) rest)) : ℚ) := by
        have hc := congrArg (Int.cast : ℤ → ℚ) (cutSumTrieGo_eq t_cur c₀ rest (c₀ - 1) 0)
        simpa only [zero_add, Int.cast_sum] using hc
      simp_rw [hterm, ← Finset.sum_div, hcQ]
    have hjc_val : α.joinCutNeighborSum f (hcOf α) =
        ((joinSumTrieGo t_cur c₀ rest rest 0 + cutSumTrieGo t_cur c₀ rest (c₀ - 1) 0 : ℤ) : ℚ) /
          (D_cur : ℚ) := by
      rw [hjc, hsum_j, hsum_c, ← add_div, Int.cast_add]
    rw [← hcons, joinCutRowOk] at hrow
    simp only [beq_iff_eq, Nat.beq_eq] at hrow
    have hrowQ : ((D_prev : ℚ) * ((d : ℚ) * (t_cur.getInt (c₀ :: rest) : ℚ) -
        ((joinSumTrieGo t_cur c₀ rest rest 0 +
          cutSumTrieGo t_cur c₀ rest (c₀ - 1) 0 : ℤ) : ℚ))) =
        if c₀ = 1 then (d : ℚ) * (D_cur : ℚ) * (t_prev.getInt rest : ℚ) else 0 := by
      have hc := congrArg (Int.cast : ℤ → ℚ) hrow
      split_ifs at hc ⊢ <;>
        simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_zero] using hc
    have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hDcQ : (D_cur : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDc.ne'
    have hDpQ : (D_prev : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDp.ne'
    have hf_val : f α = (t_cur.getInt (c₀ :: rest) : ℚ) / (D_cur : ℚ) := by
      simp only [f, ← hcons]
    rw [hf_val, hjc_val]
    by_cases h1 : c₀ = 1
    · rw [dite_eq_left h1]
      rw [ite_eq_left h1] at hrowQ
      have herase_asc : ascParts (α.eraseOne (Eq.mp (congrArg (· ∈ α.parts) h1) (hcOf α))) =
          rest := by
        refine ascParts_eq_of_parts_eq_coe _ ?_ hsort_rest
        rw [Nat.Partition.parts_eraseOne, hparts, h1, ← Multiset.cons_coe, Multiset.erase_cons_head]
      have hprev_val :
          prev (α.eraseOne (Eq.mp (congrArg (· ∈ α.parts) h1) (hcOf α))) =
            (t_prev.getInt rest : ℚ) / (D_prev : ℚ) := by
        simp only [prev, herase_asc]
      rw [hprev_val]
      simp only [q]
      field_simp [hdQ, hDcQ, hDpQ]
      linear_combination hrowQ
    · rw [dite_eq_right h1]
      rw [ite_eq_right h1] at hrowQ
      simp only [q]
      field_simp [hdQ, hDcQ]
      have hzero : (d : ℚ) * (t_cur.getInt (c₀ :: rest) : ℚ) -
          ((joinSumTrieGo t_cur c₀ rest rest 0 +
            cutSumTrieGo t_cur c₀ rest (c₀ - 1) 0 : ℤ) : ℚ) = 0 :=
        (mul_eq_zero.mp hrowQ).resolve_left hDpQ
      linarith
  have hprev' : ∀ β : k.Partition, (prev β : ℝ) = β.monotoneWalkSeries (q : ℝ) := fun β ↦ by
    simpa only [prev, hqR, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using hprev β
  have hres := Nat.Partition.eq_monotoneWalkSeries_of_join_cut_rat_choice
    hq_bound hprev' cOf hcOf hf_eq
  exact fun α ↦ by
    simpa only [f, hqR, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using hres α

/-- Base-case trie certification at `k = 0`: `PartTrie.leaf 1` with denominator `1`. -/
theorem monotoneWalkSeries_zero_trie (x : ℝ) : ∀ β : (0 : ℕ).Partition,
    (((PartTrie.leaf 1).getInt (ascParts β) : ℚ) / ((1 : ℕ) : ℚ) : ℝ) =
      β.monotoneWalkSeries x := fun β ↦ by
  have hnil : ascParts β = [] := ascParts_eq_nil_iff.mpr rfl
  simp [hnil, PartTrie.getInt, monotoneWalkSeries_zero_eq_one]

/-- Final `(D, t)` pair of a chain starting from `(D_prev, t_prev)`. -/
@[expose] def lastLevel : ℕ → PartTrie → List (ℕ × PartTrie) → ℕ × PartTrie
  | D_prev, t_prev, [] => (D_prev, t_prev)
  | _, _, (D_cur, t_cur) :: rest => lastLevel D_cur t_cur rest

/-- Boolean join--cut chain verifier starting at level `k` (`(D_prev, t_prev)`). -/
@[expose] def joinCutChainOk (d : ℕ) : ℕ → ℕ → PartTrie → List (ℕ × PartTrie) → Bool
  | _, _, _, [] => true
  | k, D_prev, t_prev, (D_cur, t_cur) :: rest =>
    Nat.blt 0 D_cur && Nat.ble (k + 1) d &&
      (ascPartsTree (k + 1)).all (joinCutRowOk d D_cur D_prev t_cur t_prev) &&
      joinCutChainOk d (k + 1) D_cur t_cur rest

/-- Inductive soundness of `joinCutChainOk` from any starting level `k`. -/
theorem joinCutChain_sound {d : ℕ} (hd : 1 ≤ d) :
    ∀ (levels : List (ℕ × PartTrie)) (k D_prev : ℕ) (t_prev : PartTrie) {k_out : ℕ},
      k + levels.length = k_out →
      0 < D_prev →
      (∀ β : k.Partition,
        ((t_prev.getInt (ascParts β) : ℚ) / (D_prev : ℚ) : ℝ) =
          β.monotoneWalkSeries (1 / (d : ℝ))) →
      joinCutChainOk d k D_prev t_prev levels = true →
      0 < (lastLevel D_prev t_prev levels).1 ∧
        ∀ α : k_out.Partition,
          (((lastLevel D_prev t_prev levels).2.getInt (ascParts α) : ℚ) /
            ((lastLevel D_prev t_prev levels).1 : ℚ) : ℝ) =
            α.monotoneWalkSeries (1 / (d : ℝ))
  | [], _, D_prev, t_prev, _, rfl, hDp, hprev, _ => ⟨hDp, by simpa [lastLevel] using hprev⟩
  | (D_cur, t_cur) :: rest, k, D_prev, t_prev, k_out, hk_eq, hDp, hprev, hok => by
    simp only [joinCutChainOk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hok
    have hDc : 0 < D_cur := hok.1.1.1
    have hk : k + 1 ≤ d := hok.1.1.2
    have hrow : (ascPartsTree (k + 1)).all (joinCutRowOk d D_cur D_prev t_cur t_prev) = true :=
      hok.1.2
    have hnext := joinCutLevel_sound hd hk hDc hDp t_cur t_prev hprev hrow
    exact joinCutChain_sound hd rest (k + 1) D_cur t_cur
      (by simp only [List.length_cons] at hk_eq; omega) hDc hnext hok.2

/-- Full-tower join--cut soundness from `k = 0` to `d`. -/
theorem joinCutTower_sound {d D_out : ℕ} {t_out : PartTrie} (hd : 1 ≤ d)
    (levels : List (ℕ × PartTrie)) (hlen : levels.length = d)
    (hlast : lastLevel 1 (.leaf 1) levels = (D_out, t_out))
    (hok : joinCutChainOk d 0 1 (.leaf 1) levels = true) :
    0 < D_out ∧ ∀ α : d.Partition,
      ((t_out.getInt (ascParts α) : ℚ) / (D_out : ℚ) : ℝ) =
        α.monotoneWalkSeries (1 / (d : ℝ)) := by
  have h := joinCutChain_sound hd levels 0 1 (.leaf 1) (k_out := d) (by omega) Nat.zero_lt_one
    (monotoneWalkSeries_zero_trie (1 / (d : ℝ))) hok
  rwa [hlast] at h

/-! ### 3. Chain monotonicity and failure-set extraction -/

/-- Check whether `t.getInt b < t.getInt a` for every adjacent pair `a, b` in `l`. -/
@[expose] def adjGtCheck (t : PartTrie) : List (List ℕ) → Bool
  | [] | [_] => true
  | a :: b :: rest => decide (t.getInt b < t.getInt a) && adjGtCheck t (b :: rest)

/-- Extract all elements `a` in `l` whose immediate successor `b` in `l` satisfies
`t.getInt a < t.getInt b`. -/
@[expose] def adjFailKeys (t : PartTrie) : List (List ℕ) → List (List ℕ)
  | [] | [_] => []
  | a :: b :: rest =>
    if decide (t.getInt a < t.getInt b) then a :: adjFailKeys t (b :: rest)
    else adjFailKeys t (b :: rest)

/-- Count of adjacent elements `a, b` in `l` with `t.getInt a < t.getInt b`. -/
@[expose] def adjFailCount (t : PartTrie) : List (List ℕ) → ℕ
  | [] | [_] => 0
  | a :: b :: rest =>
    (if decide (t.getInt a < t.getInt b) then 1 else 0) + adjFailCount t (b :: rest)

private lemma adjFailCount_eq_length_adjFailKeys (t : PartTrie) :
    ∀ l : List (List ℕ), adjFailCount t l = (adjFailKeys t l).length
  | [] | [_] => rfl
  | a :: b :: rest => by
    simp only [adjFailCount, adjFailKeys]
    split_ifs <;> simp [adjFailCount_eq_length_adjFailKeys t (b :: rest), Nat.add_comm]

private lemma mem_adjFailKeys_head_iff (t : PartTrie) (a : List ℕ) (l : List (List ℕ))
    (hs : (a :: l).Pairwise (List.Lex (· < ·))) :
    a ∈ adjFailKeys t (a :: l) ↔
      match l with
      | [] => False
      | b :: _ => t.getInt a < t.getInt b := by
  cases l with
  | nil => simp [adjFailKeys]
  | cons b rest =>
    have hnot : a ∉ adjFailKeys t (b :: rest) := fun hmem ↦ by
      have sub : ∀ xs : List (List ℕ), ∀ x ∈ adjFailKeys t xs, x ∈ xs := by
        intro xs x hx
        induction xs with
        | nil => simp [adjFailKeys] at hx
        | cons u us ih =>
          cases us with
          | nil => simp [adjFailKeys] at hx
          | cons v vs =>
            simp only [adjFailKeys] at hx
            split_ifs at hx
            · rcases List.mem_cons.mp hx with rfl | hrest
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (ih hrest)
            · exact List.mem_cons_of_mem _ (ih hx)
      have ha_mem := sub (b :: rest) a hmem
      have hlt := (List.pairwise_cons.mp hs).1 a ha_mem
      exact lt_irrefl a hlt
    simp only [adjFailKeys, decide_eq_true_eq]
    split_ifs with hlt
    · simp [hlt]
    · simp [hlt, hnot]

/-- A chain check `adjGtCheck t l = true` implies pairwise strict decrease `t.getInt b <
t.getInt a` along `l`. -/
theorem pairwise_gt_of_adjGtCheck (t : PartTrie) :
    ∀ {l : List (List ℕ)}, adjGtCheck t l = true →
      l.Pairwise (fun a b ↦ t.getInt b < t.getInt a)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [adjGtCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_gt_of_adjGtCheck t h.2
    refine List.pairwise_cons.mpr ⟨fun c hc ↦ ?_, ih⟩
    rcases List.mem_cons.mp hc with rfl | hcre
    · exact h.1
    · exact lt_trans ((List.pairwise_cons.mp ih).1 c hcre) h.1

private lemma listLex_irrefl (a : List ℕ) : ¬ List.Lex (· < ·) a a := lt_irrefl a
private lemma listLex_asymm {a b : List ℕ} (h : List.Lex (· < ·) a b) : ¬ List.Lex (· < ·) b a :=
  lt_asymm (α := List ℕ) h
private lemma listLex_trans {a b c : List ℕ} (h₁ : List.Lex (· < ·) a b)
    (h₂ : List.Lex (· < ·) b c) : List.Lex (· < ·) a c := lt_trans (α := List ℕ) h₁ h₂

/-- From a pairwise `List.Lex (· < ·)` and pairwise `(t.getInt b < t.getInt a)` list `l`,
any `a, b ∈ l` with `List.Lex (· < ·) a b` satisfy `t.getInt b < t.getInt a`. -/
theorem lt_of_lex_of_pairwise (t : PartTrie) :
    ∀ {l : List (List ℕ)}, l.Pairwise (List.Lex (· < ·)) →
      l.Pairwise (fun a b ↦ t.getInt b < t.getInt a) →
      ∀ {a b : List ℕ}, a ∈ l → b ∈ l → List.Lex (· < ·) a b → t.getInt b < t.getInt a
  | [], _, _, _, _, ha, _, _ => absurd ha (by simp)
  | _ :: _, hlx, hgt, _, _, ha, hb, hab => by
    rw [List.pairwise_cons] at hlx hgt
    rcases List.mem_cons.mp ha with rfl | hax <;> rcases List.mem_cons.mp hb with rfl | hbx
    · exact absurd hab (listLex_irrefl _)
    · exact hgt.1 _ hbx
    · exact absurd (listLex_trans hab (hlx.1 _ hax)) (listLex_irrefl _)
    · exact lt_of_lex_of_pairwise t hlx.2 hgt.2 hax hbx hab

private lemma adjFailKeys_sublist (t : PartTrie) :
    ∀ l : List (List ℕ), (adjFailKeys t l).Sublist l
  | [] => .slnil
  | [x] => .cons x .slnil
  | a :: b :: rest => by
    simp only [adjFailKeys]
    split_ifs
    · exact (adjFailKeys_sublist t (b :: rest)).cons_cons a
    · exact (adjFailKeys_sublist t (b :: rest)).cons a

private lemma mem_adjFailKeys_iff_exists_succ (t : PartTrie) :
    ∀ {l : List (List ℕ)}, l.Pairwise (List.Lex (· < ·)) → ∀ {a : List ℕ},
      a ∈ adjFailKeys t l ↔
        a ∈ l ∧ ∃ b ∈ l, List.Lex (· < ·) a b ∧
          (∀ c ∈ l, ¬ (List.Lex (· < ·) a c ∧ List.Lex (· < ·) c b)) ∧
          t.getInt a < t.getInt b
  | [], _, a => by simp [adjFailKeys]
  | [_], _, _ => by
    simp only [adjFailKeys, List.not_mem_nil, List.mem_singleton, false_iff, not_and,
      not_exists]
    rintro rfl b rfl hlt - -
    exact absurd hlt (listLex_irrefl _)
  | x :: y :: rest, hs, a => by
    have hcons := List.pairwise_cons.mp hs
    have hcons_yr := List.pairwise_cons.mp hcons.2
    have ih := mem_adjFailKeys_iff_exists_succ t hcons.2 (a := a)
    by_cases hax : a = x
    · subst hax
      have hlhs : a ∈ adjFailKeys t (a :: y :: rest) ↔ t.getInt a < t.getInt y := by
        simpa using mem_adjFailKeys_head_iff t a (y :: rest) hs
      rw [hlhs]
      refine ⟨fun hlt ↦ ⟨List.mem_cons_self, y, List.mem_cons_of_mem _ List.mem_cons_self,
          hcons.1 y List.mem_cons_self, fun c hc ⟨hac, hcy⟩ ↦ ?_, hlt⟩,
        fun ⟨_, b, hb, hlt, hnob, hval⟩ ↦ ?_⟩
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact listLex_irrefl _ hac
        · rcases List.mem_cons.mp hc' with rfl | hc''
          · exact listLex_irrefl _ hcy
          · exact listLex_asymm hcy (hcons_yr.1 _ hc'')
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact absurd hlt (listLex_irrefl _)
        · rcases List.mem_cons.mp hb' with rfl | hb''
          · exact hval
          · exact absurd ⟨hcons.1 y List.mem_cons_self, hcons_yr.1 _ hb''⟩
              (hnob y (List.mem_cons_of_mem _ List.mem_cons_self))
    · have hlhs : a ∈ adjFailKeys t (x :: y :: rest) ↔ a ∈ adjFailKeys t (y :: rest) := by
        simp only [adjFailKeys]
        split_ifs
        · simp [hax]
        · rfl
      rw [hlhs, ih]
      have ha_mem : a ∈ x :: y :: rest ↔ a ∈ y :: rest := by simp [hax]
      refine ⟨fun ⟨hayr, b, hbyr, hab, hnob, hval⟩ ↦
          ⟨ha_mem.mpr hayr, b, List.mem_cons_of_mem _ hbyr, hab, fun c hc ⟨hac, hcb⟩ ↦ ?_, hval⟩,
        fun ⟨ha, b, hb, hab, hnob, hval⟩ ↦ ?_⟩
      · rcases List.mem_cons.mp hc with rfl | hcyr
        · exact listLex_asymm hac (hcons.1 _ hayr)
        · exact hnob c hcyr ⟨hac, hcb⟩
      · have hayr := ha_mem.mp ha
        rcases List.mem_cons.mp hb with rfl | hbyr
        · exact absurd (listLex_trans hab (hcons.1 _ hayr)) (listLex_irrefl _)
        · exact ⟨hayr, b, hbyr, hab, fun c hc ↦ hnob c (List.mem_cons_of_mem _ hc), hval⟩

private lemma getInt_lt_iff_series_lt {d D : ℕ} (hD : 0 < D) (t : PartTrie)
    (ht : ∀ α : d.Partition,
      ((t.getInt (ascParts α) : ℚ) / (D : ℚ) : ℝ) = α.monotoneWalkSeries (1 / (d : ℝ)))
    {α β : d.Partition} :
    t.getInt (ascParts α) < t.getInt (ascParts β) ↔
      α.monotoneWalkSeries (1 / (d : ℝ)) < β.monotoneWalkSeries (1 / (d : ℝ)) := by
  rw [← ht α, ← ht β]
  have hD' : (0 : ℝ) < ((D : ℚ) : ℝ) := by exact_mod_cast hD
  rw [div_lt_div_iff_of_pos_right hD']
  norm_cast

/-- Universal dictionary monotonicity on `d.Partition` from `adjGtCheck t (ascPartsTree d).toList`.
-/
theorem procesi_lt_of_adjGtCheck {d D : ℕ} (hD : 0 < D) (t : PartTrie)
    (ht : ∀ α : d.Partition,
      ((t.getInt (ascParts α) : ℚ) / (D : ℚ) : ℝ) = α.monotoneWalkSeries (1 / (d : ℝ)))
    (hok : adjGtCheck t (ascPartsTree d).toList = true) :
    ∀ α β : d.Partition, ProcesiGT α β →
      β.monotoneWalkSeries (1 / (d : ℝ)) < α.monotoneWalkSeries (1 / (d : ℝ)) := by
  intro α β hgt
  rw [procesiGT_def, dictLT_def] at hgt
  have hp := pairwise_gt_of_adjGtCheck t hok
  have hlt := lt_of_lex_of_pairwise t (pairwise_toList_ascPartsTree d) hp
    (ascParts_mem_toList_ascPartsTree α) (ascParts_mem_toList_ascPartsTree β) hgt
  exact (getInt_lt_iff_series_lt hD t ht).mp hlt

/-- Strict dictionary decrease on the half-open interval `(lo, hi]` of `d.Partition` from a
filtered `adjGtCheck`. -/
theorem interval_lt_of_adjGtCheck {d D : ℕ} (hD : 0 < D) (t : PartTrie)
    (ht : ∀ α : d.Partition,
      ((t.getInt (ascParts α) : ℚ) / (D : ℚ) : ℝ) = α.monotoneWalkSeries (1 / (d : ℝ)))
    (lo hi : d.Partition)
    (hok : adjGtCheck t ((ascPartsTree d).toList.filter fun l ↦
      lexLtBool (ascParts lo) l && lexLeBool l (ascParts hi)) = true) :
    ∀ α β : d.Partition, DictLT lo α → DictLT α β → DictLE β hi →
      β.monotoneWalkSeries (1 / (d : ℝ)) < α.monotoneWalkSeries (1 / (d : ℝ)) := by
  intro α β hlo hαβ hhi
  let p : List ℕ → Bool := fun l ↦ lexLtBool (ascParts lo) l && lexLeBool l (ascParts hi)
  have hp_α : p (ascParts α) = true := by
    simp only [p, Bool.and_eq_true, lexLtBool_ascParts_eq_decide, lexLeBool_ascParts_eq_decide,
      decide_eq_true_eq]
    exact ⟨hlo, (hαβ.dictLE).trans hhi⟩
  have hp_β : p (ascParts β) = true := by
    simp only [p, Bool.and_eq_true, lexLtBool_ascParts_eq_decide, lexLeBool_ascParts_eq_decide,
      decide_eq_true_eq]
    exact ⟨hlo.trans hαβ, hhi⟩
  have hsub : ((ascPartsTree d).toList.filter p).Pairwise (List.Lex (· < ·)) :=
    (pairwise_toList_ascPartsTree d).filter p
  have hp := pairwise_gt_of_adjGtCheck t hok
  have hlt := lt_of_lex_of_pairwise t hsub hp
    (List.mem_filter.mpr ⟨ascParts_mem_toList_ascPartsTree α, hp_α⟩)
    (List.mem_filter.mpr ⟨ascParts_mem_toList_ascPartsTree β, hp_β⟩)
    ((dictLT_def α β).mp hαβ)
  exact (getInt_lt_iff_series_lt hD t ht).mp hlt

/-- Exact equivalence between membership in `adjFailKeys t (ascPartsTree d).toList` and being a
consecutive failure `α` with `dictSucc? α = some β` and `M_α(1/d) < M_β(1/d)`. -/
theorem mem_adjFailKeys_iff {d D : ℕ} (hD : 0 < D) (t : PartTrie)
    (ht : ∀ α : d.Partition,
      ((t.getInt (ascParts α) : ℚ) / (D : ℚ) : ℝ) = α.monotoneWalkSeries (1 / (d : ℝ)))
    (α : d.Partition) :
    ascParts α ∈ adjFailKeys t (ascPartsTree d).toList ↔
      ∃ β : d.Partition, dictSucc? α = some β ∧
        α.monotoneWalkSeries (1 / (d : ℝ)) < β.monotoneWalkSeries (1 / (d : ℝ)) := by
  rw [mem_adjFailKeys_iff_exists_succ t (pairwise_toList_ascPartsTree d)]
  refine ⟨fun ⟨_, l', hl', hlex, hnob, hval⟩ ↦ ?_, fun ⟨β, hsucc, hlt⟩ ↦ ?_⟩
  · obtain ⟨hpos, hsum, hsort⟩ := mem_toList_ascPartsTree_iff.mp hl'
    let β := ofAscParts d l' hpos hsum hsort
    have hβ : ascParts β = l' := ascParts_ofAscParts ..
    have hsucc : IsDictSucc α β := by
      refine (isDictSucc_def α β).mpr ⟨(dictLT_def α β).mpr (hβ ▸ hlex), fun γ ⟨hαγ, hγβ⟩ ↦ ?_⟩
      exact hnob (ascParts γ) (ascParts_mem_toList_ascPartsTree γ)
        ⟨(dictLT_def α γ).mp hαγ, hβ ▸ (dictLT_def γ β).mp hγβ⟩
    exact ⟨β, isDictSucc_iff_dictSucc?.mp hsucc,
      (getInt_lt_iff_series_lt hD t ht).mp (hβ ▸ hval)⟩
  · have hsucc' := isDictSucc_iff_dictSucc?.mpr hsucc
    refine ⟨ascParts_mem_toList_ascPartsTree α, ascParts β, ascParts_mem_toList_ascPartsTree β,
      (dictLT_def α β).mp hsucc'.dictLT, fun c hc ⟨hac, hcβ⟩ ↦ ?_,
      (getInt_lt_iff_series_lt hD t ht).mpr hlt⟩
    obtain ⟨hpos, hsum, hsort⟩ := mem_toList_ascPartsTree_iff.mp hc
    let γ := ofAscParts d c hpos hsum hsort
    have hγ : ascParts γ = c := ascParts_ofAscParts ..
    exact hsucc'.not_between ⟨(dictLT_def α γ).mpr (hγ ▸ hac), (dictLT_def γ β).mpr (hγ ▸ hcβ)⟩

/-- Exact cardinality bridge: `(Finset.univ.filter P).card = adjFailCount t (ascPartsTree d).toList`
when `P α` characterizes consecutive failures at rank `d`. -/
theorem card_filter_eq_adjFailCount {d D : ℕ} (hD : 0 < D) (t : PartTrie)
    (ht : ∀ α : d.Partition,
      ((t.getInt (ascParts α) : ℚ) / (D : ℚ) : ℝ) = α.monotoneWalkSeries (1 / (d : ℝ)))
    (P : d.Partition → Prop) [DecidablePred P]
    (hP : ∀ α : d.Partition, P α ↔
      ∃ β : d.Partition, dictSucc? α = some β ∧
        α.monotoneWalkSeries (1 / (d : ℝ)) < β.monotoneWalkSeries (1 / (d : ℝ))) :
    (Finset.univ.filter P).card = adjFailCount t (ascPartsTree d).toList := by
  have himg : (Finset.univ.filter P).image ascParts =
      (adjFailKeys t (ascPartsTree d).toList).toFinset := by
    ext l
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    refine ⟨fun ⟨α, hPα, h⟩ ↦ h ▸ (mem_adjFailKeys_iff hD t ht α).mpr ((hP α).mp hPα),
      fun hl ↦ ?_⟩
    have hl_tree : l ∈ (ascPartsTree d).toList :=
      (adjFailKeys_sublist t (ascPartsTree d).toList).subset hl
    obtain ⟨hpos, hsum, hsort⟩ := mem_toList_ascPartsTree_iff.mp hl_tree
    let α := ofAscParts d l hpos hsum hsort
    have hα : ascParts α = l := ascParts_ofAscParts ..
    exact ⟨α, (hP α).mpr ((mem_adjFailKeys_iff hD t ht α).mp (hα.symm ▸ hl)), hα⟩
  have hnodup : (adjFailKeys t (ascPartsTree d).toList).Nodup :=
    (nodup_toList_ascPartsTree d).sublist (adjFailKeys_sublist t (ascPartsTree d).toList)
  rw [← Finset.card_image_of_injective _ ascParts_injective, himg,
    List.toFinset_card_of_nodup hnodup, ← adjFailCount_eq_length_adjFailKeys]

end Papers.arxiv_2203_08714
