module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Fuchs, Alexandre Kirillov, "Jordan
   types of triangular matrices over a finite field", arXiv:2204.00066 (v1),
   https://arxiv.org/abs/2204.00066, DOI: https://doi.org/10.1007/s40598-022-00214-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2204_00066.QuotientPoly

/-!
# Appendix Table ($P_\lambda$, $n(\lambda) \le 10$) and Erratum 8 Disproofs

Formalizes Section 7 (`main.tex`, lines 465–618): verifies all
137 Appendix rows (`n = 2..10`) via a proved-sound memoized verifier in Lean's kernel (`rfl`),
proves exhaustiveness against `Nat.Partition n` (`2 ≤ n ≤ 10`), verifies the line-467 examples
(`31`, `51^3`) and three bracket-typo rows, and proves disproofs plus repaired values for all six
Erratum 8 rows.

## Main declarations

- **List-partition statistics & corner reduction**: `listPartition`, `listPartition_parts`,
  `listColLen`, `colLen_listPartition`, `listEStat`, `eStat_listPartition`, `listDStat`,
  `dStat_listPartition`, `isDescPosList`, `isDescPosList_iff`, `insertDesc`, `decPart`,
  `decPart_sortedGE`, `decPart_pos`, `decPart_sum`, `cornersEquivDedup`,
  `erasePartition_parts_eq_listPartition_decPart`.
- **Polynomial arithmetic & memoized verifier**: `ofCoeffList`, `coeff_ofCoeffList`,
  `polyAddList`, `ofCoeffList_polyAddList`, `polyShift`, `ofCoeffList_polyShift`, `polyGeomMul`,
  `ofCoeffList_polyGeomMul`, `polyShiftGeomMulList`, `ofCoeffList_polyShiftGeomMulList`,
  `rStepSumAux`, `rStepLookup`, `rStepLookup_sound`, `verifyTableAux`, `verifyTableAux_sound`.
- **Appendix table & completeness (`n = 2..10`)**: `appendixEntries`, `appendixTable`,
  `appendixTable_eq_filter`, `appendixEntries_verified`, `appendixTable_sound`,
  `pPoly_eq_of_mem_appendixTable`, `appendixTable_nodup`, `appendixTable_rows_nodup`,
  `appendixTable_length`, `appendixTable_counts`, `appendixTable_complete`,
  `card_partition_eq_appendixTable_count`.
- **Worked examples, bracket typos & Erratum 8**: `example_line467_three_one`,
  `example_line467_five_one_cubed`, `appendix_bracket_typo_rows`, `erratum_appendix_432`,
  `erratum_appendix_721`, `erratum_appendix_532`, `erratum_appendix_442`, `erratum_appendix_433`,
  `erratum_appendix_4321`, `erratum_appendix_all`.

## Source correspondence & errata (lines 465–618)

- **Line 467 examples**: `example_line467_three_one`, `example_line467_five_one_cubed` (prose
  prints `31\ q^21Q^2\ [1,3]`; line 478 and $P_{31}$ give $q^2 Q^2 [1, 3]$).
- **Lines 471–617 table (`n = 2..10`)**: `appendixTable`, `appendixEntries_verified`,
  `appendixTable_sound`, `pPoly_eq_of_mem_appendixTable`, `appendixTable_length`,
  `appendixTable_counts`, `appendixTable_complete`, `card_partition_eq_appendixTable_count`.
- **Lines 524, 530, 535 missing `[`**: `appendix_bracket_typo_rows` (`51^3`, `3^2 2`, `2^4`).
- **Erratum 8**: `432` (`329`→`357`, $q^5$), `721` (`136`→`146`, $q^3$), `532` (`654`→`682`, $q^5$),
  `4^2 2` (`404`→`432`, $q^5$), `43^2` (`533`→`561`, $q^6$), `4321` (`154`→`155` at $q^3$,
  `3217`→`3185` at $q^8$), proved in `erratum_appendix_*`.
-/

@[expose] public section

namespace Papers.arxiv_2204_00066

open scoped BigOperators

/-! ### Section 1: List-Partition Statistics and Corner Reduction -/

section ListPartitions

/-- Construct an integer partition of `l.sum` from the positive entries of `l`. -/
def listPartition (l : List ℕ) : l.sum.Partition := Nat.Partition.ofSums l.sum ↑l (by simp)

/-- Definitional unfolding of `listPartition`. -/
theorem listPartition_def (l : List ℕ) :
    listPartition l = Nat.Partition.ofSums l.sum ↑l (by simp) := rfl

/-- When every entry of `l` is positive, `(listPartition l).parts = ↑l`. -/
@[simp] theorem listPartition_parts {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) :
    (listPartition l).parts = ↑l := by
  rw [listPartition_def, Nat.Partition.ofSums_parts]
  exact Multiset.filter_eq_self.mpr (by simpa using fun x hx ↦ (hpos x hx).ne')

/-- Computable column length $\lambda'_{j+1}$ of a list partition `l`. -/
def listColLen (l : List ℕ) (j : ℕ) : ℕ := l.countP (j < ·)

/-- Definitional unfolding of `listColLen`. -/
theorem listColLen_def (l : List ℕ) (j : ℕ) : listColLen l j = l.countP (j < ·) := rfl

/-- For any positive list `l`, `colLen (listPartition l) j` equals `listColLen l j`. -/
theorem colLen_listPartition {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) (j : ℕ) :
    colLen (listPartition l) j = listColLen l j := by
  rw [colLen_def, YoungDiagram.colLen_ofPartition, listPartition_parts hpos, Multiset.filter_coe,
    Multiset.coe_card, ← List.countP_eq_length_filter, listColLen_def]

/-- Computable $(q - 1)$-exponent $e(\lambda) = n(\lambda) - N(\lambda)$ for a list `l`. -/
def listEStat (l : List ℕ) : ℕ := l.sum - l.length

/-- Definitional unfolding of `listEStat`. -/
theorem listEStat_def (l : List ℕ) : listEStat l = l.sum - l.length := rfl

/-- For any positive list `l`, `eStat (listPartition l)` equals `listEStat l`. -/
theorem eStat_listPartition {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) :
    eStat (listPartition l) = listEStat l := by
  rw [eStat_def, listPartition_parts hpos, Multiset.coe_card, listEStat_def]

/-- Computable $q$-valuation exponent $d(\lambda)$ for a list `l`. -/
def listDStat (l : List ℕ) : ℕ :=
  l.sum * (l.sum - 1) / 2 - l.length * (l.length - 1) / 2 -
    ((List.range (l.foldr max 0 - 1)).map fun i ↦ listColLen l i * listColLen l (i + 1)).sum

/-- Definitional unfolding of `listDStat`. -/
theorem listDStat_def (l : List ℕ) : listDStat l = l.sum * (l.sum - 1) / 2 -
    l.length * (l.length - 1) / 2 - ((List.range (l.foldr max 0 - 1)).map fun i ↦
      listColLen l i * listColLen l (i + 1)).sum := rfl

private theorem mem_foldr_max_of_ne_nil : ∀ {l : List ℕ}, l ≠ [] → l.foldr max 0 ∈ l
  | [], h => absurd rfl h | [x], _ => by simp
  | x :: y :: rest, _ => by
    have ih := mem_foldr_max_of_ne_nil (l := y :: rest) (by simp)
    change max x ((y :: rest).foldr max 0) ∈ x :: y :: rest
    rcases le_total x ((y :: rest).foldr max 0) with h | h
    · rw [max_eq_right h]; exact List.mem_cons_of_mem x ih
    · rw [max_eq_left h]; exact List.mem_cons_self

private theorem le_foldr_max : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.foldr max 0
  | [], _, hx => by simp at hx
  | _ :: _, _, hx => (List.mem_cons.mp hx).elim (fun h ↦ h ▸ le_max_left _ _)
      fun h ↦ (le_foldr_max h).trans (le_max_right _ _)

private theorem largestPart_listPartition {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) :
    (listPartition l).largestPart = l.foldr max 0 := by
  cases l with | nil => simpa using Nat.Partition.largestPart_zero (listPartition []) | cons a as =>
    have hmem := mem_foldr_max_of_ne_nil (l := a :: as) (by simp)
    rw [Nat.Partition.largestPart_eq_iff (hpos _ hmem), listPartition_parts hpos]
    exact ⟨Multiset.mem_coe.mpr hmem, fun x hx ↦ le_foldr_max (Multiset.mem_coe.mp hx)⟩

private theorem finset_sum_range_eq_list_sum_map (k : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range k, f i = ((List.range k).map f).sum := by
  induction k with | zero => simp | succ k ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

/-- For any positive list `l`, `dStat (listPartition l)` equals `listDStat l`. -/
theorem dStat_listPartition {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) :
    dStat (listPartition l) = listDStat l := by
  rw [dStat_def, listDStat_def, Nat.choose_two_right, Nat.choose_two_right,
    listPartition_parts hpos, Multiset.coe_card, largestPart_listPartition hpos,
    finset_sum_range_eq_list_sum_map]; simp only [colLen_listPartition hpos]

/-- Computable check that `l` is descending (`SortedGE`) with all entries positive. -/
def isDescPosList : List ℕ → Bool
  | [] => true
  | [x] => decide (0 < x)
  | x :: y :: rest => decide (y ≤ x) && isDescPosList (y :: rest)

/-- Characterization of `isDescPosList l = true` as `l.SortedGE ∧ ∀ x ∈ l, 0 < x`. -/
theorem isDescPosList_iff {l : List ℕ} :
    isDescPosList l = true ↔ l.SortedGE ∧ ∀ x ∈ l, 0 < x := by
  induction l with
  | nil => simp [isDescPosList, List.sortedGE_nil]
  | cons x xs ih =>
    cases xs with
    | nil => simp [isDescPosList, (List.pairwise_singleton _ _).sortedGE]
    | cons y ys =>
      simp only [isDescPosList, Bool.and_eq_true, decide_eq_true_eq, ih]; constructor
      · rintro ⟨hyx, hsort, hpos⟩
        refine ⟨(List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hsort.pairwise⟩).sortedGE, fun z hz ↦ ?_⟩
        · rcases List.mem_cons.mp hz with rfl | hz'
          exacts [hyx, le_trans ((List.pairwise_cons.mp hsort.pairwise).1 z hz') hyx]
        · rcases List.mem_cons.mp hz with rfl | hz'
          exacts [lt_of_lt_of_le (hpos y List.mem_cons_self) hyx, hpos z hz']
      · rintro ⟨hsort, hpos⟩
        exact ⟨(List.pairwise_cons.mp hsort.pairwise).1 y List.mem_cons_self,
          hsort.pairwise.tail.sortedGE, fun z hz ↦ hpos z (List.mem_cons_of_mem _ hz)⟩

/-- Insert `y` into a descending list while preserving descending order. -/
def insertDesc (y : ℕ) : List ℕ → List ℕ
  | [] => [y]
  | a :: as => if a ≤ y then y :: a :: as else a :: insertDesc y as

/-- Definitional unfolding of `insertDesc` on `[]`. -/
@[simp] theorem insertDesc_nil (y : ℕ) : insertDesc y [] = [y] := rfl

/-- Definitional unfolding of `insertDesc` on `a :: as`. -/
@[simp] theorem insertDesc_cons (y a : ℕ) (as : List ℕ) :
    insertDesc y (a :: as) = if a ≤ y then y :: a :: as else a :: insertDesc y as := rfl

private theorem mem_insertDesc {y a : ℕ} {l : List ℕ} : a ∈ insertDesc y l ↔ a = y ∨ a ∈ l := by
  induction l with | nil => simp | cons b bs ih =>
    rw [insertDesc_cons]; split_ifs <;> simp [ih, or_left_comm]

private theorem coe_insertDesc (y : ℕ) (l : List ℕ) :
    (↑(insertDesc y l) : Multiset ℕ) = y ::ₘ ↑l := by
  induction l with | nil => simp | cons b bs ih =>
    rw [insertDesc_cons]; split_ifs; · rfl
    · change b ::ₘ ↑(insertDesc y bs) = y ::ₘ (b ::ₘ ↑bs); rw [ih, Multiset.cons_swap]

private theorem sortedGE_insertDesc {y : ℕ} {l : List ℕ} (hl : l.SortedGE) :
    (insertDesc y l).SortedGE := by
  induction l with | nil => exact (List.pairwise_singleton _ _).sortedGE | cons b bs ih =>
    rw [insertDesc_cons]; split_ifs with hby
    · refine (List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hl.pairwise⟩).sortedGE
      rcases List.mem_cons.mp hz with rfl | hz'
      exacts [hby, le_trans ((List.pairwise_cons.mp hl.pairwise).1 z hz') hby]
    · refine (List.pairwise_cons.mpr
        ⟨fun z hz ↦ ?_, (ih hl.pairwise.tail.sortedGE).pairwise⟩).sortedGE
      rw [mem_insertDesc] at hz
      exact hz.elim (fun _ ↦ by omega) ((List.pairwise_cons.mp hl.pairwise).1 z)

/-- Remove one copy of `x` from `l` and, when `1 < x`, reinsert `x - 1` in descending order. -/
def decPart (x : ℕ) (l : List ℕ) : List ℕ :=
  if 1 < x then insertDesc (x - 1) (l.erase x) else l.erase x

/-- Definitional unfolding of `decPart`. -/
theorem decPart_def (x : ℕ) (l : List ℕ) :
    decPart x l = if 1 < x then insertDesc (x - 1) (l.erase x) else l.erase x := rfl

/-- `decPart x l` preserves descending order `SortedGE`. -/
theorem decPart_sortedGE {x : ℕ} {l : List ℕ} (hl : l.SortedGE) : (decPart x l).SortedGE := by
  rw [decPart_def]
  have her : (l.erase x).SortedGE := (hl.pairwise.sublist List.erase_sublist).sortedGE
  split_ifs; exacts [sortedGE_insertDesc her, her]

/-- `decPart x l` preserves positivity of all entries. -/
theorem decPart_pos {x : ℕ} {l : List ℕ} (hpos : ∀ a ∈ l, 0 < a) : ∀ a ∈ decPart x l, 0 < a := by
  rw [decPart_def]; split_ifs with hx
  · intro a ha; rw [mem_insertDesc] at ha
    exact ha.elim (fun _ ↦ by omega) fun ha' ↦ hpos a (List.mem_of_mem_erase ha')
  · exact fun a ha ↦ hpos a (List.mem_of_mem_erase ha)

/-- Removing a box from part `x ∈ l` drops the sum of `l` by `1`. -/
theorem decPart_sum {x : ℕ} {l : List ℕ} (hx : x ∈ l) (hpos : ∀ a ∈ l, 0 < a) :
    (decPart x l).sum + 1 = l.sum := by
  have hx_pos := hpos x hx
  have hsum_er : (l.erase x).sum + x = l.sum := by
    have := (List.perm_cons_erase hx).sum_eq; simp only [List.sum_cons] at this; omega
  rw [decPart_def]; split_ifs with h1
  · have := congrArg Multiset.sum (coe_insertDesc (x - 1) (l.erase x)); simp at this; omega
  · rw [show x = 1 by omega] at hsum_er ⊢; exact hsum_er

private theorem coe_decPart {x : ℕ} {l : List ℕ} (hx : x ∈ l) (hpos : ∀ a ∈ l, 0 < a) :
    (↑(decPart x l) : Multiset ℕ) =
      if 1 < x then (x - 1) ::ₘ (↑l : Multiset ℕ).erase x else (↑l : Multiset ℕ).erase 1 := by
  have hx_pos := hpos x hx; rw [decPart_def]; split_ifs with h1
  · rw [coe_insertDesc, Multiset.coe_erase]
  · rw [show x = 1 by omega, Multiset.coe_erase]

/-- Explicit bijection between removable corners `(i, j)` of `listPartition l` and distinct
parts `x ∈ l.dedup` via `c ↦ c.2 + 1`. -/
def cornersEquivDedup {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) :
    (YoungDiagram.ofPartition (listPartition l)).corners ≃ {x : ℕ // x ∈ l.dedup} where
  toFun c := ⟨c.1.2 + 1, by
    rw [List.mem_dedup]; have hmem := (mem_parts_iff_exists_isCorner (listPartition l)
      (c.1.2 + 1)).mpr ⟨c.1, YoungDiagram.mem_corners.mp c.2, rfl⟩
    rwa [listPartition_parts hpos, Multiset.mem_coe] at hmem⟩
  invFun x := ⟨(listColLen l (x.1 - 1) - 1, x.1 - 1), by
    have hx_mem := List.mem_dedup.mp x.2; have hx_pos := hpos x.1 hx_mem
    have hcnt_pos : 0 < (listPartition l).parts.count ((x.1 - 1) + 1) := by
      simpa [Nat.sub_add_cancel hx_pos, listPartition_parts hpos] using hx_mem
    have hdiff := colLen_eq_colLen_succ_add_count (listPartition l) (x.1 - 1)
    rw [YoungDiagram.mem_corners, isCorner_iff_colLen]; dsimp only
    exact ⟨by omega, by rw [colLen_listPartition hpos], by omega⟩⟩
  left_inv c := Subtype.ext <| by
    have hc := (isCorner_iff_colLen (listPartition l) c.1).mp (YoungDiagram.mem_corners.mp c.2)
    dsimp only; rw [Nat.add_sub_cancel, ← colLen_listPartition hpos, ← hc.2.1]
  right_inv x := Subtype.ext (Nat.sub_add_cancel (hpos x.1 (List.mem_dedup.mp x.2)))

/-- Forward evaluation of `cornersEquivDedup`. -/
@[simp] theorem cornersEquivDedup_apply {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x)
    (c : (YoungDiagram.ofPartition (listPartition l)).corners) :
    (cornersEquivDedup hpos c : ℕ) = c.1.2 + 1 := rfl

/-- Inverse evaluation of `cornersEquivDedup`. -/
@[simp] theorem cornersEquivDedup_symm_apply {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x)
    (x : {x : ℕ // x ∈ l.dedup}) :
    ((cornersEquivDedup hpos).symm x : ℕ × ℕ) = (listColLen l (x.1 - 1) - 1, x.1 - 1) := rfl

/-- Removing a corner `c` in column `x - 1` (`c.2 + 1 = x`) from `lam` (with `lam.parts = ↑l`)
yields `listPartition (decPart x l)`, and `decPart x l` remains descending and positive. -/
theorem erasePartition_parts_eq_listPartition_decPart {n : ℕ} {lam : (n + 1).Partition}
    {l : List ℕ} (hl : l.SortedGE) (hpos : ∀ a ∈ l, 0 < a) (hparts : lam.parts = ↑l)
    {c : ℕ × ℕ} (hc : (YoungDiagram.ofPartition lam).IsCorner c) {x : ℕ} (hx : c.2 + 1 = x) :
    hc.erasePartition.parts = (listPartition (decPart x l)).parts ∧
      (decPart x l).SortedGE ∧ ∀ a ∈ decPart x l, 0 < a := by
  have hx_mem : x ∈ l := by
    have hm := (mem_parts_iff_exists_isCorner lam (c.2 + 1)).mpr ⟨c, hc, rfl⟩
    rwa [hparts, Multiset.mem_coe, hx] at hm
  refine ⟨?_, decPart_sortedGE hl, decPart_pos (x := x) hpos⟩
  rw [listPartition_parts (decPart_pos hpos), coe_decPart hx_mem hpos]
  rcases Nat.eq_zero_or_pos c.2 with hc2 | hc2
  · rw [ite_eq_right (by omega), parts_erasePartition_of_zero hc hc2, hparts]
  · rw [ite_eq_left (by omega : 1 < x), parts_erasePartition_of_pos hc hc2, hparts, ← hx,
      Nat.add_sub_cancel]

end ListPartitions

/-! ### Section 2: Computable Polynomial Arithmetic and Memoized Verifier -/

section PolyListEngine

/-- Convert a list of coefficients `[a₀, a₁, ..., a_d]` to $a_0 + a_1 X + \dots + a_d X^d$. -/
noncomputable def ofCoeffList : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: as => Polynomial.C a + Polynomial.X * ofCoeffList as

/-- Definitional unfolding of `ofCoeffList` on `[]`. -/
@[simp] theorem ofCoeffList_nil : ofCoeffList [] = 0 := rfl

/-- Definitional unfolding of `ofCoeffList` on `a :: as`. -/
@[simp] theorem ofCoeffList_cons (a : ℤ) (as : List ℤ) :
    ofCoeffList (a :: as) = Polynomial.C a + Polynomial.X * ofCoeffList as := rfl

/-- The `k`-th coefficient of `ofCoeffList cs` equals `cs.getD k 0`. -/
@[simp] theorem coeff_ofCoeffList (cs : List ℤ) (k : ℕ) :
    (ofCoeffList cs).coeff k = cs.getD k 0 := by
  induction cs generalizing k with | nil => simp | cons a as ih =>
    cases k with | zero => simp | succ k =>
      rw [ofCoeffList_cons, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih, List.getD_cons_succ]

/-- Coefficientwise addition of `List ℤ` polynomials. -/
def polyAddList : List ℤ → List ℤ → List ℤ
  | [], bs => bs | as, [] => as | a :: as, b :: bs => (a + b) :: polyAddList as bs

/-- Soundness of `polyAddList` with respect to `ofCoeffList`. -/
theorem ofCoeffList_polyAddList (as bs : List ℤ) :
    ofCoeffList (polyAddList as bs) = ofCoeffList as + ofCoeffList bs := by
  induction as generalizing bs with | nil => simp [polyAddList] | cons a as ih =>
    cases bs with | nil => simp [polyAddList] | cons b bs =>
      simp only [polyAddList, ofCoeffList_cons, map_add, ih]; ring

/-- Multiply a coefficient list by `X ^ s` without creating trailing zeros on `[]`. -/
def polyShift : ℕ → List ℤ → List ℤ
  | 0, cs => cs | s + 1, cs => match cs with | [] => [] | _ => 0 :: polyShift s cs

/-- Soundness of `polyShift` with respect to `ofCoeffList`. -/
theorem ofCoeffList_polyShift (s : ℕ) (cs : List ℤ) :
    ofCoeffList (polyShift s cs) = Polynomial.X ^ s * ofCoeffList cs := by
  induction s with | zero => simp [polyShift] | succ s ih =>
    cases cs with | nil => simp [polyShift] | cons a as =>
      simp only [polyShift, ofCoeffList_cons, map_zero, zero_add] at ih ⊢; rw [ih, pow_succ']; ring

/-- Multiply a coefficient list by $\sum_{i=0}^m X^i$. -/
def polyGeomMul : ℕ → List ℤ → List ℤ
  | 0, cs => cs | m + 1, cs => polyAddList cs (polyShift 1 (polyGeomMul m cs))

/-- Soundness of `polyGeomMul` with respect to `ofCoeffList`. -/
theorem ofCoeffList_polyGeomMul (m : ℕ) (cs : List ℤ) :
    ofCoeffList (polyGeomMul m cs) =
      (∑ i ∈ Finset.range (m + 1), Polynomial.X ^ i) * ofCoeffList cs := by
  induction m with | zero => simp [polyGeomMul] | succ m ih =>
    rw [polyGeomMul, ofCoeffList_polyAddList, ofCoeffList_polyShift, pow_one, ih]
    calc ofCoeffList cs + Polynomial.X *
            ((∑ i ∈ Finset.range (m + 1), Polynomial.X ^ i) * ofCoeffList cs)
        = (1 + ∑ i ∈ Finset.range (m + 1), Polynomial.X ^ (i + 1)) * ofCoeffList cs := by
          rw [← mul_assoc, Finset.mul_sum]; simp_rw [← pow_succ']; ring
      _ = (∑ i ∈ Finset.range (m + 2), Polynomial.X ^ i) * ofCoeffList cs := by
          conv_rhs => rw [Finset.sum_range_succ', pow_zero, add_comm]

/-- Multiply a coefficient list by `X ^ s * ∑ i ∈ Finset.range (m + 1), X ^ i`. -/
def polyShiftGeomMulList (s m : ℕ) (cs : List ℤ) : List ℤ := polyShift s (polyGeomMul m cs)

/-- Definitional unfolding of `polyShiftGeomMulList`. -/
theorem polyShiftGeomMulList_def (s m : ℕ) (cs : List ℤ) :
    polyShiftGeomMulList s m cs = polyShift s (polyGeomMul m cs) := rfl

/-- Soundness of `polyShiftGeomMulList` with respect to `ofCoeffList`. -/
theorem ofCoeffList_polyShiftGeomMulList (s m : ℕ) (cs : List ℤ) :
    ofCoeffList (polyShiftGeomMulList s m cs) =
      Polynomial.X ^ s * (∑ i ∈ Finset.range (m + 1), Polynomial.X ^ i) * ofCoeffList cs := by
  rw [polyShiftGeomMulList_def, ofCoeffList_polyShift, ofCoeffList_polyGeomMul, mul_assoc]

/-- Auxiliary accumulator folding over distinct parts `xs` in one `rPoly` corner-recursion step. -/
def rStepSumAux (tbl : List (List ℕ × List ℤ)) (l : List ℕ) :
    List ℕ → List ℤ → Option (List ℤ)
  | [], acc => some acc
  | x :: xs, acc =>
    match tbl.lookup (decPart x l) with
    | none => none
    | some subCoeffs => rStepSumAux tbl l xs (polyAddList acc (polyShiftGeomMulList
        (listColLen l x) (if x ≤ 1 then 0 else l.count (x - 1)) subCoeffs))

/-- Memoized single-step evaluator for `rPoly (listPartition l)` using lookup table `tbl`. -/
def rStepLookup (tbl : List (List ℕ × List ℤ)) (l : List ℕ) : Option (List ℤ) := match l with
  | [] => some [1] | _ :: _ => if isDescPosList l then rStepSumAux tbl l l.dedup [] else none

private theorem mem_of_lookup_eq_some : ∀ {tbl : List (List ℕ × List ℤ)} {k : List ℕ} {v : List ℤ},
    tbl.lookup k = some v → (k, v) ∈ tbl
  | [], _, _, h => by simp [List.lookup] at h
  | (k', _) :: _, k, _, h => by
    simp only [List.lookup] at h; cases heq : k == k'
    · rw [heq] at h; exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)
    · rw [heq] at h; obtain rfl := Option.some.inj h; obtain rfl : k = k' := eq_of_beq heq
      exact List.mem_cons_self

private theorem rPoly_eq_of_parts_eq {m n : ℕ} {lam : m.Partition} {mu : n.Partition}
    (hmn : m = n) (hparts : lam.parts = mu.parts) : rPoly lam = rPoly mu := by
  subst hmn; exact congrArg rPoly (Nat.Partition.ext hparts)

private theorem mem_corners_congr {D E : YoungDiagram} (h : D = E) {c : ℕ × ℕ}
    (hc : c ∈ D.corners) : c ∈ E.corners := h ▸ hc

private theorem rStepSumAux_sound {tbl : List (List ℕ × List ℤ)} {l : List ℕ}
    (htbl : ∀ p cs, (p, cs) ∈ tbl → (∀ a ∈ p, 0 < a) ∧ rPoly (listPartition p) = ofCoeffList cs)
    (xs : List ℕ) (acc res : List ℤ) (hres : rStepSumAux tbl l xs acc = some res) :
    ofCoeffList res = ofCoeffList acc + (xs.map fun x ↦ Polynomial.X ^ listColLen l x *
      (∑ i ∈ Finset.range ((if x ≤ 1 then 0 else l.count (x - 1)) + 1), Polynomial.X ^ i) *
      rPoly (listPartition (decPart x l))).sum := by
  induction xs generalizing acc with
  | nil => simp only [rStepSumAux] at hres; obtain rfl := Option.some.inj hres; simp
  | cons x xs ih =>
    simp only [rStepSumAux] at hres; cases hlu : tbl.lookup (decPart x l) with
    | none => rw [hlu] at hres; cases hres | some subCoeffs =>
      rw [hlu] at hres; have hsub := (htbl _ _ (mem_of_lookup_eq_some hlu)).2
      rw [ih _ hres, ofCoeffList_polyAddList, ofCoeffList_polyShiftGeomMulList, ← hsub,
        List.map_cons, List.sum_cons]; ring

private theorem rPoly_listPartition_eq_sum_dedup {n : ℕ} {l : List ℕ}
    (hsum : l.sum = n + 1) (hl : l.SortedGE) (hpos : ∀ a ∈ l, 0 < a) :
    rPoly (listPartition l) = ∑ x ∈ l.dedup.toFinset, Polynomial.X ^ listColLen l x *
      (∑ i ∈ Finset.range ((if x ≤ 1 then 0 else l.count (x - 1)) + 1), Polynomial.X ^ i) *
      rPoly (listPartition (decPart x l)) := by
  set lam : (n + 1).Partition := ⟨(listPartition l).parts, (listPartition l).parts_pos,
    by rw [(listPartition l).parts_sum, hsum]⟩
  have hparts_lam : lam.parts = ↑l := listPartition_parts hpos
  have hYD : YoungDiagram.ofPartition lam = YoungDiagram.ofPartition (listPartition l) := by
    ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.colLen_ofPartition]; rfl
  rw [rPoly_eq_of_parts_eq (mu := lam) hsum rfl, rPoly_eq_sum_rTerm lam]
  refine Finset.sum_bij (fun c _ ↦ c.1.2 + 1)
    (fun c _ ↦ List.mem_toFinset.mpr (cornersEquivDedup hpos ⟨c.1, mem_corners_congr hYD c.2⟩).2)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg Subtype.val
      ((cornersEquivDedup hpos).injective (Subtype.ext h))))
    (fun x hx ↦ ⟨⟨((cornersEquivDedup hpos).symm ⟨x, List.mem_toFinset.mp hx⟩).1,
        mem_corners_congr hYD.symm ((cornersEquivDedup hpos).symm _).2⟩, Finset.mem_attach _ _,
      congrArg Subtype.val ((cornersEquivDedup hpos).apply_symm_apply _)⟩) ?_
  intro c _; have hc := YoungDiagram.mem_corners.mp c.2
  have hcol : colLen lam (c.1.2 + 1) = listColLen l (c.1.2 + 1) := by
    rw [← colLen_listPartition hpos]; simp only [colLen_def, YoungDiagram.colLen_ofPartition]; rfl
  have hcnt : lam.parts.count c.1.2 = if c.1.2 + 1 ≤ 1 then 0 else l.count (c.1.2 + 1 - 1) := by
    split_ifs with hle; · rw [show c.1.2 = 0 by omega, parts_count_zero_eq_zero]
    · rw [Nat.add_sub_cancel, hparts_lam, Multiset.coe_count]
  have hm : c.1.2 + 1 ∈ l :=
    List.mem_dedup.mp (cornersEquivDedup hpos ⟨c.1, mem_corners_congr hYD c.2⟩).2
  have hsum_er : n = (decPart (c.1.2 + 1) l).sum := by have := decPart_sum hm hpos; omega
  rw [rTerm_def, hcol, hcnt, rPoly_eq_of_parts_eq hsum_er
    (erasePartition_parts_eq_listPartition_decPart hl hpos hparts_lam hc rfl).1]

/-- Universal soundness of `rStepLookup`: whenever `tbl` is sound on all stored entries and
`isDescPosList l = true`, any `some res` returned by `rStepLookup tbl l` equals
`rPoly (listPartition l)`. -/
theorem rStepLookup_sound {tbl : List (List ℕ × List ℤ)} {l : List ℕ} {res : List ℤ}
    (htbl : ∀ p cs, (p, cs) ∈ tbl → (∀ a ∈ p, 0 < a) ∧ rPoly (listPartition p) = ofCoeffList cs)
    (hdesc : isDescPosList l = true) (hstep : rStepLookup tbl l = some res) :
    rPoly (listPartition l) = ofCoeffList res := by
  obtain ⟨hl_sort, hpos⟩ := isDescPosList_iff.mp hdesc
  cases l with
  | nil => simp only [rStepLookup] at hstep; obtain rfl := Option.some.inj hstep
           simpa [ofCoeffList] using (dVal_and_rPoly_zero (listPartition [])).2
  | cons a as =>
    simp only [rStepLookup, hdesc, ↓reduceIte] at hstep
    have hsum_pos : 0 < (a :: as).sum :=
      Nat.lt_of_lt_of_le (hpos a List.mem_cons_self) (List.le_sum_of_mem List.mem_cons_self)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hsum_pos.ne'
    have haux := rStepSumAux_sound htbl (a :: as).dedup [] res hstep
    rw [ofCoeffList_nil, zero_add, ← List.sum_toFinset _ (List.nodup_dedup (a :: as)),
      ← rPoly_listPartition_eq_sum_dedup hn hl_sort hpos] at haux; exact haux.symm

/-- Sequential verifier checking `isDescPosList`, `listDStat`, `listEStat`, and `rStepLookup`
along `rows`, prepending each verified `(l, cs)` pair to `tbl`. -/
def verifyTableAux (tbl : List (List ℕ × List ℤ)) : List (List ℕ × ℕ × ℕ × List ℤ) → Bool
  | [] => true
  | (l, d, e, cs) :: rest => isDescPosList l && (listDStat l == d) && (listEStat l == e) &&
      (rStepLookup tbl l == some cs) && verifyTableAux ((l, cs) :: tbl) rest

/-- Soundness of `verifyTableAux`: if `verifyTableAux tbl rows = true` from a sound `tbl`, then
every row in `rows` is descending, positive, and matches `dStat`, `eStat`, and `rPoly`. -/
theorem verifyTableAux_sound :
    ∀ {tbl : List (List ℕ × List ℤ)} {rows : List (List ℕ × ℕ × ℕ × List ℤ)},
      (∀ p cs, (p, cs) ∈ tbl → (∀ a ∈ p, 0 < a) ∧ rPoly (listPartition p) = ofCoeffList cs) →
      verifyTableAux tbl rows = true →
      ∀ row ∈ rows, isDescPosList row.1 = true ∧ dStat (listPartition row.1) = row.2.1 ∧
        eStat (listPartition row.1) = row.2.2.1 ∧
        rPoly (listPartition row.1) = ofCoeffList row.2.2.2
  | _, [], _, _, row, hmem => by simp at hmem
  | tbl, (l, d, e, cs) :: rest, htbl, hver, row, hmem => by
    simp only [verifyTableAux, Bool.and_eq_true, beq_iff_eq] at hver
    obtain ⟨⟨⟨⟨hdesc, hd⟩, he⟩, hr⟩, hrest⟩ := hver
    have hpos := (isDescPosList_iff.mp hdesc).2; have hr_eq := rStepLookup_sound htbl hdesc hr
    have htbl' : ∀ p cs', (p, cs') ∈ (l, cs) :: tbl →
        (∀ a ∈ p, 0 < a) ∧ rPoly (listPartition p) = ofCoeffList cs' := fun p cs' hp ↦
      (List.mem_cons.mp hp).elim
        (fun h ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨hpos, hr_eq⟩) (htbl p cs')
    exact (List.mem_cons.mp hmem).elim (fun h ↦ h ▸ ⟨hdesc, (dStat_listPartition hpos).trans hd,
      (eStat_listPartition hpos).trans he, hr_eq⟩) (verifyTableAux_sound htbl' hrest row)

private def tablePush (tbl : List (List ℕ × List ℤ)) :
    List (List ℕ × ℕ × ℕ × List ℤ) → List (List ℕ × List ℤ)
  | [] => tbl | r :: rs => tablePush ((r.1, r.2.2.2) :: tbl) rs

private theorem verifyTableAux_append (tbl : List (List ℕ × List ℤ))
    (rows₁ rows₂ : List (List ℕ × ℕ × ℕ × List ℤ)) :
    verifyTableAux tbl (rows₁ ++ rows₂) =
      (verifyTableAux tbl rows₁ && verifyTableAux (tablePush tbl rows₁) rows₂) := by
  induction rows₁ generalizing tbl with
  | nil => simp [verifyTableAux, tablePush]
  | cons r rs ih => simp only [List.cons_append, verifyTableAux, tablePush, ih, Bool.and_assoc]

end PolyListEngine

/-! ### Section 3: Appendix Table Data ($n = 2..10$), Kernel Verification, and Completeness -/

section AppendixData

/-- Base cases `[]` and `[1]` followed by all 137 repaired Appendix rows (`n = 2..10`). -/
def appendixEntries : List (List ℕ × ℕ × ℕ × List ℤ) := [
  ([], 0, 0, [1]), ([1], 0, 0, [1]), ([2], 0, 1, [1]), ([1, 1], 0, 0, [1]), ([3], 1, 2, [1]),
  ([2, 1], 0, 1, [1, 2]), ([1, 1, 1], 0, 0, [1]), ([4], 3, 3, [1]), ([3, 1], 2, 2, [1, 3]),
  ([2, 2], 1, 2, [1, 2]), ([2, 1, 1], 0, 1, [1, 2, 3]), ([1, 1, 1, 1], 0, 0, [1]), ([5], 6, 4, [1]),
  ([4, 1], 5, 3, [1, 4]), ([3, 2], 3, 3, [1, 4, 5]), ([3, 1, 1], 3, 2, [1, 3, 6]),
  ([2, 2, 1], 1, 2, [1, 3, 6, 5]), ([2, 1, 1, 1], 0, 1, [1, 2, 3, 4]),
  ([1, 1, 1, 1, 1], 0, 0, [1]), ([6], 10, 5, [1]), ([5, 1], 9, 4, [1, 5]),
  ([4, 2], 7, 4, [1, 5, 9]), ([4, 1, 1], 7, 3, [1, 4, 10]), ([3, 3], 6, 4, [1, 4, 5]),
  ([3, 2, 1], 4, 3, [1, 5, 14, 24, 16]), ([3, 1, 1, 1], 4, 2, [1, 3, 6, 10]),
  ([2, 2, 2], 3, 3, [1, 3, 6, 5]), ([2, 2, 1, 1], 1, 2, [1, 3, 7, 12, 13, 9]),
  ([2, 1, 1, 1, 1], 0, 1, [1, 2, 3, 4, 5]), ([1, 1, 1, 1, 1, 1], 0, 0, [1]), ([7], 15, 6, [1]),
  ([6, 1], 14, 5, [1, 6]), ([5, 2], 12, 5, [1, 6, 14]), ([5, 1, 1], 12, 4, [1, 5, 15]),
  ([4, 3], 10, 5, [1, 6, 14, 14]), ([4, 2, 1], 9, 4, [1, 6, 20, 43, 35]),
  ([4, 1, 1, 1], 9, 3, [1, 4, 10, 20]), ([3, 3, 1], 8, 4, [1, 5, 15, 28, 21]),
  ([3, 2, 2], 6, 4, [1, 5, 15, 28, 35, 21]), ([3, 2, 1, 1], 5, 3, [1, 5, 15, 34, 58, 62, 35]),
  ([3, 1, 1, 1, 1], 5, 2, [1, 3, 6, 10, 15]), ([2, 2, 2, 1], 3, 3, [1, 4, 10, 20, 28, 28, 14]),
  ([2, 2, 1, 1, 1], 1, 2, [1, 3, 7, 13, 21, 24, 22, 14]),
  ([2, 1, 1, 1, 1, 1], 0, 1, [1, 2, 3, 4, 5, 6]), ([1, 1, 1, 1, 1, 1, 1], 0, 0, [1]),
  ([8], 21, 7, [1]), ([7, 1], 20, 6, [1, 7]), ([6, 2], 18, 6, [1, 7, 20]),
  ([6, 1, 1], 18, 5, [1, 6, 21]), ([5, 3], 16, 6, [1, 7, 20, 28]),
  ([5, 2, 1], 15, 5, [1, 7, 27, 69, 64]), ([5, 1, 1, 1], 15, 4, [1, 5, 15, 35]),
  ([4, 4], 15, 6, [1, 6, 14, 14]), ([4, 3, 1], 13, 5, [1, 7, 27, 69, 106, 70]),
  ([4, 2, 2], 12, 5, [1, 6, 21, 48, 78, 56]), ([4, 2, 1, 1], 11, 4, [1, 6, 21, 55, 112, 135, 90]),
  ([4, 1, 1, 1, 1], 11, 3, [1, 4, 10, 20, 35]), ([3, 3, 2], 10, 5, [1, 6, 21, 48, 78, 84, 42]),
  ([3, 3, 1, 1], 10, 4, [1, 5, 16, 39, 73, 90, 56]),
  ([3, 2, 2, 1], 7, 4, [1, 6, 21, 55, 112, 183, 218, 174, 70]),
  ([3, 2, 1, 1, 1], 6, 3, [1, 5, 15, 35, 69, 113, 135, 123, 64]),
  ([3, 1, 1, 1, 1, 1], 6, 2, [1, 3, 6, 10, 15, 21]),
  ([2, 2, 2, 2], 6, 4, [1, 4, 10, 20, 28, 28, 14]),
  ([2, 2, 2, 1, 1], 3, 3, [1, 4, 11, 24, 45, 68, 87, 88, 64, 28]),
  ([2, 2, 1, 1, 1, 1], 1, 2, [1, 3, 7, 13, 22, 33, 39, 39, 33, 20]),
  ([2, 1, 1, 1, 1, 1, 1], 0, 1, [1, 2, 3, 4, 5, 6, 7]), ([1, 1, 1, 1, 1, 1, 1, 1], 0, 0, [1]),
  ([9], 28, 8, [1]), ([8, 1], 27, 7, [1, 8]), ([7, 2], 25, 7, [1, 8, 27]),
  ([7, 1, 1], 25, 6, [1, 7, 28]), ([6, 3], 23, 7, [1, 8, 27, 48]),
  ([6, 2, 1], 22, 6, [1, 8, 35, 103, 105]), ([6, 1, 1, 1], 22, 5, [1, 6, 21, 56]),
  ([5, 4], 21, 7, [1, 8, 27, 48, 42]), ([5, 3, 1], 20, 6, [1, 8, 35, 103, 195, 162]),
  ([5, 2, 2], 19, 6, [1, 7, 28, 75, 147, 120]),
  ([5, 2, 1, 1], 18, 5, [1, 7, 28, 83, 194, 254, 189]),
  ([5, 1, 1, 1, 1], 18, 4, [1, 5, 15, 35, 70]), ([4, 4, 1], 19, 6, [1, 7, 28, 75, 120, 84]),
  ([4, 3, 2], 16, 6, [1, 8, 35, 103, 222, 357, 366, 168]),
  ([4, 3, 1, 1], 16, 5, [1, 7, 28, 83, 194, 344, 387, 216]),
  ([4, 2, 2, 1], 14, 5, [1, 7, 28, 83, 194, 371, 513, 477, 216]),
  ([4, 2, 1, 1, 1], 13, 4, [1, 6, 21, 56, 125, 237, 312, 313, 189]),
  ([4, 1, 1, 1, 1, 1], 13, 3, [1, 4, 10, 20, 35, 56]),
  ([3, 3, 3], 15, 6, [1, 6, 21, 48, 78, 84, 42]),
  ([3, 3, 2, 1], 12, 5, [1, 7, 28, 83, 194, 371, 561, 633, 474, 168]),
  ([3, 3, 1, 1, 1], 12, 4, [1, 5, 16, 40, 85, 152, 208, 213, 120]),
  ([3, 2, 2, 2], 10, 5, [1, 6, 21, 56, 117, 198, 273, 288, 216, 84]),
  ([3, 2, 2, 1, 1], 8, 4, [1, 6, 22, 61, 141, 277, 472, 672, 793, 720, 453, 162]),
  ([3, 2, 1, 1, 1, 1], 7, 3, [1, 5, 15, 35, 70, 125, 196, 243, 253, 212, 105]),
  ([3, 1, 1, 1, 1, 1, 1], 7, 2, [1, 3, 6, 10, 15, 21, 28]),
  ([2, 2, 2, 2, 1], 6, 4, [1, 5, 15, 35, 70, 117, 165, 195, 180, 120, 42]),
  ([2, 2, 2, 1, 1, 1], 3, 3, [1, 4, 11, 25, 49, 86, 131, 178, 212, 218, 180, 117, 48]),
  ([2, 2, 1, 1, 1, 1, 1], 1, 2, [1, 3, 7, 13, 22, 34, 49, 58, 61, 57, 46, 27]),
  ([2, 1, 1, 1, 1, 1, 1, 1], 0, 1, [1, 2, 3, 4, 5, 6, 7, 8]),
  ([1, 1, 1, 1, 1, 1, 1, 1, 1], 0, 0, [1]), ([10], 36, 9, [1]), ([9, 1], 35, 8, [1, 9]),
  ([8, 2], 33, 8, [1, 9, 35]), ([8, 1, 1], 33, 7, [1, 8, 36]), ([7, 3], 31, 8, [1, 9, 35, 75]),
  ([7, 2, 1], 30, 7, [1, 9, 44, 146, 160]), ([7, 1, 1, 1], 30, 6, [1, 7, 28, 84]),
  ([6, 4], 29, 8, [1, 9, 35, 75, 90]), ([6, 3, 1], 28, 7, [1, 9, 44, 146, 325, 315]),
  ([6, 2, 2], 27, 7, [1, 8, 36, 110, 250, 225]),
  ([6, 2, 1, 1], 26, 6, [1, 8, 36, 119, 312, 434, 350]),
  ([6, 1, 1, 1, 1], 26, 5, [1, 6, 21, 56, 126]), ([5, 5], 28, 8, [1, 8, 27, 48, 42]),
  ([5, 4, 1], 26, 7, [1, 9, 44, 146, 325, 447, 288]),
  ([5, 3, 2], 24, 7, [1, 9, 44, 146, 360, 682, 828, 450]),
  ([5, 3, 1, 1], 24, 6, [1, 8, 36, 119, 312, 641, 836, 567]),
  ([5, 2, 2, 1], 22, 6, [1, 8, 36, 119, 312, 676, 1036, 1067, 525]),
  ([5, 2, 1, 1, 1], 21, 5, [1, 7, 28, 84, 209, 445, 626, 672, 448]),
  ([5, 1, 1, 1, 1, 1], 21, 4, [1, 5, 15, 35, 70, 126]),
  ([4, 4, 2], 23, 7, [1, 8, 36, 110, 250, 432, 486, 252]),
  ([4, 4, 1, 1], 23, 6, [1, 7, 29, 90, 222, 419, 507, 300]),
  ([4, 3, 3], 21, 7, [1, 8, 36, 110, 250, 432, 561, 492, 210]),
  ([4, 3, 2, 1], 19, 6, [1, 9, 44, 155, 431, 988, 1877, 2838, 3185, 2304, 768]),
  ([4, 3, 1, 1, 1], 19, 5, [1, 7, 28, 84, 209, 445, 791, 1077, 1033, 525]),
  ([4, 2, 2, 2], 18, 6, [1, 7, 28, 84, 200, 392, 644, 801, 693, 300]),
  ([4, 2, 2, 1, 1], 16, 5, [1, 7, 29, 90, 231, 507, 973, 1540, 2026, 2047, 1432, 567]),
  ([4, 2, 1, 1, 1, 1], 15, 4, [1, 6, 21, 56, 126, 251, 446, 601, 676, 616, 350]),
  ([4, 1, 1, 1, 1, 1, 1], 15, 3, [1, 4, 10, 20, 35, 56, 84]),
  ([3, 3, 3, 1], 18, 6, [1, 7, 28, 84, 200, 392, 609, 711, 558, 210]),
  ([3, 3, 2, 2], 15, 6, [1, 7, 29, 90, 222, 454, 782, 1130, 1338, 1221, 774, 252]),
  ([3, 3, 2, 1, 1], 14, 5, [1, 7, 29, 90, 231, 507, 973, 1615, 2281, 2647, 2347, 1422, 450]),
  ([3, 3, 1, 1, 1, 1], 14, 4, [1, 5, 16, 40, 86, 165, 281, 395, 461, 425, 225]), ([3, 2, 2, 2, 1],
    11, 5, [1, 7, 28, 84, 209, 445, 826, 1352, 1918, 2323, 2323, 1803, 993, 288]),
  ([3, 2, 2, 1, 1, 1], 9, 4,
    [1, 6, 22, 62, 147, 307, 572, 962, 1432, 1897, 2186, 2121, 1635, 935, 315]),
  ([3, 2, 1, 1, 1, 1, 1], 8, 3, [1, 5, 15, 35, 70, 126, 209, 315, 395, 435, 420, 334, 160]),
  ([3, 1, 1, 1, 1, 1, 1, 1], 8, 2, [1, 3, 6, 10, 15, 21, 28, 36]), ([2, 2, 2, 2, 2], 10, 5,
    [1, 5, 15, 35, 70, 117, 165, 195, 180, 120, 42]), ([2, 2, 2, 2, 1, 1], 6, 4,
    [1, 5, 16, 40, 86, 165, 281, 430, 591, 725, 775, 710, 525, 285, 90]),
  ([2, 2, 2, 1, 1, 1, 1], 3, 3,
    [1, 4, 11, 25, 50, 90, 150, 225, 310, 390, 449, 461, 409, 310, 190, 75]),
  ([2, 2, 1, 1, 1, 1, 1, 1], 1, 2, [1, 3, 7, 13, 22, 34, 50, 69, 82, 88, 87, 78, 61, 35]),
  ([2, 1, 1, 1, 1, 1, 1, 1, 1], 0, 1, [1, 2, 3, 4, 5, 6, 7, 8, 9]),
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 0, 0, [1]) ]

/-- All 137 Appendix table rows (`2 ≤ n ≤ 10`) in exact Appendix order. -/
def appendixTable : List (List ℕ × ℕ × ℕ × List ℤ) := appendixEntries.drop 2

/-- Definitional unfolding of `appendixTable`. -/
theorem appendixTable_def : appendixTable = appendixEntries.drop 2 := rfl

private abbrev s01 := appendixEntries.take 2
private abbrev s2to6 := (appendixEntries.drop 2).take 28
private abbrev s78 := (appendixEntries.drop 30).take 37
private abbrev s9 := (appendixEntries.drop 67).take 30
private abbrev s10a := (appendixEntries.drop 97).take 21
private abbrev s10b := appendixEntries.drop 118

private theorem appendixTable_eq_blocks : appendixTable = s2to6 ++ s78 ++ s9 ++ s10a ++ s10b := by
  have hd (a b : ℕ) : (appendixEntries.drop a).take b ++ appendixEntries.drop (a + b) =
      appendixEntries.drop a := by rw [← List.drop_drop, List.take_append_drop]
  calc appendixTable = appendixEntries.drop 2 := appendixTable_def
    _ = s2to6 ++ (s78 ++ (s9 ++ (s10a ++ s10b))) := by
        rw [← hd 2 28, ← hd 30 37, ← hd 67 30, ← hd 97 21]
    _ = s2to6 ++ s78 ++ s9 ++ s10a ++ s10b := by simp only [List.append_assoc]

private theorem appendixEntries_eq_blocks : appendixEntries = s01 ++ appendixTable := by
  rw [appendixTable_def]; exact (List.take_append_drop 2 appendixEntries).symm

/-- `appendixTable` equals `appendixEntries.filter (fun r ↦ 2 ≤ r.1.sum)`. -/
theorem appendixTable_eq_filter : appendixTable = appendixEntries.filter (fun r ↦ 2 ≤ r.1.sum) := by
  have h01 : s01.filter (fun r ↦ 2 ≤ r.1.sum) = [] := rfl
  have hf {rs : List (List ℕ × ℕ × ℕ × List ℤ)} (h : rs.all (fun r ↦ 2 ≤ r.1.sum) = true) :
      rs.filter (fun r ↦ 2 ≤ r.1.sum) = rs :=
    List.filter_eq_self.mpr fun r hr ↦ List.all_eq_true.mp h r hr
  have hs : s2to6.all (fun r ↦ 2 ≤ r.1.sum) = true ∧ s78.all (fun r ↦ 2 ≤ r.1.sum) = true ∧
      s9.all (fun r ↦ 2 ≤ r.1.sum) = true ∧ s10a.all (fun r ↦ 2 ≤ r.1.sum) = true ∧
      s10b.all (fun r ↦ 2 ≤ r.1.sum) = true := ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [appendixEntries_eq_blocks, List.filter_append, h01, List.nil_append, appendixTable_eq_blocks]
  simp only [List.filter_append, hf hs.1, hf hs.2.1, hf hs.2.2.1, hf hs.2.2.2.1, hf hs.2.2.2.2]

/-- Kernel verification of all 139 entries in `appendixEntries` (`[], [1]` and all 137 table rows
for `n = 2..10`). -/
theorem appendixEntries_verified : verifyTableAux [] appendixEntries = true := by
  let tbl2 := tablePush [] s01; let tbl7 := tablePush tbl2 s2to6
  let tbl9 := tablePush tbl7 s78; let tbl10a := tablePush tbl9 s9
  let tbl10b := tablePush tbl10a s10a
  have hv : verifyTableAux [] s01 = true ∧ verifyTableAux tbl2 s2to6 = true ∧
      verifyTableAux tbl7 s78 = true ∧ verifyTableAux tbl9 s9 = true ∧
      verifyTableAux tbl10a s10a = true ∧ verifyTableAux tbl10b s10b = true :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [appendixEntries_eq_blocks, appendixTable_eq_blocks]; simp only [verifyTableAux_append]
  change (verifyTableAux [] s01 && (verifyTableAux tbl2 s2to6 && (verifyTableAux tbl7 s78 &&
    (verifyTableAux tbl9 s9 && (verifyTableAux tbl10a s10a && verifyTableAux tbl10b s10b))))) =
    true
  rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2]; rfl

/-- Every row in `appendixTable` has exact `dStat`, `eStat`, and `rPoly` matching the repaired
Appendix table. -/
theorem appendixTable_sound :
    ∀ row ∈ appendixTable, dStat (listPartition row.1) = row.2.1 ∧
      eStat (listPartition row.1) = row.2.2.1 ∧
      rPoly (listPartition row.1) = ofCoeffList row.2.2.2 := fun row hmem ↦
  let h := verifyTableAux_sound (fun _ _ h ↦ by simp at h) appendixEntries_verified row
    (appendixEntries_eq_blocks ▸ List.mem_append_right _ hmem)
  ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- Every row in `appendixTable` yields
$P_\lambda(q) = q^{d(\lambda)} Q^{e(\lambda)} R_\lambda(q)$. -/
theorem pPoly_eq_of_mem_appendixTable {row : List ℕ × ℕ × ℕ × List ℤ} (hmem : row ∈ appendixTable) :
    pPoly (listPartition row.1) =
      Polynomial.X ^ row.2.1 * qPoly ^ row.2.2.1 * ofCoeffList row.2.2.2 := by
  obtain ⟨hd, he, hR⟩ := appendixTable_sound row hmem
  rw [pPoly_eq_X_pow_dStat_mul_qPoly_pow_mul_rPoly, hd, he, hR]

private def checkNodup : List (List ℕ) → Bool
  | [] => true | x :: xs => !(xs.elem x) && checkNodup xs

private theorem checkNodup_sound : ∀ {ls : List (List ℕ)}, checkNodup ls = true → ls.Nodup
  | [], _ => List.nodup_nil | _ :: _, h => by
    simp only [checkNodup, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem,
      decide_eq_false_iff_not] at h; exact List.nodup_cons.mpr ⟨h.1, checkNodup_sound h.2⟩

private theorem nodup_append_disjoint_range {lo hi : ℕ} (hle : lo ≤ hi)
    (rs acc : List (List ℕ × ℕ × ℕ × List ℤ))
    (hrs_sum : rs.all (fun r ↦ decide (lo ≤ r.1.sum ∧ r.1.sum ≤ hi)) = true)
    (hrs_nd : checkNodup (rs.map Prod.fst) = true)
    (hacc_sum : ∀ r ∈ acc, hi < r.1.sum) (hacc_nd : (acc.map Prod.fst).Nodup) :
    ((rs ++ acc).map Prod.fst).Nodup ∧ ∀ r ∈ rs ++ acc, lo ≤ r.1.sum := by
  have hrs_s : ∀ r ∈ rs, lo ≤ r.1.sum ∧ r.1.sum ≤ hi :=
    fun r hr ↦ decide_eq_true_eq.mp (List.all_eq_true.mp hrs_sum r hr)
  refine ⟨?_, fun r hr ↦ (List.mem_append.mp hr).elim (fun h ↦ (hrs_s r h).1)
    fun h ↦ le_of_lt (lt_of_le_of_lt hle (hacc_sum r h))⟩
  rw [List.map_append, List.nodup_append]
  refine ⟨checkNodup_sound hrs_nd, hacc_nd, fun _ hl1 _ hl2 heq ↦ ?_⟩
  obtain ⟨r1, hr1, rfl⟩ := List.mem_map.mp hl1; obtain ⟨r2, hr2, rfl⟩ := List.mem_map.mp hl2
  have h1 := (hrs_s r1 hr1).2; have h2 := hacc_sum r2 hr2; rw [heq] at h1; omega

private theorem nodup_s10 :
    ((s10a ++ s10b).map Prod.fst).Nodup ∧ ∀ r ∈ s10a ++ s10b, 9 < r.1.sum := by
  have hc : checkNodup (s10a.map Prod.fst) = true ∧ checkNodup (s10b.map Prod.fst) = true ∧
      (s10a.map Prod.fst).all (fun l ↦ !(s10b.map Prod.fst).elem l) = true ∧
      s10a.all (fun r ↦ r.1.sum == 10) = true ∧ s10b.all (fun r ↦ r.1.sum == 10) = true :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, fun r hr ↦ (List.mem_append.mp hr).elim
    (fun h ↦ by have := beq_iff_eq.mp (List.all_eq_true.mp hc.2.2.2.1 r h); omega)
    (fun h ↦ by have := beq_iff_eq.mp (List.all_eq_true.mp hc.2.2.2.2 r h); omega)⟩
  rw [List.map_append, List.nodup_append]
  refine ⟨checkNodup_sound hc.1, checkNodup_sound hc.2.1, fun l₁ hl1 _ hl2 heq ↦ ?_⟩
  have hnot := List.all_eq_true.mp hc.2.2.1 l₁ hl1
  simp only [Bool.not_eq_true', List.elem_eq_mem, decide_eq_false_iff_not] at hnot
  exact hnot (heq ▸ hl2)

/-- The partition keys in `appendixTable` are pairwise distinct. -/
theorem appendixTable_nodup : (appendixTable.map Prod.fst).Nodup := by
  have h9 := nodup_append_disjoint_range (by omega : 9 ≤ 9) s9 _ rfl rfl nodup_s10.2 nodup_s10.1
  have h78 := nodup_append_disjoint_range (by omega : 7 ≤ 8) s78 _ rfl rfl h9.2 h9.1
  have h26 := nodup_append_disjoint_range (by omega : 2 ≤ 6) s2to6 _ rfl rfl h78.2 h78.1
  rw [appendixTable_eq_blocks]; simpa only [List.append_assoc] using h26.1

/-- `appendixTable` contains no duplicate rows. -/
theorem appendixTable_rows_nodup : appendixTable.Nodup := appendixTable_nodup.of_map Prod.fst

/-- `appendixTable` contains exactly `137` rows. -/
theorem appendixTable_length : appendixTable.length = 137 := by
  have hl : s2to6.length = 28 ∧ s78.length = 37 ∧ s9.length = 30 ∧ s10a.length = 21 ∧
      s10b.length = 21 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [appendixTable_eq_blocks, List.length_append, List.length_append, List.length_append,
    List.length_append, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2]

private theorem appendixTable_countP_sum (n : ℕ) :
    (appendixTable.filter (fun r ↦ r.1.sum == n)).length =
      s2to6.countP (fun r ↦ r.1.sum == n) + s78.countP (fun r ↦ r.1.sum == n) +
      s9.countP (fun r ↦ r.1.sum == n) + s10a.countP (fun r ↦ r.1.sum == n) +
      s10b.countP (fun r ↦ r.1.sum == n) := by
  rw [appendixTable_eq_blocks]; simp only [← List.countP_eq_length_filter, List.countP_append]

/-- Partition counts in `appendixTable` for `n = 2..10` equal `[2, 3, 5, 7, 11, 15, 22, 30, 42]`. -/
theorem appendixTable_counts : (List.range 9).map (fun k ↦ (appendixTable.filter
    (fun r ↦ r.1.sum == k + 2)).length) = [2, 3, 5, 7, 11, 15, 22, 30, 42] := by
  simp_rw [appendixTable_countP_sum]; rfl

private def descPosListsOfSum : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [] | _ + 1, _, 0 => [[]]
  | fuel + 1, bound, s + 1 => (List.range (min bound (s + 1))).flatMap fun k ↦
      (descPosListsOfSum fuel (k + 1) (s - k)).map ((k + 1) :: ·)

private theorem mem_descPosListsOfSum {l : List ℕ} (hl : l.SortedGE) (hpos : ∀ x ∈ l, 0 < x)
    {fuel bound sum : ℕ} (hfuel : sum < fuel) (hb : ∀ x ∈ l, x ≤ bound) (hs : l.sum = sum) :
    l ∈ descPosListsOfSum fuel bound sum := by
  induction l generalizing fuel bound sum with
  | nil => obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
           subst hs; simp [descPosListsOfSum]
  | cons a l ih =>
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    simp only [List.sum_cons] at hs
    have ha_pos := hpos a List.mem_cons_self; have ha_le := hb a List.mem_cons_self
    obtain ⟨s, rfl⟩ : ∃ s, sum = s + 1 := ⟨sum - 1, by omega⟩
    rw [descPosListsOfSum, List.mem_flatMap]
    refine ⟨a - 1, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨l, ih hl.pairwise.tail.sortedGE
      (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)) (by omega)
      (fun x hx ↦ by have := (List.pairwise_cons.mp hl.pairwise).1 x hx; omega) (by omega),
      by simp [Nat.sub_add_cancel ha_pos]⟩⟩

private def blockKeys : ℕ → List (List ℕ)
  | 2 => s2to6.map Prod.fst | 3 => s2to6.map Prod.fst | 4 => s2to6.map Prod.fst
  | 5 => s2to6.map Prod.fst | 6 => s2to6.map Prod.fst | 7 => s78.map Prod.fst
  | 8 => s78.map Prod.fst | 9 => s9.map Prod.fst | 10 => (s10a ++ s10b).map Prod.fst
  | _ => []

private theorem checkAppendixComplete_eq_true : ((List.range 9).all fun k ↦
    (descPosListsOfSum 11 (k + 2) (k + 2)).all (fun l ↦ (blockKeys (k + 2)).elem l)) = true := rfl

private theorem mem_appendixTable_of_blockKeys {n : ℕ} (hn2 : 2 ≤ n) (hn10 : n ≤ 10)
    {l : List ℕ} (hl : l ∈ blockKeys n) : ∃ row ∈ appendixTable, row.1 = l := by
  have hsub : blockKeys n ⊆ appendixTable.map Prod.fst := by
    rw [appendixTable_eq_blocks]
    rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      intro x hx <;> simp only [blockKeys, List.map_append, List.mem_append] at hx ⊢ <;> tauto
  exact List.mem_map.mp (hsub hl)

/-- Completeness of `appendixTable`: every partition `lam : n.Partition` with `2 ≤ n ≤ 10`
appears in `appendixTable` with matching `dStat`, `eStat`, and `rPoly`. -/
theorem appendixTable_complete {n : ℕ} (hn2 : 2 ≤ n) (hn10 : n ≤ 10) (lam : n.Partition) :
    ∃ row ∈ appendixTable,
      row.1 = lam.parts.sort (· ≥ ·) ∧ (listPartition row.1).parts = lam.parts ∧
      dStat lam = row.2.1 ∧ eStat lam = row.2.2.1 ∧ rPoly lam = ofCoeffList row.2.2.2 := by
  let l := lam.parts.sort (· ≥ ·)
  have hl_sort : l.SortedGE := (Multiset.pairwise_sort lam.parts (· ≥ ·)).sortedGE
  have hl_pos : ∀ x ∈ l, 0 < x := fun x hx ↦ lam.parts_pos ((Multiset.mem_sort _).mp hx)
  have hl_sum : l.sum = n := Nat.Partition.sum_sort_parts lam
  have hall := List.all_eq_true.mp checkAppendixComplete_eq_true (n - 2)
    (List.mem_range.mpr (by omega)); rw [show n - 2 + 2 = n by omega] at hall
  have hl_bk : l ∈ blockKeys n := by
    simpa [List.elem_eq_mem] using List.all_eq_true.mp hall l (mem_descPosListsOfSum hl_sort
      hl_pos (by omega) (fun x hx ↦ hl_sum ▸ List.le_sum_of_mem hx) hl_sum)
  obtain ⟨row, hmem, hrow1⟩ := mem_appendixTable_of_blockKeys hn2 hn10 hl_bk
  have hparts : (listPartition row.1).parts = lam.parts := by
    rw [hrow1, listPartition_parts hl_pos, Multiset.sort_eq]
  obtain ⟨hd, he, hr⟩ := appendixTable_sound row hmem
  have hsum : row.1.sum = n := by rw [hrow1, hl_sum]
  have hinv : dStat lam = dStat (listPartition row.1) ∧ eStat lam = eStat (listPartition row.1) ∧
      rPoly lam = rPoly (listPartition row.1) := by
    subst hsum; obtain rfl := Nat.Partition.ext hparts.symm; exact ⟨rfl, rfl, rfl⟩
  exact ⟨row, hmem, hrow1, hparts, hinv.1.trans hd, hinv.2.1.trans he, hinv.2.2.trans hr⟩

/-- For every `2 ≤ n ≤ 10`, `Fintype.card (Nat.Partition n)` equals the number of rows of sum `n`
in `appendixTable`. -/
theorem card_partition_eq_appendixTable_count {n : ℕ} (hn2 : 2 ≤ n) (hn10 : n ≤ 10) :
    Fintype.card (Nat.Partition n) = (appendixTable.filter (fun r ↦ r.1.sum == n)).length := by
  let ps := (appendixTable.filter (fun r ↦ r.1.sum == n)).map Prod.fst
  have hrow : ∀ l ∈ ps, l.SortedGE ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = n := fun l hl ↦ by
    obtain ⟨row, hmem, rfl⟩ := List.mem_map.mp hl; have hf := List.mem_filter.mp hmem
    have hver := verifyTableAux_sound (fun _ _ h ↦ by simp at h) appendixEntries_verified row
      (appendixEntries_eq_blocks ▸ List.mem_append_right _ hf.1)
    exact ⟨(isDescPosList_iff.mp hver.1).1, (isDescPosList_iff.mp hver.1).2, beq_iff_eq.mp hf.2⟩
  let hequiv : Nat.Partition n ≃ ↥ps.toFinset :=
    { toFun := fun lam ↦ ⟨lam.parts.sort (· ≥ ·), by
        obtain ⟨row, hmem, hrow1, -⟩ := appendixTable_complete hn2 hn10 lam
        refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨row, List.mem_filter.mpr ⟨hmem, ?_⟩, hrow1⟩)
        rw [beq_iff_eq, hrow1, Nat.Partition.sum_sort_parts]⟩
      invFun := fun l ↦ have h := hrow l.1 (List.mem_toFinset.mp l.2)
        ⟨↑l.1, fun hx ↦ h.2.1 _ (Multiset.mem_coe.mp hx), by simpa using h.2.2⟩
      left_inv := fun lam ↦ Nat.Partition.ext <| by dsimp only; exact Multiset.sort_eq _ _
      right_inv := fun l ↦ Subtype.ext <| by
        have h := hrow l.1 (List.mem_toFinset.mp l.2)
        dsimp only; rw [Multiset.coe_sort]; exact List.mergeSort_eq_self _ h.1.pairwise }
  rw [Fintype.card_congr hequiv, Fintype.card_coe, List.toFinset_card_of_nodup
    (appendixTable_nodup.sublist (List.Sublist.map Prod.fst List.filter_sublist)), List.length_map]

end AppendixData

/-! ### Section 4: Worked Examples (Line 467), Bracket Typos, and Erratum 8 Disproofs -/

section ExamplesAndErrata

private theorem mem_slice {rs : List (List ℕ × ℕ × ℕ × List ℤ)}
    (h : rs = s2to6 ∨ rs = s78 ∨ rs = s9 ∨ rs = s10a ∨ rs = s10b) {r : List ℕ × ℕ × ℕ × List ℤ}
    (hf : rs.find? (fun x ↦ x.1 == r.1) = some r) : r ∈ appendixTable := by
  have hr := List.mem_of_find?_eq_some hf; rw [appendixTable_eq_blocks]
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [List.mem_append] <;> tauto

private theorem erratum_disproof_of_mem {l : List ℕ} {d e : ℕ} {rep printed : List ℤ} {k : ℕ}
    (hmem : (l, d, e, rep) ∈ appendixTable) (hk : rep.getD k 0 ≠ printed.getD k 0) :
    dStat (listPartition l) = d ∧ eStat (listPartition l) = e ∧
    rPoly (listPartition l) = ofCoeffList rep ∧
    pPoly (listPartition l) = Polynomial.X ^ d * qPoly ^ e * ofCoeffList rep ∧
    (rPoly (listPartition l)).coeff k = rep.getD k 0 ∧
    (ofCoeffList printed).coeff k = printed.getD k 0 ∧
    rPoly (listPartition l) ≠ ofCoeffList printed ∧
    pPoly (listPartition l) ≠ Polynomial.X ^ d * qPoly ^ e * ofCoeffList printed := by
  obtain ⟨hd, he, hr⟩ := appendixTable_sound (l, d, e, rep) hmem
  have hp := pPoly_eq_of_mem_appendixTable hmem; dsimp only at hd he hr hp
  have hr_ne : rPoly (listPartition l) ≠ ofCoeffList printed := fun heq ↦ hk <| by
    have := congrArg (fun p : Polynomial ℤ ↦ p.coeff k) heq; simpa [hr] using this
  have hfac_ne : (Polynomial.X ^ d * qPoly ^ e : Polynomial ℤ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (pow_ne_zero _ qPoly_ne_zero)
  exact ⟨hd, he, hr, hp, by rw [hr, coeff_ofCoeffList], coeff_ofCoeffList printed k, hr_ne,
    fun heq ↦ hr_ne (hr.trans (mul_left_cancel₀ hfac_ne (hp ▸ heq)))⟩

/-- Line 467 worked example for $\lambda = 31 \vdash 4$: $P_{31}(q) = q^2 Q^2 (1 + 3q)$. -/
theorem example_line467_three_one :
    let lam := listPartition [3, 1]
    dStat lam = 2 ∧ eStat lam = 2 ∧ rPoly lam = 1 + 3 * Polynomial.X ∧
      pPoly lam = Polynomial.X ^ 2 * qPoly ^ 2 * (1 + 3 * Polynomial.X) := by
  have hm := mem_slice (Or.inl rfl) (r := ([3, 1], 2, 2, [1, 3])) rfl
  have hp : ofCoeffList [1, 3] = 1 + 3 * Polynomial.X := by simp [ofCoeffList]; ring
  exact ⟨(appendixTable_sound _ hm).1, (appendixTable_sound _ hm).2.1,
    hp ▸ (appendixTable_sound _ hm).2.2, hp ▸ pPoly_eq_of_mem_appendixTable hm⟩

/-- Line 467 worked example for $\lambda = 51^3 \vdash 8$:
$P_{51^3}(q) = q^{15} Q^4 (1 + 5q + 15q^2 + 35q^3)$. -/
theorem example_line467_five_one_cubed :
    let lam := listPartition [5, 1, 1, 1]
    dStat lam = 15 ∧ eStat lam = 4 ∧
      rPoly lam = 1 + 5 * Polynomial.X + 15 * Polynomial.X ^ 2 + 35 * Polynomial.X ^ 3 ∧
      pPoly lam = Polynomial.X ^ 15 * qPoly ^ 4 *
        (1 + 5 * Polynomial.X + 15 * Polynomial.X ^ 2 + 35 * Polynomial.X ^ 3) := by
  have hm := mem_slice (Or.inr (Or.inl rfl)) (r := ([5, 1, 1, 1], 15, 4, [1, 5, 15, 35])) rfl
  have hp : ofCoeffList [1, 5, 15, 35] = 1 + 5 * Polynomial.X + 15 * Polynomial.X ^ 2 +
      35 * Polynomial.X ^ 3 := by simp [ofCoeffList]; ring
  exact ⟨(appendixTable_sound _ hm).1, (appendixTable_sound _ hm).2.1,
    hp ▸ (appendixTable_sound _ hm).2.2, hp ▸ pPoly_eq_of_mem_appendixTable hm⟩

/-- Verification of the three Appendix rows whose printed lines omit `[` (`51^3`, `3^2 2`,
`2^4`). -/
theorem appendix_bracket_typo_rows :
    (dStat (listPartition [5, 1, 1, 1]) = 15 ∧ eStat (listPartition [5, 1, 1, 1]) = 4 ∧
      rPoly (listPartition [5, 1, 1, 1]) = ofCoeffList [1, 5, 15, 35] ∧
      pPoly (listPartition [5, 1, 1, 1]) =
        Polynomial.X ^ 15 * qPoly ^ 4 * ofCoeffList [1, 5, 15, 35]) ∧
    (dStat (listPartition [3, 3, 2]) = 10 ∧ eStat (listPartition [3, 3, 2]) = 5 ∧
      rPoly (listPartition [3, 3, 2]) = ofCoeffList [1, 6, 21, 48, 78, 84, 42] ∧
      pPoly (listPartition [3, 3, 2]) =
        Polynomial.X ^ 10 * qPoly ^ 5 * ofCoeffList [1, 6, 21, 48, 78, 84, 42]) ∧
    (dStat (listPartition [2, 2, 2, 2]) = 6 ∧ eStat (listPartition [2, 2, 2, 2]) = 4 ∧
      rPoly (listPartition [2, 2, 2, 2]) = ofCoeffList [1, 4, 10, 20, 28, 28, 14] ∧
      pPoly (listPartition [2, 2, 2, 2]) =
        Polynomial.X ^ 6 * qPoly ^ 4 * ofCoeffList [1, 4, 10, 20, 28, 28, 14]) := by
  have row {rs} (h : rs = s78) {r} (hf : rs.find? (fun x ↦ x.1 == r.1) = some r) :=
    have hm := mem_slice (Or.inr (Or.inl h)) hf
    (⟨(appendixTable_sound r hm).1, (appendixTable_sound r hm).2.1, (appendixTable_sound r hm).2.2,
      pPoly_eq_of_mem_appendixTable hm⟩ : dStat (listPartition r.1) = r.2.1 ∧
        eStat (listPartition r.1) = r.2.2.1 ∧ rPoly (listPartition r.1) = ofCoeffList r.2.2.2 ∧
        pPoly (listPartition r.1) = Polynomial.X ^ r.2.1 * qPoly ^ r.2.2.1 * ofCoeffList r.2.2.2)
  exact ⟨row rfl (r := ([5, 1, 1, 1], 15, 4, [1, 5, 15, 35])) rfl,
    row rfl (r := ([3, 3, 2], 10, 5, [1, 6, 21, 48, 78, 84, 42])) rfl,
    row rfl (r := ([2, 2, 2, 2], 6, 4, [1, 4, 10, 20, 28, 28, 14])) rfl⟩

/-- **Erratum 8 (line 555, $\lambda = 432 \vdash 9$)**: prints `329` at $q^5$, true is `357`. -/
theorem erratum_appendix_432 :
    let lam := listPartition [4, 3, 2]; let printed := [1, 8, 35, 103, 222, 329, 366, 168]
    let repaired := [1, 8, 35, 103, 222, 357, 366, 168]
    dStat lam = 16 ∧ eStat lam = 6 ∧ rPoly lam = ofCoeffList repaired ∧
      pPoly lam = Polynomial.X ^ 16 * qPoly ^ 6 * ofCoeffList repaired ∧ (rPoly lam).coeff 5 = 357
      ∧ (ofCoeffList printed).coeff 5 = 329 ∧ rPoly lam ≠ ofCoeffList printed ∧
      pPoly lam ≠ Polynomial.X ^ 16 * qPoly ^ 6 * ofCoeffList printed :=
  erratum_disproof_of_mem (k := 5) (mem_slice (Or.inr (Or.inr (Or.inl rfl)))
    (r := ([4, 3, 2], 16, 6, [1, 8, 35, 103, 222, 357, 366, 168])) rfl) (by decide)

/-- **Erratum 8 (line 577, $\lambda = 721 \vdash 10$)**: prints `136` at $q^3$, true is `146`. -/
theorem erratum_appendix_721 :
    let lam := listPartition [7, 2, 1]; let printed := [1, 9, 44, 136, 160]
    let repaired := [1, 9, 44, 146, 160]
    dStat lam = 30 ∧ eStat lam = 7 ∧ rPoly lam = ofCoeffList repaired ∧
      pPoly lam = Polynomial.X ^ 30 * qPoly ^ 7 * ofCoeffList repaired ∧ (rPoly lam).coeff 3 = 146
      ∧ (ofCoeffList printed).coeff 3 = 136 ∧ rPoly lam ≠ ofCoeffList printed ∧
      pPoly lam ≠ Polynomial.X ^ 30 * qPoly ^ 7 * ofCoeffList printed :=
  erratum_disproof_of_mem (k := 3) (mem_slice (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    (r := ([7, 2, 1], 30, 7, [1, 9, 44, 146, 160])) rfl) (by decide)

/-- **Erratum 8 (line 589, $\lambda = 532 \vdash 10$)**: prints `654` at $q^5$, true is `682`. -/
theorem erratum_appendix_532 :
    let lam := listPartition [5, 3, 2]; let printed := [1, 9, 44, 146, 360, 654, 828, 450]
    let repaired := [1, 9, 44, 146, 360, 682, 828, 450]
    dStat lam = 24 ∧ eStat lam = 7 ∧ rPoly lam = ofCoeffList repaired ∧
      pPoly lam = Polynomial.X ^ 24 * qPoly ^ 7 * ofCoeffList repaired ∧ (rPoly lam).coeff 5 = 682
      ∧ (ofCoeffList printed).coeff 5 = 654 ∧ rPoly lam ≠ ofCoeffList printed ∧
      pPoly lam ≠ Polynomial.X ^ 24 * qPoly ^ 7 * ofCoeffList printed :=
  erratum_disproof_of_mem (k := 5) (mem_slice (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    (r := ([5, 3, 2], 24, 7, [1, 9, 44, 146, 360, 682, 828, 450])) rfl) (by decide)

/-- **Erratum 8 (line 594, $\lambda = 4^2 2 \vdash 10$)**: prints `404` at $q^5$, true is `432`. -/
theorem erratum_appendix_442 :
    let lam := listPartition [4, 4, 2]; let printed := [1, 8, 36, 110, 250, 404, 486, 252]
    let repaired := [1, 8, 36, 110, 250, 432, 486, 252]
    dStat lam = 23 ∧ eStat lam = 7 ∧ rPoly lam = ofCoeffList repaired ∧
      pPoly lam = Polynomial.X ^ 23 * qPoly ^ 7 * ofCoeffList repaired ∧ (rPoly lam).coeff 5 = 432
      ∧ (ofCoeffList printed).coeff 5 = 404 ∧ rPoly lam ≠ ofCoeffList printed ∧
      pPoly lam ≠ Polynomial.X ^ 23 * qPoly ^ 7 * ofCoeffList printed :=
  erratum_disproof_of_mem (k := 5) (mem_slice (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    (r := ([4, 4, 2], 23, 7, [1, 8, 36, 110, 250, 432, 486, 252])) rfl) (by decide)

/-- **Erratum 8 (line 596, $\lambda = 43^2 \vdash 10$)**: prints `533` at $q^6$, true is `561`. -/
theorem erratum_appendix_433 :
    let lam := listPartition [4, 3, 3]; let printed := [1, 8, 36, 110, 250, 432, 533, 492, 210]
    let repaired := [1, 8, 36, 110, 250, 432, 561, 492, 210]
    dStat lam = 21 ∧ eStat lam = 7 ∧ rPoly lam = ofCoeffList repaired ∧
      pPoly lam = Polynomial.X ^ 21 * qPoly ^ 7 * ofCoeffList repaired ∧ (rPoly lam).coeff 6 = 561
      ∧ (ofCoeffList printed).coeff 6 = 533 ∧ rPoly lam ≠ ofCoeffList printed ∧
      pPoly lam ≠ Polynomial.X ^ 21 * qPoly ^ 7 * ofCoeffList printed :=
  erratum_disproof_of_mem (k := 6) (mem_slice (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    (r := ([4, 3, 3], 21, 7, [1, 8, 36, 110, 250, 432, 561, 492, 210])) rfl) (by decide)

/-- **Erratum 8 (line 597, $\lambda = 4321 \vdash 10$)**: prints `154` at $q^3$ and `3217` at
$q^8$; true values are `155` and `3185`. -/
theorem erratum_appendix_4321 :
    let lam := listPartition [4, 3, 2, 1]
    let printed := [1, 9, 44, 154, 431, 988, 1877, 2838, 3217, 2304, 768]
    let repaired := [1, 9, 44, 155, 431, 988, 1877, 2838, 3185, 2304, 768]
    dStat lam = 19 ∧ eStat lam = 6 ∧ rPoly lam = ofCoeffList repaired ∧
      pPoly lam = Polynomial.X ^ 19 * qPoly ^ 6 * ofCoeffList repaired ∧ (rPoly lam).coeff 3 = 155
      ∧ (ofCoeffList printed).coeff 3 = 154 ∧ (rPoly lam).coeff 8 = 3185 ∧
      (ofCoeffList printed).coeff 8 = 3217 ∧ rPoly lam ≠ ofCoeffList printed ∧
      pPoly lam ≠ Polynomial.X ^ 19 * qPoly ^ 6 * ofCoeffList printed := by
  have h3 := erratum_disproof_of_mem (k := 3) (mem_slice (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    (r := ([4, 3, 2, 1], 19, 6, [1, 9, 44, 155, 431, 988, 1877, 2838, 3185, 2304, 768])) rfl)
    (printed := [1, 9, 44, 154, 431, 988, 1877, 2838, 3217, 2304, 768]) (by decide)
  exact ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1,
    by rw [h3.2.2.1, coeff_ofCoeffList]; decide, by rw [coeff_ofCoeffList]; decide,
    h3.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2⟩

/-- Summary theorem packaging all six Erratum 8 Appendix disproofs and repaired values. -/
theorem erratum_appendix_all :
    (rPoly (listPartition [4, 3, 2]) = ofCoeffList [1, 8, 35, 103, 222, 357, 366, 168] ∧
      rPoly (listPartition [4, 3, 2]) ≠ ofCoeffList [1, 8, 35, 103, 222, 329, 366, 168]) ∧
    (rPoly (listPartition [7, 2, 1]) = ofCoeffList [1, 9, 44, 146, 160] ∧
      rPoly (listPartition [7, 2, 1]) ≠ ofCoeffList [1, 9, 44, 136, 160]) ∧
    (rPoly (listPartition [5, 3, 2]) = ofCoeffList [1, 9, 44, 146, 360, 682, 828, 450] ∧
      rPoly (listPartition [5, 3, 2]) ≠ ofCoeffList [1, 9, 44, 146, 360, 654, 828, 450]) ∧
    (rPoly (listPartition [4, 4, 2]) = ofCoeffList [1, 8, 36, 110, 250, 432, 486, 252] ∧
      rPoly (listPartition [4, 4, 2]) ≠ ofCoeffList [1, 8, 36, 110, 250, 404, 486, 252]) ∧
    (rPoly (listPartition [4, 3, 3]) = ofCoeffList [1, 8, 36, 110, 250, 432, 561, 492, 210] ∧
      rPoly (listPartition [4, 3, 3]) ≠ ofCoeffList [1, 8, 36, 110, 250, 432, 533, 492, 210]) ∧
    (rPoly (listPartition [4, 3, 2, 1]) = ofCoeffList
        [1, 9, 44, 155, 431, 988, 1877, 2838, 3185, 2304, 768] ∧
      rPoly (listPartition [4, 3, 2, 1]) ≠ ofCoeffList
        [1, 9, 44, 154, 431, 988, 1877, 2838, 3217, 2304, 768]) :=
  ⟨⟨erratum_appendix_432.2.2.1, erratum_appendix_432.2.2.2.2.2.2.1⟩,
    ⟨erratum_appendix_721.2.2.1, erratum_appendix_721.2.2.2.2.2.2.1⟩,
    ⟨erratum_appendix_532.2.2.1, erratum_appendix_532.2.2.2.2.2.2.1⟩,
    ⟨erratum_appendix_442.2.2.1, erratum_appendix_442.2.2.2.2.2.2.1⟩,
    ⟨erratum_appendix_433.2.2.1, erratum_appendix_433.2.2.2.2.2.2.1⟩,
    ⟨erratum_appendix_4321.2.2.1, erratum_appendix_4321.2.2.2.2.2.2.2.2.1⟩⟩

end ExamplesAndErrata

end Papers.arxiv_2204_00066
