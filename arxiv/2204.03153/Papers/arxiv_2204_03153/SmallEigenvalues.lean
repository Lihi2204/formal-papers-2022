module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena V. Konstantinova, Artem Kravchuk,
   "Spectrum of the Transposition graph", arXiv:2204.03153, https://arxiv.org/abs/2204.03153,
   DOI: https://doi.org/10.1016/j.laa.2022.08.033. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03153.PartitionBounds

/-!
# Small Integer Eigenvalues Around Zero in the Transposition Graph Spectrum

This module formalizes Section 2.2 (*"New technical results"*) and Section 3 (*"Proof of
Theorem 2"*) of Konstantinova and Kravchuk, *"Spectrum of the Transposition graph"*
(`arXiv:2204.03153v1`), under standard Lean axioms:

1. **Eigenvalue zero**: explicit partitions
   `zeroOddPartition` and `zeroEvenPartition` realizing the eigenvalue $0$ of $T_n$ for odd
   $n \ge 1$ and even $n \ge 4$, exact spectrum calculation
   `distinctEigenvalues_transpositionGraph_two` ($\mathrm{Spec}(T_2) = \{1, -1\}$), and the sharp
   characterization `zero_mem_spectrumMultiset_transpositionGraph_iff`
   ($0 \in \mathrm{Spec}(T_n) \iff n \ne 2$).
2. **Eigenvalue one (`main.tex:177-179`)**: explicit partitions `oneOddPartition` and
   `oneEvenPartition` realizing the eigenvalue $1$ of $T_n$ for odd $n \ge 7$ and even $n \ge 14$.
3. **Parametric integer eigenvalues**: explicit partition
   families `oddLambdaPartition` and `evenLambdaPartition` realizing every integer eigenvalue
   $\lambda \in \mathbb{N}$ with $1 \le \lambda \le \frac{n - 3}{4}$ when $n \ge 7$ is odd, and
   every $\lambda \in \mathbb{N}$ with $1 \le \lambda \le \frac{n - 4}{10}$ when $n \ge 14$ is
   even.
4. **Contiguous integer intervals around zero**: the
   threshold $n_0 = 10k + 4$ solving
   $\min\!\left(\frac{n_0 - 3}{4}, \frac{n_0 - 4}{10}\right) = k$, Theorem 2, and the bipartite
   symmetric interval $[-k, k] \cap \mathbb{Z} \subseteq \mathrm{Spec}(T_n)$.

## Main declarations

- `zeroOddPartition`, `zeroEvenPartition`, `distinctEigenvalues_transpositionGraph_two`,
  `zero_mem_spectrumMultiset_transpositionGraph`,
  `zero_mem_spectrumMultiset_transpositionGraph_iff`.
- `oneOddPartition`, `oneEvenPartition`, `one_mem_spectrumMultiset_transpositionGraph_of_odd`,
  `one_mem_spectrumMultiset_transpositionGraph_of_even`,
  `one_mem_spectrumMultiset_transpositionGraph_of_fourteen_le`.
- `oddLambdaPartition`, `partitionEigenvalue_oddLambdaPartition`,
  `mem_spectrumMultiset_transpositionGraph_of_odd_le`, `evenLambdaPartition`,
  `partitionEigenvalue_evenLambdaPartition`,
  `mem_spectrumMultiset_transpositionGraph_of_even_le`.
- `min_sub_three_div_four_sub_four_div_ten_eq_iff`, `min_ten_mul_add_four_nat`,
  `min_ten_mul_add_four_int`, `mem_spectrumMultiset_of_ten_mul_add_four_le`,
  `int_mem_spectrumMultiset_of_ten_mul_add_four_le`,
  `exists_nat_forall_int_mem_spectrumMultiset_transpositionGraph`,
  `exists_nat_forall_nat_mem_spectrumMultiset_transpositionGraph`,
  `exists_nat_forall_symm_int_mem_spectrumMultiset_transpositionGraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.03153v1`):
-  (`main.tex:149-160`): `zeroOddPartition`, `partitionEigenvalue_zeroOddPartition`,
  `zero_mem_spectrumMultiset_transpositionGraph_of_odd`, `zeroEvenPartition`,
  `partitionEigenvalue_zeroEvenPartition`, `zero_mem_spectrumMultiset_transpositionGraph_of_even`.
-  (`main.tex:162-171`): `distinctEigenvalues_transpositionGraph_two`,
  `zero_notMem_spectrumMultiset_transpositionGraph_two`,
  `zero_mem_spectrumMultiset_transpositionGraph`,
  `zero_mem_spectrumMultiset_transpositionGraph_iff`.
- Unlabelled Lemma 2 (`main.tex:177-189`): `oneOddPartition`, `partitionEigenvalue_oneOddPartition`,
  `one_mem_spectrumMultiset_transpositionGraph_of_odd`, `oneEvenPartition`,
  `partitionEigenvalue_oneEvenPartition`, `one_mem_spectrumMultiset_transpositionGraph_of_even`.
-  (`main.tex:193-214`): `oddLambdaPartition`,
  `partitionEigenvalue_oddLambdaPartition`, `mem_spectrumMultiset_transpositionGraph_of_odd_le`.
-  (`main.tex:216-241`): `evenLambdaPartition`,
  `partitionEigenvalue_evenLambdaPartition`, `mem_spectrumMultiset_transpositionGraph_of_even_le`.
- , ,  (`main.tex:97-100, 243-263`):
  `min_sub_three_div_four_sub_four_div_ten_eq_iff`, `mem_spectrumMultiset_of_ten_mul_add_four_le`,
  `exists_nat_forall_int_mem_spectrumMultiset_transpositionGraph`,
  `exists_nat_forall_nat_mem_spectrumMultiset_transpositionGraph`,
  `exists_nat_forall_symm_int_mem_spectrumMultiset_transpositionGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_03153

open SimpleGraph

/-! ### 1. Block Row-Length Helpers for Partition Substitutions -/

private def rowFnOfList (L : List ℕ) {k : ℕ} (hk : L.length = k) : Fin k → ℕ :=
  fun i ↦ L[i.1]'(hk ▸ i.2)

private lemma ofFn_rowFnOfList (L : List ℕ) {k : ℕ} (hk : L.length = k) :
    List.ofFn (rowFnOfList L hk) = L := by
  refine List.ext_getElem (by rw [List.length_ofFn, hk]) fun i hi1 hi2 ↦ ?_
  simp [rowFnOfList]

private lemma antitone_rowFnOfList {L : List ℕ} {k : ℕ} (hk : L.length = k)
    (hpair : L.Pairwise (· ≥ ·)) : Antitone (rowFnOfList L hk) := by
  intro i j hij
  rcases eq_or_lt_of_le (Fin.le_def.mp hij) with heq | hlt
  · rw [Fin.ext heq]
  · exact List.pairwise_iff_getElem.mp hpair i.1 j.1 (hk ▸ i.2) (hk ▸ j.2) hlt

private lemma sum_rowFnOfList (L : List ℕ) {k : ℕ} (hk : L.length = k) :
    ∑ i : Fin k, rowFnOfList L hk i = L.sum := by
  induction L generalizing k with
  | nil => subst hk; simp
  | cons x xs ih =>
    have hk' : k = xs.length + 1 := hk.symm
    subst hk'
    rw [Fin.sum_univ_succ, List.sum_cons, ← ih rfl]
    rfl

private def listEigenSum (r : ℕ) : List ℕ → ℤ
  | [] => 0
  | x :: xs => (x : ℤ) * ((x : ℤ) - 1 - 2 * (r : ℤ)) + listEigenSum (r + 1) xs

private lemma sum_eigenTerm_rowFnOfList (L : List ℕ) (r : ℕ) {k : ℕ} (hk : L.length = k) :
    ∑ i : Fin k,
      (rowFnOfList L hk i : ℤ) * ((rowFnOfList L hk i : ℤ) - 1 - 2 * ((r + i.1 : ℕ) : ℤ)) =
      listEigenSum r L := by
  induction L generalizing r k with
  | nil => subst hk; simp [listEigenSum]
  | cons x xs ih =>
    have hk' : k = xs.length + 1 := hk.symm
    subst hk'
    rw [Fin.sum_univ_succ, listEigenSum, ← ih (r + 1) rfl]
    simp only [rowFnOfList, Fin.val_zero, add_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hidx : r + (i.1 + 1) = r + 1 + i.1 := by omega
    rw [hidx]

private lemma listEigenSum_append (r : ℕ) (L₁ L₂ : List ℕ) :
    listEigenSum r (L₁ ++ L₂) = listEigenSum r L₁ + listEigenSum (r + L₁.length) L₂ := by
  induction L₁ generalizing r with
  | nil => simp [listEigenSum]
  | cons x xs ih =>
    simp only [List.cons_append, listEigenSum, List.length_cons]
    rw [ih (r + 1)]
    have hidx : r + 1 + xs.length = r + (xs.length + 1) := by omega
    rw [hidx, add_assoc]

private lemma listEigenSum_replicate (r m c : ℕ) :
    listEigenSum r (List.replicate m c) =
      (m : ℤ) * (c : ℤ) * ((c : ℤ) - 2 * (r : ℤ) - (m : ℤ)) := by
  induction m generalizing r with
  | zero => simp [listEigenSum]
  | succ m ih => rw [List.replicate_succ, listEigenSum, ih (r + 1)]; push_cast; ring

private def BoundedAntitonePos (ub : ℕ) (L : List ℕ) : Prop :=
  L.Pairwise (· ≥ ·) ∧ (∀ x ∈ L, x ≤ ub) ∧ (∀ x ∈ L, 0 < x)

private lemma bap_nil (ub : ℕ) : BoundedAntitonePos ub [] :=
  ⟨by simp, by simp, by simp⟩

private lemma bap_cons {ub a : ℕ} {L : List ℕ} (ha_ub : a ≤ ub) (ha_pos : 0 < a)
    (hL : BoundedAntitonePos a L) : BoundedAntitonePos ub (a :: L) := by
  refine ⟨List.pairwise_cons.mpr ⟨hL.2.1, hL.1⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hxL
    · exact ha_ub
    · exact (hL.2.1 x hxL).trans ha_ub
  · rcases List.mem_cons.mp hx with rfl | hxL
    · exact ha_pos
    · exact hL.2.2 x hxL

private lemma bap_replicate_append {ub m c : ℕ} {L : List ℕ} (hc_ub : c ≤ ub) (hc_pos : 0 < c)
    (hL : BoundedAntitonePos c L) : BoundedAntitonePos ub (List.replicate m c ++ L) := by
  induction m generalizing ub with
  | zero => exact ⟨hL.1, fun x hx ↦ (hL.2.1 x hx).trans hc_ub, hL.2.2⟩
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    exact bap_cons hc_ub hc_pos (ih le_rfl)

private lemma bap_replicate {ub m c : ℕ} (hc_ub : c ≤ ub) (hc_pos : 0 < c) :
    BoundedAntitonePos ub (List.replicate m c) := by
  simpa using bap_replicate_append hc_ub hc_pos (bap_nil c)

private lemma rowFnOfList_pos {L : List ℕ} {k ub : ℕ} (hk : L.length = k)
    (hbap : BoundedAntitonePos ub L) (i : Fin k) : 0 < rowFnOfList L hk i := by
  change 0 < L[i.1]'(hk ▸ i.2)
  exact hbap.2.2 _ (List.getElem_mem _)

private def mkPartitionOfBap {n k ub : ℕ} (L : List ℕ) (hk : L.length = k)
    (hbap : BoundedAntitonePos ub L) (hsum : L.sum = n) : n.Partition :=
  mkPartitionOfRowLens (rowFnOfList L hk) (antitone_rowFnOfList hk hbap.1)
    (by rw [sum_rowFnOfList, hsum])

private lemma sort_parts_mkPartitionOfBap {n k ub : ℕ} (L : List ℕ) (hk : L.length = k)
    (hbap : BoundedAntitonePos ub L) (hsum : L.sum = n) :
    (mkPartitionOfBap L hk hbap hsum).parts.sort (· ≥ ·) = L := by
  rw [mkPartitionOfBap,
    sort_parts_mkPartitionOfRowLens_of_pos (rowFnOfList L hk) _ _ (rowFnOfList_pos hk hbap),
    ofFn_rowFnOfList]

private lemma partitionEigenvalueInt_mkPartitionOfBap_eq {n k ub : ℕ} {v : ℤ} (L : List ℕ)
    (hk : L.length = k) (hbap : BoundedAntitonePos ub L) (hsum : L.sum = n)
    (hev : listEigenSum 0 L = 2 * v) :
    partitionEigenvalueInt (mkPartitionOfBap L hk hbap hsum) = v := by
  have h2 : 2 * partitionEigenvalueInt (mkPartitionOfBap L hk hbap hsum) = listEigenSum 0 L := by
    rw [mkPartitionOfBap, two_mul_partitionEigenvalueInt_mkPartitionOfRowLens]
    simpa only [zero_add] using sum_eigenTerm_rowFnOfList L 0 hk
  omega

private lemma partitionEigenvalue_mkPartitionOfBap_eq {n k ub : ℕ} {v : ℤ} (L : List ℕ)
    (hk : L.length = k) (hbap : BoundedAntitonePos ub L) (hsum : L.sum = n)
    (hev : listEigenSum 0 L = 2 * v) :
    partitionEigenvalue (mkPartitionOfBap L hk hbap hsum) = (v : ℝ) := by
  rw [← coe_partitionEigenvalueInt,
    partitionEigenvalueInt_mkPartitionOfBap_eq L hk hbap hsum hev]

/-! ### 2. Partitions Realizing Eigenvalue Zero -/

private def zeroOddPartsList (n : ℕ) : List ℕ := (n + 1) / 2 :: List.replicate ((n - 1) / 2) 1

/-- Partition $\left(\frac{n + 1}{2}, 1 \times \frac{n - 1}{2}\right) \vdash n$ for odd $n \ge 1$,
constructed via `mkPartitionOfRowLens` on `Fin ((n + 1) / 2)`. -/
def zeroOddPartition (n : ℕ) (hodd : Odd n) : n.Partition :=
  mkPartitionOfBap (k := (n + 1) / 2) (ub := (n + 1) / 2) (zeroOddPartsList n)
    (by obtain ⟨q, rfl⟩ := hodd; simp [zeroOddPartsList]; omega)
    (by obtain ⟨q, rfl⟩ := hodd; exact bap_cons le_rfl (by omega) (bap_replicate (by omega)
      (by omega)))
    (by obtain ⟨q, rfl⟩ := hodd; simp [zeroOddPartsList]; omega)

/-- Decreasingly sorted parts list of `zeroOddPartition n hodd`. -/
theorem sort_parts_zeroOddPartition (n : ℕ) (hodd : Odd n) :
    (zeroOddPartition n hodd).parts.sort (· ≥ ·) =
      (n + 1) / 2 :: List.replicate ((n - 1) / 2) 1 := by
  rw [zeroOddPartition]; exact sort_parts_mkPartitionOfBap _ _ _ _

/-- For any odd $n$, the partition `zeroOddPartition n hodd` has eigenvalue $0$ in $T_n$. -/
@[simp]
theorem partitionEigenvalue_zeroOddPartition (n : ℕ) (hodd : Odd n) :
    partitionEigenvalue (zeroOddPartition n hodd) = 0 := by
  rw [zeroOddPartition, ← Int.cast_zero]
  refine partitionEigenvalue_mkPartitionOfBap_eq _ _ _ _ ?_
  obtain ⟨q, rfl⟩ := hodd
  have hq1 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
  have hq2 : (2 * q + 1 - 1) / 2 = q := by omega
  simp only [zeroOddPartsList, hq1, hq2, listEigenSum, listEigenSum_replicate]
  push_cast; ring

/-- For any odd $n$, $0$ lies in the spectrum of `transpositionGraph n`. -/
theorem zero_mem_spectrumMultiset_transpositionGraph_of_odd {n : ℕ} (hodd : Odd n) :
    (0 : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  rw [← partitionEigenvalue_zeroOddPartition n hodd]
  exact partitionEigenvalue_mem_spectrumMultiset _

private def zeroEvenPartsList (n : ℕ) : List ℕ := n / 2 :: 2 :: List.replicate ((n - 4) / 2) 1

/-- Partition $\left(\frac{n}{2}, 2, 1 \times \frac{n - 4}{2}\right) \vdash n$ for even $n \ge 4$,
constructed via `mkPartitionOfRowLens` on `Fin ((n - 4) / 2 + 2)`. -/
def zeroEvenPartition (n : ℕ) (heven : Even n) (hn : 4 ≤ n) : n.Partition :=
  mkPartitionOfBap (k := (n - 4) / 2 + 2) (ub := n / 2) (zeroEvenPartsList n)
    (by simp [zeroEvenPartsList])
    (by
      obtain ⟨q, rfl⟩ := heven
      exact bap_cons le_rfl (by omega) <| bap_cons (by omega) (by omega) <|
        bap_replicate (by omega) (by omega))
    (by obtain ⟨q, rfl⟩ := heven; simp [zeroEvenPartsList]; omega)

/-- Decreasingly sorted parts list of `zeroEvenPartition n heven hn`. -/
theorem sort_parts_zeroEvenPartition (n : ℕ) (heven : Even n) (hn : 4 ≤ n) :
    (zeroEvenPartition n heven hn).parts.sort (· ≥ ·) =
      n / 2 :: 2 :: List.replicate ((n - 4) / 2) 1 := by
  rw [zeroEvenPartition]; exact sort_parts_mkPartitionOfBap _ _ _ _

/-- For any even $n \ge 4$, the partition `zeroEvenPartition n heven hn` has eigenvalue $0$ in
$T_n$. -/
@[simp]
theorem partitionEigenvalue_zeroEvenPartition (n : ℕ) (heven : Even n) (hn : 4 ≤ n) :
    partitionEigenvalue (zeroEvenPartition n heven hn) = 0 := by
  rw [zeroEvenPartition, ← Int.cast_zero]
  refine partitionEigenvalue_mkPartitionOfBap_eq _ _ _ _ ?_
  obtain ⟨q, rfl⟩ := heven
  have hq1 : (q + q) / 2 = q := by omega
  have hq2 : (q + q - 4) / 2 = q - 2 := by omega
  have hqge : 2 ≤ q := by omega
  simp only [zeroEvenPartsList, hq1, hq2, listEigenSum, listEigenSum_replicate]
  push_cast [Int.ofNat_sub hqge]; ring

/-- For any even $n \ge 4$, $0$ lies in the spectrum of `transpositionGraph n`. -/
theorem zero_mem_spectrumMultiset_transpositionGraph_of_even {n : ℕ} (heven : Even n)
    (hn : 4 ≤ n) : (0 : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  rw [← partitionEigenvalue_zeroEvenPartition n heven hn]
  exact partitionEigenvalue_mem_spectrumMultiset _

/-! ### 3. Characterization of Zero in $\mathrm{Spec}(T_n)$ -/

private lemma partitionEigenvalue_eq_one_or_neg_one_of_two (μ : (2 : ℕ).Partition) :
    partitionEigenvalue μ = 1 ∨ partitionEigenvalue μ = -1 := by
  set D := YoungDiagram.ofPartition μ
  have hsum : D.rowLen 0 + D.rowLen 1 = 2 := by
    have hc := YoungDiagram.sum_range_rowLen_eq_card_filter_fst D 2
    have hsub : D.cells.filter (fun c ↦ c.1 < 2) = D.cells := by
      refine Finset.filter_eq_self.mpr fun c hc_mem ↦ ?_
      have hlt := YoungDiagram.lt_colLen_zero_of_mem hc_mem
      rw [YoungDiagram.colLen_zero_ofPartition] at hlt
      exact lt_of_lt_of_le hlt μ.card_parts_le
    have hcard : D.cells.card = 2 := YoungDiagram.card_ofPartition μ
    rw [Finset.sum_range_succ, Finset.sum_range_one, hsub, hcard] at hc
    exact hc
  have hanti : D.rowLen 1 ≤ D.rowLen 0 := D.rowLen_anti 0 1 zero_le_one
  have h2 := two_mul_partitionEigenvalueInt_eq_sum_range μ μ.card_parts_le
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
  rcases (by omega : (D.rowLen 0 = 2 ∧ D.rowLen 1 = 0) ∨ (D.rowLen 0 = 1 ∧ D.rowLen 1 = 1)) with
    ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; rw [h0, h1] at h2
    have hint : partitionEigenvalueInt μ = 1 := by omega
    rw [← coe_partitionEigenvalueInt, hint, Int.cast_one]
  · right; rw [h0, h1] at h2
    have hint : partitionEigenvalueInt μ = -1 := by omega
    rw [← coe_partitionEigenvalueInt, hint, Int.cast_neg, Int.cast_one]

/-- The distinct eigenvalues of $T_2$ in strictly decreasing order are `[1, -1]`, corresponding to
the partitions `(2)` and `(1, 1)`. -/
theorem distinctEigenvalues_transpositionGraph_two :
    (transpositionGraph 2).distinctEigenvalues = [1, -1] := by
  refine distinctEigenvalues_eq_of_pairwise_gt (transpositionGraph 2) (by simp) fun θ ↦ ?_
  rw [mem_spectrumMultiset_transpositionGraph_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl)
    · have hbap : BoundedAntitonePos 2 [2] := bap_cons le_rfl (by decide) (bap_nil 2)
      refine ⟨mkPartitionOfBap [2] rfl hbap rfl, ?_⟩
      simpa using partitionEigenvalue_mkPartitionOfBap_eq (n := 2) (v := 1) [2] rfl hbap rfl
        (by decide)
    · have hbap : BoundedAntitonePos 1 [1, 1] :=
        bap_cons le_rfl (by decide) (bap_cons le_rfl (by decide) (bap_nil 1))
      refine ⟨mkPartitionOfBap [1, 1] rfl hbap rfl, ?_⟩
      simpa using partitionEigenvalue_mkPartitionOfBap_eq (n := 2) (v := -1) [1, 1] rfl hbap rfl
        (by decide)
  · rintro ⟨μ, rfl⟩
    exact partitionEigenvalue_eq_one_or_neg_one_of_two μ

/-- Zero is not in the spectrum of $T_2$. -/
theorem zero_notMem_spectrumMultiset_transpositionGraph_two :
    (0 : ℝ) ∉ (transpositionGraph 2).spectrumMultiset := by
  rw [← mem_distinctEigenvalues_iff, distinctEigenvalues_transpositionGraph_two]; norm_num

private lemma zero_mem_spectrumMultiset_transpositionGraph_zero :
    (0 : ℝ) ∈ (transpositionGraph 0).spectrumMultiset := by
  let μ₀ : (0 : ℕ).Partition := mkPartitionOfBap [] rfl (bap_nil 0) rfl
  have hreal : partitionEigenvalue μ₀ = 0 := by
    simpa using partitionEigenvalue_mkPartitionOfBap_eq (n := 0) (v := 0) [] rfl (bap_nil 0) rfl
      rfl
  rw [← hreal]; exact partitionEigenvalue_mem_spectrumMultiset μ₀

/-- Zero is an eigenvalue of $T_n$ for every $n \ne 2$. -/
theorem zero_mem_spectrumMultiset_transpositionGraph {n : ℕ} (hn : n ≠ 2) :
    (0 : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact zero_mem_spectrumMultiset_transpositionGraph_zero
  · rcases Nat.even_or_odd n with heven | hodd
    · refine zero_mem_spectrumMultiset_transpositionGraph_of_even heven ?_
      obtain ⟨q, rfl⟩ := heven; omega
    · exact zero_mem_spectrumMultiset_transpositionGraph_of_odd hodd

/-- Zero belongs to $\mathrm{Spec}(T_n)$ if and only if $n \ne 2$. -/
@[simp]
theorem zero_mem_spectrumMultiset_transpositionGraph_iff {n : ℕ} :
    (0 : ℝ) ∈ (transpositionGraph n).spectrumMultiset ↔ n ≠ 2 :=
  ⟨fun h h2 ↦ zero_notMem_spectrumMultiset_transpositionGraph_two (h2 ▸ h),
    zero_mem_spectrumMultiset_transpositionGraph⟩

/-! ### 4. Partitions Realizing Eigenvalue One -/

private def oneOddPartsList (n : ℕ) : List ℕ :=
  (n - 1) / 2 :: 3 :: List.replicate ((n - 5) / 2) 1

/-- Partition $\left(\frac{n - 1}{2}, 3, 1 \times \frac{n - 5}{2}\right) \vdash n$ for odd
$n \ge 7$. -/
def oneOddPartition (n : ℕ) (hodd : Odd n) (hn : 7 ≤ n) : n.Partition :=
  mkPartitionOfBap (k := (n - 5) / 2 + 2) (ub := (n - 1) / 2) (oneOddPartsList n)
    (by simp [oneOddPartsList])
    (by
      obtain ⟨q, rfl⟩ := hodd
      exact bap_cons le_rfl (by omega) <| bap_cons (by omega) (by omega) <|
        bap_replicate (by omega) (by omega))
    (by obtain ⟨q, rfl⟩ := hodd; simp [oneOddPartsList]; omega)

/-- Decreasingly sorted parts list of `oneOddPartition n hodd hn`. -/
theorem sort_parts_oneOddPartition (n : ℕ) (hodd : Odd n) (hn : 7 ≤ n) :
    (oneOddPartition n hodd hn).parts.sort (· ≥ ·) =
      (n - 1) / 2 :: 3 :: List.replicate ((n - 5) / 2) 1 := by
  rw [oneOddPartition]; exact sort_parts_mkPartitionOfBap _ _ _ _

/-- For any odd $n \ge 7$, the partition `oneOddPartition n hodd hn` has eigenvalue $1$ in $T_n$. -/
@[simp]
theorem partitionEigenvalue_oneOddPartition (n : ℕ) (hodd : Odd n) (hn : 7 ≤ n) :
    partitionEigenvalue (oneOddPartition n hodd hn) = 1 := by
  rw [oneOddPartition, ← Int.cast_one]
  refine partitionEigenvalue_mkPartitionOfBap_eq _ _ _ _ ?_
  obtain ⟨q, rfl⟩ := hodd
  have hq1 : (2 * q + 1 - 1) / 2 = q := by omega
  have hq2 : (2 * q + 1 - 5) / 2 = q - 2 := by omega
  have hqge : 2 ≤ q := by omega
  simp only [oneOddPartsList, hq1, hq2, listEigenSum, listEigenSum_replicate]
  push_cast [Int.ofNat_sub hqge]; ring

/-- For any odd $n \ge 7$, $1$ lies in the spectrum of `transpositionGraph n`. -/
theorem one_mem_spectrumMultiset_transpositionGraph_of_odd {n : ℕ} (hodd : Odd n) (hn : 7 ≤ n) :
    (1 : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  rw [← partitionEigenvalue_oneOddPartition n hodd hn]
  exact partitionEigenvalue_mem_spectrumMultiset _

private def oneEvenPartsList (n : ℕ) : List ℕ :=
  (n - 6) / 2 :: 4 :: 4 :: 2 :: List.replicate ((n - 14) / 2) 1

/-- Partition $\left(\frac{n - 6}{2}, 4, 4, 2, 1 \times \frac{n - 14}{2}\right) \vdash n$ for even
$n \ge 14$. -/
def oneEvenPartition (n : ℕ) (heven : Even n) (hn : 14 ≤ n) : n.Partition :=
  mkPartitionOfBap (k := (n - 14) / 2 + 4) (ub := (n - 6) / 2) (oneEvenPartsList n)
    (by simp [oneEvenPartsList])
    (by
      obtain ⟨q, rfl⟩ := heven
      exact bap_cons le_rfl (by omega) <| bap_cons (by omega) (by omega) <|
        bap_cons (by omega) (by omega) <| bap_cons (by omega) (by omega) <|
        bap_replicate (by omega) (by omega))
    (by obtain ⟨q, rfl⟩ := heven; simp [oneEvenPartsList]; omega)

/-- Decreasingly sorted parts list of `oneEvenPartition n heven hn`. -/
theorem sort_parts_oneEvenPartition (n : ℕ) (heven : Even n) (hn : 14 ≤ n) :
    (oneEvenPartition n heven hn).parts.sort (· ≥ ·) =
      (n - 6) / 2 :: 4 :: 4 :: 2 :: List.replicate ((n - 14) / 2) 1 := by
  rw [oneEvenPartition]; exact sort_parts_mkPartitionOfBap _ _ _ _

/-- For any even $n \ge 14$, the partition `oneEvenPartition n heven hn` has eigenvalue $1$ in
$T_n$. -/
@[simp]
theorem partitionEigenvalue_oneEvenPartition (n : ℕ) (heven : Even n) (hn : 14 ≤ n) :
    partitionEigenvalue (oneEvenPartition n heven hn) = 1 := by
  rw [oneEvenPartition, ← Int.cast_one]
  refine partitionEigenvalue_mkPartitionOfBap_eq _ _ _ _ ?_
  obtain ⟨q, rfl⟩ := heven
  have hq1 : (q + q - 6) / 2 = q - 3 := by omega
  have hq2 : (q + q - 14) / 2 = q - 7 := by omega
  have hq3 : 3 ≤ q := by omega
  have hq7 : 7 ≤ q := by omega
  simp only [oneEvenPartsList, hq1, hq2, listEigenSum, listEigenSum_replicate]
  push_cast [Int.ofNat_sub hq3, Int.ofNat_sub hq7]; ring

/-- For any even $n \ge 14$, $1$ lies in the spectrum of `transpositionGraph n`. -/
theorem one_mem_spectrumMultiset_transpositionGraph_of_even {n : ℕ} (heven : Even n)
    (hn : 14 ≤ n) : (1 : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  rw [← partitionEigenvalue_oneEvenPartition n heven hn]
  exact partitionEigenvalue_mem_spectrumMultiset _

/-- For every $n \ge 14$ (of either parity), $1$ lies in the spectrum of `transpositionGraph n`. -/
theorem one_mem_spectrumMultiset_transpositionGraph_of_fourteen_le {n : ℕ} (hn : 14 ≤ n) :
    (1 : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  rcases Nat.even_or_odd n with heven | hodd
  · exact one_mem_spectrumMultiset_transpositionGraph_of_even heven hn
  · exact one_mem_spectrumMultiset_transpositionGraph_of_odd hodd (by omega)

/-! ### 5. Parametric Integer Eigenvalues $\lambda$ -/

private lemma four_mul_le_sub_three_of_le_div {n lam : ℕ} (hn : 7 ≤ n)
    (hlam_le : (lam : ℝ) ≤ ((n : ℝ) - 3) / 4) : 4 * lam ≤ n - 3 := by
  have hn3 : 3 ≤ n := Nat.le_trans (by decide) hn
  have hsub : (n : ℝ) - 3 = ((n - 3 : ℕ) : ℝ) := (Nat.cast_sub hn3).symm
  have hr : ((4 * lam : ℕ) : ℝ) ≤ ((n - 3 : ℕ) : ℝ) := by push_cast; linarith
  exact Nat.cast_le.mp hr

private def oddLambdaPartsList (n lam : ℕ) : List ℕ :=
  (n - 2 * lam + 1) / 2 :: (lam + 2) ::
    (List.replicate (lam - 1) 2 ++ List.replicate ((n - 4 * lam - 1) / 2) 1)

/-- Partition
$\left(\frac{n - 2\lambda + 1}{2}, \lambda + 2, 2 \times (\lambda - 1),
1 \times \frac{n - 4\lambda - 1}{2}\right) \vdash n$ for odd $n \ge 7$ and
$1 \le \lambda \le \frac{n - 3}{4}$. -/
def oddLambdaPartition (n lam : ℕ) (hodd : Odd n) (hn : 7 ≤ n) (hlam1 : 1 ≤ lam)
    (hlam_le : (lam : ℝ) ≤ ((n : ℝ) - 3) / 4) : n.Partition :=
  mkPartitionOfBap (k := lam + 1 + (n - 4 * lam - 1) / 2) (ub := (n - 2 * lam + 1) / 2)
    (oddLambdaPartsList n lam)
    (by simp [oddLambdaPartsList]; omega)
    (by
      have hbound := four_mul_le_sub_three_of_le_div hn hlam_le
      obtain ⟨q, rfl⟩ := hodd
      exact bap_cons le_rfl (by omega) <| bap_cons (by omega) (by omega) <|
        bap_replicate_append (by omega) (by omega) <| bap_replicate (by omega) (by omega))
    (by
      have hbound := four_mul_le_sub_three_of_le_div hn hlam_le
      obtain ⟨q, rfl⟩ := hodd; simp [oddLambdaPartsList]; omega)

/-- Decreasingly sorted parts list of `oddLambdaPartition`. -/
theorem sort_parts_oddLambdaPartition (n lam : ℕ) (hodd : Odd n) (hn : 7 ≤ n) (hlam1 : 1 ≤ lam)
    (hlam_le : (lam : ℝ) ≤ ((n : ℝ) - 3) / 4) :
    (oddLambdaPartition n lam hodd hn hlam1 hlam_le).parts.sort (· ≥ ·) =
      (n - 2 * lam + 1) / 2 :: (lam + 2) ::
        (List.replicate (lam - 1) 2 ++ List.replicate ((n - 4 * lam - 1) / 2) 1) := by
  rw [oddLambdaPartition]; exact sort_parts_mkPartitionOfBap _ _ _ _

/-- For odd $n \ge 7$ and natural number $1 \le \lambda \le \frac{n - 3}{4}$, the partition
`oddLambdaPartition` has eigenvalue $\lambda$ in $T_n$. -/
@[simp]
theorem partitionEigenvalue_oddLambdaPartition (n lam : ℕ) (hodd : Odd n) (hn : 7 ≤ n)
    (hlam1 : 1 ≤ lam) (hlam_le : (lam : ℝ) ≤ ((n : ℝ) - 3) / 4) :
    partitionEigenvalue (oddLambdaPartition n lam hodd hn hlam1 hlam_le) = (lam : ℝ) := by
  have hbound := four_mul_le_sub_three_of_le_div hn hlam_le
  rw [oddLambdaPartition, ← Int.cast_natCast]
  refine partitionEigenvalue_mkPartitionOfBap_eq _ _ _ _ ?_
  obtain ⟨q, rfl⟩ := hodd
  have hq_lam : lam ≤ q := by omega
  have hq_2lam : 2 * lam ≤ q := by omega
  have ha0 : (2 * q + 1 - 2 * lam + 1) / 2 = q - lam + 1 := by omega
  have hm1 : (2 * q + 1 - 4 * lam - 1) / 2 = q - 2 * lam := by omega
  simp only [oddLambdaPartsList, ha0, hm1, listEigenSum, listEigenSum_append,
    List.length_replicate, listEigenSum_replicate]
  push_cast [Int.ofNat_sub hq_lam, Int.ofNat_sub hlam1, Int.ofNat_sub hq_2lam]; ring

/-- For odd $n \ge 7$ and $1 \le \lambda \le \frac{n - 3}{4}$, $\lambda$ lies in the spectrum of
`transpositionGraph n`. -/
theorem mem_spectrumMultiset_transpositionGraph_of_odd_le {n lam : ℕ} (hodd : Odd n) (hn : 7 ≤ n)
    (hlam1 : 1 ≤ lam) (hlam_le : (lam : ℝ) ≤ ((n : ℝ) - 3) / 4) :
    (lam : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  rw [← partitionEigenvalue_oddLambdaPartition n lam hodd hn hlam1 hlam_le]
  exact partitionEigenvalue_mem_spectrumMultiset _

private lemma ten_mul_le_sub_four_of_le_div {n lam : ℕ} (hn : 14 ≤ n)
    (hlam_le : (lam : ℝ) ≤ ((n : ℝ) - 4) / 10) : 10 * lam ≤ n - 4 := by
  have hn4 : 4 ≤ n := Nat.le_trans (by decide) hn
  have hsub : (n : ℝ) - 4 = ((n - 4 : ℕ) : ℝ) := (Nat.cast_sub hn4).symm
  have hr : ((10 * lam : ℕ) : ℝ) ≤ ((n - 4 : ℕ) : ℝ) := by push_cast; linarith
  exact Nat.cast_le.mp hr

private def evenLambdaPartsList (n lam : ℕ) : List ℕ :=
  (n - 6 * lam) / 2 :: (2 * lam + 2) :: (lam + 3) ::
    (List.replicate (lam - 1) 3 ++ List.replicate lam 2 ++
      List.replicate ((n - 10 * lam - 4) / 2) 1)

/-- Partition
$\left(\frac{n - 6\lambda}{2}, 2\lambda + 2, \lambda + 3, 3 \times (\lambda - 1),
2 \times \lambda, 1 \times \frac{n - 10\lambda - 4}{2}\right) \vdash n$ for even $n \ge 14$ and
$1 \le \lambda \le \frac{n - 4}{10}$. -/
def evenLambdaPartition (n lam : ℕ) (heven : Even n) (hn : 14 ≤ n) (hlam1 : 1 ≤ lam)
    (hlam_le : (lam : ℝ) ≤ ((n : ℝ) - 4) / 10) : n.Partition :=
  mkPartitionOfBap (k := 2 * lam + 2 + (n - 10 * lam - 4) / 2) (ub := (n - 6 * lam) / 2)
    (evenLambdaPartsList n lam)
    (by simp [evenLambdaPartsList]; omega)
    (by
      have hbound := ten_mul_le_sub_four_of_le_div hn hlam_le
      obtain ⟨q, rfl⟩ := heven
      rw [evenLambdaPartsList, List.append_assoc]
      exact bap_cons le_rfl (by omega) <| bap_cons (by omega) (by omega) <|
        bap_cons (by omega) (by omega) <| bap_replicate_append (by omega) (by omega) <|
        bap_replicate_append (by omega) (by omega) <| bap_replicate (by omega) (by omega))
    (by
      have hbound := ten_mul_le_sub_four_of_le_div hn hlam_le
      obtain ⟨q, rfl⟩ := heven; simp [evenLambdaPartsList]; omega)

/-- Decreasingly sorted parts list of `evenLambdaPartition`. -/
theorem sort_parts_evenLambdaPartition (n lam : ℕ) (heven : Even n) (hn : 14 ≤ n)
    (hlam1 : 1 ≤ lam) (hlam_le : (lam : ℝ) ≤ ((n : ℝ) - 4) / 10) :
    (evenLambdaPartition n lam heven hn hlam1 hlam_le).parts.sort (· ≥ ·) =
      (n - 6 * lam) / 2 :: (2 * lam + 2) :: (lam + 3) ::
        (List.replicate (lam - 1) 3 ++ List.replicate lam 2 ++
          List.replicate ((n - 10 * lam - 4) / 2) 1) := by
  rw [evenLambdaPartition]; exact sort_parts_mkPartitionOfBap _ _ _ _

/-- For even $n \ge 14$ and natural number $1 \le \lambda \le \frac{n - 4}{10}$, the partition
`evenLambdaPartition` has eigenvalue $\lambda$ in $T_n$. -/
@[simp]
theorem partitionEigenvalue_evenLambdaPartition (n lam : ℕ) (heven : Even n) (hn : 14 ≤ n)
    (hlam1 : 1 ≤ lam) (hlam_le : (lam : ℝ) ≤ ((n : ℝ) - 4) / 10) :
    partitionEigenvalue (evenLambdaPartition n lam heven hn hlam1 hlam_le) = (lam : ℝ) := by
  have hbound := ten_mul_le_sub_four_of_le_div hn hlam_le
  rw [evenLambdaPartition, ← Int.cast_natCast]
  refine partitionEigenvalue_mkPartitionOfBap_eq _ _ _ _ ?_
  obtain ⟨q, rfl⟩ := heven
  have hq_3lam : 3 * lam ≤ q := by omega
  have hq_5lam2 : 5 * lam + 2 ≤ q := by omega
  have ha0 : (q + q - 6 * lam) / 2 = q - 3 * lam := by omega
  have hm1 : (q + q - 10 * lam - 4) / 2 = q - (5 * lam + 2) := by omega
  simp only [evenLambdaPartsList, ha0, hm1, listEigenSum, listEigenSum_append,
    List.length_append, List.length_replicate, listEigenSum_replicate]
  push_cast [Int.ofNat_sub hq_3lam, Int.ofNat_sub hlam1, Int.ofNat_sub hq_5lam2]; ring

/-- For even $n \ge 14$ and $1 \le \lambda \le \frac{n - 4}{10}$, $\lambda$ lies in the spectrum
of `transpositionGraph n`. -/
theorem mem_spectrumMultiset_transpositionGraph_of_even_le {n lam : ℕ} (heven : Even n)
    (hn : 14 ≤ n) (hlam1 : 1 ≤ lam) (hlam_le : (lam : ℝ) ≤ ((n : ℝ) - 4) / 10) :
    (lam : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  rw [← partitionEigenvalue_evenLambdaPartition n lam heven hn hlam1 hlam_le]
  exact partitionEigenvalue_mem_spectrumMultiset _

/-! ### 6. Contiguous Integer Intervals Around Zero -/

/-- For any real $k \ge 0$ and real $x$,
$\min\!\left(\frac{x - 3}{4}, \frac{x - 4}{10}\right) = k$ holds if and only if $x = 10k + 4$. -/
theorem min_sub_three_div_four_sub_four_div_ten_eq_iff {x k : ℝ} (hk : 0 ≤ k) :
    min ((x - 3) / 4) ((x - 4) / 10) = k ↔ x = 10 * k + 4 := by
  constructor
  · intro hmin
    have hle10 : k ≤ (x - 4) / 10 := by rw [← hmin]; exact min_le_right _ _
    have hx4 : 4 ≤ x := by linarith
    have hcmp : (x - 4) / 10 ≤ (x - 3) / 4 := by linarith
    rw [min_eq_right hcmp] at hmin; linarith
  · rintro rfl
    have hcmp : ((10 * k + 4) - 4) / 10 ≤ ((10 * k + 4) - 3) / 4 := by linarith
    rw [min_eq_right hcmp]; ring

/-- For any $k \in \mathbb{N}$, setting $n_0 = 10k + 4$ satisfies
$\min\!\left(\frac{n_0 - 3}{4}, \frac{n_0 - 4}{10}\right) = k$. -/
theorem min_ten_mul_add_four_nat (k : ℕ) :
    min ((((10 * k + 4 : ℕ) : ℝ) - 3) / 4) ((((10 * k + 4 : ℕ) : ℝ) - 4) / 10) = (k : ℝ) := by
  rw [min_sub_three_div_four_sub_four_div_ten_eq_iff (Nat.cast_nonneg k)]; push_cast; ring

/-- For any integer $k \ge 0$, setting $n_0 = (10k + 4).\mathrm{toNat}$ satisfies
$\min\!\left(\frac{n_0 - 3}{4}, \frac{n_0 - 4}{10}\right) = k$. -/
theorem min_ten_mul_add_four_int {k : ℤ} (hk : 0 ≤ k) :
    let n₀ : ℕ := (10 * k + 4).toNat
    min (((n₀ : ℝ) - 3) / 4) (((n₀ : ℝ) - 4) / 10) = (k : ℝ) := by
  dsimp only
  have hk_nonneg : 0 ≤ 10 * k + 4 := by omega
  have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [min_sub_three_div_four_sub_four_div_ten_eq_iff hkr]
  have hZ : (((10 * k + 4).toNat : ℕ) : ℤ) = 10 * k + 4 := Int.toNat_of_nonneg hk_nonneg
  have hR := congrArg (Int.cast (R := ℝ)) hZ
  push_cast at hR; exact hR

/-- For any $k \in \mathbb{N}$, any $n \ge 10k + 4$, and any $m \in \{0, \dots, k\}$, $m$ lies in
the spectrum of `transpositionGraph n`. -/
theorem mem_spectrumMultiset_of_ten_mul_add_four_le {k n m : ℕ}
    (hn : 10 * k + 4 ≤ n) (hm : m ≤ k) :
    (m : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Nat.cast_zero]
    rcases Nat.even_or_odd n with heven | hodd
    · exact zero_mem_spectrumMultiset_transpositionGraph_of_even heven (by omega)
    · exact zero_mem_spectrumMultiset_transpositionGraph_of_odd hodd
  · have hm1 : 1 ≤ m := by omega
    have hn14 : 14 ≤ n := by omega
    have hmr : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hm
    have hnr : 10 * (k : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast hn
    rcases Nat.even_or_odd n with heven | hodd
    · refine mem_spectrumMultiset_transpositionGraph_of_even_le heven hn14 hm1 ?_
      linarith
    · refine mem_spectrumMultiset_transpositionGraph_of_odd_le hodd (by omega) hm1 ?_
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith

/-- For any $k \in \mathbb{N}$, any $n \ge 10k + 4$, and any integer $m$ with $-k \le m \le k$,
$m$ lies in $\mathrm{Spec}(T_n)$. -/
theorem int_mem_spectrumMultiset_of_ten_mul_add_four_le {k n : ℕ}
    (hn : 10 * k + 4 ≤ n) {m : ℤ} (hm_lo : -(k : ℤ) ≤ m) (hm_hi : m ≤ (k : ℤ)) :
    (m : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  rcases le_or_gt 0 m with hm0 | hmlt
  · have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
    have hcast : (m : ℝ) = (m.toNat : ℝ) := by exact_mod_cast hm_eq.symm
    rw [hcast]; exact mem_spectrumMultiset_of_ten_mul_add_four_le hn (by omega)
  · have hneg_eq : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    have hpos_mem : ((-m).toNat : ℝ) ∈ (transpositionGraph n).spectrumMultiset :=
      mem_spectrumMultiset_of_ten_mul_add_four_le hn (by omega)
    have hneg_mem : -((-m).toNat : ℝ) ∈ (transpositionGraph n).spectrumMultiset :=
      (neg_mem_spectrumMultiset_transpositionGraph_iff n _).mpr hpos_mem
    have hcast : -((-m).toNat : ℝ) = (m : ℝ) := by
      have hR := congrArg (Int.cast (R := ℝ)) hneg_eq
      push_cast at hR; linarith
    rwa [hcast] at hneg_mem

/-- For any integer $k \ge 0$, there exists $n_0 \in \mathbb{N}$ such that for every $n \ge n_0$
and every integer $m$ with $0 \le m \le k$, $m \in \mathrm{Spec}(T_n)$. -/
theorem exists_nat_forall_int_mem_spectrumMultiset_transpositionGraph (k : ℤ) (hk : 0 ≤ k) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℤ, 0 ≤ m → m ≤ k →
      (m : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
  refine ⟨10 * k.toNat + 4, fun n hn m hm0 hmk ↦ ?_⟩
  exact int_mem_spectrumMultiset_of_ten_mul_add_four_le hn (by omega) (hk_eq ▸ hmk)

/-- For any $k \in \mathbb{N}$, there exists $n_0 \in \mathbb{N}$ such that for every $n \ge n_0$
and every $m \le k$, $m \in \mathrm{Spec}(T_n)$. -/
theorem exists_nat_forall_nat_mem_spectrumMultiset_transpositionGraph (k : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m ≤ k,
      (m : ℝ) ∈ (transpositionGraph n).spectrumMultiset :=
  ⟨10 * k + 4, fun _ hn _ hm ↦ mem_spectrumMultiset_of_ten_mul_add_four_le hn hm⟩

/-- For any integer $k \ge 0$, there exists $n_0 \in \mathbb{N}$ such that for every $n \ge n_0$
and every integer $m$ with $-k \le m \le k$, $m \in \mathrm{Spec}(T_n)$. -/
theorem exists_nat_forall_symm_int_mem_spectrumMultiset_transpositionGraph (k : ℤ) (hk : 0 ≤ k) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℤ, -k ≤ m → m ≤ k →
      (m : ℝ) ∈ (transpositionGraph n).spectrumMultiset := by
  have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
  refine ⟨10 * k.toNat + 4, fun n hn m hlo hhi ↦ ?_⟩
  exact int_mem_spectrumMultiset_of_ten_mul_add_four_le hn (hk_eq.symm ▸ hlo) (hk_eq ▸ hhi)

end Papers.arxiv_2204_03153
