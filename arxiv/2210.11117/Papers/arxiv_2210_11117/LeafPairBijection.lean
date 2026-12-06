module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Chen, Sebastian Ohlig, "Associated
   Permutations of Complete Non-Ambiguous Trees", arXiv:2210.11117v2,
   https://arxiv.org/abs/2210.11117, DOI: https://doi.org/10.46298/dmtcs.11169. Original paper
   copyright (c) 2022-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11117.SecondDiagRecurrence

/-!
# Leaf-Pair Deletion-Insertion Bijection and Case 1 of the Second-Diagonal Recurrence

This module constructs the explicit row/column deletion and insertion bijection (`deleteLeafPair`,
`insertLeafPair`, `leafPairEquiv`) between upper-diagonal `n × n` complete non-ambiguous matrices
(`CNM n`) with `k < n - 1` leading zeros on the second diagonal and upper-diagonal
`(n - 1) × (n - 1)` CNMs with at least `k - 1` leading zeros, establishing Case 1 of the
second-diagonal recurrence (`secondDiagLeadZeroCount_rec_lt`) inside `Papers.arxiv_2210_11117`.

## Main declarations

- `Papers.arxiv_2210_11117.NonAmbiguousTree.deleteLeafPair`: forward deletion map removing row
  `n - 1 - k` and column `k + 1`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.insertLeafPair`: inverse insertion map restoring the
  anti-diagonal leaf pair `(n - 2 - k, k + 1)` and `(n - 1 - k, k)`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.leafPairEquiv`, `leafPairEquiv_apply`,
  `leafPairEquiv_symm_apply`: explicit equivalence between the two subtypes.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.secondDiagLeadZeroCount_rec_lt`: Case 1 of
  Theorem 4.21, proving
  `f(n, k) = ∑ j ∈ Finset.Ico (k - 1) (n - 1), f(n - 1, j)` for `2 ≤ n` and `k < n - 1`.

## Source correspondence

Corresponds to Section 4.1.3 (Theorem 4.21, Case 1, lines 714–737) of Chen and Ohlig,
`arXiv:2210.11117v2`.

## Formalization Notes

In the proof of Theorem 4.21 (Case 1, line 733 of `main.tex`), the prose mentions "the
deletion of row `k+2`"; the deleted row is actually row `n - k` (`0`-indexed row `n - 1 - k`),
paired with column `k + 2` (`0`-indexed column `k + 1`).
-/

namespace Papers.arxiv_2210_11117

public section

namespace NonAmbiguousTree

/-! ### Grid index embeddings skipping one row and one column -/

/-- Order-preserving index embedding `Fin (n - 1) → Fin n` skipping index `p`. -/
private def skipIdx {n : ℕ} (p : Fin n) (i : Fin (n - 1)) : Fin n :=
  ⟨if i.val < p.val then i.val else i.val + 1, by
    have := i.isLt
    have := p.isLt
    split_ifs <;> omega⟩

private theorem skipIdx_val {n : ℕ} (p : Fin n) (i : Fin (n - 1)) :
    (skipIdx p i).val = if i.val < p.val then i.val else i.val + 1 :=
  rfl

private theorem skipIdx_val_of_lt {n : ℕ} (p : Fin n) (i : Fin (n - 1)) (h : i.val < p.val) :
    (skipIdx p i).val = i.val := by
  rw [skipIdx_val]
  split_ifs
  rfl

private theorem skipIdx_val_of_le {n : ℕ} (p : Fin n) (i : Fin (n - 1)) (h : p.val ≤ i.val) :
    (skipIdx p i).val = i.val + 1 := by
  rw [skipIdx_val]
  split_ifs
  · omega
  · rfl

private theorem skipIdx_strictMono {n : ℕ} (p : Fin n) : StrictMono (skipIdx p) := fun i j hij ↦ by
  rw [Fin.lt_def, skipIdx_val, skipIdx_val]
  have : i.val < j.val := hij
  split_ifs <;> omega

private theorem skipIdx_injective {n : ℕ} (p : Fin n) : Function.Injective (skipIdx p) :=
  (skipIdx_strictMono p).injective

private theorem skipIdx_lt_iff {n : ℕ} (p : Fin n) {i j : Fin (n - 1)} :
    skipIdx p i < skipIdx p j ↔ i < j :=
  (skipIdx_strictMono p).lt_iff_lt

private theorem skipIdx_ne {n : ℕ} (p : Fin n) (i : Fin (n - 1)) : skipIdx p i ≠ p := fun h ↦ by
  have hv := congrArg Fin.val h
  rw [skipIdx_val] at hv
  split_ifs at hv <;> omega

private theorem exists_skipIdx_eq {n : ℕ} (p x : Fin n) (hx : x ≠ p) :
    ∃ i : Fin (n - 1), skipIdx p i = x := by
  have hne : x.val ≠ p.val := fun h ↦ hx (Fin.ext h)
  by_cases hlt : x.val < p.val
  · exact ⟨⟨x.val, by have := p.isLt; omega⟩, Fin.ext (skipIdx_val_of_lt p _ hlt)⟩
  · refine ⟨⟨x.val - 1, by have := x.isLt; omega⟩, Fin.ext ?_⟩
    rw [skipIdx_val_of_le p _ (by dsimp only; omega)]
    dsimp only
    omega

private theorem le_skipIdx_val {n : ℕ} (p : Fin n) (i : Fin (n - 1)) :
    i.val ≤ (skipIdx p i).val := by
  rw [skipIdx_val]
  split_ifs <;> omega

/-- The grid embedding `Fin (n - 1) × Fin (n - 1) ↪ Fin n × Fin n` skipping row `n - 1 - k` and
column `k + 1`. -/
private def leafPairEmb {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1) :
    Fin (n - 1) × Fin (n - 1) ↪ Fin n × Fin n where
  toFun p := (skipIdx ⟨n - 1 - k, by omega⟩ p.1, skipIdx ⟨k + 1, by omega⟩ p.2)
  inj' _ _ h := Prod.ext
    (skipIdx_injective _ (Prod.mk.inj h).1) (skipIdx_injective _ (Prod.mk.inj h).2)

private theorem leafPairEmb_fst {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    (p : Fin (n - 1) × Fin (n - 1)) :
    (leafPairEmb hn hk p).1 = skipIdx ⟨n - 1 - k, by omega⟩ p.1 :=
  rfl

private theorem leafPairEmb_snd {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    (p : Fin (n - 1) × Fin (n - 1)) :
    (leafPairEmb hn hk p).2 = skipIdx ⟨k + 1, by omega⟩ p.2 :=
  rfl

private theorem leafPairEmb_zero {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1) :
    leafPairEmb hn hk (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩) :=
  Prod.ext (Fin.ext (skipIdx_val_of_lt _ _ (by dsimp only; omega)))
    (Fin.ext (skipIdx_val_of_lt _ _ (by dsimp only; omega)))

private theorem leafPairEmb_pivot {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1) :
    leafPairEmb hn hk (⟨n - 2 - k, by omega⟩, ⟨k, by omega⟩) = secondDiagPos n ⟨k, hk⟩ :=
  Prod.ext
    (Fin.ext (by rw [secondDiagPos_fst_val]; exact skipIdx_val_of_lt _ _ (by dsimp only; omega)))
    (Fin.ext (by rw [secondDiagPos_snd_val]; exact skipIdx_val_of_lt _ _ (by dsimp only; omega)))

private theorem eq_pivot_fst_of_skipIdx {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    {i : Fin (n - 1)} (h : (skipIdx ⟨n - 1 - k, by omega⟩ i).val = n - 2 - k) :
    i = ⟨n - 2 - k, by omega⟩ :=
  skipIdx_injective _ <| Fin.ext <| by rw [h, skipIdx_val_of_lt _ _ (by dsimp only; omega)]

private theorem eq_pivot_snd_of_skipIdx {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    {j : Fin (n - 1)} (h : (skipIdx ⟨k + 1, by omega⟩ j).val = k) :
    j = ⟨k, by omega⟩ :=
  skipIdx_injective _ <| Fin.ext <| by rw [h, skipIdx_val_of_lt _ _ (by dsimp only; omega)]

private theorem leafPairEmb_secondDiagPos {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    (j : Fin (n - 1 - 1)) (hj : j.val < k - 1) :
    leafPairEmb hn hk (secondDiagPos (n - 1) j) = secondDiagPos n ⟨j.val, by omega⟩ := by
  apply Prod.ext <;> apply Fin.ext
  · rw [secondDiagPos_fst_val, leafPairEmb_fst,
      skipIdx_val_of_le _ _ (by rw [secondDiagPos_fst_val]; dsimp only; omega),
      secondDiagPos_fst_val]
    dsimp only
    omega
  · rw [secondDiagPos_snd_val, leafPairEmb_snd,
      skipIdx_val_of_lt _ _ (by rw [secondDiagPos_snd_val]; dsimp only; omega),
      secondDiagPos_snd_val]

private theorem leafPairEmb_anti_sum {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    {i j : Fin (n - 1)} (hij : i.val + j.val + 1 = n - 1) (hne : i.val ≠ n - 2 - k) :
    (leafPairEmb hn hk (i, j)).1.val + (leafPairEmb hn hk (i, j)).2.val + 1 = n := by
  rw [leafPairEmb_fst, leafPairEmb_snd]
  by_cases hlt : i.val < n - 2 - k
  · rw [skipIdx_val_of_lt _ i (by dsimp only; omega),
      skipIdx_val_of_le _ j (by dsimp only; omega)]
    omega
  · rw [skipIdx_val_of_le _ i (by dsimp only; omega),
      skipIdx_val_of_lt _ j (by dsimp only; omega)]
    omega

/-! ### Row/column deletion map `deleteLeafPair` -/

/-- In an upper-diagonal CNM with `secondDiagLeadZeros = k < n - 1`, row `n - 1 - k` contains only
the anti-diagonal leaf `(n - 1 - k, k)`. -/
private theorem eq_downLeaf_of_row_eq {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    {M : CNM n} (hUD : M.IsUpperDiagonal) (hlead : M.secondDiagLeadZeros = k)
    {q : Fin n × Fin n} (hq : q ∈ M.vertices) (hq1 : q.1 = ⟨n - 1 - k, by omega⟩) :
    q = (⟨n - 1 - k, by omega⟩, ⟨k, by omega⟩) := by
  let pD : Fin n × Fin n := (⟨n - 1 - k, by omega⟩, ⟨k, by omega⟩)
  have hv : secondDiagPos n ⟨k, hk⟩ ∈ M.vertices :=
    (CNM.secondDiagEntry_eq_true M _).mp ((M.secondDiagLeadZeros_eq_iff_lt hk).mp hlead).2
  have hpD_leaf : M.isLeaf pD :=
    (M.isUpperDiagonal_iff_leaves.mp hUD _ _).mpr (by dsimp [pD]; omega)
  have hle : q.2 ≤ pD.2 := ((CNM.isLeaf_def M pD).mp hpD_leaf).2.1 q hq hq1
  by_contra hne
  have hlt : q.2 < pD.2 := lt_of_le_of_ne hle fun h2 ↦ hne (Prod.ext hq1 h2)
  have hpD_ne_root : pD ≠ M.root := fun h ↦ by
    have hv1 := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h
    rw [CNM.root_fst_val] at hv1
    dsimp [pD] at hv1
    omega
  have hU : ∃ r ∈ M.vertices, r.2 = pD.2 ∧ r.1 < pD.1 :=
    ⟨secondDiagPos n ⟨k, hk⟩, hv, Fin.ext (secondDiagPos_snd_val n _),
      by rw [Fin.lt_def, secondDiagPos_fst_val]; dsimp [pD]; omega⟩
  rcases M.nonAmbiguous pD hpD_leaf.1 hpD_ne_root with ⟨_, hnoU⟩ | ⟨_, hnoL⟩
  · exact hnoU hU
  · exact hnoL ⟨q, hq, hq1, hlt⟩

/-- In an upper-diagonal CNM with `secondDiagLeadZeros = k < n - 1`, column `k + 1` contains only
the anti-diagonal leaf `(n - 2 - k, k + 1)`. -/
private theorem eq_rightLeaf_of_col_eq {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    {M : CNM n} (hUD : M.IsUpperDiagonal) (hlead : M.secondDiagLeadZeros = k)
    {q : Fin n × Fin n} (hq : q ∈ M.vertices) (hq2 : q.2 = ⟨k + 1, by omega⟩) :
    q = (⟨n - 2 - k, by omega⟩, ⟨k + 1, by omega⟩) := by
  let pR : Fin n × Fin n := (⟨n - 2 - k, by omega⟩, ⟨k + 1, by omega⟩)
  have hv : secondDiagPos n ⟨k, hk⟩ ∈ M.vertices :=
    (CNM.secondDiagEntry_eq_true M _).mp ((M.secondDiagLeadZeros_eq_iff_lt hk).mp hlead).2
  have hpR_leaf : M.isLeaf pR :=
    (M.isUpperDiagonal_iff_leaves.mp hUD _ _).mpr (by dsimp [pR]; omega)
  have hle : q.1 ≤ pR.1 := ((CNM.isLeaf_def M pR).mp hpR_leaf).2.2 q hq hq2
  by_contra hne
  have hlt : q.1 < pR.1 := lt_of_le_of_ne hle fun h1 ↦ hne (Prod.ext h1 hq2)
  have hpR_ne_root : pR ≠ M.root := fun h ↦ by
    have hv2 := congrArg (fun p : Fin n × Fin n ↦ p.2.val) h
    rw [CNM.root_snd_val] at hv2
    dsimp [pR] at hv2
    omega
  have hL : ∃ r ∈ M.vertices, r.1 = pR.1 ∧ r.2 < pR.2 :=
    ⟨secondDiagPos n ⟨k, hk⟩, hv, Fin.ext (secondDiagPos_fst_val n _),
      by rw [Fin.lt_def, secondDiagPos_snd_val]; dsimp [pR]; omega⟩
  rcases M.nonAmbiguous pR hpR_leaf.1 hpR_ne_root with ⟨_, hnoU⟩ | ⟨_, hnoL⟩
  · exact hnoU ⟨q, hq, hq2, hlt⟩
  · exact hnoL hL

/-- Helper: pulling back a vertex outside row `n - 1 - k` and column `k + 1` along `leafPairEmb`. -/
private theorem exists_leafPairEmb_eq {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    (q : Fin n × Fin n) (h1 : q.1 ≠ ⟨n - 1 - k, by omega⟩) (h2 : q.2 ≠ ⟨k + 1, by omega⟩) :
    ∃ p : Fin (n - 1) × Fin (n - 1), leafPairEmb hn hk p = q := by
  obtain ⟨p1, hp1⟩ := exists_skipIdx_eq ⟨n - 1 - k, by omega⟩ q.1 h1
  obtain ⟨p2, hp2⟩ := exists_skipIdx_eq ⟨k + 1, by omega⟩ q.2 h2
  exact ⟨(p1, p2), Prod.ext hp1 hp2⟩

private def deleteLeafPairCNM {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    (M : CNM n) (hUD : M.IsUpperDiagonal) (hlead : M.secondDiagLeadZeros = k) : CNM (n - 1) :=
  let emb := leafPairEmb hn hk
  let rowDel : Fin n := ⟨n - 1 - k, by omega⟩
  let colDel : Fin n := ⟨k + 1, by omega⟩
  let pR : Fin n × Fin n := (⟨n - 2 - k, by omega⟩, colDel)
  let pD : Fin n × Fin n := (rowDel, ⟨k, by omega⟩)
  let v' : Fin (n - 1) × Fin (n - 1) := (⟨n - 2 - k, by omega⟩, ⟨k, by omega⟩)
  let verts' : Finset (Fin (n - 1) × Fin (n - 1)) :=
    Finset.univ.filter fun p ↦ emb p ∈ M.vertices
  have hmem' : ∀ p, p ∈ verts' ↔ emb p ∈ M.vertices := fun p ↦
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p))
  have hv : emb v' ∈ M.vertices := by
    rw [leafPairEmb_pivot hn hk, ← CNM.secondDiagEntry_eq_true]
    exact ((M.secondDiagLeadZeros_eq_iff_lt hk).mp hlead).2
  have hv' : v' ∈ verts' := (hmem' v').mpr hv
  have hpR_leaf : M.isLeaf pR :=
    (M.isUpperDiagonal_iff_leaves.mp hUD _ _).mpr (by dsimp [pR, colDel]; omega)
  have hpD_leaf : M.isLeaf pD :=
    (M.isUpperDiagonal_iff_leaves.mp hUD _ _).mpr (by dsimp [pD, rowDel]; omega)
  have hanti : ∀ i j : Fin (n - 1), i.val + j.val + 1 = n - 1 → (i, j) ∈ verts' := by
    intro i j hij
    rw [hmem']
    by_cases heq : i.val = n - 2 - k
    · have hp : (i, j) = v' := Prod.ext (Fin.ext heq) (Fin.ext (by dsimp [v']; omega))
      exact hp ▸ hv
    · exact ((M.isUpperDiagonal_iff_leaves.mp hUD _ _).mpr
        (leafPairEmb_anti_sum hn hk hij heq)).1
  { pos := by omega
    vertices := verts'
    root_mem := (hmem' _).mpr ((leafPairEmb_zero hn hk).symm ▸ M.root_mem)
    nonAmbiguous := fun p hp hne ↦ by
      have hpM : emb p ∈ M.vertices := (hmem' p).mp hp
      have hneM : emb p ≠ M.root := fun h ↦
        hne (emb.injective (h.trans (leafPairEmb_zero hn hk).symm))
      have hL : (∃ r ∈ verts', r.1 = p.1 ∧ r.2 < p.2) ↔
          (∃ q ∈ M.vertices, q.1 = (emb p).1 ∧ q.2 < (emb p).2) := by
        refine ⟨fun ⟨r, hr, h1, h2⟩ ↦ ⟨emb r, (hmem' r).mp hr, congrArg (skipIdx rowDel) h1,
          (skipIdx_lt_iff colDel).mpr h2⟩, fun ⟨q, hq, h1, h2⟩ ↦ ?_⟩
        have hq1 : q.1 ≠ rowDel := h1.symm ▸ skipIdx_ne rowDel p.1
        have hq2 : q.2 ≠ colDel := fun hc ↦ by
          have hqpR : q = pR := eq_rightLeaf_of_col_eq hn hk hUD hlead hq hc
          have hle := ((CNM.isLeaf_def M pR).mp hpR_leaf).2.1 (emb p) hpM
            (h1.symm.trans (congrArg Prod.fst hqpR))
          rw [hqpR] at h2
          exact not_lt_of_ge hle h2
        obtain ⟨r, hr⟩ := exists_leafPairEmb_eq hn hk q hq1 hq2
        exact ⟨r, (hmem' r).mpr (hr ▸ hq),
          skipIdx_injective rowDel (by rw [← leafPairEmb_fst hn hk, hr, h1]; rfl),
          (skipIdx_lt_iff colDel).mp (by rw [← leafPairEmb_snd hn hk, hr]; exact h2)⟩
      have hU : (∃ r ∈ verts', r.2 = p.2 ∧ r.1 < p.1) ↔
          (∃ q ∈ M.vertices, q.2 = (emb p).2 ∧ q.1 < (emb p).1) := by
        refine ⟨fun ⟨r, hr, h2, h1⟩ ↦ ⟨emb r, (hmem' r).mp hr, congrArg (skipIdx colDel) h2,
          (skipIdx_lt_iff rowDel).mpr h1⟩, fun ⟨q, hq, h2, h1⟩ ↦ ?_⟩
        have hq2 : q.2 ≠ colDel := h2.symm ▸ skipIdx_ne colDel p.2
        have hq1 : q.1 ≠ rowDel := fun hr ↦ by
          have hqpD : q = pD := eq_downLeaf_of_row_eq hn hk hUD hlead hq hr
          have hle := ((CNM.isLeaf_def M pD).mp hpD_leaf).2.2 (emb p) hpM
            (h2.symm.trans (congrArg Prod.snd hqpD))
          rw [hqpD] at h1
          exact not_lt_of_ge hle h1
        obtain ⟨r, hr⟩ := exists_leafPairEmb_eq hn hk q hq1 hq2
        exact ⟨r, (hmem' r).mpr (hr ▸ hq),
          skipIdx_injective colDel (by rw [← leafPairEmb_snd hn hk, hr, h2]; rfl),
          (skipIdx_lt_iff rowDel).mp (by rw [← leafPairEmb_fst hn hk, hr]; exact h1)⟩
      rcases M.nonAmbiguous (emb p) hpM hneM with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨hL.mpr ha, fun h ↦ hb (hU.mp h)⟩
      · exact Or.inr ⟨hU.mpr ha, fun h ↦ hb (hL.mp h)⟩
    complete := fun p hp ↦ by
      by_cases hpv : p = v'
      · subst hpv
        refine ⟨fun ⟨q, hq, h1, h2⟩ ↦ False.elim ?_, fun ⟨q, hq, h2, h1⟩ ↦ False.elim ?_⟩
        · have hq1 : (emb q).1 = pR.1 := Fin.ext <| by
            rw [leafPairEmb_fst, h1, skipIdx_val_of_lt _ v'.1 (by dsimp [v']; omega)]
          have hle : (emb q).2.val ≤ k + 1 :=
            ((CNM.isLeaf_def M pR).mp hpR_leaf).2.1 (emb q) ((hmem' q).mp hq) hq1
          have hlt : k < q.2.val := h2
          have hge : k + 2 ≤ (emb q).2.val := by
            rw [leafPairEmb_snd, skipIdx_val_of_le _ q.2 (by dsimp only; omega)]
            omega
          omega
        · have hq2 : (emb q).2 = pD.2 := Fin.ext <| by
            rw [leafPairEmb_snd, h2, skipIdx_val_of_lt _ v'.2 (by dsimp [v']; omega)]
          have hle : (emb q).1.val ≤ n - 1 - k :=
            ((CNM.isLeaf_def M pD).mp hpD_leaf).2.2 (emb q) ((hmem' q).mp hq) hq2
          have hlt : n - 2 - k < q.1.val := h1
          have hge : n - k ≤ (emb q).1.val := by
            rw [leafPairEmb_fst, skipIdx_val_of_le _ q.1 (by dsimp only; omega)]
            omega
          omega
      · have hpM : emb p ∈ M.vertices := (hmem' p).mp hp
        have hR : (∃ q ∈ verts', q.1 = p.1 ∧ p.2 < q.2) ↔
            (∃ q ∈ M.vertices, q.1 = (emb p).1 ∧ (emb p).2 < q.2) := by
          refine ⟨fun ⟨q, hq, h1, h2⟩ ↦ ⟨emb q, (hmem' q).mp hq, congrArg (skipIdx rowDel) h1,
            (skipIdx_lt_iff colDel).mpr h2⟩, fun ⟨q, hq, h1, h2⟩ ↦ ?_⟩
          have hq1 : q.1 ≠ rowDel := h1.symm ▸ skipIdx_ne rowDel p.1
          by_cases hq2 : q.2 = colDel
          · have hqpR : q = pR := eq_rightLeaf_of_col_eq hn hk hUD hlead hq hq2
            have hp1 : p.1 = v'.1 := eq_pivot_fst_of_skipIdx hn hk
              (congrArg Fin.val (h1.symm.trans (congrArg Prod.fst hqpR)))
            have hlt_val : (emb p).2.val < k + 1 := by
              rw [hqpR] at h2
              exact h2
            have hle_val : p.2.val ≤ k := by
              have hle2 : p.2.val ≤ (emb p).2.val := le_skipIdx_val colDel p.2
              omega
            exact ⟨v', hv', hp1.symm, lt_of_le_of_ne hle_val (fun h2' ↦ hpv (Prod.ext hp1 h2'))⟩
          · obtain ⟨r, hr⟩ := exists_leafPairEmb_eq hn hk q hq1 hq2
            exact ⟨r, (hmem' r).mpr (hr ▸ hq),
              skipIdx_injective rowDel (by rw [← leafPairEmb_fst hn hk, hr, h1]; rfl),
              (skipIdx_lt_iff colDel).mp (by
                rw [← leafPairEmb_snd hn hk p, ← leafPairEmb_snd hn hk r, hr]
                exact h2)⟩
        have hD : (∃ q ∈ verts', q.2 = p.2 ∧ p.1 < q.1) ↔
            (∃ q ∈ M.vertices, q.2 = (emb p).2 ∧ (emb p).1 < q.1) := by
          refine ⟨fun ⟨q, hq, h2, h1⟩ ↦ ⟨emb q, (hmem' q).mp hq, congrArg (skipIdx colDel) h2,
            (skipIdx_lt_iff rowDel).mpr h1⟩, fun ⟨q, hq, h2, h1⟩ ↦ ?_⟩
          have hq2 : q.2 ≠ colDel := h2.symm ▸ skipIdx_ne colDel p.2
          by_cases hq1 : q.1 = rowDel
          · have hqpD : q = pD := eq_downLeaf_of_row_eq hn hk hUD hlead hq hq1
            have hp2 : p.2 = v'.2 := eq_pivot_snd_of_skipIdx hn hk
              (congrArg Fin.val (h2.symm.trans (congrArg Prod.snd hqpD)))
            have hlt_val : (emb p).1.val < n - 1 - k := by
              rw [hqpD] at h1
              exact h1
            have hle_val : p.1.val ≤ n - 2 - k := by
              have hle1 : p.1.val ≤ (emb p).1.val := le_skipIdx_val rowDel p.1
              omega
            exact ⟨v', hv', hp2.symm, lt_of_le_of_ne hle_val (fun h1' ↦ hpv (Prod.ext h1' hp2))⟩
          · obtain ⟨r, hr⟩ := exists_leafPairEmb_eq hn hk q hq1 hq2
            exact ⟨r, (hmem' r).mpr (hr ▸ hq),
              skipIdx_injective colDel (by rw [← leafPairEmb_snd hn hk, hr, h2]; rfl),
              (skipIdx_lt_iff rowDel).mp (by
                rw [← leafPairEmb_fst hn hk p, ← leafPairEmb_fst hn hk r, hr]
                exact h1)⟩
        exact hR.trans ((M.complete (emb p) hpM).trans hD.symm)
    row_nonempty := fun i ↦ ⟨i.rev, hanti i i.rev (by rw [Fin.val_rev]; have := i.isLt; omega)⟩
    col_nonempty := fun j ↦ ⟨j.rev, hanti j.rev j (by rw [Fin.val_rev]; have := j.isLt; omega)⟩ }

private theorem mem_deleteLeafPairCNM_iff {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    {M : CNM n} (hUD : M.IsUpperDiagonal) (hlead : M.secondDiagLeadZeros = k)
    (p : Fin (n - 1) × Fin (n - 1)) :
    p ∈ (deleteLeafPairCNM hn hk M hUD hlead).vertices ↔ leafPairEmb hn hk p ∈ M.vertices :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p))

private theorem deleteLeafPairCNM_isUpperDiagonal {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    {M : CNM n} (hUD : M.IsUpperDiagonal) (hlead : M.secondDiagLeadZeros = k) :
    (deleteLeafPairCNM hn hk M hUD hlead).IsUpperDiagonal := by
  let M' := deleteLeafPairCNM hn hk M hUD hlead
  let rowDel : Fin n := ⟨n - 1 - k, by omega⟩
  let colDel : Fin n := ⟨k + 1, by omega⟩
  let pR : Fin n × Fin n := (⟨n - 2 - k, by omega⟩, colDel)
  have hpR_leaf : M.isLeaf pR :=
    (M.isUpperDiagonal_iff_leaves.mp hUD _ _).mpr (by dsimp [pR, colDel]; omega)
  have hv : secondDiagPos n ⟨k, hk⟩ ∈ M.vertices :=
    (CNM.secondDiagEntry_eq_true M _).mp ((M.secondDiagLeadZeros_eq_iff_lt hk).mp hlead).2
  rw [CNM.isUpperDiagonal_def]
  intro i
  rw [← CNM.isLeaf_iff_perm_eq]
  have hi := i.isLt
  have hrev : i.rev.val + i.val + 1 = n - 1 := by
    rw [Fin.val_rev]
    omega
  have hmem_rev : (i, i.rev) ∈ M'.vertices := by
    rw [mem_deleteLeafPairCNM_iff]
    by_cases heq : i.val = n - 2 - k
    · have hp : (i, i.rev) = (⟨n - 2 - k, by omega⟩, ⟨k, by omega⟩) :=
        Prod.ext (Fin.ext heq) (Fin.ext (by dsimp only; omega))
      rw [hp, leafPairEmb_pivot hn hk]
      exact hv
    · exact ((M.isUpperDiagonal_iff_leaves.mp hUD _ _).mpr
        (leafPairEmb_anti_sum hn hk (by omega) heq)).1
  rw [CNM.isLeaf_iff_rightmost hmem_rev]
  intro q hq hq1
  have hqM : leafPairEmb hn hk q ∈ M.vertices := (mem_deleteLeafPairCNM_iff hn hk hUD hlead q).mp hq
  have hsum := M.mem_of_isUpperDiagonal_lt hUD (leafPairEmb hn hk q) hqM
  rw [Fin.le_def, Fin.val_rev]
  by_cases hlt : i.val < n - 2 - k
  · have h1 : (leafPairEmb hn hk q).1.val = i.val := by
      rw [leafPairEmb_fst, hq1, skipIdx_val_of_lt _ i (by dsimp only; omega)]
    have h2 : (leafPairEmb hn hk q).2.val =
        if q.2.val < k + 1 then q.2.val else q.2.val + 1 :=
      skipIdx_val colDel q.2
    split_ifs at h2 <;> omega
  · by_cases heq : i.val = n - 2 - k
    · have h1 : (leafPairEmb hn hk q).1 = pR.1 := Fin.ext <| by
        rw [leafPairEmb_fst, hq1, skipIdx_val_of_lt _ i (by dsimp only; omega), heq]
      have hle : (leafPairEmb hn hk q).2.val ≤ k + 1 :=
        ((CNM.isLeaf_def M pR).mp hpR_leaf).2.1 _ hqM h1
      have hne : (leafPairEmb hn hk q).2.val ≠ k + 1 := fun hv2 ↦
        skipIdx_ne colDel q.2 (Fin.ext hv2)
      have hle2 := le_skipIdx_val colDel q.2
      rw [← leafPairEmb_snd hn hk] at hle2
      omega
    · have h1 : (leafPairEmb hn hk q).1.val = i.val + 1 := by
        rw [leafPairEmb_fst, hq1, skipIdx_val_of_le _ i (by dsimp only; omega)]
      have hle2 := le_skipIdx_val colDel q.2
      rw [← leafPairEmb_snd hn hk] at hle2
      omega

private theorem deleteLeafPairCNM_leadZeros {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    {M : CNM n} (hUD : M.IsUpperDiagonal) (hlead : M.secondDiagLeadZeros = k) :
    k - 1 ≤ (deleteLeafPairCNM hn hk M hUD hlead).secondDiagLeadZeros := by
  rw [(deleteLeafPairCNM hn hk M hUD hlead).ge_secondDiagLeadZeros_iff (by omega)]
  intro j hj
  rw [CNM.secondDiagEntry_eq_false]
  intro hmem
  have hmemM : leafPairEmb hn hk (secondDiagPos (n - 1) j) ∈ M.vertices :=
    (mem_deleteLeafPairCNM_iff hn hk hUD hlead _).mp hmem
  rw [leafPairEmb_secondDiagPos hn hk j hj] at hmemM
  have hfalse := ((M.secondDiagLeadZeros_eq_iff_lt hk).mp hlead).1
    ⟨j.val, by omega⟩ (by dsimp only; omega)
  exact (CNM.secondDiagEntry_eq_false M _).mp hfalse hmemM

/-- Forward map of the row/column deletion-insertion bijection: given an upper-diagonal `n × n` CNM
with `k < n - 1` leading zeros in its second diagonal, delete row `n - 1 - k` and column `k + 1`
to obtain an upper-diagonal `(n - 1) × (n - 1)` CNM with at least `k - 1` leading zeros. -/
def deleteLeafPair {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    (M : {M : CNM n // M.IsUpperDiagonal ∧ M.secondDiagLeadZeros = k}) :
    {M' : CNM (n - 1) // M'.IsUpperDiagonal ∧ k - 1 ≤ M'.secondDiagLeadZeros} :=
  ⟨deleteLeafPairCNM hn hk M.1 M.2.1 M.2.2,
    deleteLeafPairCNM_isUpperDiagonal hn hk M.2.1 M.2.2,
    deleteLeafPairCNM_leadZeros hn hk M.2.1 M.2.2⟩

/-! ### Row/column insertion map `insertLeafPair` -/

private def insertLeafPairVerts {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1) (M' : CNM (n - 1)) :
    Finset (Fin n × Fin n) :=
  insert (⟨n - 2 - k, by omega⟩, ⟨k + 1, by omega⟩)
    (insert (⟨n - 1 - k, by omega⟩, ⟨k, by omega⟩) (M'.vertices.map (leafPairEmb hn hk)))

private theorem mem_insertLeafPairVerts {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    (M' : CNM (n - 1)) (q : Fin n × Fin n) :
    q ∈ insertLeafPairVerts hn hk M' ↔
      q = (⟨n - 2 - k, by omega⟩, ⟨k + 1, by omega⟩) ∨
      q = (⟨n - 1 - k, by omega⟩, ⟨k, by omega⟩) ∨
      ∃ p ∈ M'.vertices, leafPairEmb hn hk p = q := by
  simp only [insertLeafPairVerts, Finset.mem_insert, Finset.mem_map]

private theorem emb_mem_insertLeafPairVerts {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    (M' : CNM (n - 1)) (p : Fin (n - 1) × Fin (n - 1)) :
    leafPairEmb hn hk p ∈ insertLeafPairVerts hn hk M' ↔ p ∈ M'.vertices := by
  rw [mem_insertLeafPairVerts]
  refine ⟨?_, fun hp ↦ Or.inr (Or.inr ⟨p, hp, rfl⟩)⟩
  rintro (h | h | ⟨p', hp', heq⟩)
  · exact False.elim (skipIdx_ne ⟨k + 1, by omega⟩ p.2 (congrArg Prod.snd h))
  · exact False.elim (skipIdx_ne ⟨n - 1 - k, by omega⟩ p.1 (congrArg Prod.fst h))
  · exact ((leafPairEmb hn hk).injective heq) ▸ hp'

private theorem insertVerts_rowDel_only {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    {M' : CNM (n - 1)} {q : Fin n × Fin n}
    (hq : q ∈ insertLeafPairVerts hn hk M') (hq1 : q.1 = ⟨n - 1 - k, by omega⟩) :
    q = (⟨n - 1 - k, by omega⟩, ⟨k, by omega⟩) := by
  rcases (mem_insertLeafPairVerts hn hk M' q).mp hq with rfl | rfl | ⟨p, _, rfl⟩
  · have hv1 := congrArg Fin.val hq1
    dsimp only at hv1
    omega
  · rfl
  · exact False.elim (skipIdx_ne ⟨n - 1 - k, by omega⟩ p.1 hq1)

private theorem insertVerts_colDel_only {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    {M' : CNM (n - 1)} {q : Fin n × Fin n}
    (hq : q ∈ insertLeafPairVerts hn hk M') (hq2 : q.2 = ⟨k + 1, by omega⟩) :
    q = (⟨n - 2 - k, by omega⟩, ⟨k + 1, by omega⟩) := by
  rcases (mem_insertLeafPairVerts hn hk M' q).mp hq with rfl | rfl | ⟨p, _, rfl⟩
  · rfl
  · have hv2 := congrArg Fin.val hq2
    dsimp only at hv2
    omega
  · exact False.elim (skipIdx_ne ⟨k + 1, by omega⟩ p.2 hq2)

private theorem insertVerts_row_r_le {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    {M' : CNM (n - 1)} (hUD' : M'.IsUpperDiagonal) {q : Fin n × Fin n}
    (hq : q ∈ insertLeafPairVerts hn hk M') (hq1 : q.1 = ⟨n - 2 - k, by omega⟩) :
    q.2 ≤ ⟨k + 1, by omega⟩ := by
  let v' : Fin (n - 1) × Fin (n - 1) := (⟨n - 2 - k, by omega⟩, ⟨k, by omega⟩)
  have hv'_leaf : M'.isLeaf v' :=
    (M'.isUpperDiagonal_iff_leaves.mp hUD' _ _).mpr (by dsimp [v']; omega)
  rcases (mem_insertLeafPairVerts hn hk M' q).mp hq with rfl | rfl | ⟨p, hp, rfl⟩
  · exact le_rfl
  · have hv1 := congrArg Fin.val hq1
    dsimp only at hv1
    omega
  · have hp1 := eq_pivot_fst_of_skipIdx hn hk (congrArg Fin.val hq1)
    have hp2 : p.2.val ≤ k := ((CNM.isLeaf_def M' v').mp hv'_leaf).2.1 p hp hp1
    rw [Fin.le_def, leafPairEmb_snd, skipIdx_val_of_lt _ p.2 (by dsimp only; omega)]
    dsimp only
    omega

private theorem insertVerts_col_c_le {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    {M' : CNM (n - 1)} (hUD' : M'.IsUpperDiagonal) {q : Fin n × Fin n}
    (hq : q ∈ insertLeafPairVerts hn hk M') (hq2 : q.2 = ⟨k, by omega⟩) :
    q.1 ≤ ⟨n - 1 - k, by omega⟩ := by
  let v' : Fin (n - 1) × Fin (n - 1) := (⟨n - 2 - k, by omega⟩, ⟨k, by omega⟩)
  have hv'_leaf : M'.isLeaf v' :=
    (M'.isUpperDiagonal_iff_leaves.mp hUD' _ _).mpr (by dsimp [v']; omega)
  rcases (mem_insertLeafPairVerts hn hk M' q).mp hq with rfl | rfl | ⟨p, hp, rfl⟩
  · rw [Fin.le_def]
    dsimp only
    omega
  · exact le_rfl
  · have hp2 := eq_pivot_snd_of_skipIdx hn hk (congrArg Fin.val hq2)
    have hp1 : p.1.val ≤ n - 2 - k := ((CNM.isLeaf_def M' v').mp hv'_leaf).2.2 p hp hp2
    rw [Fin.le_def, leafPairEmb_fst, skipIdx_val_of_lt _ p.1 (by dsimp only; omega)]
    dsimp only
    omega

private def insertLeafPairCNM {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    (M' : CNM (n - 1)) (hUD' : M'.IsUpperDiagonal) : CNM n :=
  let emb := leafPairEmb hn hk
  let rowDel : Fin n := ⟨n - 1 - k, by omega⟩
  let colDel : Fin n := ⟨k + 1, by omega⟩
  let pR : Fin n × Fin n := (⟨n - 2 - k, by omega⟩, colDel)
  let pD : Fin n × Fin n := (rowDel, ⟨k, by omega⟩)
  let v' : Fin (n - 1) × Fin (n - 1) := (⟨n - 2 - k, by omega⟩, ⟨k, by omega⟩)
  let verts := insertLeafPairVerts hn hk M'
  have hv'_leaf : M'.isLeaf v' :=
    (M'.isUpperDiagonal_iff_leaves.mp hUD' _ _).mpr (by dsimp [v']; omega)
  have hv_mem : emb v' ∈ verts := (emb_mem_insertLeafPairVerts hn hk M' v').mpr hv'_leaf.1
  have hpR_mem : pR ∈ verts := (mem_insertLeafPairVerts hn hk M' pR).mpr (Or.inl rfl)
  have hpD_mem : pD ∈ verts := (mem_insertLeafPairVerts hn hk M' pD).mpr (Or.inr (Or.inl rfl))
  { pos := by omega
    vertices := verts
    root_mem := (leafPairEmb_zero hn hk) ▸ (emb_mem_insertLeafPairVerts hn hk M' _).mpr M'.root_mem
    nonAmbiguous := fun q hq hne ↦ by
      rcases (mem_insertLeafPairVerts hn hk M' q).mp hq with rfl | rfl | ⟨p, hp, rfl⟩
      · refine Or.inl ⟨⟨emb v', hv_mem, Fin.ext (by rw [leafPairEmb_pivot hn hk]; rfl),
            by rw [Fin.lt_def, leafPairEmb_pivot hn hk, secondDiagPos_snd_val]; dsimp only; omega⟩,
          fun ⟨t, ht, ht2, ht1⟩ ↦ lt_irrefl _ (insertVerts_colDel_only hn hk ht ht2 ▸ ht1)⟩
      · refine Or.inr ⟨⟨emb v', hv_mem, Fin.ext (by rw [leafPairEmb_pivot hn hk]; rfl),
            by rw [Fin.lt_def, leafPairEmb_pivot hn hk, secondDiagPos_fst_val]; dsimp only; omega⟩,
          fun ⟨t, ht, ht1, ht2⟩ ↦ lt_irrefl _ (insertVerts_rowDel_only hn hk ht ht1 ▸ ht2)⟩
      · have hpne : p ≠ M'.root := fun h ↦ hne (by rw [h]; exact leafPairEmb_zero hn hk)
        have hL : (∃ t ∈ verts, t.1 = (emb p).1 ∧ t.2 < (emb p).2) ↔
            (∃ t' ∈ M'.vertices, t'.1 = p.1 ∧ t'.2 < p.2) := by
          refine ⟨fun ⟨t, ht, h1, h2⟩ ↦ ?_, fun ⟨t', ht'm, h1, h2⟩ ↦
            ⟨emb t', (emb_mem_insertLeafPairVerts hn hk M' t').mpr ht'm,
              congrArg (skipIdx rowDel) h1, (skipIdx_lt_iff colDel).mpr h2⟩⟩
          rcases (mem_insertLeafPairVerts hn hk M' t).mp ht with rfl | rfl | ⟨t', ht'm, rfl⟩
          · exact False.elim (not_lt_of_ge (insertVerts_row_r_le hn hk hUD'
              ((emb_mem_insertLeafPairVerts hn hk M' p).mpr hp) h1.symm) h2)
          · exact False.elim (skipIdx_ne rowDel p.1 h1.symm)
          · exact ⟨t', ht'm, skipIdx_injective rowDel h1, (skipIdx_lt_iff colDel).mp h2⟩
        have hU : (∃ t ∈ verts, t.2 = (emb p).2 ∧ t.1 < (emb p).1) ↔
            (∃ t' ∈ M'.vertices, t'.2 = p.2 ∧ t'.1 < p.1) := by
          refine ⟨fun ⟨t, ht, h2, h1⟩ ↦ ?_, fun ⟨t', ht'm, h2, h1⟩ ↦
            ⟨emb t', (emb_mem_insertLeafPairVerts hn hk M' t').mpr ht'm,
              congrArg (skipIdx colDel) h2, (skipIdx_lt_iff rowDel).mpr h1⟩⟩
          rcases (mem_insertLeafPairVerts hn hk M' t).mp ht with rfl | rfl | ⟨t', ht'm, rfl⟩
          · exact False.elim (skipIdx_ne colDel p.2 h2.symm)
          · exact False.elim (not_lt_of_ge (insertVerts_col_c_le hn hk hUD'
              ((emb_mem_insertLeafPairVerts hn hk M' p).mpr hp) h2.symm) h1)
          · exact ⟨t', ht'm, skipIdx_injective colDel h2, (skipIdx_lt_iff rowDel).mp h1⟩
        rcases M'.nonAmbiguous p hp hpne with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨hL.mpr ha, fun h ↦ hb (hU.mp h)⟩
        · exact Or.inr ⟨hU.mpr ha, fun h ↦ hb (hL.mp h)⟩
    complete := fun q hq ↦ by
      rcases (mem_insertLeafPairVerts hn hk M' q).mp hq with rfl | rfl | ⟨p, hp, rfl⟩
      · exact ⟨fun ⟨t, ht, h1, h2⟩ ↦
            False.elim (not_lt_of_ge (insertVerts_row_r_le hn hk hUD' ht h1) h2),
          fun ⟨t, ht, h2, h1⟩ ↦ False.elim (lt_irrefl _ (insertVerts_colDel_only hn hk ht h2 ▸ h1))⟩
      · exact ⟨fun ⟨t, ht, h1, h2⟩ ↦
            False.elim (lt_irrefl _ (insertVerts_rowDel_only hn hk ht h1 ▸ h2)),
          fun ⟨t, ht, h2, h1⟩ ↦
            False.elim (not_lt_of_ge (insertVerts_col_c_le hn hk hUD' ht h2) h1)⟩
      · by_cases hpv : p = v'
        · subst hpv
          refine ⟨fun _ ↦ ⟨pD, hpD_mem, Fin.ext (by rw [leafPairEmb_pivot hn hk]; rfl),
              by rw [Fin.lt_def, leafPairEmb_pivot hn hk, secondDiagPos_fst_val]
                 dsimp [pD, rowDel]; omega⟩,
            fun _ ↦ ⟨pR, hpR_mem, Fin.ext (by rw [leafPairEmb_pivot hn hk]; rfl),
              by rw [Fin.lt_def, leafPairEmb_pivot hn hk, secondDiagPos_snd_val]
                 dsimp [pR, colDel]; omega⟩⟩
        · have hR : (∃ t ∈ verts, t.1 = (emb p).1 ∧ (emb p).2 < t.2) ↔
              (∃ t' ∈ M'.vertices, t'.1 = p.1 ∧ p.2 < t'.2) := by
            refine ⟨fun ⟨t, ht, h1, h2⟩ ↦ ?_, fun ⟨t', ht'm, h1, h2⟩ ↦
              ⟨emb t', (emb_mem_insertLeafPairVerts hn hk M' t').mpr ht'm,
                congrArg (skipIdx rowDel) h1, (skipIdx_lt_iff colDel).mpr h2⟩⟩
            rcases (mem_insertLeafPairVerts hn hk M' t).mp ht with rfl | rfl | ⟨t', ht'm, rfl⟩
            · have hp1 := eq_pivot_fst_of_skipIdx hn hk (congrArg Fin.val h1).symm
              have hp2_le : p.2 ≤ v'.2 := ((CNM.isLeaf_def M' v').mp hv'_leaf).2.1 p hp hp1
              exact ⟨v', hv'_leaf.1, hp1.symm,
                lt_of_le_of_ne hp2_le (fun h2' ↦ hpv (Prod.ext hp1 h2'))⟩
            · exact False.elim (skipIdx_ne rowDel p.1 h1.symm)
            · exact ⟨t', ht'm, skipIdx_injective rowDel h1, (skipIdx_lt_iff colDel).mp h2⟩
          have hD : (∃ t ∈ verts, t.2 = (emb p).2 ∧ (emb p).1 < t.1) ↔
              (∃ t' ∈ M'.vertices, t'.2 = p.2 ∧ p.1 < t'.1) := by
            refine ⟨fun ⟨t, ht, h2, h1⟩ ↦ ?_, fun ⟨t', ht'm, h2, h1⟩ ↦
              ⟨emb t', (emb_mem_insertLeafPairVerts hn hk M' t').mpr ht'm,
                congrArg (skipIdx colDel) h2, (skipIdx_lt_iff rowDel).mpr h1⟩⟩
            rcases (mem_insertLeafPairVerts hn hk M' t).mp ht with rfl | rfl | ⟨t', ht'm, rfl⟩
            · exact False.elim (skipIdx_ne colDel p.2 h2.symm)
            · have hp2 := eq_pivot_snd_of_skipIdx hn hk (congrArg Fin.val h2).symm
              have hp1_le : p.1 ≤ v'.1 := ((CNM.isLeaf_def M' v').mp hv'_leaf).2.2 p hp hp2
              exact ⟨v', hv'_leaf.1, hp2.symm,
                lt_of_le_of_ne hp1_le (fun h1' ↦ hpv (Prod.ext h1' hp2))⟩
            · exact ⟨t', ht'm, skipIdx_injective colDel h2, (skipIdx_lt_iff rowDel).mp h1⟩
          exact hR.trans ((M'.complete p hp).trans hD.symm)
    row_nonempty := fun i ↦ by
      by_cases hi : i = rowDel
      · exact ⟨⟨k, by omega⟩, by subst hi; exact hpD_mem⟩
      · obtain ⟨i', hi'⟩ := exists_skipIdx_eq rowDel i hi
        obtain ⟨j', hj'⟩ := M'.row_nonempty i'
        exact ⟨skipIdx colDel j', hi' ▸ (emb_mem_insertLeafPairVerts hn hk M' (i', j')).mpr hj'⟩
    col_nonempty := fun j ↦ by
      by_cases hj : j = colDel
      · exact ⟨⟨n - 2 - k, by omega⟩, by subst hj; exact hpR_mem⟩
      · obtain ⟨j', hj'⟩ := exists_skipIdx_eq colDel j hj
        obtain ⟨i', hi'⟩ := M'.col_nonempty j'
        exact ⟨skipIdx rowDel i', hj' ▸ (emb_mem_insertLeafPairVerts hn hk M' (i', j')).mpr hi'⟩ }

private theorem insertLeafPairCNM_isUpperDiagonal {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    {M' : CNM (n - 1)} (hUD' : M'.IsUpperDiagonal) :
    (insertLeafPairCNM hn hk M' hUD').IsUpperDiagonal := by
  let M := insertLeafPairCNM hn hk M' hUD'
  let rowDel : Fin n := ⟨n - 1 - k, by omega⟩
  let colDel : Fin n := ⟨k + 1, by omega⟩
  let pR : Fin n × Fin n := (⟨n - 2 - k, by omega⟩, colDel)
  let pD : Fin n × Fin n := (rowDel, ⟨k, by omega⟩)
  rw [CNM.isUpperDiagonal_def]
  intro i
  rw [← CNM.isLeaf_iff_perm_eq]
  have hi := i.isLt
  have hrev : i.rev.val = n - (i.val + 1) := Fin.val_rev i
  by_cases hrow : i = rowDel
  · have heq : (i, i.rev) = pD :=
      Prod.ext hrow (Fin.ext (by rw [hrev, hrow]; dsimp [pD, rowDel]; omega))
    rw [heq, CNM.isLeaf_iff_rightmost
      ((mem_insertLeafPairVerts hn hk M' pD).mpr (Or.inr (Or.inl rfl)))]
    exact fun q hq hq1 ↦ (insertVerts_rowDel_only hn hk hq hq1) ▸ le_rfl
  · by_cases hr : i.val = n - 2 - k
    · have heq : (i, i.rev) = pR := Prod.ext (Fin.ext hr) (Fin.ext (by dsimp [pR, colDel]; omega))
      rw [heq, CNM.isLeaf_iff_rightmost ((mem_insertLeafPairVerts hn hk M' pR).mpr (Or.inl rfl))]
      exact fun q hq hq1 ↦ insertVerts_row_r_le hn hk hUD' hq hq1
    · have hne_col : i.rev ≠ colDel := fun h ↦ hr (by
        have := congrArg Fin.val h
        dsimp [colDel] at this
        omega)
      obtain ⟨p', hemb_eq⟩ := exists_leafPairEmb_eq hn hk (i, i.rev) hrow hne_col
      have hp'_sum : p'.1.val + p'.2.val + 1 = n - 1 := by
        have h1 : (skipIdx rowDel p'.1).val = i.val :=
          congrArg (fun q : Fin n × Fin n ↦ q.1.val) hemb_eq
        have h2 : (skipIdx colDel p'.2).val = i.rev.val :=
          congrArg (fun q : Fin n × Fin n ↦ q.2.val) hemb_eq
        rw [skipIdx_val] at h1 h2
        dsimp [rowDel, colDel] at h1 h2
        split_ifs at h1 <;> split_ifs at h2 <;> omega
      have hp'_leaf : M'.isLeaf p' := (M'.isUpperDiagonal_iff_leaves.mp hUD' _ _).mpr hp'_sum
      rw [CNM.isLeaf_iff_rightmost
        (hemb_eq ▸ (emb_mem_insertLeafPairVerts hn hk M' p').mpr hp'_leaf.1)]
      intro q hq hq1
      rcases (mem_insertLeafPairVerts hn hk M' q).mp hq with rfl | rfl | ⟨p, hp, rfl⟩
      · exact False.elim (hr (congrArg Fin.val hq1).symm)
      · exact False.elim (hrow hq1.symm)
      · have hp1 : p.1 = p'.1 :=
          skipIdx_injective rowDel (hq1.trans (congrArg Prod.fst hemb_eq).symm)
        have hp2 : p.2 ≤ p'.2 := ((CNM.isLeaf_def M' p').mp hp'_leaf).2.1 p hp hp1
        rw [← congrArg Prod.snd hemb_eq]
        exact (skipIdx_strictMono colDel).monotone hp2

private theorem insertLeafPairCNM_leadZeros {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    {M' : CNM (n - 1)} (hUD' : M'.IsUpperDiagonal) (hlead' : k - 1 ≤ M'.secondDiagLeadZeros) :
    (insertLeafPairCNM hn hk M' hUD').secondDiagLeadZeros = k := by
  let M := insertLeafPairCNM hn hk M' hUD'
  rw [M.secondDiagLeadZeros_eq_iff_lt hk]
  refine ⟨fun j hj ↦ (CNM.secondDiagEntry_eq_false M j).mpr fun hmem ↦ ?_, ?_⟩
  · by_cases hlast : j.val + 1 = k
    · rcases (mem_insertLeafPairVerts hn hk M' _).mp hmem with h | h | ⟨p, _, hp⟩
      · have hv1 := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h
        rw [secondDiagPos_fst_val] at hv1
        dsimp only at hv1
        omega
      · have hv2 := congrArg (fun p : Fin n × Fin n ↦ p.2.val) h
        rw [secondDiagPos_snd_val] at hv2
        dsimp only at hv2
        omega
      · have hv1 := congrArg (fun q : Fin n × Fin n ↦ q.1.val) hp
        rw [secondDiagPos_fst_val, leafPairEmb_fst] at hv1
        exact skipIdx_ne ⟨n - 1 - k, by omega⟩ p.1 (Fin.ext (by dsimp only; omega))
    · let j' : Fin (n - 1 - 1) := ⟨j.val, by omega⟩
      have hpos : leafPairEmb hn hk (secondDiagPos (n - 1) j') = secondDiagPos n j :=
        (leafPairEmb_secondDiagPos hn hk j' (by dsimp [j']; omega)).trans
          (congrArg (secondDiagPos n) (Fin.ext rfl))
      have hmem' : secondDiagPos (n - 1) j' ∈ M'.vertices :=
        (emb_mem_insertLeafPairVerts hn hk M' _).mp (hpos.symm ▸ hmem)
      have hfalse := (M'.ge_secondDiagLeadZeros_iff (by omega)).mp hlead' j' (by dsimp [j']; omega)
      exact (CNM.secondDiagEntry_eq_false M' _).mp hfalse hmem'
  · rw [CNM.secondDiagEntry_eq_true, ← leafPairEmb_pivot hn hk]
    exact (emb_mem_insertLeafPairVerts hn hk M' _).mpr
      ((M'.isUpperDiagonal_iff_leaves.mp hUD' _ _).mpr (by dsimp only; omega)).1

/-- Backward map of the row/column deletion-insertion bijection: given an upper-diagonal
`(n - 1) × (n - 1)` CNM with at least `k - 1` leading zeros in its second diagonal (`k < n - 1`),
embed it avoiding row `n - 1 - k` and column `k + 1` and insert the anti-diagonal leaf pair
`(n - 2 - k, k + 1)` and `(n - 1 - k, k)`. -/
def insertLeafPair {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    (M' : {M' : CNM (n - 1) // M'.IsUpperDiagonal ∧ k - 1 ≤ M'.secondDiagLeadZeros}) :
    {M : CNM n // M.IsUpperDiagonal ∧ M.secondDiagLeadZeros = k} :=
  ⟨insertLeafPairCNM hn hk M'.1 M'.2.1,
    insertLeafPairCNM_isUpperDiagonal hn hk M'.2.1,
    insertLeafPairCNM_leadZeros hn hk M'.2.1 M'.2.2⟩

/-! ### Leaf-pair equivalence and Case 1 of the recurrence -/

/-- Bijection between upper-diagonal `n × n` CNMs with `k < n - 1` leading zeros in the second
diagonal and upper-diagonal `(n - 1) × (n - 1)` CNMs with at least `k - 1` leading zeros. -/
def leafPairEquiv {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1) :
    {M : CNM n // M.IsUpperDiagonal ∧ M.secondDiagLeadZeros = k} ≃
      {M' : CNM (n - 1) // M'.IsUpperDiagonal ∧ k - 1 ≤ M'.secondDiagLeadZeros} where
  toFun := deleteLeafPair hn hk
  invFun := insertLeafPair hn hk
  left_inv := fun ⟨M, hUD, hlead⟩ ↦ Subtype.ext <| CNM.ext <| Finset.ext fun q ↦ by
    change q ∈ insertLeafPairVerts hn hk (deleteLeafPairCNM hn hk M hUD hlead) ↔ q ∈ M.vertices
    rw [mem_insertLeafPairVerts]
    constructor
    · rintro (rfl | rfl | ⟨p, hp, rfl⟩)
      · exact ((M.isUpperDiagonal_iff_leaves.mp hUD _ _).mpr (by dsimp only; omega)).1
      · exact ((M.isUpperDiagonal_iff_leaves.mp hUD _ _).mpr (by dsimp only; omega)).1
      · exact (mem_deleteLeafPairCNM_iff hn hk hUD hlead p).mp hp
    · intro hq
      by_cases hq1 : q.1 = ⟨n - 1 - k, by omega⟩
      · exact Or.inr (Or.inl (eq_downLeaf_of_row_eq hn hk hUD hlead hq hq1))
      · by_cases hq2 : q.2 = ⟨k + 1, by omega⟩
        · exact Or.inl (eq_rightLeaf_of_col_eq hn hk hUD hlead hq hq2)
        · obtain ⟨p, hp⟩ := exists_leafPairEmb_eq hn hk q hq1 hq2
          exact Or.inr (Or.inr ⟨p, (mem_deleteLeafPairCNM_iff hn hk hUD hlead p).mpr (hp ▸ hq), hp⟩)
  right_inv := fun ⟨M', hUD', hlead'⟩ ↦ Subtype.ext <| CNM.ext <| Finset.ext fun p ↦ by
    change p ∈ (deleteLeafPairCNM hn hk (insertLeafPairCNM hn hk M' hUD')
      (insertLeafPairCNM_isUpperDiagonal hn hk hUD')
      (insertLeafPairCNM_leadZeros hn hk hUD' hlead')).vertices ↔ p ∈ M'.vertices
    rw [mem_deleteLeafPairCNM_iff]
    exact emb_mem_insertLeafPairVerts hn hk M' p

theorem leafPairEquiv_apply {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    (M : {M : CNM n // M.IsUpperDiagonal ∧ M.secondDiagLeadZeros = k}) :
    leafPairEquiv hn hk M = deleteLeafPair hn hk M := by
  rw [leafPairEquiv]
  rfl

theorem leafPairEquiv_symm_apply {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    (M' : {M' : CNM (n - 1) // M'.IsUpperDiagonal ∧ k - 1 ≤ M'.secondDiagLeadZeros}) :
    (leafPairEquiv hn hk).symm M' = insertLeafPair hn hk M' := by
  rw [leafPairEquiv]
  rfl

/-- Non-diagonal second-diagonal leading-zero recurrence: for `2 ≤ n` and `k < n - 1`,
`f(n, k) = ∑ j ∈ Finset.Ico (k - 1) (n - 1), f(n - 1, j)`. -/
theorem secondDiagLeadZeroCount_rec_lt {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1) :
    secondDiagLeadZeroCount n k =
      ∑ j ∈ Finset.Ico (k - 1) (n - 1), secondDiagLeadZeroCount (n - 1) j := by
  rw [secondDiagLeadZeroCount_def, ← Fintype.card_subtype,
    Fintype.card_congr (leafPairEquiv hn hk), Fintype.card_subtype]
  have hmaps : ∀ M' ∈ (Finset.univ.filter fun M' : CNM (n - 1) ↦
      M'.IsUpperDiagonal ∧ k - 1 ≤ M'.secondDiagLeadZeros),
      M'.secondDiagLeadZeros ∈ Finset.Ico (k - 1) (n - 1) := fun M' hM' ↦ by
    rw [Finset.mem_Ico]
    have := M'.secondDiagLeadZeros_le
    exact ⟨(Finset.mem_filter.mp hM').2.2, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [secondDiagLeadZeroCount_def, Finset.filter_filter]
  congr 1
  ext M'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨hUD', _⟩, heq⟩ ↦ ⟨hUD', heq⟩,
    fun ⟨hUD', heq⟩ ↦ ⟨⟨hUD', heq ▸ (Finset.mem_Ico.mp hj).1⟩, heq⟩⟩

end NonAmbiguousTree

end

end Papers.arxiv_2210_11117
