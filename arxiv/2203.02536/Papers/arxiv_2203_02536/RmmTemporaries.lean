module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley Smith, Aidan Goldfarb, Chen Ding,
   "Beyond Time Complexity: Data Movement Complexity Analysis for Matrix Multiplication",
   arXiv:2203.02536, https://arxiv.org/abs/2203.02536. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02536.RmmFootprints
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RMM Temporary Reuse-Distance Matrices (Lemmas 2 and 3)

This module proves Lemmas 2 and 3 (`lemma:temp1` and `lemma:temp2`, `main.tex:349-400`) directly
on the exact RMM trace `rmmCall` for all recursion depths `k : ℕ`, establishing exact temporary
reuse distances `dt1` and `dt2Exact` and the Lemma 2 literal-parenthesization witness at `N = 4`.

## Main results

* `rmm_temp_first_eq_dt1`: Lemma 2 (`lemma:temp1`, `main.tex:349-374`, repaired).
* `rmm_temp_second_eq_dt2`: Lemma 3 (`lemma:temp2`, `main.tex:375-400`).
* `rmm_add_crossReuseMultiset`: combined cross-reuse multiset of `rmmAddLoop` after `C0 ++ C1`.
* `lemma2_literal_d1_discrepancy_at_4`: compiling witness that `dt1D1Literal 4 = 276 ≠ 270`.
-/

public section

namespace Papers.arxiv_2203_02536

/-! ### Part 3: Lemmas 2 and 3 (`DT1` and `DT2`) -/

section RmmDt1Dt2

/-- Row-major output entries `{ T p r c | (r, c) ≤ (i, j) }` in an `N × N` matrix. -/
private def rowMajorLeSet (p : List (Fin 8)) (N i j : ℕ) : Finset RmmAddr :=
  ((Finset.range N ×ˢ Finset.range N).filter fun q ↦ q.1 < i ∨ (q.1 = i ∧ q.2 ≤ j)).image
    fun q ↦ RmmAddr.T p q.1 q.2

/-- Row-major output entries `{ T p r c | (r, c) < (i, j) }` in an `N × N` matrix. -/
private def rowMajorLtSet (p : List (Fin 8)) (N i j : ℕ) : Finset RmmAddr :=
  ((Finset.range N ×ˢ Finset.range N).filter fun q ↦ q.1 < i ∨ (q.1 = i ∧ q.2 < j)).image
    fun q ↦ RmmAddr.T p q.1 q.2

/-- Row-major output entries `{ T p (cr+r) (cc+c) | (r, c) > (i, j) }` in an `h × h` block. -/
private def rowMajorGtSetOff (p : List (Fin 8)) (cr cc h i j : ℕ) : Finset RmmAddr :=
  ((Finset.range h ×ˢ Finset.range h).filter
      fun q ↦ (q.1 = i ∧ j < q.2) ∨ i < q.1).image
    fun q ↦ RmmAddr.T p (cr + q.1) (cc + q.2)

private theorem mem_rowMajorLeSet {p : List (Fin 8)} {N i j : ℕ} {x : RmmAddr} :
    x ∈ rowMajorLeSet p N i j ↔
      ∃ r < N, ∃ c < N, (r < i ∨ (r = i ∧ c ≤ j)) ∧ x = RmmAddr.T p r c := by
  simp only [rowMajorLeSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨r, c, ⟨⟨hr, hc⟩, hord⟩, rfl⟩; exact ⟨r, hr, c, hc, hord, rfl⟩
  · rintro ⟨r, hr, c, hc, hord, rfl⟩; exact ⟨r, c, ⟨⟨hr, hc⟩, hord⟩, rfl⟩

private theorem mem_rowMajorLtSet {p : List (Fin 8)} {N i j : ℕ} {x : RmmAddr} :
    x ∈ rowMajorLtSet p N i j ↔
      ∃ r < N, ∃ c < N, (r < i ∨ (r = i ∧ c < j)) ∧ x = RmmAddr.T p r c := by
  simp only [rowMajorLtSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨r, c, ⟨⟨hr, hc⟩, hord⟩, rfl⟩; exact ⟨r, hr, c, hc, hord, rfl⟩
  · rintro ⟨r, hr, c, hc, hord, rfl⟩; exact ⟨r, c, ⟨⟨hr, hc⟩, hord⟩, rfl⟩

private theorem mem_rowMajorGtSetOff {p : List (Fin 8)} {cr cc h i j : ℕ} {x : RmmAddr} :
    x ∈ rowMajorGtSetOff p cr cc h i j ↔
      ∃ r < h, ∃ c < h, ((r = i ∧ j < c) ∨ i < r) ∧ x = RmmAddr.T p (cr + r) (cc + c) := by
  simp only [rowMajorGtSetOff, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨r, c, ⟨⟨hr, hc⟩, hord⟩, rfl⟩; exact ⟨r, hr, c, hc, hord, rfl⟩
  · rintro ⟨r, hr, c, hc, hord, rfl⟩; exact ⟨r, c, ⟨⟨hr, hc⟩, hord⟩, rfl⟩

private theorem rowMajorLtSet_card {p : List (Fin 8)} {N i j : ℕ} (hi : i < N) (hj : j < N) :
    (rowMajorLtSet p N i j).card = i * N + j := by
  unfold rowMajorLtSet
  rw [Finset.card_image_of_injective]
  · have hsplit :
        ((Finset.range N ×ˢ Finset.range N).filter fun q ↦ q.1 < i ∨ (q.1 = i ∧ q.2 < j)) =
        (Finset.range i ×ˢ Finset.range N) ∪ ({i} ×ˢ Finset.range j) := by
      ext ⟨r, c⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        Finset.mem_singleton]
      omega
    rw [hsplit, Finset.card_union_of_disjoint]
    · simp
    · rw [Finset.disjoint_left]
      rintro ⟨r, c⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at h1 h2
      omega
  · intro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
    simp only [RmmAddr.T.injEq] at h
    exact Prod.ext h.2.1 h.2.2

private theorem rowMajorLeSet_card {p : List (Fin 8)} {N i j : ℕ} (hi : i < N) (hj : j < N) :
    (rowMajorLeSet p N i j).card = i * N + j + 1 := by
  have hins : rowMajorLeSet p N i j = insert (RmmAddr.T p i j) (rowMajorLtSet p N i j) := by
    ext x
    simp only [Finset.mem_insert, mem_rowMajorLeSet, mem_rowMajorLtSet]
    constructor
    · rintro ⟨r, hr, c, hc, hord, rfl⟩
      by_cases hEq : r = i ∧ c = j
      · left; rw [hEq.1, hEq.2]
      · right; exact ⟨r, hr, c, hc, by omega, rfl⟩
    · rintro (rfl | ⟨r, hr, c, hc, hord, rfl⟩)
      · exact ⟨i, hi, j, hj, Or.inr ⟨rfl, le_refl _⟩, rfl⟩
      · exact ⟨r, hr, c, hc, by omega, rfl⟩
  rw [hins, Finset.card_insert_of_notMem, rowMajorLtSet_card hi hj]
  rw [mem_rowMajorLtSet]
  rintro ⟨r, _, c, _, hord, hEq⟩
  simp only [RmmAddr.T.injEq] at hEq
  omega

private theorem rowMajorGtSetOff_card {p : List (Fin 8)} {cr cc h i j : ℕ}
    (hi : i < h) (hj : j < h) :
    (rowMajorGtSetOff p cr cc h i j).card = h ^ 2 - 1 - (i * h + j) := by
  unfold rowMajorGtSetOff
  rw [Finset.card_image_of_injective]
  · have hsplit :
        (Finset.range h ×ˢ Finset.range h) =
        ((Finset.range h ×ˢ Finset.range h).filter fun q ↦ q.1 < i ∨ (q.1 = i ∧ q.2 ≤ j)) ∪
        ((Finset.range h ×ˢ Finset.range h).filter fun q ↦ (q.1 = i ∧ j < q.2) ∨ i < q.1) := by
      ext ⟨r, c⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    have hdisj : Disjoint
        ((Finset.range h ×ˢ Finset.range h).filter fun q ↦ q.1 < i ∨ (q.1 = i ∧ q.2 ≤ j))
        ((Finset.range h ×ˢ Finset.range h).filter fun q ↦ (q.1 = i ∧ j < q.2) ∨ i < q.1) := by
      rw [Finset.disjoint_left]
      rintro ⟨r, c⟩ h1 h2
      simp only [Finset.mem_filter] at h1 h2
      omega
    have hcard_le :
        ((Finset.range h ×ˢ Finset.range h).filter fun q ↦ q.1 < i ∨ (q.1 = i ∧ q.2 ≤ j)).card =
          i * h + j + 1 := by
      have := rowMajorLeSet_card (p := p) hi hj
      unfold rowMajorLeSet at this
      rw [Finset.card_image_of_injective] at this
      · exact this
      · intro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ hEq
        simp only [RmmAddr.T.injEq] at hEq
        exact Prod.ext hEq.2.1 hEq.2.2
    have htot := congrArg Finset.card hsplit
    rw [Finset.card_union_of_disjoint hdisj, hcard_le, Finset.card_product, Finset.card_range]
      at htot
    have hsq : h * h = h ^ 2 := by ring
    omega
  · intro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ hEq
    simp only [RmmAddr.T.injEq, Nat.add_left_cancel_iff] at hEq
    exact Prod.ext hEq.2.1 hEq.2.2

private theorem addLoopSuf_toFinset {p : List (Fin 8)} {c₁ c₂ : Fin 8} {cr cc h i' j' : ℕ}
    (hi' : i' < h) (hj' : j' < h) :
    (addLoopSuf (p ++ [c₁]) (p ++ [c₂]) p cr cc h i' j').toFinset =
      rowMajorGtSetOff (p ++ [c₁]) 0 0 h i' j' ∪
      rowMajorGtSetOff (p ++ [c₂]) 0 0 h i' j' ∪
      rowMajorGtSetOff p cr cc h i' j' := by
  ext x
  simp only [List.mem_toFinset, mem_addLoopSuf hi' hj', Finset.mem_union, mem_rowMajorGtSetOff]
  constructor
  · rintro ⟨r, c, hord, rfl | rfl | rfl⟩
    · left; left; exact ⟨r, by omega, c, by omega, by omega, by simp⟩
    · left; right; exact ⟨r, by omega, c, by omega, by omega, by simp⟩
    · right; exact ⟨r, by omega, c, by omega, by omega, rfl⟩
  · rintro ((⟨r, hr, c, hc, hord, rfl⟩ | ⟨r, hr, c, hc, hord, rfl⟩) | ⟨r, hr, c, hc, hord, rfl⟩)
    · exact ⟨r, c, by omega, Or.inl (by simp)⟩
    · exact ⟨r, c, by omega, Or.inr (Or.inl (by simp))⟩
    · exact ⟨r, c, by omega, Or.inr (Or.inr rfl)⟩

private theorem quadrant_toFinset (m : ℕ) (p : List (Fin 8)) (c₁ c₂ : Fin 8)
    (ar1 ac1 br1 bc1 ar2 ac2 br2 bc2 cr cc : ℕ) :
    (rmmCall m (p ++ [c₁]) ar1 ac1 br1 bc1 ++ rmmCall m (p ++ [c₂]) ar2 ac2 br2 bc2 ++
      rmmAddLoop (p ++ [c₁]) (p ++ [c₂]) p cr cc (2 ^ m)).toFinset =
    (rmmBlockA ar1 ac1 (2 ^ m) ∪ rmmBlockA ar2 ac2 (2 ^ m)) ∪
    (rmmBlockB br1 bc1 (2 ^ m) ∪ rmmBlockB br2 bc2 (2 ^ m)) ∪
    (rmmTempSet m (p ++ [c₁]) ∪ rmmTempSet m (p ++ [c₂])) ∪
    rmmOutSetOff p cr cc (2 ^ m) := by
  simp only [List.toFinset_append, rmmCall_toFinset_eq, rmmAddLoop_toFinset]
  have h1 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet m (p ++ [c₁]))
  have h2 := Finset.union_eq_left.mpr (rmmOutSet_subset_rmmTempSet m (p ++ [c₂]))
  calc _ = (rmmBlockA ar1 ac1 (2 ^ m) ∪ rmmBlockA ar2 ac2 (2 ^ m)) ∪
        (rmmBlockB br1 bc1 (2 ^ m) ∪ rmmBlockB br2 bc2 (2 ^ m)) ∪
        ((rmmTempSet m (p ++ [c₁]) ∪ rmmOutSet (p ++ [c₁]) (2 ^ m)) ∪
          (rmmTempSet m (p ++ [c₂]) ∪ rmmOutSet (p ++ [c₂]) (2 ^ m))) ∪
        rmmOutSetOff p cr cc (2 ^ m) := by ac_rfl
    _ = _ := by rw [h1, h2]

private theorem card_addr_partition4 (p : List (Fin 8)) (SA SB STc STr : Finset RmmAddr)
    (hA : ∀ x ∈ SA, ∃ r c, x = RmmAddr.A r c)
    (hB : ∀ x ∈ SB, ∃ r c, x = RmmAddr.B r c)
    (hTc : ∀ x ∈ STc, ∃ c q r' c', x = RmmAddr.T (p ++ c :: q) r' c')
    (hTr : ∀ x ∈ STr, ∃ r' c', x = RmmAddr.T p r' c') :
    (SA ∪ SB ∪ STc ∪ STr).card = SA.card + SB.card + STc.card + STr.card := by
  have dAB : Disjoint SA SB := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
    rcases hA x hxA with ⟨_, _, rfl⟩; rcases hB _ hxB with ⟨_, _, hEq⟩
    exact RmmAddr.noConfusion hEq
  have dATc : Disjoint SA STc := Finset.disjoint_left.mpr fun x hxA hxT ↦ by
    rcases hA x hxA with ⟨_, _, rfl⟩; rcases hTc _ hxT with ⟨_, _, _, _, hEq⟩
    exact RmmAddr.noConfusion hEq
  have dBTc : Disjoint SB STc := Finset.disjoint_left.mpr fun x hxB hxT ↦ by
    rcases hB x hxB with ⟨_, _, rfl⟩; rcases hTc _ hxT with ⟨_, _, _, _, hEq⟩
    exact RmmAddr.noConfusion hEq
  have dATr : Disjoint SA STr := Finset.disjoint_left.mpr fun x hxA hxT ↦ by
    rcases hA x hxA with ⟨_, _, rfl⟩; rcases hTr _ hxT with ⟨_, _, hEq⟩
    exact RmmAddr.noConfusion hEq
  have dBTr : Disjoint SB STr := Finset.disjoint_left.mpr fun x hxB hxT ↦ by
    rcases hB x hxB with ⟨_, _, rfl⟩; rcases hTr _ hxT with ⟨_, _, hEq⟩
    exact RmmAddr.noConfusion hEq
  have dTcTr : Disjoint STc STr := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    rcases hTc x hx1 with ⟨_, _, _, _, rfl⟩; rcases hTr _ hx2 with ⟨_, _, hEq⟩
    simp only [RmmAddr.T.injEq] at hEq
    have := congrArg List.length hEq.1; simp at this
  rw [Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨dATr, dBTr⟩, dTcTr⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨dATc, dBTc⟩),
    Finset.card_union_of_disjoint dAB]

private theorem rmm_quad_not_mem (m : ℕ) (p : List (Fin 8)) (c₁ c₂ : Fin 8)
    (ar1 ac1 br1 bc1 ar2 ac2 br2 bc2 cr cc r' c' : ℕ)
    (hout : ¬(cr ≤ r' ∧ r' < cr + 2 ^ m ∧ cc ≤ c' ∧ c' < cc + 2 ^ m)) :
    RmmAddr.T p r' c' ∉
      (rmmCall m (p ++ [c₁]) ar1 ac1 br1 bc1 ++ rmmCall m (p ++ [c₂]) ar2 ac2 br2 bc2 ++
        rmmAddLoop (p ++ [c₁]) (p ++ [c₂]) p cr cc (2 ^ m)) := by
  intro hmem
  rw [← List.mem_toFinset, quadrant_toFinset] at hmem
  simp only [Finset.mem_union] at hmem
  rcases hmem with (((h | h) | (h | h)) | (h | h)) | h
  · rcases mem_rmmBlockA.mp h with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
  · rcases mem_rmmBlockA.mp h with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
  · rcases mem_rmmBlockB.mp h with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
  · rcases mem_rmmBlockB.mp h with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
  · rcases mem_rmmTempSet_child_ne_root h with ⟨_, _, _, hEq⟩
    simp only [RmmAddr.T.injEq] at hEq; have := congrArg List.length hEq.1; simp at this
  · rcases mem_rmmTempSet_child_ne_root h with ⟨_, _, _, hEq⟩
    simp only [RmmAddr.T.injEq] at hEq; have := congrArg List.length hEq.1; simp at this
  · rcases mem_rmmOutSetOff.mp h with ⟨a, ha, b, hb, hEq⟩
    simp only [RmmAddr.T.injEq] at hEq
    exact hout ⟨by omega, by omega, by omega, by omega⟩

private theorem disjoint_of_child_tag {p : List (Fin 8)} {c₁ c₂ : Fin 8} (hne : c₁ ≠ c₂)
    {X Y : Finset RmmAddr}
    (hX : ∀ x ∈ X, ∃ q r' c', x = RmmAddr.T (p ++ c₁ :: q) r' c')
    (hY : ∀ x ∈ Y, ∃ q r' c', x = RmmAddr.T (p ++ c₂ :: q) r' c') :
    Disjoint X Y :=
  Finset.disjoint_left.mpr fun x hxX hxY ↦ by
    rcases hX x hxX with ⟨_, _, _, rfl⟩
    rcases hY _ hxY with ⟨_, _, _, hEq⟩
    simp only [RmmAddr.T.injEq, List.append_cancel_left_eq, List.cons.injEq] at hEq
    exact hne hEq.1.1

private theorem rmmBlockA_half_card (ar h : ℕ) :
    (rmmBlockA ar 0 h ∪ rmmBlockA ar h h).card = (2 * h) ^ 2 / 2 := by
  have hd : Disjoint (rmmBlockA ar 0 h) (rmmBlockA ar h h) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      rcases mem_rmmBlockA.mp h1 with ⟨_, _, c₁, hc₁, rfl⟩
      rcases mem_rmmBlockA.mp h2 with ⟨_, _, c₂, _, hEq⟩
      simp only [RmmAddr.A.injEq] at hEq; omega
  rw [Finset.card_union_of_disjoint hd, rmmBlockA_card, rmmBlockA_card]
  have : (2 * h) ^ 2 = 2 * (h ^ 2 + h ^ 2) := by ring
  rw [this, Nat.mul_div_right _ (by omega)]

private theorem rmmBlockB_half_card (bc h : ℕ) :
    (rmmBlockB 0 bc h ∪ rmmBlockB h bc h).card = (2 * h) ^ 2 / 2 := by
  have hd : Disjoint (rmmBlockB 0 bc h) (rmmBlockB h bc h) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      rcases mem_rmmBlockB.mp h1 with ⟨r₁, hr₁, _, _, rfl⟩
      rcases mem_rmmBlockB.mp h2 with ⟨r₂, _, _, _, hEq⟩
      simp only [RmmAddr.B.injEq] at hEq; omega
  rw [Finset.card_union_of_disjoint hd, rmmBlockB_card, rmmBlockB_card]
  have : (2 * h) ^ 2 = 2 * (h ^ 2 + h ^ 2) := by ring
  rw [this, Nat.mul_div_right _ (by omega)]

private theorem rmmCall_suffix_union_rowMajorLe_card (m : ℕ) (p : List (Fin 8)) {i j : ℕ}
    (hi : i < 2 ^ (m + 1)) (hj : j < 2 ^ (m + 1)) :
    let N := 2 ^ (m + 1)
    let h := 2 ^ m
    ((suffixFromLast (rmmCall (m + 1) p 0 0 0 0) (RmmAddr.T p i j)).toFinset ∪
        rowMajorLeSet p N i j).card =
      if i < h then
        if j < h then
          2 * N ^ 2 + (6 * tempCount h + 2 * (h ^ 2 - 1 - (i * h + j))) + N ^ 2
        else
          N ^ 2 / 2 + N ^ 2 + (4 * tempCount h + 2 * (h ^ 2 - 1 - (i * h + (j - h)))) +
            (3 * h ^ 2 + (i + 1) * h)
      else
        if j < h then
          N ^ 2 / 2 + N ^ 2 / 2 + (2 * tempCount h + 2 * (h ^ 2 - 1 - ((i - h) * h + j))) + N ^ 2
        else
          2 * (h ^ 2 - 1 - ((i - h) * h + (j - h))) + (3 * h ^ 2 + (i - h + 1) * h) := by
  intro N h
  have hN : N = 2 * h := by dsimp only [N, h]; ring
  let p0 := p ++ [0]; let p1 := p ++ [1]; let p2 := p ++ [2]; let p3 := p ++ [3]
  let p4 := p ++ [4]; let p5 := p ++ [5]; let p6 := p ++ [6]; let p7 := p ++ [7]
  let Q0 := rmmCall m p0 0 0 0 0 ++ rmmCall m p1 0 h h 0 ++ rmmAddLoop p0 p1 p 0 0 h
  let Q1 := rmmCall m p2 0 0 0 h ++ rmmCall m p3 0 h h h ++ rmmAddLoop p2 p3 p 0 h h
  let Q2 := rmmCall m p4 h 0 0 0 ++ rmmCall m p5 h h h 0 ++ rmmAddLoop p4 p5 p h 0 h
  let Q3 := rmmCall m p6 h 0 0 h ++ rmmCall m p7 h h h h ++ rmmAddLoop p6 p7 p h h h
  have hcall : rmmCall (m + 1) p 0 0 0 0 = Q0 ++ Q1 ++ Q2 ++ Q3 := by
    rw [rmmCall_succ]
    simp only [Q0, Q1, Q2, Q3, p0, p1, p2, p3, p4, p5, p6, p7, h, Nat.zero_add, List.append_assoc]
  have hpne : ∀ c : Fin 8, p ++ [c] ≠ p := fun c hEq ↦ by
    have := congrArg List.length hEq; simp at this
  have hTp : ∀ c : Fin 8, ∀ x ∈ rmmTempSet m (p ++ [c]),
      ∃ q r' c', x = RmmAddr.T (p ++ c :: q) r' c' :=
    fun _ _ hx ↦ mem_rmmTempSet_child_ne_root hx
  have hGp : ∀ (c : Fin 8) (i' j' : ℕ), ∀ x ∈ rowMajorGtSetOff (p ++ [c]) 0 0 h i' j',
      ∃ q r' c', x = RmmAddr.T (p ++ c :: q) r' c' := fun c i' j' x hx ↦ by
    rcases mem_rowMajorGtSetOff.mp hx with ⟨r, _, col, _, _, rfl⟩
    exact ⟨[], 0 + r, 0 + col, rfl⟩
  rw [hcall]
  by_cases hih : i < h <;> by_cases hjh : j < h
  · -- Quadrant 0: `i < h, j < h`
    simp only [hih, hjh, ↓reduceIte]
    have hnot1 : RmmAddr.T p i j ∉ Q1 := rmm_quad_not_mem m p 2 3 0 0 0 h 0 h h h 0 h i j (by omega)
    have hnot2 : RmmAddr.T p i j ∉ Q2 := rmm_quad_not_mem m p 4 5 h 0 0 0 h h h 0 h 0 i j (by omega)
    have hnot3 : RmmAddr.T p i j ∉ Q3 := rmm_quad_not_mem m p 6 7 h 0 0 h h h h h h h i j (by omega)
    have hmem0 : RmmAddr.T p i j ∈ rmmAddLoop p0 p1 p 0 0 h := by
      rw [← List.mem_toFinset, rmmAddLoop_toFinset]
      exact Finset.mem_union_right _ (mem_rmmOutSetOff.mpr ⟨i, hih, j, hjh, by simp⟩)
    rw [suffixFromLast_append_of_notMem_right hnot3,
      suffixFromLast_append_of_notMem_right hnot2,
      suffixFromLast_append_of_notMem_right hnot1]
    have hsuf0 : suffixFromLast Q0 (RmmAddr.T p i j) = addLoopSuf p0 p1 p 0 0 h i j := by
      dsimp only [Q0]
      rw [suffixFromLast_append_of_mem_right hmem0]
      simpa using suffixFromLast_addLoop_TC (hpne 0) (hpne 1) (cr := 0) (cc := 0) hih hjh
    rw [hsuf0, List.toFinset_append, List.toFinset_append, List.toFinset_append,
      addLoopSuf_toFinset hih hjh, quadrant_toFinset m p 2 3, quadrant_toFinset m p 4 5,
      quadrant_toFinset m p 6 7]
    let S0 := rowMajorGtSetOff p0 0 0 h i j
    let S1 := rowMajorGtSetOff p1 0 0 h i j
    let STc := S0 ∪ S1 ∪ (rmmTempSet m p2 ∪ rmmTempSet m p3) ∪
      (rmmTempSet m p4 ∪ rmmTempSet m p5) ∪ (rmmTempSet m p6 ∪ rmmTempSet m p7)
    have hA : (rmmBlockA 0 0 h ∪ rmmBlockA 0 h h) ∪ (rmmBlockA h 0 h ∪ rmmBlockA h h h) ∪
        (rmmBlockA h 0 h ∪ rmmBlockA h h h) = rmmBlockA 0 0 N := by
      rw [Finset.union_assoc, Finset.union_idempotent, hN, rmmBlockA_quadrants]
      simp [Finset.union_assoc]
    have hB : (rmmBlockB 0 h h ∪ rmmBlockB h h h) ∪ (rmmBlockB 0 0 h ∪ rmmBlockB h 0 h) ∪
        (rmmBlockB 0 h h ∪ rmmBlockB h h h) = rmmBlockB 0 0 N := by
      rw [hN, rmmBlockB_quadrants]
      have h1 : (rmmBlockB 0 h h ∪ rmmBlockB h h h) ∪ (rmmBlockB 0 0 h ∪ rmmBlockB h 0 h) ∪
          (rmmBlockB 0 h h ∪ rmmBlockB h h h) =
          ((rmmBlockB 0 h h ∪ rmmBlockB h h h) ∪ (rmmBlockB 0 h h ∪ rmmBlockB h h h)) ∪
            (rmmBlockB 0 0 h ∪ rmmBlockB h 0 h) := by ac_rfl
      rw [h1, Finset.union_idempotent]; simp only [Nat.zero_add]; ac_rfl
    have hO : rowMajorGtSetOff p 0 0 h i j ∪ rmmOutSetOff p 0 h h ∪ rmmOutSetOff p h 0 h ∪
        rmmOutSetOff p h h h ∪ rowMajorLeSet p N i j = rmmOutSet p N := by
      ext x
      simp only [Finset.mem_union, mem_rowMajorGtSetOff, mem_rmmOutSetOff, mem_rowMajorLeSet,
        mem_rmmOutSet]
      constructor
      · rintro ((((⟨r, hr, c, hc, _, rfl⟩ | ⟨r, hr, c, hc, rfl⟩) | ⟨r, hr, c, hc, rfl⟩) |
          ⟨r, hr, c, hc, rfl⟩) | ⟨r, hr, c, hc, _, rfl⟩)
        · exact ⟨r, by omega, c, by omega, by simp⟩
        · exact ⟨r, by omega, h + c, by omega, by simp⟩
        · exact ⟨h + r, by omega, c, by omega, by simp⟩
        · exact ⟨h + r, by omega, h + c, by omega, by simp⟩
        · exact ⟨r, hr, c, hc, rfl⟩
      · rintro ⟨r, hr, c, hc, rfl⟩
        by_cases hrh : r < h <;> by_cases hch : c < h
        · by_cases hle : r < i ∨ (r = i ∧ c ≤ j)
          · right; exact ⟨r, hr, c, hc, hle, rfl⟩
          · left; left; left; left; exact ⟨r, hrh, c, hch, by omega, by simp⟩
        · left; left; left; right; exact ⟨r, hrh, c - h, by omega, by congr 1 <;> omega⟩
        · left; left; right; exact ⟨r - h, by omega, c, hch, by congr 1 <;> omega⟩
        · left; right; exact ⟨r - h, by omega, c - h, by omega, by congr 1 <;> omega⟩
    have hunion :
        (S0 ∪ S1 ∪ rowMajorGtSetOff p 0 0 h i j) ∪
        ((rmmBlockA 0 0 h ∪ rmmBlockA 0 h h) ∪ (rmmBlockB 0 h h ∪ rmmBlockB h h h) ∪
          (rmmTempSet m p2 ∪ rmmTempSet m p3) ∪ rmmOutSetOff p 0 h h) ∪
        ((rmmBlockA h 0 h ∪ rmmBlockA h h h) ∪ (rmmBlockB 0 0 h ∪ rmmBlockB h 0 h) ∪
          (rmmTempSet m p4 ∪ rmmTempSet m p5) ∪ rmmOutSetOff p h 0 h) ∪
        ((rmmBlockA h 0 h ∪ rmmBlockA h h h) ∪ (rmmBlockB 0 h h ∪ rmmBlockB h h h) ∪
          (rmmTempSet m p6 ∪ rmmTempSet m p7) ∪ rmmOutSetOff p h h h) ∪
        rowMajorLeSet p N i j =
        rmmBlockA 0 0 N ∪ rmmBlockB 0 0 N ∪ STc ∪ rmmOutSet p N := by
      rw [← hA, ← hB, ← hO]; dsimp only [STc]; ac_rfl
    rw [hunion, card_addr_partition4 p (rmmBlockA 0 0 N) (rmmBlockB 0 0 N) STc (rmmOutSet p N)]
    · have hTc_card : STc.card = 6 * tempCount h + 2 * (h ^ 2 - 1 - (i * h + j)) := by
        dsimp only [STc, S0, S1, p0, p1, p2, p3, p4, p5, p6, p7]
        have hd : ∀ {a b : Fin 8} {X Y : Finset RmmAddr},
            (∀ x ∈ X, ∃ q r' c', x = RmmAddr.T (p ++ a :: q) r' c') →
            (∀ x ∈ Y, ∃ q r' c', x = RmmAddr.T (p ++ b :: q) r' c') →
            a ≠ b → Disjoint X Y := fun hX hY hne ↦ disjoint_of_child_tag hne hX hY
        repeat rw [Finset.card_union_of_disjoint (by
          try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
          repeat (first | refine ⟨?_, ?_⟩ |
            exact hd (hGp _ _ _) (hTp _) (by decide) |
            exact hd (hGp _ _ _) (hGp _ _ _) (by decide) |
            exact hd (hTp _) (hTp _) (by decide)))]
        rw [rowMajorGtSetOff_card hih hjh, rowMajorGtSetOff_card hih hjh,
          rmmTempSet_card, rmmTempSet_card, rmmTempSet_card, rmmTempSet_card,
          rmmTempSet_card, rmmTempSet_card]
        dsimp only [h]; ring
      rw [hTc_card, rmmBlockA_card, rmmBlockB_card, rmmOutSet_card]; ring
    · intro x hx; rcases mem_rmmBlockA.mp hx with ⟨_, _, _, _, rfl⟩; exact ⟨_, _, rfl⟩
    · intro x hx; rcases mem_rmmBlockB.mp hx with ⟨_, _, _, _, rfl⟩; exact ⟨_, _, rfl⟩
    · intro x hx
      simp only [STc, Finset.mem_union] at hx
      rcases hx with ((((h1 | h1) | (h1 | h1)) | (h1 | h1)) | (h1 | h1))
      · rcases hGp 0 i j x h1 with ⟨q, r', c', rfl⟩; exact ⟨0, q, r', c', rfl⟩
      · rcases hGp 1 i j x h1 with ⟨q, r', c', rfl⟩; exact ⟨1, q, r', c', rfl⟩
      · rcases hTp 2 x h1 with ⟨q, r', c', rfl⟩; exact ⟨2, q, r', c', rfl⟩
      · rcases hTp 3 x h1 with ⟨q, r', c', rfl⟩; exact ⟨3, q, r', c', rfl⟩
      · rcases hTp 4 x h1 with ⟨q, r', c', rfl⟩; exact ⟨4, q, r', c', rfl⟩
      · rcases hTp 5 x h1 with ⟨q, r', c', rfl⟩; exact ⟨5, q, r', c', rfl⟩
      · rcases hTp 6 x h1 with ⟨q, r', c', rfl⟩; exact ⟨6, q, r', c', rfl⟩
      · rcases hTp 7 x h1 with ⟨q, r', c', rfl⟩; exact ⟨7, q, r', c', rfl⟩
    · intro x hx; rcases mem_rmmOutSet.mp hx with ⟨_, _, _, _, rfl⟩; exact ⟨_, _, rfl⟩
  · -- Quadrant 1: `i < h, h ≤ j < 2*h`
    simp only [hih, hjh, ↓reduceIte]
    have hj' : j - h < h := by omega
    have hnot2 : RmmAddr.T p i j ∉ Q2 := rmm_quad_not_mem m p 4 5 h 0 0 0 h h h 0 h 0 i j (by omega)
    have hnot3 : RmmAddr.T p i j ∉ Q3 := rmm_quad_not_mem m p 6 7 h 0 0 h h h h h h h i j (by omega)
    have hmem1 : RmmAddr.T p i j ∈ rmmAddLoop p2 p3 p 0 h h := by
      rw [← List.mem_toFinset, rmmAddLoop_toFinset]
      exact Finset.mem_union_right _
        (mem_rmmOutSetOff.mpr ⟨i, hih, j - h, hj', by congr 1 <;> omega⟩)
    rw [suffixFromLast_append_of_notMem_right hnot3,
      suffixFromLast_append_of_notMem_right hnot2,
      suffixFromLast_append_of_mem_right (by simp [Q1, hmem1])]
    have hsuf1 : suffixFromLast Q1 (RmmAddr.T p i j) = addLoopSuf p2 p3 p 0 h h i (j - h) := by
      dsimp only [Q1]
      rw [suffixFromLast_append_of_mem_right hmem1]
      have hjeq : h + (j - h) = j := by omega
      have h0 : 0 + i = i := by omega
      simpa [hjeq, h0] using suffixFromLast_addLoop_TC (hpne 2) (hpne 3) (cr := 0) (cc := h) hih hj'
    rw [hsuf1, List.toFinset_append, List.toFinset_append, addLoopSuf_toFinset hih hj',
      quadrant_toFinset m p 4 5, quadrant_toFinset m p 6 7]
    let SA := rmmBlockA h 0 h ∪ rmmBlockA h h h
    let SB := rmmBlockB 0 0 N
    let S2 := rowMajorGtSetOff p2 0 0 h i (j - h)
    let S3 := rowMajorGtSetOff p3 0 0 h i (j - h)
    let STc := S2 ∪ S3 ∪ (rmmTempSet m p4 ∪ rmmTempSet m p5) ∪ (rmmTempSet m p6 ∪ rmmTempSet m p7)
    let Srect := (Finset.range (i + 1) ×ˢ Finset.range h).image fun q ↦ RmmAddr.T p q.1 q.2
    let STr := rmmOutSetOff p 0 h h ∪ rmmOutSetOff p h 0 h ∪ rmmOutSetOff p h h h ∪ Srect
    have hA : (rmmBlockA h 0 h ∪ rmmBlockA h h h) ∪ (rmmBlockA h 0 h ∪ rmmBlockA h h h) = SA :=
      Finset.union_idempotent _
    have hB : (rmmBlockB 0 0 h ∪ rmmBlockB h 0 h) ∪ (rmmBlockB 0 h h ∪ rmmBlockB h h h) = SB := by
      dsimp only [SB]; rw [hN, rmmBlockB_quadrants]; simp only [Nat.zero_add]; ac_rfl
    have hO : rowMajorGtSetOff p 0 h h i (j - h) ∪ rmmOutSetOff p h 0 h ∪ rmmOutSetOff p h h h ∪
        rowMajorLeSet p N i j = STr := by
      ext x
      simp only [STr, Srect, Finset.mem_union, mem_rowMajorGtSetOff, mem_rmmOutSetOff,
        mem_rowMajorLeSet, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
      constructor
      · rintro (((⟨r, hr, c, hc, _, rfl⟩ | ⟨r, hr, c, hc, rfl⟩) | ⟨r, hr, c, hc, rfl⟩) |
          ⟨r, hr, c, hc, hord, rfl⟩)
        · left; left; left; exact ⟨r, hr, c, hc, rfl⟩
        · left; left; right; exact ⟨r, hr, c, hc, rfl⟩
        · left; right; exact ⟨r, hr, c, hc, rfl⟩
        · by_cases hch : c < h
          · right; exact ⟨r, c, ⟨by omega, hch⟩, rfl⟩
          · left; left; left; exact ⟨r, by omega, c - h, by omega, by congr 1 <;> omega⟩
      · rintro (((⟨r, hr, c, hc, rfl⟩ | ⟨r, hr, c, hc, rfl⟩) | ⟨r, hr, c, hc, rfl⟩) |
          ⟨r, c, ⟨hr1, hch⟩, rfl⟩)
        · by_cases hle : r < i ∨ (r = i ∧ h + c ≤ j)
          · right; exact ⟨r, by omega, h + c, by omega, hle, by simp⟩
          · left; left; left; exact ⟨r, hr, c, hc, by omega, rfl⟩
        · left; left; right; exact ⟨r, hr, c, hc, rfl⟩
        · left; right; exact ⟨r, hr, c, hc, rfl⟩
        · right; exact ⟨r, by omega, c, by omega, by omega, rfl⟩
    have hunion :
        (S2 ∪ S3 ∪ rowMajorGtSetOff p 0 h h i (j - h)) ∪
        ((rmmBlockA h 0 h ∪ rmmBlockA h h h) ∪ (rmmBlockB 0 0 h ∪ rmmBlockB h 0 h) ∪
          (rmmTempSet m p4 ∪ rmmTempSet m p5) ∪ rmmOutSetOff p h 0 h) ∪
        ((rmmBlockA h 0 h ∪ rmmBlockA h h h) ∪ (rmmBlockB 0 h h ∪ rmmBlockB h h h) ∪
          (rmmTempSet m p6 ∪ rmmTempSet m p7) ∪ rmmOutSetOff p h h h) ∪
        rowMajorLeSet p N i j = SA ∪ SB ∪ STc ∪ STr := by
      rw [← hA, ← hB, ← hO]; dsimp only [STc]; ac_rfl
    rw [hunion, card_addr_partition4 p SA SB STc STr]
    · have hTc_card : STc.card = 4 * tempCount h + 2 * (h ^ 2 - 1 - (i * h + (j - h))) := by
        dsimp only [STc, S2, S3, p2, p3, p4, p5, p6, p7]
        have hd : ∀ {a b : Fin 8} {X Y : Finset RmmAddr},
            (∀ x ∈ X, ∃ q r' c', x = RmmAddr.T (p ++ a :: q) r' c') →
            (∀ x ∈ Y, ∃ q r' c', x = RmmAddr.T (p ++ b :: q) r' c') →
            a ≠ b → Disjoint X Y := fun hX hY hne ↦ disjoint_of_child_tag hne hX hY
        repeat rw [Finset.card_union_of_disjoint (by
          try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
          repeat (first | refine ⟨?_, ?_⟩ |
            exact hd (hGp _ _ _) (hTp _) (by decide) |
            exact hd (hGp _ _ _) (hGp _ _ _) (by decide) |
            exact hd (hTp _) (hTp _) (by decide)))]
        rw [rowMajorGtSetOff_card hih hj', rowMajorGtSetOff_card hih hj',
          rmmTempSet_card, rmmTempSet_card, rmmTempSet_card, rmmTempSet_card]
        dsimp only [h]; ring
      have hTr_card : STr.card = 3 * h ^ 2 + (i + 1) * h := by
        dsimp only [STr]
        have hd1 : Disjoint (rmmOutSetOff p 0 h h) (rmmOutSetOff p h 0 h) :=
          Finset.disjoint_left.mpr fun x h1 h2 ↦ by
            rcases mem_rmmOutSetOff.mp h1 with ⟨r₁, hr₁, _, _, rfl⟩
            rcases mem_rmmOutSetOff.mp h2 with ⟨r₂, _, _, _, hEq'⟩
            simp only [RmmAddr.T.injEq] at hEq'; omega
        have hd2 : Disjoint (rmmOutSetOff p 0 h h ∪ rmmOutSetOff p h 0 h)
            (rmmOutSetOff p h h h) :=
          Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun x h1 h2 ↦ by
              rcases mem_rmmOutSetOff.mp h1 with ⟨r₁, hr₁, _, _, rfl⟩
              rcases mem_rmmOutSetOff.mp h2 with ⟨r₂, _, _, _, hEq'⟩
              simp only [RmmAddr.T.injEq] at hEq'; omega,
            Finset.disjoint_left.mpr fun x h1 h2 ↦ by
              rcases mem_rmmOutSetOff.mp h1 with ⟨_, _, c₁, hc₁, rfl⟩
              rcases mem_rmmOutSetOff.mp h2 with ⟨_, _, c₂, _, hEq'⟩
              simp only [RmmAddr.T.injEq] at hEq'; omega⟩
        have hd3 : Disjoint
            (rmmOutSetOff p 0 h h ∪ rmmOutSetOff p h 0 h ∪ rmmOutSetOff p h h h) Srect := by
          refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩ <;>
            refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
          · rcases mem_rmmOutSetOff.mp h1 with ⟨_, _, c₁, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨q, hq, hEq'⟩
            rcases Finset.mem_product.mp hq with ⟨_, hq2⟩
            rw [Finset.mem_range] at hq2; simp only [RmmAddr.T.injEq] at hEq'; omega
          · rcases mem_rmmOutSetOff.mp h1 with ⟨r₁, _, _, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨q, hq, hEq'⟩
            rcases Finset.mem_product.mp hq with ⟨hq1, _⟩
            rw [Finset.mem_range] at hq1; simp only [RmmAddr.T.injEq] at hEq'; omega
          · rcases mem_rmmOutSetOff.mp h1 with ⟨r₁, _, _, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨q, hq, hEq'⟩
            rcases Finset.mem_product.mp hq with ⟨hq1, _⟩
            rw [Finset.mem_range] at hq1; simp only [RmmAddr.T.injEq] at hEq'; omega
        have hrect : Srect.card = (i + 1) * h := by
          dsimp only [Srect]
          rw [Finset.card_image_of_injective]
          · simp
          · intro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ hEq'; simp only [RmmAddr.T.injEq] at hEq'
            exact Prod.ext hEq'.2.1 hEq'.2.2
        rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
          Finset.card_union_of_disjoint hd1, rmmOutSetOff_card, rmmOutSetOff_card,
          rmmOutSetOff_card, hrect]
        ring
      have hA_card : SA.card = N ^ 2 / 2 := by rw [hN]; exact rmmBlockA_half_card h h
      rw [hTc_card, hTr_card, hA_card, rmmBlockB_card]
    · intro x hx
      rcases Finset.mem_union.mp hx with h1 | h1 <;>
        rcases mem_rmmBlockA.mp h1 with ⟨_, _, _, _, rfl⟩ <;> exact ⟨_, _, rfl⟩
    · intro x hx; rcases mem_rmmBlockB.mp hx with ⟨_, _, _, _, rfl⟩; exact ⟨_, _, rfl⟩
    · intro x hx
      simp only [STc, Finset.mem_union] at hx
      rcases hx with (((h1 | h1) | (h1 | h1)) | (h1 | h1))
      · rcases hGp 2 i (j - h) x h1 with ⟨q, r', c', rfl⟩; exact ⟨2, q, r', c', rfl⟩
      · rcases hGp 3 i (j - h) x h1 with ⟨q, r', c', rfl⟩; exact ⟨3, q, r', c', rfl⟩
      · rcases hTp 4 x h1 with ⟨q, r', c', rfl⟩; exact ⟨4, q, r', c', rfl⟩
      · rcases hTp 5 x h1 with ⟨q, r', c', rfl⟩; exact ⟨5, q, r', c', rfl⟩
      · rcases hTp 6 x h1 with ⟨q, r', c', rfl⟩; exact ⟨6, q, r', c', rfl⟩
      · rcases hTp 7 x h1 with ⟨q, r', c', rfl⟩; exact ⟨7, q, r', c', rfl⟩
    · intro x hx
      simp only [STr, Srect, Finset.mem_union] at hx
      rcases hx with ((h1 | h1) | h1) | h1
      · rcases mem_rmmOutSetOff.mp h1 with ⟨_, _, _, _, rfl⟩; exact ⟨_, _, rfl⟩
      · rcases mem_rmmOutSetOff.mp h1 with ⟨_, _, _, _, rfl⟩; exact ⟨_, _, rfl⟩
      · rcases mem_rmmOutSetOff.mp h1 with ⟨_, _, _, _, rfl⟩; exact ⟨_, _, rfl⟩
      · rcases Finset.mem_image.mp h1 with ⟨q, _, rfl⟩; exact ⟨q.1, q.2, rfl⟩
  · -- Quadrant 2: `h ≤ i < 2*h, j < h`
    simp only [hih, hjh, ↓reduceIte]
    have hi' : i - h < h := by omega
    have hnot3 : RmmAddr.T p i j ∉ Q3 := rmm_quad_not_mem m p 6 7 h 0 0 h h h h h h h i j (by omega)
    have hmem2 : RmmAddr.T p i j ∈ rmmAddLoop p4 p5 p h 0 h := by
      rw [← List.mem_toFinset, rmmAddLoop_toFinset]
      exact Finset.mem_union_right _
        (mem_rmmOutSetOff.mpr ⟨i - h, hi', j, hjh, by congr 1 <;> omega⟩)
    rw [suffixFromLast_append_of_notMem_right hnot3,
      suffixFromLast_append_of_mem_right (by simp [Q2, hmem2])]
    have hsuf2 : suffixFromLast Q2 (RmmAddr.T p i j) = addLoopSuf p4 p5 p h 0 h (i - h) j := by
      dsimp only [Q2]
      rw [suffixFromLast_append_of_mem_right hmem2]
      have hieq : h + (i - h) = i := by omega
      have h0 : 0 + j = j := by omega
      simpa [hieq, h0] using suffixFromLast_addLoop_TC (hpne 4) (hpne 5) (cr := h) (cc := 0) hi' hjh
    rw [hsuf2, List.toFinset_append, addLoopSuf_toFinset hi' hjh, quadrant_toFinset m p 6 7]
    let SA := rmmBlockA h 0 h ∪ rmmBlockA h h h
    let SB := rmmBlockB 0 h h ∪ rmmBlockB h h h
    let S4 := rowMajorGtSetOff p4 0 0 h (i - h) j
    let S5 := rowMajorGtSetOff p5 0 0 h (i - h) j
    let STc := S4 ∪ S5 ∪ (rmmTempSet m p6 ∪ rmmTempSet m p7)
    have hO : rowMajorGtSetOff p h 0 h (i - h) j ∪ rmmOutSetOff p h h h ∪
        rowMajorLeSet p N i j = rmmOutSet p N := by
      ext x
      simp only [Finset.mem_union, mem_rowMajorGtSetOff, mem_rmmOutSetOff, mem_rowMajorLeSet,
        mem_rmmOutSet]
      constructor
      · rintro ((⟨r, hr, c, hc, _, rfl⟩ | ⟨r, hr, c, hc, rfl⟩) | ⟨r, hr, c, hc, _, rfl⟩)
        · exact ⟨h + r, by omega, c, by omega, by simp⟩
        · exact ⟨h + r, by omega, h + c, by omega, by simp⟩
        · exact ⟨r, hr, c, hc, rfl⟩
      · rintro ⟨r, hr, c, hc, rfl⟩
        by_cases hrh : r < h
        · right; exact ⟨r, hr, c, hc, Or.inl (by omega), rfl⟩
        · by_cases hch : c < h
          · by_cases hle : r < i ∨ (r = i ∧ c ≤ j)
            · right; exact ⟨r, hr, c, hc, hle, rfl⟩
            · left; left; exact ⟨r - h, by omega, c, hch, by omega, by congr 1 <;> omega⟩
          · left; right; exact ⟨r - h, by omega, c - h, by omega, by congr 1 <;> omega⟩
    have hunion :
        (S4 ∪ S5 ∪ rowMajorGtSetOff p h 0 h (i - h) j) ∪
        (SA ∪ SB ∪ (rmmTempSet m p6 ∪ rmmTempSet m p7) ∪ rmmOutSetOff p h h h) ∪
        rowMajorLeSet p N i j = SA ∪ SB ∪ STc ∪ rmmOutSet p N := by
      rw [← hO]; dsimp only [STc]; ac_rfl
    rw [hunion, card_addr_partition4 p SA SB STc (rmmOutSet p N)]
    · have hTc_card : STc.card = 2 * tempCount h + 2 * (h ^ 2 - 1 - ((i - h) * h + j)) := by
        dsimp only [STc, S4, S5, p4, p5, p6, p7]
        have hd : ∀ {a b : Fin 8} {X Y : Finset RmmAddr},
            (∀ x ∈ X, ∃ q r' c', x = RmmAddr.T (p ++ a :: q) r' c') →
            (∀ x ∈ Y, ∃ q r' c', x = RmmAddr.T (p ++ b :: q) r' c') →
            a ≠ b → Disjoint X Y := fun hX hY hne ↦ disjoint_of_child_tag hne hX hY
        repeat rw [Finset.card_union_of_disjoint (by
          try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
          repeat (first | refine ⟨?_, ?_⟩ |
            exact hd (hGp _ _ _) (hTp _) (by decide) |
            exact hd (hGp _ _ _) (hGp _ _ _) (by decide) |
            exact hd (hTp _) (hTp _) (by decide)))]
        rw [rowMajorGtSetOff_card hi' hjh, rowMajorGtSetOff_card hi' hjh,
          rmmTempSet_card, rmmTempSet_card]
        dsimp only [h]; ring
      have hA_card : SA.card = N ^ 2 / 2 := by rw [hN]; exact rmmBlockA_half_card h h
      have hB_card : SB.card = N ^ 2 / 2 := by rw [hN]; exact rmmBlockB_half_card h h
      rw [hTc_card, hA_card, hB_card, rmmOutSet_card]
    · intro x hx
      rcases Finset.mem_union.mp hx with h1 | h1 <;>
        rcases mem_rmmBlockA.mp h1 with ⟨_, _, _, _, rfl⟩ <;> exact ⟨_, _, rfl⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with h1 | h1 <;>
        rcases mem_rmmBlockB.mp h1 with ⟨_, _, _, _, rfl⟩ <;> exact ⟨_, _, rfl⟩
    · intro x hx
      simp only [STc, Finset.mem_union] at hx
      rcases hx with (h1 | h1) | (h1 | h1)
      · rcases hGp 4 (i - h) j x h1 with ⟨q, r', c', rfl⟩; exact ⟨4, q, r', c', rfl⟩
      · rcases hGp 5 (i - h) j x h1 with ⟨q, r', c', rfl⟩; exact ⟨5, q, r', c', rfl⟩
      · rcases hTp 6 x h1 with ⟨q, r', c', rfl⟩; exact ⟨6, q, r', c', rfl⟩
      · rcases hTp 7 x h1 with ⟨q, r', c', rfl⟩; exact ⟨7, q, r', c', rfl⟩
    · intro x hx; rcases mem_rmmOutSet.mp hx with ⟨_, _, _, _, rfl⟩; exact ⟨_, _, rfl⟩
  · -- Quadrant 3: `h ≤ i < 2*h, h ≤ j < 2*h`
    simp only [hih, hjh, ↓reduceIte]
    have hi' : i - h < h := by omega
    have hj' : j - h < h := by omega
    have hmem3 : RmmAddr.T p i j ∈ rmmAddLoop p6 p7 p h h h := by
      rw [← List.mem_toFinset, rmmAddLoop_toFinset]
      exact Finset.mem_union_right _
        (mem_rmmOutSetOff.mpr ⟨i - h, hi', j - h, hj', by congr 1 <;> omega⟩)
    rw [suffixFromLast_append_of_mem_right (by simp [Q3, hmem3])]
    have hsuf3 :
        suffixFromLast Q3 (RmmAddr.T p i j) = addLoopSuf p6 p7 p h h h (i - h) (j - h) := by
      dsimp only [Q3]
      rw [suffixFromLast_append_of_mem_right hmem3]
      have hieq : h + (i - h) = i := by omega
      have hjeq : h + (j - h) = j := by omega
      simpa [hieq, hjeq] using
        suffixFromLast_addLoop_TC (hpne 6) (hpne 7) (cr := h) (cc := h) hi' hj'
    rw [hsuf3, addLoopSuf_toFinset hi' hj']
    let S6 := rowMajorGtSetOff p6 0 0 h (i - h) (j - h)
    let S7 := rowMajorGtSetOff p7 0 0 h (i - h) (j - h)
    let STc := S6 ∪ S7
    let Srect := (Finset.range (i - h + 1) ×ˢ Finset.range h).image
      fun q ↦ RmmAddr.T p (h + q.1) q.2
    let STr := rmmOutSetOff p 0 0 h ∪ rmmOutSetOff p 0 h h ∪ rmmOutSetOff p h h h ∪ Srect
    have hO : rowMajorGtSetOff p h h h (i - h) (j - h) ∪ rowMajorLeSet p N i j = STr := by
      ext x
      simp only [STr, Srect, Finset.mem_union, mem_rowMajorGtSetOff, mem_rmmOutSetOff,
        mem_rowMajorLeSet, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
      constructor
      · rintro (⟨r, hr, c, hc, _, rfl⟩ | ⟨r, hr, c, hc, hord, rfl⟩)
        · left; right; exact ⟨r, hr, c, hc, rfl⟩
        · by_cases hrh : r < h
          · by_cases hch : c < h
            · left; left; left; exact ⟨r, hrh, c, hch, by simp⟩
            · left; left; right; exact ⟨r, hrh, c - h, by omega, by congr 1 <;> omega⟩
          · by_cases hch : c < h
            · right; exact ⟨r - h, c, ⟨by omega, hch⟩, by congr 1; omega⟩
            · left; right; exact ⟨r - h, by omega, c - h, by omega, by congr 1 <;> omega⟩
      · rintro (((⟨r, hr, c, hc, rfl⟩ | ⟨r, hr, c, hc, rfl⟩) | ⟨r, hr, c, hc, rfl⟩) |
          ⟨r, c, ⟨hr1, hch⟩, rfl⟩)
        · right; exact ⟨r, by omega, c, by omega, Or.inl (by omega), by simp⟩
        · right; exact ⟨r, by omega, h + c, by omega, Or.inl (by omega), by simp⟩
        · by_cases hle : h + r < i ∨ (h + r = i ∧ h + c ≤ j)
          · right; exact ⟨h + r, by omega, h + c, by omega, hle, rfl⟩
          · left; exact ⟨r, hr, c, hc, by omega, rfl⟩
        · right; exact ⟨h + r, by omega, c, by omega, by omega, rfl⟩
    have hunion : (S6 ∪ S7 ∪ rowMajorGtSetOff p h h h (i - h) (j - h)) ∪
        rowMajorLeSet p N i j = ∅ ∪ ∅ ∪ STc ∪ STr := by
      rw [Finset.empty_union, Finset.empty_union, Finset.union_assoc, hO]
    rw [hunion, card_addr_partition4 p ∅ ∅ STc STr]
    · have hTc_card : STc.card = 2 * (h ^ 2 - 1 - ((i - h) * h + (j - h))) := by
        have hd : Disjoint S6 S7 :=
          disjoint_of_child_tag (by decide) (hGp 6 (i - h) (j - h)) (hGp 7 (i - h) (j - h))
        rw [Finset.card_union_of_disjoint hd, rowMajorGtSetOff_card hi' hj',
          rowMajorGtSetOff_card hi' hj']
        ring
      have hTr_card : STr.card = 3 * h ^ 2 + (i - h + 1) * h := by
        dsimp only [STr]
        have hd1 : Disjoint (rmmOutSetOff p 0 0 h) (rmmOutSetOff p 0 h h) :=
          Finset.disjoint_left.mpr fun x h1 h2 ↦ by
            rcases mem_rmmOutSetOff.mp h1 with ⟨_, _, c₁, hc₁, rfl⟩
            rcases mem_rmmOutSetOff.mp h2 with ⟨_, _, c₂, _, hEq'⟩
            simp only [RmmAddr.T.injEq] at hEq'; omega
        have hd2 : Disjoint (rmmOutSetOff p 0 0 h ∪ rmmOutSetOff p 0 h h)
            (rmmOutSetOff p h h h) :=
          Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun x h1 h2 ↦ by
              rcases mem_rmmOutSetOff.mp h1 with ⟨r₁, hr₁, _, _, rfl⟩
              rcases mem_rmmOutSetOff.mp h2 with ⟨r₂, _, _, _, hEq'⟩
              simp only [RmmAddr.T.injEq] at hEq'; omega,
            Finset.disjoint_left.mpr fun x h1 h2 ↦ by
              rcases mem_rmmOutSetOff.mp h1 with ⟨r₁, hr₁, _, _, rfl⟩
              rcases mem_rmmOutSetOff.mp h2 with ⟨r₂, _, _, _, hEq'⟩
              simp only [RmmAddr.T.injEq] at hEq'; omega⟩
        have hd3 : Disjoint
            (rmmOutSetOff p 0 0 h ∪ rmmOutSetOff p 0 h h ∪ rmmOutSetOff p h h h) Srect := by
          refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩ <;>
            refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
          · rcases mem_rmmOutSetOff.mp h1 with ⟨r₁, hr₁, _, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨q, _, hEq'⟩
            simp only [RmmAddr.T.injEq] at hEq'; omega
          · rcases mem_rmmOutSetOff.mp h1 with ⟨r₁, hr₁, _, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨q, _, hEq'⟩
            simp only [RmmAddr.T.injEq] at hEq'; omega
          · rcases mem_rmmOutSetOff.mp h1 with ⟨_, _, c₁, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨q, hq, hEq'⟩
            rcases Finset.mem_product.mp hq with ⟨_, hq2⟩
            rw [Finset.mem_range] at hq2; simp only [RmmAddr.T.injEq] at hEq'; omega
        have hrect : Srect.card = (i - h + 1) * h := by
          dsimp only [Srect]
          rw [Finset.card_image_of_injective]
          · simp
          · intro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ hEq'
            simp only [RmmAddr.T.injEq, Nat.add_left_cancel_iff] at hEq'
            exact Prod.ext hEq'.2.1 hEq'.2.2
        rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
          Finset.card_union_of_disjoint hd1, rmmOutSetOff_card, rmmOutSetOff_card,
          rmmOutSetOff_card, hrect]
        ring
      rw [hTc_card, hTr_card]; simp
    · intro x hx; simp at hx
    · intro x hx; simp at hx
    · intro x hx
      rcases Finset.mem_union.mp hx with h1 | h1
      · rcases hGp 6 (i - h) (j - h) x h1 with ⟨q, r', c', rfl⟩; exact ⟨6, q, r', c', rfl⟩
      · rcases hGp 7 (i - h) (j - h) x h1 with ⟨q, r', c', rfl⟩; exact ⟨7, q, r', c', rfl⟩
    · intro x hx
      simp only [STr, Srect, Finset.mem_union] at hx
      rcases hx with ((h1 | h1) | h1) | h1
      · rcases mem_rmmOutSetOff.mp h1 with ⟨_, _, _, _, rfl⟩; exact ⟨_, _, rfl⟩
      · rcases mem_rmmOutSetOff.mp h1 with ⟨_, _, _, _, rfl⟩; exact ⟨_, _, rfl⟩
      · rcases mem_rmmOutSetOff.mp h1 with ⟨_, _, _, _, rfl⟩; exact ⟨_, _, rfl⟩
      · rcases Finset.mem_image.mp h1 with ⟨q, _, rfl⟩; exact ⟨h + q.1, q.2, rfl⟩

/-- Pure arithmetic reduction for the `k = m + 1` case of Lemma 2 (`dt1`). -/
private theorem dt1_arith_step {h i j : ℕ} (hh1 : 1 ≤ h) (hi : i < 2 * h) (hj : j < 2 * h) :
    (if i < h then
      if j < h then
        2 * (2 * h) ^ 2 + (6 * tempCount h + 2 * (h ^ 2 - 1 - (i * h + j))) + (2 * h) ^ 2
      else
        (2 * h) ^ 2 / 2 + (2 * h) ^ 2 +
          (4 * tempCount h + 2 * (h ^ 2 - 1 - (i * h + (j - h)))) +
          (3 * h ^ 2 + (i + 1) * h)
    else if j < h then
      (2 * h) ^ 2 / 2 + (2 * h) ^ 2 / 2 +
        (2 * tempCount h + 2 * (h ^ 2 - 1 - ((i - h) * h + j))) + (2 * h) ^ 2
    else
      2 * (h ^ 2 - 1 - ((i - h) * h + (j - h))) + (3 * h ^ 2 + (i - h + 1) * h)) +
      rmmDataSize (2 * h) + (i * (2 * h) + j) = dt1 (2 * h) i j := by
  rw [dt1_two_mul hh1]
  dsimp only
  rw [dt1D1_two_mul hh1, dt1D2_two_mul hh1, rmmDataSize_eq (by omega)]
  have hT : tempCount h = h ^ 2 * (2 * h - 1) := rfl
  rw [hT]
  have h1 : 1 ≤ 2 * h := by omega
  have h2 : 2 ≤ 28 * h ^ 3 + 12 * h ^ 2 := by nlinarith
  have h3 : 2 ≤ 24 * h ^ 3 + 12 * h ^ 2 + h := by nlinarith
  have h4 : (2 * h) ^ 2 / 2 = 2 * h ^ 2 := by
    have : (2 * h) ^ 2 = 2 * (2 * h ^ 2) := by ring
    rw [this, Nat.mul_div_right _ (by omega)]
  rw [h4]
  have h5 : 1 ≤ h ^ 2 := by nlinarith
  have hlt_sq : ∀ {a b : ℕ}, a < h → b < h → a * h + b ≤ h ^ 2 - 1 := fun {a b} ha hb ↦ by
    have hlt : a * h + b < h ^ 2 := by nlinarith
    omega
  by_cases hih : i < h <;> by_cases hjh : j < h <;> simp only [hih, hjh, ↓reduceIte]
  · have hle1 := hlt_sq hih hjh
    have h6 : j ≤ 28 * h ^ 3 + 12 * h ^ 2 - 2 := by zify [h2]; nlinarith
    zify [h1, h2, h5, hle1, h6]; ring
  · have hj' : j - h < h := by omega
    have hle1 := hlt_sq hih hj'
    have h6 : h ^ 2 ≤ 24 * h ^ 3 + 12 * h ^ 2 + h - 2 + (i + 1) * h := by zify [h3]; nlinarith
    have h7 : j - h ≤ 24 * h ^ 3 + 12 * h ^ 2 + h - 2 + (i + 1) * h - h ^ 2 := by
      zify [h3, h6]; nlinarith
    have hjge : h ≤ j := by omega
    zify [h1, h3, h5, hle1, h6, h7, hjge]; ring
  · have hi' : i - h < h := by omega
    have hle1 := hlt_sq hi' hjh
    have h6 : 2 * h ^ 2 ≤ (2 * h) ^ 3 := by nlinarith
    have h7 : (2 * h) ^ 3 - 2 * h ^ 2 ≤ 28 * h ^ 3 + 12 * h ^ 2 - 2 := by zify [h2, h6]; nlinarith
    have h8 : j ≤ 28 * h ^ 3 + 12 * h ^ 2 - 2 - ((2 * h) ^ 3 - 2 * h ^ 2) := by
      zify [h2, h6, h7]; nlinarith
    have hige : h ≤ i := by omega
    zify [h1, h2, h5, hle1, h6, h7, h8, hige]; ring
  · have hi' : i - h < h := by omega
    have hj' : j - h < h := by omega
    have hle1 := hlt_sq hi' hj'
    have h6 : (2 * h) ^ 3 ≤ 24 * h ^ 3 + 12 * h ^ 2 + h - 2 := by zify [h3]; nlinarith
    have h7 : h ^ 2 ≤ 24 * h ^ 3 + 12 * h ^ 2 + h - 2 - (2 * h) ^ 3 + (i - h + 1) * h := by
      zify [h3, h6]; nlinarith
    have h8 : j - h ≤
        24 * h ^ 3 + 12 * h ^ 2 + h - 2 - (2 * h) ^ 3 + (i - h + 1) * h - h ^ 2 := by
      zify [h3, h6, h7]; nlinarith
    have hige : h ≤ i := by omega
    have hjge : h ≤ j := by omega
    zify [h1, h3, h5, hle1, h6, h7, h8, hige, hjge]; ring

/-- Pure arithmetic reduction for the `k = m + 1` case of Lemma 3 (`dt2Exact`). -/
private theorem dt2_arith_step {h i j : ℕ} (hh1 : 1 ≤ h) (hi : i < 2 * h) (hj : j < 2 * h) :
    (if i < h then
      if j < h then
        2 * (2 * h) ^ 2 + (6 * tempCount h + 2 * (h ^ 2 - 1 - (i * h + j))) + (2 * h) ^ 2
      else
        (2 * h) ^ 2 / 2 + (2 * h) ^ 2 +
          (4 * tempCount h + 2 * (h ^ 2 - 1 - (i * h + (j - h)))) +
          (3 * h ^ 2 + (i + 1) * h)
    else if j < h then
      (2 * h) ^ 2 / 2 + (2 * h) ^ 2 / 2 +
        (2 * tempCount h + 2 * (h ^ 2 - 1 - ((i - h) * h + j))) + (2 * h) ^ 2
    else
      2 * (h ^ 2 - 1 - ((i - h) * h + (j - h))) + (3 * h ^ 2 + (i - h + 1) * h)) +
      (i * (2 * h) + j + 1) + (i * (2 * h) + j) = dt2Exact (2 * h) i j := by
  rw [dt2Exact_two_mul hh1]
  dsimp only
  rw [dt2D3_two_mul hh1, dt2D4Exact_two_mul]
  have hT : tempCount h = h ^ 2 * (2 * h - 1) := rfl
  rw [hT]
  have h1 : 1 ≤ 2 * h := by omega
  have h2 : 1 ≤ 12 * h ^ 3 + 8 * h ^ 2 := by nlinarith
  have h3 : 1 ≤ 8 * h ^ 3 + 7 * h ^ 2 + 3 * h := by nlinarith
  have h4 : (2 * h) ^ 2 / 2 = 2 * h ^ 2 := by
    have : (2 * h) ^ 2 = 2 * (2 * h ^ 2) := by ring
    rw [this, Nat.mul_div_right _ (by omega)]
  rw [h4]
  have h5 : 1 ≤ h ^ 2 := by nlinarith
  have hlt_sq : ∀ {a b : ℕ}, a < h → b < h → a * h + b ≤ h ^ 2 - 1 := fun {a b} ha hb ↦ by
    have hlt : a * h + b < h ^ 2 := by nlinarith
    omega
  by_cases hih : i < h <;> by_cases hjh : j < h <;> simp only [hih, hjh, ↓reduceIte]
  · have hle1 := hlt_sq hih hjh
    zify [h1, h2, h5, hle1]; ring
  · have hj' : j - h < h := by omega
    have hle1 := hlt_sq hih hj'
    have hjge : h ≤ j := by omega
    zify [h1, h3, h5, hle1, hjge]; ring
  · have hi' : i - h < h := by omega
    have hle1 := hlt_sq hi' hjh
    have h6 : (2 * h) ^ 2 ≤ (2 * h) ^ 3 := by nlinarith
    have h7 : (2 * h) ^ 3 - (2 * h) ^ 2 ≤ 12 * h ^ 3 + 8 * h ^ 2 - 1 := by zify [h2, h6]; nlinarith
    have hige : h ≤ i := by omega
    zify [h1, h2, h5, hle1, h6, h7, hige]; ring
  · have hi' : i - h < h := by omega
    have hj' : j - h < h := by omega
    have hle1 := hlt_sq hi' hj'
    have h6 : 2 * h ^ 2 ≤ (2 * h) ^ 3 := by nlinarith
    have h7 : (2 * h) ^ 3 - 2 * h ^ 2 ≤ 8 * h ^ 3 + 7 * h ^ 2 + 3 * h - 1 := by
      zify [h3, h6]; nlinarith
    have hige : h ≤ i := by omega
    have hjge : h ≤ j := by omega
    zify [h1, h3, h5, hle1, h6, h7, hige, hjge]; ring

/-- **Lemma 2 (`lemma:temp1`, `main.tex:349-374`, repaired)**: exact reuse distance of entry
`(i, j)` of the first-child temporary matrix `T[0]` when read in `rmmAddLoop [0] [1] [] 0 0 (2^k)`
equals `dt1 (2^k) i j` for all `k : ℕ` and `i, j < 2^k`. -/
theorem rmm_temp_first_eq_dt1 (k : ℕ) {i j : ℕ} (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
    let C0 := rmmCall k [0] 0 0 0 0
    let C1 := rmmCall k [1] 0 (2 ^ k) (2 ^ k) 0
    let Add01 := rmmAddLoop [0] [1] [] 0 0 (2 ^ k)
    let x := RmmAddr.T [0] i j
    (insert x ((suffixFromLast (C0 ++ C1) x).toFinset ∪
        (prefixBeforeFirst Add01 x).toFinset)).card =
      dt1 (2 ^ k) i j := by
  intro C0 C1 Add01 x
  cases k with
  | zero =>
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0 hj0
    dsimp only [C0, C1, Add01, x]
    rw [pow_zero, rmmCall_zero, rmmCall_zero, rmmAddLoop_one, dt1_one]
    simp [suffixFromLast_eq_reverse_prefixBeforeFirst, prefixBeforeFirst_cons]
  | succ m =>
    let N := 2 ^ (m + 1)
    let h := 2 ^ m
    have hN : N = 2 * h := by dsimp only [N, h]; ring
    have hh1 : 1 ≤ h := Nat.one_le_two_pow
    have hnotC1 : x ∉ C1 := by
      intro hmem
      rw [← List.mem_toFinset, rmmCall_toFinset_eq] at hmem
      simp only [Finset.mem_union] at hmem
      rcases hmem with (hA | hB) | hT
      · rcases mem_rmmBlockA.mp hA with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
      · rcases mem_rmmBlockB.mp hB with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
      · rcases mem_rmmTempSet_prefix hT with ⟨_, _, _, hEq⟩
        simp only [x, RmmAddr.T.injEq] at hEq
        have := congrArg List.head? hEq.1
        simp at this
    rw [suffixFromLast_append_of_notMem_right hnotC1,
      prefixBeforeFirst_addLoop_T1 (by decide) (by decide) hi hj]
    have haddPre : (addLoopPre [0] [1] [] 0 0 N i j).toFinset =
        rowMajorLtSet [0] N i j ∪ rowMajorLtSet [1] N i j ∪ rowMajorLtSet [] N i j := by
      ext y
      simp only [List.mem_toFinset, mem_addLoopPre, Finset.mem_union, mem_rowMajorLtSet]
      constructor
      · rintro ⟨r, c, hord, rfl | rfl | rfl⟩
        · left; left; exact ⟨r, by omega, c, by omega, by omega, rfl⟩
        · left; right; exact ⟨r, by omega, c, by omega, by omega, rfl⟩
        · right; exact ⟨r, by omega, c, by omega, by omega, by simp⟩
      · rintro ((⟨r, hr, c, hc, hord, rfl⟩ | ⟨r, hr, c, hc, hord, rfl⟩) |
          ⟨r, hr, c, hc, hord, rfl⟩)
        · exact ⟨r, c, by omega, Or.inl rfl⟩
        · exact ⟨r, c, by omega, Or.inr (Or.inl rfl)⟩
        · exact ⟨r, c, by omega, Or.inr (Or.inr (by simp))⟩
    have hlt_sub_C1 : rowMajorLtSet [1] N i j ⊆ C1.toFinset := by
      intro y hy
      rcases mem_rowMajorLtSet.mp hy with ⟨r, hr, c, hc, _, rfl⟩
      rw [rmmCall_toFinset_eq]
      exact Finset.mem_union_right _
        (rmmOutSet_subset_rmmTempSet (m + 1) [1] (mem_rmmOutSet.mpr ⟨r, hr, c, hc, rfl⟩))
    have hle_eq : insert x (rowMajorLtSet [0] N i j) = rowMajorLeSet [0] N i j := by
      ext y
      simp only [Finset.mem_insert, mem_rowMajorLtSet, mem_rowMajorLeSet, x]
      constructor
      · rintro (rfl | ⟨r, hr, c, hc, hord, rfl⟩)
        · exact ⟨i, hi, j, hj, Or.inr ⟨rfl, le_refl _⟩, rfl⟩
        · exact ⟨r, hr, c, hc, by omega, rfl⟩
      · rintro ⟨r, hr, c, hc, hord, rfl⟩
        by_cases hEq : r = i ∧ c = j
        · left; rw [hEq.1, hEq.2]
        · right; exact ⟨r, hr, c, hc, by omega, rfl⟩
    have hunion :
        insert x ((suffixFromLast C0 x ++ C1).toFinset ∪
          (addLoopPre [0] [1] [] 0 0 N i j).toFinset) =
        ((suffixFromLast C0 x).toFinset ∪ rowMajorLeSet [0] N i j) ∪
          C1.toFinset ∪ rowMajorLtSet [] N i j := by
      rw [List.toFinset_append, haddPre]
      have hC1_abs := Finset.union_eq_left.mpr hlt_sub_C1
      calc insert x (((suffixFromLast C0 x).toFinset ∪ C1.toFinset) ∪
              (rowMajorLtSet [0] N i j ∪ rowMajorLtSet [1] N i j ∪ rowMajorLtSet [] N i j))
          = ((suffixFromLast C0 x).toFinset ∪ insert x (rowMajorLtSet [0] N i j)) ∪
              (C1.toFinset ∪ rowMajorLtSet [1] N i j) ∪ rowMajorLtSet [] N i j := by
            rw [Finset.insert_eq, Finset.insert_eq]; ac_rfl
        _ = _ := by rw [hle_eq, hC1_abs]
    rw [hunion]
    have hsuf_sub_C0 : (suffixFromLast C0 x).toFinset ⊆ C0.toFinset := by
      intro y hy
      rw [List.mem_toFinset] at hy ⊢
      have hxC0 : x ∈ C0 := by
        rw [← List.mem_toFinset, rmmCall_toFinset_eq]
        exact Finset.mem_union_right _
          (rmmOutSet_subset_rmmTempSet (m + 1) [0] (mem_rmmOutSet.mpr ⟨i, hi, j, hj, rfl⟩))
      rcases suffixFromLast_spec hxC0 with ⟨pre, hC0, _⟩
      rw [hC0]; simp [hy]
    have hdisj_C0_C1 : Disjoint C0.toFinset C1.toFinset := by
      rw [rmmCall_toFinset_eq, rmmCall_toFinset_eq, Finset.disjoint_left]
      intro y hy0 hy1
      simp only [Finset.mem_union] at hy0 hy1
      rcases hy0 with (hA0 | hB0) | hT0 <;> rcases hy1 with (hA1 | hB1) | hT1
      · rcases mem_rmmBlockA.mp hA0 with ⟨_, _, c₀, hc₀, rfl⟩
        rcases mem_rmmBlockA.mp hA1 with ⟨_, _, c₁, _, hEq⟩
        simp only [RmmAddr.A.injEq] at hEq; omega
      · exact Finset.disjoint_left.mp rmmBlockA_disjoint_B hA0 hB1
      · exact Finset.disjoint_left.mp rmmBlockA_disjoint_tempSet hA0 hT1
      · exact Finset.disjoint_left.mp rmmBlockA_disjoint_B hA1 hB0
      · rcases mem_rmmBlockB.mp hB0 with ⟨r₀, hr₀, _, _, rfl⟩
        rcases mem_rmmBlockB.mp hB1 with ⟨r₁, _, _, _, hEq⟩
        simp only [RmmAddr.B.injEq] at hEq; omega
      · exact Finset.disjoint_left.mp rmmBlockB_disjoint_tempSet hB0 hT1
      · exact Finset.disjoint_left.mp rmmBlockA_disjoint_tempSet hA1 hT0
      · exact Finset.disjoint_left.mp rmmBlockB_disjoint_tempSet hB1 hT0
      · exact Finset.disjoint_left.mp (rmmTempSet_disjoint_siblings (path := []) (by decide))
          hT0 hT1
    have hdisj1 : Disjoint ((suffixFromLast C0 x).toFinset ∪ rowMajorLeSet [0] N i j)
        C1.toFinset := by
      refine Finset.disjoint_union_left.mpr ⟨Disjoint.mono_left hsuf_sub_C0 hdisj_C0_C1, ?_⟩
      refine Disjoint.mono_left ?_ hdisj_C0_C1
      intro y hy
      rcases mem_rowMajorLeSet.mp hy with ⟨r, hr, c, hc, _, rfl⟩
      rw [rmmCall_toFinset_eq]
      exact Finset.mem_union_right _
        (rmmOutSet_subset_rmmTempSet (m + 1) [0] (mem_rmmOutSet.mpr ⟨r, hr, c, hc, rfl⟩))
    have hdisj2 : Disjoint (((suffixFromLast C0 x).toFinset ∪ rowMajorLeSet [0] N i j) ∪
        C1.toFinset) (rowMajorLtSet [] N i j) := by
      have hroot_disj : ∀ (c : Fin 8) (ar ac br bc : ℕ),
          Disjoint (rmmCall (m + 1) [c] ar ac br bc).toFinset (rowMajorLtSet [] N i j) := by
        intro c ar ac br bc
        rw [rmmCall_toFinset_eq, Finset.disjoint_left]
        intro y hy1 hy2
        rcases mem_rowMajorLtSet.mp hy2 with ⟨_, _, _, _, _, rfl⟩
        simp only [Finset.mem_union] at hy1
        rcases hy1 with (hA | hB) | hT
        · rcases mem_rmmBlockA.mp hA with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
        · rcases mem_rmmBlockB.mp hB with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
        · rcases mem_rmmTempSet_prefix hT with ⟨_, _, _, hEq⟩
          simp only [RmmAddr.T.injEq] at hEq
          have := congrArg List.length hEq.1; simp at this
      refine Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Disjoint.mono_left hsuf_sub_C0 (hroot_disj 0 0 0 0 0), ?_⟩, hroot_disj 1 0 N N 0⟩
      refine Finset.disjoint_left.mpr fun y h1 h2 ↦ ?_
      rcases mem_rowMajorLeSet.mp h1 with ⟨_, _, _, _, _, rfl⟩
      rcases mem_rowMajorLtSet.mp h2 with ⟨_, _, _, _, _, hEq⟩
      simp only [RmmAddr.T.injEq] at hEq
      have := congrArg List.length hEq.1; simp at this
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      rmmCall_toFinset_card, rowMajorLtSet_card hi hj,
      rmmCall_suffix_union_rowMajorLe_card m [0] hi hj]
    have h2N : 2 ^ (m + 1) = 2 * h := hN
    have h2m : 2 ^ m = h := rfl
    rw [h2N, h2m]
    exact dt1_arith_step hh1 (by omega) (by omega)

/-- **Lemma 3 (`lemma:temp2`, `main.tex:375-400`)**: exact reuse distance of entry `(i, j)` of
the second-child temporary matrix `T[1]` when read in `rmmAddLoop [0] [1] [] 0 0 (2^k)` equals
`dt2Exact (2^k) i j` for all `k : ℕ` and `i, j < 2^k`. -/
theorem rmm_temp_second_eq_dt2 (k : ℕ) {i j : ℕ} (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
    let C0 := rmmCall k [0] 0 0 0 0
    let C1 := rmmCall k [1] 0 (2 ^ k) (2 ^ k) 0
    let Add01 := rmmAddLoop [0] [1] [] 0 0 (2 ^ k)
    let x := RmmAddr.T [1] i j
    (insert x ((suffixFromLast (C0 ++ C1) x).toFinset ∪
        (prefixBeforeFirst Add01 x).toFinset)).card =
      dt2Exact (2 ^ k) i j := by
  intro C0 C1 Add01 x
  cases k with
  | zero =>
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0 hj0
    dsimp only [C0, C1, Add01, x]
    rw [pow_zero, rmmCall_zero, rmmCall_zero, rmmAddLoop_one, dt2Exact_one]
    simp [suffixFromLast_eq_reverse_prefixBeforeFirst, prefixBeforeFirst_cons]
  | succ m =>
    let N := 2 ^ (m + 1)
    let h := 2 ^ m
    have hN : N = 2 * h := by dsimp only [N, h]; ring
    have hh1 : 1 ≤ h := Nat.one_le_two_pow
    have hmemC1 : x ∈ C1 := by
      rw [← List.mem_toFinset, rmmCall_toFinset_eq]
      exact Finset.mem_union_right _
        (rmmOutSet_subset_rmmTempSet (m + 1) [1] (mem_rmmOutSet.mpr ⟨i, hi, j, hj, rfl⟩))
    rw [suffixFromLast_append_of_mem_right hmemC1,
      prefixBeforeFirst_addLoop_T2 (by decide) (by decide) hi hj]
    have haddPre : (addLoopPre [0] [1] [] 0 0 N i j ++ [RmmAddr.T [0] i j]).toFinset =
        rowMajorLeSet [0] N i j ∪ rowMajorLtSet [1] N i j ∪ rowMajorLtSet [] N i j := by
      ext y
      simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
        Finset.mem_insert, Finset.notMem_empty, or_false, List.mem_toFinset, mem_addLoopPre,
        mem_rowMajorLeSet, mem_rowMajorLtSet]
      constructor
      · rintro (⟨r, c, hord, rfl | rfl | rfl⟩ | rfl)
        · left; left; exact ⟨r, by omega, c, by omega, by omega, rfl⟩
        · left; right; exact ⟨r, by omega, c, by omega, by omega, rfl⟩
        · right; exact ⟨r, by omega, c, by omega, by omega, by simp⟩
        · left; left; exact ⟨i, hi, j, hj, Or.inr ⟨rfl, le_refl _⟩, rfl⟩
      · rintro ((⟨r, hr, c, hc, hord, rfl⟩ | ⟨r, hr, c, hc, hord, rfl⟩) |
          ⟨r, hr, c, hc, hord, rfl⟩)
        · by_cases hEq : r = i ∧ c = j
          · right; rw [hEq.1, hEq.2]
          · left; exact ⟨r, c, by omega, Or.inl rfl⟩
        · left; exact ⟨r, c, by omega, Or.inr (Or.inl rfl)⟩
        · left; exact ⟨r, c, by omega, Or.inr (Or.inr (by simp))⟩
    have hle_eq : insert x (rowMajorLtSet [1] N i j) = rowMajorLeSet [1] N i j := by
      ext y
      simp only [Finset.mem_insert, mem_rowMajorLtSet, mem_rowMajorLeSet, x]
      constructor
      · rintro (rfl | ⟨r, hr, c, hc, hord, rfl⟩)
        · exact ⟨i, hi, j, hj, Or.inr ⟨rfl, le_refl _⟩, rfl⟩
        · exact ⟨r, hr, c, hc, by omega, rfl⟩
      · rintro ⟨r, hr, c, hc, hord, rfl⟩
        by_cases hEq : r = i ∧ c = j
        · left; rw [hEq.1, hEq.2]
        · right; exact ⟨r, hr, c, hc, by omega, rfl⟩
    have hunion :
        insert x ((suffixFromLast C1 x).toFinset ∪
          (addLoopPre [0] [1] [] 0 0 N i j ++ [RmmAddr.T [0] i j]).toFinset) =
        ((suffixFromLast C1 x).toFinset ∪ rowMajorLeSet [1] N i j) ∪
          rowMajorLeSet [0] N i j ∪ rowMajorLtSet [] N i j := by
      rw [haddPre]
      calc insert x ((suffixFromLast C1 x).toFinset ∪
              (rowMajorLeSet [0] N i j ∪ rowMajorLtSet [1] N i j ∪ rowMajorLtSet [] N i j))
          = ((suffixFromLast C1 x).toFinset ∪ insert x (rowMajorLtSet [1] N i j)) ∪
              rowMajorLeSet [0] N i j ∪ rowMajorLtSet [] N i j := by
            rw [Finset.insert_eq, Finset.insert_eq]; ac_rfl
        _ = _ := by rw [hle_eq]
    rw [hunion]
    have hsuf_sub_C1 : (suffixFromLast C1 x).toFinset ⊆ C1.toFinset := by
      intro y hy
      rw [List.mem_toFinset] at hy ⊢
      rcases suffixFromLast_spec hmemC1 with ⟨pre, hC1, _⟩
      rw [hC1]; simp [hy]
    have hC1_disj_p0 : Disjoint C1.toFinset (rowMajorLeSet [0] N i j) := by
      rw [rmmCall_toFinset_eq, Finset.disjoint_left]
      intro y hy1 hy0
      rcases mem_rowMajorLeSet.mp hy0 with ⟨_, _, _, _, _, rfl⟩
      simp only [Finset.mem_union] at hy1
      rcases hy1 with (hA | hB) | hT
      · rcases mem_rmmBlockA.mp hA with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
      · rcases mem_rmmBlockB.mp hB with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
      · rcases mem_rmmTempSet_prefix hT with ⟨_, _, _, hEq⟩
        simp only [RmmAddr.T.injEq] at hEq
        have := congrArg List.head? hEq.1; simp at this
    have hC1_disj_root : Disjoint C1.toFinset (rowMajorLtSet [] N i j) := by
      rw [rmmCall_toFinset_eq, Finset.disjoint_left]
      intro y hy1 hy0
      rcases mem_rowMajorLtSet.mp hy0 with ⟨_, _, _, _, _, rfl⟩
      simp only [Finset.mem_union] at hy1
      rcases hy1 with (hA | hB) | hT
      · rcases mem_rmmBlockA.mp hA with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
      · rcases mem_rmmBlockB.mp hB with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
      · rcases mem_rmmTempSet_prefix hT with ⟨_, _, _, hEq⟩
        simp only [RmmAddr.T.injEq] at hEq
        have := congrArg List.length hEq.1; simp at this
    have hd_1_0 : Disjoint (rowMajorLeSet [1] N i j) (rowMajorLeSet [0] N i j) :=
      Finset.disjoint_left.mpr fun y h1 h0 ↦ by
        rcases mem_rowMajorLeSet.mp h1 with ⟨_, _, _, _, _, rfl⟩
        rcases mem_rowMajorLeSet.mp h0 with ⟨_, _, _, _, _, hEq⟩
        simp only [RmmAddr.T.injEq, List.cons.injEq] at hEq
        exact absurd hEq.1.1 (by decide)
    have hd_1_r : Disjoint (rowMajorLeSet [1] N i j) (rowMajorLtSet [] N i j) :=
      Finset.disjoint_left.mpr fun y h1 h0 ↦ by
        rcases mem_rowMajorLeSet.mp h1 with ⟨_, _, _, _, _, rfl⟩
        rcases mem_rowMajorLtSet.mp h0 with ⟨_, _, _, _, _, hEq⟩
        simp only [RmmAddr.T.injEq] at hEq
        have := congrArg List.length hEq.1; simp at this
    have hd_0_r : Disjoint (rowMajorLeSet [0] N i j) (rowMajorLtSet [] N i j) :=
      Finset.disjoint_left.mpr fun y h1 h0 ↦ by
        rcases mem_rowMajorLeSet.mp h1 with ⟨_, _, _, _, _, rfl⟩
        rcases mem_rowMajorLtSet.mp h0 with ⟨_, _, _, _, _, hEq⟩
        simp only [RmmAddr.T.injEq] at hEq
        have := congrArg List.length hEq.1; simp at this
    have hdisj1 : Disjoint ((suffixFromLast C1 x).toFinset ∪ rowMajorLeSet [1] N i j)
        (rowMajorLeSet [0] N i j) :=
      Finset.disjoint_union_left.mpr ⟨Disjoint.mono_left hsuf_sub_C1 hC1_disj_p0, hd_1_0⟩
    have hdisj2 : Disjoint (((suffixFromLast C1 x).toFinset ∪ rowMajorLeSet [1] N i j) ∪
        rowMajorLeSet [0] N i j) (rowMajorLtSet [] N i j) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨Disjoint.mono_left hsuf_sub_C1 hC1_disj_root, hd_1_r⟩,
          hd_0_r⟩
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      rowMajorLeSet_card hi hj, rowMajorLtSet_card hi hj]
    have hC1_shift : C1 = (rmmCall (m + 1) [1] 0 0 0 0).map (rmmShift [] 0 N N 0) := by
      dsimp only [C1]
      rw [rmmCall_eq_map_rmmTrace (m + 1) [1] 0 N N 0,
        rmmCall_eq_map_rmmTrace (m + 1) [1] 0 0 0 0, List.map_map]
      apply List.map_congr_left
      intro y _; cases y <;> simp [N]
    have hx_shift : x = rmmShift [] 0 N N 0 x := by simp [x]
    have hle_shift : rowMajorLeSet [1] N i j =
        (rowMajorLeSet [1] N i j).image (rmmShift [] 0 N N 0) := by
      ext y
      simp only [Finset.mem_image, mem_rowMajorLeSet]
      constructor
      · rintro ⟨r, hr, c, hc, hord, rfl⟩
        exact ⟨RmmAddr.T [1] r c, ⟨r, hr, c, hc, hord, rfl⟩, by simp⟩
      · rintro ⟨_, ⟨r, hr, c, hc, hord, rfl⟩, rfl⟩
        exact ⟨r, hr, c, hc, hord, by simp⟩
    have hcard_C1 :
        ((suffixFromLast C1 x).toFinset ∪ rowMajorLeSet [1] N i j).card =
        ((suffixFromLast (rmmCall (m + 1) [1] 0 0 0 0) x).toFinset ∪
          rowMajorLeSet [1] N i j).card := by
      conv_lhs => rw [hC1_shift, hx_shift, hle_shift]
      rw [suffixFromLast_map (rmmShift_injective ..), list_toFinset_map, ← Finset.image_union]
      exact Finset.card_image_of_injective _ (rmmShift_injective ..)
    rw [hcard_C1, rmmCall_suffix_union_rowMajorLe_card m [1] hi hj]
    have h2N : 2 ^ (m + 1) = 2 * h := hN
    have h2m : 2 ^ m = h := rfl
    rw [h2N, h2m]
    exact dt2_arith_step hh1 (by omega) (by omega)

/-- Combined cross-reuse multiset of `rmmAddLoop [0] [1] [] 0 0 (2^k)` after `C0 ++ C1`:
equals `msT1(2^k) + msT2(2^k)` (Lemmas 2 and 3). -/
theorem rmm_add_crossReuseMultiset (k : ℕ) :
    crossReuseMultiset
        (rmmCall k [0] 0 0 0 0 ++ rmmCall k [1] 0 (2 ^ k) (2 ^ k) 0)
        (rmmAddLoop [0] [1] [] 0 0 (2 ^ k)) =
      ((Finset.range (2 ^ k) ×ˢ Finset.range (2 ^ k)).val.map fun p ↦ dt1 (2 ^ k) p.1 p.2) +
      ((Finset.range (2 ^ k) ×ˢ Finset.range (2 ^ k)).val.map
        fun p ↦ dt2Exact (2 ^ k) p.1 p.2) := by
  let C0 := rmmCall k [0] 0 0 0 0
  let C1 := rmmCall k [1] 0 (2 ^ k) (2 ^ k) 0
  let Add01 := rmmAddLoop [0] [1] [] 0 0 (2 ^ k)
  rw [crossReuseMultiset_eq_map]
  have hinter : (C0 ++ C1).toFinset ∩ Add01.toFinset =
      rmmOutSet [0] (2 ^ k) ∪ rmmOutSet [1] (2 ^ k) := by
    ext y
    simp only [C0, C1, Add01, Finset.mem_inter, List.toFinset_append, rmmCall_toFinset_eq,
      rmmAddLoop_toFinset, Finset.mem_union]
    have hsub0 := rmmOutSet_subset_rmmTempSet k [0]
    have hsub1 := rmmOutSet_subset_rmmTempSet k [1]
    constructor
    · rintro ⟨hyL, (h0 | h1) | hroot⟩
      · exact Or.inl h0
      · exact Or.inr h1
      · exfalso
        rcases mem_rmmOutSetOff.mp hroot with ⟨_, _, _, _, rfl⟩
        rcases hyL with ((hA | hB) | hT) | ((hA | hB) | hT)
        · rcases mem_rmmBlockA.mp hA with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
        · rcases mem_rmmBlockB.mp hB with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
        · rcases mem_rmmTempSet_prefix hT with ⟨_, _, _, hEq⟩
          simp only [RmmAddr.T.injEq] at hEq
          have := congrArg List.length hEq.1; simp at this
        · rcases mem_rmmBlockA.mp hA with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
        · rcases mem_rmmBlockB.mp hB with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
        · rcases mem_rmmTempSet_prefix hT with ⟨_, _, _, hEq⟩
          simp only [RmmAddr.T.injEq] at hEq
          have := congrArg List.length hEq.1; simp at this
    · rintro (h0 | h1)
      · exact ⟨Or.inl (Or.inr (hsub0 h0)), Or.inl (Or.inl h0)⟩
      · exact ⟨Or.inr (Or.inr (hsub1 h1)), Or.inl (Or.inr h1)⟩
  have hdisj : Disjoint (rmmOutSet [0] (2 ^ k)) (rmmOutSet [1] (2 ^ k)) := by
    rw [Finset.disjoint_left]
    intro y h0 h1
    rcases mem_rmmOutSet.mp h0 with ⟨_, _, _, _, rfl⟩
    rcases mem_rmmOutSet.mp h1 with ⟨_, _, _, _, hEq⟩
    simp only [RmmAddr.T.injEq, List.cons.injEq] at hEq
    exact absurd hEq.1.1 (by decide)
  rw [hinter, finset_union_val_of_disjoint hdisj, Multiset.map_add]
  congr 1
  · rw [rmmOutSet_val, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
    rw [Finset.mem_range] at hi hj
    simpa [Function.comp_apply] using rmm_temp_first_eq_dt1 k hi hj
  · rw [rmmOutSet_val, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
    rw [Finset.mem_range] at hi hj
    simpa [Function.comp_apply] using rmm_temp_second_eq_dt2 k hi hj

/-- **Discrepancy witness for Lemma 2 (`main.tex:371`)**: the literal unbalanced-parenthesis
expression `2 · (T_{N/2} - 2((N/2)^2 - 1))` evaluates `d₁ = 276` at `N = 4`, disagreeing with the
actual first-child temporary reuse distance `270 = dt1 4 0 0` proved by `rmm_temp_first_eq_dt1`. -/
theorem lemma2_literal_d1_discrepancy_at_4 :
    dt1D1Literal 4 = 276 ∧ dt1 4 0 0 = 270 ∧ dt1D1Literal 4 ≠ dt1 4 0 0 := by
  refine ⟨by decide, by decide, by decide⟩

end RmmDt1Dt2

end Papers.arxiv_2203_02536
