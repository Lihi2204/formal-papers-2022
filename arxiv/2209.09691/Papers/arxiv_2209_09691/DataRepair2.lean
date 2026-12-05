module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Shi, Zhengyi Jiang, Zhongyi Huang, Bo
   Bai, Hanxu Hou, "Two Piggybacking Codes with Flexible Sub-Packetization to Achieve Lower
   Repair Bandwidth", arXiv:2209.09691 (v1), https://arxiv.org/abs/2209.09691. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09691.Repair2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Data-Node Linear Repair for `\mathcal{C}_2(n, k, s \cdot r, L)`

This module formalizes Section V.A of Shi, Jiang, Huang, Bai, and Hou (`arXiv:2209.09691v1`),
proving that every systematic data node `t` (`t.1 < k`) of the second piggybacking code
`\mathcal{C}_2(n, k, s \cdot r, L)` is linearly exact-repairable with exact download
`data2RepairBandwidth n k s L hs2 hsr hL1 t ht`, and verifying all eight data-node repair
bandwidths (`80, 80, 80, 80, 90, 86, 86, 90`) of Example 5 (`\mathcal{C}_2(12, 8, 16, 2)`).

## Main declarations

* `Papers.arxiv_2209_09691.offDiagSwap`:
  involution swapping off-diagonal slot `(x, i)` with its symmetric partner `(i, x)` for
  inverting the `2 × 2` parity transformation `fDoublePrime2`.
* `Papers.arxiv_2209_09691.data2SlotSet`,
  `Papers.arxiv_2209_09691.data2ClosureSet`,
  `Papers.arxiv_2209_09691.data2RepairBandwidth`:
  Protect-Symbol slot set `J(t)`, symmetric closure `\widetilde{J}(t) = J(t) \cup swap(J(t))`,
  and exact data-node download count `k (u + 1) r + |\widetilde{J}(t)| + \sum (s_{u, j} - 1)`.
* `Papers.arxiv_2209_09691.data2Node_hasLinearRepair`:
  explicit `F`-linear exact-repair scheme `TauCeti.HasLinearRepair` for any data node `t`
  (`t.1 < k`) of `code2`.
* `Papers.arxiv_2209_09691.example2_dataRepairBandwidths`:
  exact evaluation `80, 80, 80, 80, 90, 86, 86, 90` on Example 5 (`(12, 8, 4, 2)`).

## Source correspondence

* `piggyback-v9.tex`:
  * Section V.A (lines 655–694): two-step data-node repair scheme and Example 5 bandwidths.

## Formalization Notes

* Section V.A (`piggyback-v9.tex`, lines 669–673, 687): the general Step 2 prose mentions
  downloading only the parity symbols corresponding to `J(t)` and omits mentioning the
  symmetric partner parity cells `\widetilde{J}(t) \setminus J(t)` (needed to invert
  `fDoublePrime2`) as well as the surviving data symbols inside each active piggyback sum (both
  of which are explicitly downloaded in Example 5, lines 681–691, yielding the reported
  `80, 80, 80, 80, 90, 86, 86, 90` totals); line 687 prints `f'_2(\mathbf{a}_3^{(4)})` for the
  second term of `\theta_{3,2} f'_2(\mathbf{a}_3^{(4)}) + f'_3(\mathbf{a}_2^{(4)})`.
-/

public section

namespace Papers.arxiv_2209_09691

open TauCeti

/-! ### Off-diagonal partner involution and computable bandwidth formulas -/

section SlotClosure

/-- Involutive permutation on `Fin (r * (r - 1))` swapping `(x, i)` with `(i, x)`. -/
@[expose] def offDiagSwap (r : ℕ) (j : Fin (r * (r - 1))) : Fin (r * (r - 1)) :=
  offDiagIdx r (offDiagInv r j).2 (offDiagInv r j).1 (offDiagInv_ne r j).symm

/-- Defining equation for `offDiagSwap`. -/
theorem offDiagSwap_def (r : ℕ) (j : Fin (r * (r - 1))) :
    offDiagSwap r j =
      offDiagIdx r (offDiagInv r j).2 (offDiagInv r j).1 (offDiagInv_ne r j).symm := rfl

@[simp]
theorem offDiagInv_offDiagSwap (r : ℕ) (j : Fin (r * (r - 1))) :
    offDiagInv r (offDiagSwap r j) = ((offDiagInv r j).2, (offDiagInv r j).1) :=
  offDiagInv_offDiagIdx r _ _ _

@[simp]
theorem offDiagSwap_involutive (r : ℕ) (j : Fin (r * (r - 1))) :
    offDiagSwap r (offDiagSwap r j) = j := by
  simp [offDiagSwap]

/-- `offDiagSwap` has no fixed points. -/
theorem offDiagSwap_ne (r : ℕ) (j : Fin (r * (r - 1))) : offDiagSwap r j ≠ j := by
  intro h
  have h2 := congrArg (offDiagInv r) h
  rw [offDiagInv_offDiagSwap] at h2
  exact offDiagInv_ne r j (congrArg Prod.fst h2).symm

private lemma list_sum_flatMap {α β F : Type*} [AddCommMonoid F]
    (l : List α) (g : α → List β) (f : β → F) :
    ((l.flatMap g).map f).sum = (l.map fun a ↦ ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]

/-- Equivalence between `List.sum` over product `finRange`s and `Finset.sum` over product. -/
lemma list_map_product_finRange_sum {F : Type*} [AddCommMonoid F] (A B : ℕ)
    (f : Fin A × Fin B → F) :
    (((List.finRange A).product (List.finRange B)).map f).sum =
      ∑ p : Fin A × Fin B, f p := by
  change (((List.finRange A).flatMap fun a ↦
    (List.finRange B).map fun b ↦ (a, b)).map f).sum = _
  rw [list_sum_flatMap, Fintype.sum_prod_type, list_map_finRange_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [List.map_map, list_map_finRange_sum]
  rfl

/-- Computable Protect-Symbol slot index parameterized directly by `(u, q)`. -/
@[expose] def data2PiggybackIdxAux (k s r L : ℕ) (_hs2 : 2 ≤ s) (_hsr : s ≤ r)
    (u : Fin L) (q : Fin (phiSize k L u)) (ℓ' : Fin (s - (u.1 + 1))) (i' : Fin r) :
    Fin (r * (r - 1)) :=
  let blk := (s - (u.1 + 1)) * r
  let pos := q.1 * blk + (ℓ'.1 * r + i'.1)
  have hr2 : 2 ≤ r := _hs2.trans _hsr
  have hM : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
  ⟨pos % (r * (r - 1)), Nat.mod_lt pos hM⟩

private lemma data2PiggybackIdxAux_eq_diff_lt {A B M : ℕ} (hmod : A % M = B % M)
    (hAB : A ≤ B) (hdiff : B - A < M) : A = B := by
  have hM : 0 < M := Nat.zero_lt_of_lt hdiff
  have hq : A / M ≤ B / M := Nat.div_le_div_right hAB
  have h1 := Nat.div_add_mod A M
  have h2 := Nat.div_add_mod B M
  rcases eq_or_lt_of_le hq with hqe | hql
  · rw [← h1, ← h2, hqe, hmod]
  · have hmul : M * (A / M + 1) ≤ M * (B / M) := Nat.mul_le_mul_left M hql
    have hstep : M * (A / M + 1) = M * (A / M) + M := by ring
    omega

/-- For fixed `(u, q)`, `(ℓ', i') ↦ data2PiggybackIdxAux k s r L hs2 hsr u q ℓ' i'` is
injective. -/
theorem data2PiggybackIdxAux_injective {k s r L : ℕ} (hs2 : 2 ≤ s) (hsr : s ≤ r)
    (u : Fin L) (q : Fin (phiSize k L u)) :
    Function.Injective (fun p : Fin (s - (u.1 + 1)) × Fin r ↦
      data2PiggybackIdxAux k s r L hs2 hsr u q p.1 p.2) := by
  intro p₁ p₂ h
  have hv := congrArg Fin.val h
  dsimp only [data2PiggybackIdxAux] at hv
  let blk := (s - (u.1 + 1)) * r
  let x₁ := p₁.1.1 * r + p₁.2.1
  let x₂ := p₂.1.1 * r + p₂.2.1
  have hr2 : 2 ≤ r := hs2.trans hsr
  have hblk_le : blk ≤ r * (r - 1) := by
    have hsub : s - (u.1 + 1) ≤ r - 1 := by omega
    calc
      blk = (s - (u.1 + 1)) * r := rfl
      _ ≤ (r - 1) * r := Nat.mul_le_mul_right r hsub
      _ = r * (r - 1) := mul_comm _ _
  have hx₁ : x₁ < blk := by
    calc
      x₁ < p₁.1.1 * r + r := Nat.add_lt_add_left p₁.2.2 _
      _ = (p₁.1.1 + 1) * r := by ring
      _ ≤ (s - (u.1 + 1)) * r := Nat.mul_le_mul_right r p₁.1.2
  have hx₂ : x₂ < blk := by
    calc
      x₂ < p₂.1.1 * r + r := Nat.add_lt_add_left p₂.2.2 _
      _ = (p₂.1.1 + 1) * r := by ring
      _ ≤ (s - (u.1 + 1)) * r := Nat.mul_le_mul_right r p₂.1.2
  have hx_eq : x₁ = x₂ := by
    rcases le_total x₁ x₂ with hle | hle
    · have htot := data2PiggybackIdxAux_eq_diff_lt hv (Nat.add_le_add_left hle _) (by omega)
      exact Nat.add_left_cancel htot
    · have htot := data2PiggybackIdxAux_eq_diff_lt hv.symm (Nat.add_le_add_left hle _) (by omega)
      exact (Nat.add_left_cancel htot).symm
  have hr_pos : 0 < r := by omega
  have h1 : x₁ / r = p₁.1.1 := by
    dsimp [x₁]
    rw [mul_comm, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt p₁.2.2, add_zero]
  have h2 : x₂ / r = p₂.1.1 := by
    dsimp [x₂]
    rw [mul_comm, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt p₂.2.2, add_zero]
  have m1 : x₁ % r = p₁.2.1 := by
    dsimp [x₁]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p₁.2.2]
  have m2 : x₂ % r = p₂.2.1 := by
    dsimp [x₂]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p₂.2.2]
  exact Prod.ext (Fin.ext (by rw [← h1, ← h2, hx_eq])) (Fin.ext (by rw [← m1, ← m2, hx_eq]))

/-- Computable Protect-Symbol slot set `J(u, q)` in `Fin (r * (r - 1))`. -/
@[expose] def data2SlotSetAux (k s r L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ r)
    (u : Fin L) (q : Fin (phiSize k L u)) : Finset (Fin (r * (r - 1))) :=
  Finset.univ.image fun p : Fin (s - (u.1 + 1)) × Fin r ↦
    data2PiggybackIdxAux k s r L hs2 hsr u q p.1 p.2

/-- Computable symmetric closure `\widetilde{J}(u, q) = J(u, q) \cup swap(J(u, q))`. -/
@[expose] def data2ClosureSetAux (k s r L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ r)
    (u : Fin L) (q : Fin (phiSize k L u)) : Finset (Fin (r * (r - 1))) :=
  data2SlotSetAux k s r L hs2 hsr u q ∪
    (data2SlotSetAux k s r L hs2 hsr u q).image (offDiagSwap r)

/-- Defining equation for `data2ClosureSetAux`. -/
theorem data2ClosureSetAux_def (k s r L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ r)
    (u : Fin L) (q : Fin (phiSize k L u)) :
    data2ClosureSetAux k s r L hs2 hsr u q =
      data2SlotSetAux k s r L hs2 hsr u q ∪
        (data2SlotSetAux k s r L hs2 hsr u q).image (offDiagSwap r) := rfl

/-- Ordered list representation of `data2ClosureSetAux`. -/
@[expose] def data2ClosureListAux (k s r L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ r)
    (u : Fin L) (q : Fin (phiSize k L u)) : List (Fin (r * (r - 1))) :=
  (List.finRange (r * (r - 1))).filter fun j ↦
    decide (j ∈ data2SlotSetAux k s r L hs2 hsr u q ∨
      offDiagSwap r j ∈ data2SlotSetAux k s r L hs2 hsr u q)

/-- Computable data-node repair bandwidth formula indexed by `(u, q)`. -/
@[expose] def data2RepairBandwidthAux (k s r L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ r)
    (u : Fin L) (q : Fin (phiSize k L u)) : ℕ :=
  k * (u.1 + 1) * r +
    (data2ClosureSetAux k s r L hs2 hsr u q).card +
    ∑ p : Fin (s - (u.1 + 1)) × Fin r,
      (piggyback2Count k s r L u (data2PiggybackIdxAux k s r L hs2 hsr u q p.1 p.2) - 1)

/-- Defining equation for `data2RepairBandwidthAux`. -/
theorem data2RepairBandwidthAux_def (k s r L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ r)
    (u : Fin L) (q : Fin (phiSize k L u)) :
    data2RepairBandwidthAux k s r L hs2 hsr u q =
      k * (u.1 + 1) * r +
        (data2ClosureSetAux k s r L hs2 hsr u q).card +
        ∑ p : Fin (s - (u.1 + 1)) × Fin r,
          (piggyback2Count k s r L u (data2PiggybackIdxAux k s r L hs2 hsr u q p.1 p.2) - 1) :=
  rfl

/-- Cardinality of `data2SlotSetAux` equals `(s - (u.1 + 1)) * r`. -/
theorem card_data2SlotSetAux {k s r L : ℕ} (hs2 : 2 ≤ s) (hsr : s ≤ r)
    (u : Fin L) (q : Fin (phiSize k L u)) :
    (data2SlotSetAux k s r L hs2 hsr u q).card = (s - (u.1 + 1)) * r := by
  dsimp [data2SlotSetAux]
  rw [Finset.card_image_of_injective _ (data2PiggybackIdxAux_injective hs2 hsr u q),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem mem_data2ClosureListAux_iff {k s r L : ℕ} (hs2 : 2 ≤ s) (hsr : s ≤ r)
    (u : Fin L) (q : Fin (phiSize k L u)) (j : Fin (r * (r - 1))) :
    j ∈ data2ClosureListAux k s r L hs2 hsr u q ↔
      j ∈ data2ClosureSetAux k s r L hs2 hsr u q := by
  simp only [data2ClosureListAux, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, data2ClosureSetAux, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨offDiagSwap r j, h, offDiagSwap_involutive r j⟩
  · rintro (h | ⟨j', hj', rfl⟩)
    · exact Or.inl h
    · exact Or.inr (by rwa [offDiagSwap_involutive])

theorem nodup_data2ClosureListAux {k s r L : ℕ} (hs2 : 2 ≤ s) (hsr : s ≤ r)
    (u : Fin L) (q : Fin (phiSize k L u)) :
    (data2ClosureListAux k s r L hs2 hsr u q).Nodup :=
  (List.nodup_finRange _).filter _

theorem length_data2ClosureListAux {k s r L : ℕ} (hs2 : 2 ≤ s) (hsr : s ≤ r)
    (u : Fin L) (q : Fin (phiSize k L u)) :
    (data2ClosureListAux k s r L hs2 hsr u q).length =
      (data2ClosureSetAux k s r L hs2 hsr u q).card := by
  rw [← List.toFinset_card_of_nodup (nodup_data2ClosureListAux hs2 hsr u q)]
  congr 1
  ext j
  rw [List.mem_toFinset, mem_data2ClosureListAux_iff]

/-- Set `J(t)` of piggyback slots containing Protect Symbols of data node `t` (`ht : t.1 < k`). -/
@[expose] noncomputable def data2SlotSet (n k s L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) (t : Fin n) (ht : t.1 < k) : Finset (Fin ((n - k) * (n - k - 1))) :=
  let t₀ : Fin k := ⟨t.1, ht⟩
  data2SlotSetAux k s (n - k) L hs2 hsr (phiPartOf hL1 t₀)
    (localIndexOf (mem_phiSet_phiPartOf hL1 t₀))

/-- Symmetric closure `\widetilde{J}(t) = J(t) \cup swap(J(t))` of parity slots in block
`s - (u + 1)` downloaded when repairing data node `t`. -/
@[expose] noncomputable def data2ClosureSet (n k s L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) (t : Fin n) (ht : t.1 < k) : Finset (Fin ((n - k) * (n - k - 1))) :=
  let t₀ : Fin k := ⟨t.1, ht⟩
  data2ClosureSetAux k s (n - k) L hs2 hsr (phiPartOf hL1 t₀)
    (localIndexOf (mem_phiSet_phiPartOf hL1 t₀))

/-- Ordered list of slots in `data2ClosureSet`. -/
@[expose] noncomputable def data2ClosureList (n k s L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) (t : Fin n) (ht : t.1 < k) : List (Fin ((n - k) * (n - k - 1))) :=
  let t₀ : Fin k := ⟨t.1, ht⟩
  data2ClosureListAux k s (n - k) L hs2 hsr (phiPartOf hL1 t₀)
    (localIndexOf (mem_phiSet_phiPartOf hL1 t₀))

/-- Exact data-node repair bandwidth `b(t)` (in field symbols) for data node `t` (`ht : t.1 < k`)
of `\mathcal{C}_2(n, k, s \cdot r, L)`. -/
@[expose] noncomputable def data2RepairBandwidth (n k s L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) (t : Fin n) (ht : t.1 < k) : ℕ :=
  let t₀ : Fin k := ⟨t.1, ht⟩
  data2RepairBandwidthAux k s (n - k) L hs2 hsr (phiPartOf hL1 t₀)
    (localIndexOf (mem_phiSet_phiPartOf hL1 t₀))

/-- Defining equation for `data2RepairBandwidth`. -/
theorem data2RepairBandwidth_def (n k s L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) (t : Fin n) (ht : t.1 < k) :
    data2RepairBandwidth n k s L hs2 hsr hL1 t ht =
      let t₀ : Fin k := ⟨t.1, ht⟩
      let u := phiPartOf hL1 t₀
      k * (u.1 + 1) * (n - k) +
        (data2ClosureSet n k s L hs2 hsr hL1 t ht).card +
        ∑ p : Fin (s - (u.1 + 1)) × Fin (n - k),
          (piggyback2Count k s (n - k) L u
            (data2PiggybackIdx n k s L hs2 hsr hL1 t ht p.1 p.2) - 1) := rfl

private lemma data2RepairBandwidthAux_congr {k s r L : ℕ} (hs2 : 2 ≤ s) (hsr : s ≤ r)
    {t₀ : Fin k} {u₁ u₂ : Fin L} (hu : u₁ = u₂)
    (h₁ : t₀ ∈ phiSet k L u₁) (h₂ : t₀ ∈ phiSet k L u₂) :
    data2RepairBandwidthAux k s r L hs2 hsr u₁ (localIndexOf h₁) =
      data2RepairBandwidthAux k s r L hs2 hsr u₂ (localIndexOf h₂) := by
  subst hu
  rfl

/-- Explicit specialization of `data2RepairBandwidth` when `⟨t.1, ht⟩ ∈ phiSet k L u`. -/
theorem data2RepairBandwidth_eq_aux {n k s L : ℕ} (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) (t : Fin n) (ht : t.1 < k) {u : Fin L}
    (hu : (⟨t.1, ht⟩ : Fin k) ∈ phiSet k L u) :
    data2RepairBandwidth n k s L hs2 hsr hL1 t ht =
      data2RepairBandwidthAux k s (n - k) L hs2 hsr u (localIndexOf hu) :=
  data2RepairBandwidthAux_congr hs2 hsr (phiPartOf_eq_of_mem hL1 hu)
    (mem_phiSet_phiPartOf hL1 ⟨t.1, ht⟩) hu

end SlotClosure

/-! ### Linear exact-repair construction for data nodes of `C₂` -/

section DataRepair2Scheme

private def findListIdx {α : Type*} [DecidableEq α] : (l : List α) → (x : α) → x ∈ l → Fin l.length
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: ys, x, hx =>
    if h : y = x then ⟨0, Nat.zero_lt_succ ys.length⟩
    else (findListIdx ys x ((List.mem_cons.mp hx).resolve_left (Ne.symm h))).succ

private lemma getElem_findListIdx {α : Type*} [DecidableEq α] :
    (l : List α) → (x : α) → (hx : x ∈ l) → l[findListIdx l x hx] = x
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: ys, x, hx => by
    dsimp [findListIdx]
    split_ifs with h
    · exact h
    · exact getElem_findListIdx ys x ((List.mem_cons.mp hx).resolve_left (Ne.symm h))

private lemma list_getElem_heq {α : Type*} {l₁ l₂ : List α} (hl : l₁ = l₂) (i : ℕ)
    (h₁ : i < l₁.length) (h₂ : i < l₂.length) : l₁[i]'h₁ = l₂[i]'h₂ := by
  subst hl
  rfl

private def evalBranchMap {F : Type*} [Field F] {V : Type*} [AddCommMonoid V] [Module F V]
    {n : ℕ} (f : Fin n → (V →ₗ[F] F)) : V →ₗ[F] (Fin n → F) where
  toFun v j := f j v
  map_add' v₁ v₂ := by ext j; exact (f j).map_add v₁ v₂
  map_smul' c v := by ext j; exact (f j).map_smul c v

private def castBlockVec {F : Type*} [Field F] {α : Type*} {n m N : ℕ} (l : List α)
    (g : α → List (Fin n × ((Fin m → F) →ₗ[F] F)))
    (hlen : ∀ i : Fin l.length, (g l[i]).length = N) (i : Fin l.length) :
    (Fin (g l[i]).length → F) →ₗ[F] (Fin N → F) where
  toFun w j := w ⟨j.1, Nat.lt_of_lt_of_eq j.2 (hlen i).symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def data2Step1Rows (n k : ℕ) (hk : k ≤ n) (t : Fin n) : List (Fin n) :=
  ((List.finRange k).map (fun d : Fin k ↦ (⟨d.1, d.2.trans_le hk⟩ : Fin n))).filter
    (fun d ↦ decide (d ≠ t))

private lemma length_data2Step1Rows {n k : ℕ} (hk : k ≤ n) {t : Fin n} (ht : t.1 < k) :
    (data2Step1Rows n k hk t).length = k - 1 := by
  dsimp [data2Step1Rows]
  rw [List.filter_map, List.length_map]
  let l := (List.finRange k).filter
    (fun d : Fin k ↦ decide ((⟨d.1, d.2.trans_le hk⟩ : Fin n) ≠ t))
  change l.length = k - 1
  have hnodup : l.Nodup := (List.nodup_finRange k).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  have hset : l.toFinset = Finset.univ.erase ⟨t.1, ht⟩ := by
    ext d
    simp only [l, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

private lemma mem_data2Step1Rows {n k : ℕ} (hk : k ≤ n) (t : Fin n)
    {x : Fin n} (hxk : x.1 < k) (hne : x ≠ t) : x ∈ data2Step1Rows n k hk t := by
  dsimp [data2Step1Rows]
  rw [List.mem_filter]
  refine ⟨?_, decide_eq_true hne⟩
  rw [List.mem_map]
  exact ⟨⟨x.1, hxk⟩, List.mem_finRange _, Fin.ext rfl⟩

private lemma mem_data2Step1Rows_ne {n k : ℕ} (hk : k ≤ n) (t : Fin n)
    {x : Fin n} (hx : x ∈ data2Step1Rows n k hk t) : x ≠ t :=
  of_decide_eq_true (List.mem_filter.mp hx).2

private def data2Step1Set (n k : ℕ) (t : Fin n) : Set (Fin n) :=
  { i : Fin n | i.1 < k + 1 ∧ i ≠ t }

private lemma ncard_data2Step1Set {n k : ℕ} (hk : k + 1 ≤ n) {t : Fin n} (ht : t.1 < k) :
    (data2Step1Set n k t).ncard = k := by
  have heq : data2Step1Set n k t = dataCoordSet n (k + 1) \ {t} := by
    ext i
    simp [data2Step1Set, dataCoordSet_def, Set.mem_sdiff, Set.mem_singleton_iff]
  have ht_sub : ({t} : Set (Fin n)) ⊆ dataCoordSet n (k + 1) := by
    rw [Set.singleton_subset_iff, mem_dataCoordSet_iff]
    omega
  rw [heq, Set.ncard_sdiff ht_sub, ncard_dataCoordSet hk, Set.ncard_singleton, Nat.add_sub_cancel]

private def data2Step1ColReqs (F : Type*) [Field F] (n k s L : ℕ)
    (hk : k ≤ n) (_hs2 : 2 ≤ s) (_hsr : s ≤ n - k) (hLs : L < s) (t : Fin n)
    (u : Fin L) (bi : Fin (u.1 + 1) × Fin (n - k)) :
    List (Fin n × ((Fin (s * (n - k)) → F) →ₗ[F] F)) :=
  let b := bi.1
  let i := bi.2
  let ℓ : Fin s := ⟨s - (u.1 + 1) + b.1, by have := u.2; have := b.2; omega⟩
  let col := col2Idx s (n - k) ℓ i
  let pRow : Fin n := ⟨k + i.1, by have := i.2; omega⟩
  (pRow, colProj F col) :: (data2Step1Rows n k hk t).map fun d ↦ (d, colProj F col)

private lemma length_data2Step1ColReqs (F : Type*) [Field F] (n k s L : ℕ)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hLs : L < s) (t : Fin n)
    (ht : t.1 < k) (u : Fin L) (bi : Fin (u.1 + 1) × Fin (n - k)) :
    (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u bi).length = k := by
  simp only [data2Step1ColReqs, List.length_cons, List.length_map,
    length_data2Step1Rows hk ht]
  omega

private noncomputable def data2Reqs1 (F : Type*) [Field F] (n k s L : ℕ)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (t : Fin n) (ht : t.1 < k) :
    List (Fin n × ((Fin (s * (n - k)) → F) →ₗ[F] F)) :=
  let u := phiPartOf hL1 (⟨t.1, ht⟩ : Fin k)
  ((List.finRange (u.1 + 1)).product (List.finRange (n - k))).flatMap
    (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u)

private noncomputable def data2Reqs2 (F : Type*) [Field F] (n k s L : ℕ)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (t : Fin n) (ht : t.1 < k) :
    List (Fin n × ((Fin (s * (n - k)) → F) →ₗ[F] F)) :=
  let u := phiPartOf hL1 (⟨t.1, ht⟩ : Fin k)
  let ℓu : Fin s := ⟨s - (u.1 + 1), by have := u.2; omega⟩
  (data2ClosureList n k s L hs2 hsr hL1 t ht).map fun j ↦
    let p := offDiagInv (n - k) j
    (⟨k + p.1.1, by have := p.1.2; omega⟩, colProj F (col2Idx s (n - k) ℓu p.2))

private noncomputable def data2Step3PairReqs (F : Type*) [Field F] (n k s L : ℕ)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (t : Fin n) (ht : t.1 < k)
    (p : Fin (s - ((phiPartOf hL1 (⟨t.1, ht⟩ : Fin k)).1 + 1)) × Fin (n - k)) :
    List (Fin n × ((Fin (s * (n - k)) → F) →ₗ[F] F)) :=
  let u := phiPartOf hL1 (⟨t.1, ht⟩ : Fin k)
  let j := data2PiggybackIdx n k s L hs2 hsr hL1 t ht p.1 p.2
  let rest := restCells (piggyback2Cells n k s L hk hs2 hsr hL1 hLs u j) t
  rest.map fun cell ↦ (cell.1, colProj F cell.2)

private noncomputable def data2Reqs3 (F : Type*) [Field F] (n k s L : ℕ)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (t : Fin n) (ht : t.1 < k) :
    List (Fin n × ((Fin (s * (n - k)) → F) →ₗ[F] F)) :=
  let u := phiPartOf hL1 (⟨t.1, ht⟩ : Fin k)
  ((List.finRange (s - (u.1 + 1))).product (List.finRange (n - k))).flatMap
    (data2Step3PairReqs F n k s L hk hs2 hsr hL1 hLs t ht)

private noncomputable def data2Reqs (F : Type*) [Field F] (n k s L : ℕ)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (t : Fin n) (ht : t.1 < k) :
    List (Fin n × ((Fin (s * (n - k)) → F) →ₗ[F] F)) :=
  data2Reqs1 F n k s L hk hs2 hsr hL1 hLs t ht ++
    (data2Reqs2 F n k s L hk hs2 hsr hL1 hLs t ht ++
      data2Reqs3 F n k s L hk hs2 hsr hL1 hLs t ht)

private noncomputable def data2To1 (F : Type*) [Field F] (n k s L : ℕ)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (t : Fin n) (ht : t.1 < k) :
    (Fin (data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht).length → F) →ₗ[F]
      (Fin (data2Reqs1 F n k s L hk hs2 hsr hL1 hLs t ht).length → F) where
  toFun v idx := v ⟨idx.1, by
    dsimp [data2Reqs]
    rw [List.length_append]
    exact Nat.lt_of_lt_of_le idx.2 (Nat.le_add_right _ _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def data2To2 (F : Type*) [Field F] (n k s L : ℕ)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (t : Fin n) (ht : t.1 < k) :
    (Fin (data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht).length → F) →ₗ[F]
      (Fin (data2ClosureList n k s L hs2 hsr hL1 t ht).length → F) where
  toFun v idx := v ⟨(data2Reqs1 F n k s L hk hs2 hsr hL1 hLs t ht).length + idx.1, by
    dsimp [data2Reqs, data2Reqs2]
    rw [List.length_append, List.length_append, List.length_map]
    omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def data2To3 (F : Type*) [Field F] (n k s L : ℕ)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (t : Fin n) (ht : t.1 < k) :
    (Fin (data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht).length → F) →ₗ[F]
      (Fin (data2Reqs3 F n k s L hk hs2 hsr hL1 hLs t ht).length → F) where
  toFun v idx := v ⟨(data2Reqs1 F n k s L hk hs2 hsr hL1 hLs t ht).length +
      (data2Reqs2 F n k s L hk hs2 hsr hL1 hLs t ht).length + idx.1, by
    dsimp [data2Reqs]
    rw [List.length_append, List.length_append]
    omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def data2Pull1 (F : Type*) [Field F] (n k : ℕ) (hk : k ≤ n) (t : Fin n)
    (ht : t.1 < k) : (Fin k → F) →ₗ[F] (data2Step1Set n k t → F) where
  toFun v x :=
    if hxk : x.1.1 < k then
      v ⟨(findRowIdx (data2Step1Rows n k hk t) x.1
          (mem_data2Step1Rows hk t hxk x.2.2)).1 + 1,
        by
          have hlt : (findRowIdx (data2Step1Rows n k hk t) x.1
              (mem_data2Step1Rows hk t hxk x.2.2)).1 < k - 1 :=
            (findRowIdx (data2Step1Rows n k hk t) x.1
              (mem_data2Step1Rows hk t hxk x.2.2)).2.trans_eq (length_data2Step1Rows hk ht)
          omega⟩
    else
      v ⟨0, by omega⟩
  map_add' v₁ v₂ := by
    ext x
    dsimp only [Pi.add_apply]
    split_ifs <;> rfl
  map_smul' c v := by
    ext x
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> rfl

private noncomputable def data2Dec1Col {F : Type*} [Field F] [DecidableEq F] {n k s L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (t : Fin n) (ht : t.1 < k) (b : Fin ((phiPartOf hL1 (⟨t.1, ht⟩ : Fin k)).1 + 1))
    (i : Fin (n - k)) :
    (Fin (data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht).length → F) →ₗ[F] (Fin k → F) :=
  let u := phiPartOf hL1 (⟨t.1, ht⟩ : Fin k)
  let bis := (List.finRange (u.1 + 1)).product (List.finRange (n - k))
  let hbi : (b, i) ∈ bis := List.mem_product.mpr ⟨List.mem_finRange b, List.mem_finRange i⟩
  let biIdx := findListIdx bis (b, i) hbi
  let recCol : (Fin k → F) →ₗ[F] (Fin k → F) :=
    (mdsRecoverLinear hMDS hdim (ncard_data2Step1Set (by have := i.2; omega) ht)).comp
      (data2Pull1 F n k hk t ht)
  let hlen : ∀ q : Fin bis.length,
      (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u bis[q]).length = k :=
    fun q ↦ length_data2Step1ColReqs F n k s L hk hs2 hsr hLs t ht u bis[q]
  recCol.comp ((castBlockVec bis (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u) hlen biIdx).comp
    ((LinearMap.proj biIdx).comp
      ((splitFlatMap bis (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u)).comp
        (data2To1 F n k s L hk hs2 hsr hL1 hLs t ht))))

private noncomputable def data2Dec2FPrime {F : Type*} [Field F] {n k s L : ℕ}
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L)
    (θ : Fin (n - k) → Fin (n - k) → F) (t : Fin n) (ht : t.1 < k)
    (p : Fin (s - ((phiPartOf hL1 (⟨t.1, ht⟩ : Fin k)).1 + 1)) × Fin (n - k)) :
    (Fin (data2ClosureList n k s L hs2 hsr hL1 t ht).length → F) →ₗ[F] F :=
  let r := n - k
  let cl := data2ClosureList n k s L hs2 hsr hL1 t ht
  let j := data2PiggybackIdx n k s L hs2 hsr hL1 t ht p.1 p.2
  let j' := offDiagSwap r j
  let x := (offDiagInv r j).1
  let i := (offDiagInv r j).2
  have hj_mem : j ∈ cl := by
    change j ∈ data2ClosureListAux k s r L hs2 hsr _ _
    rw [mem_data2ClosureListAux_iff]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  have hj'_mem : j' ∈ cl := by
    change j' ∈ data2ClosureListAux k s r L hs2 hsr _ _
    rw [mem_data2ClosureListAux_iff]
    refine Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
  let v₁ : (Fin cl.length → F) →ₗ[F] F := LinearMap.proj (findListIdx cl j hj_mem)
  let v₂ : (Fin cl.length → F) →ₗ[F] F := LinearMap.proj (findListIdx cl j' hj'_mem)
  if x.1 < i.1 then
    (θ i x - 1)⁻¹ • (v₂ - v₁)
  else
    (θ x i - 1)⁻¹ • (θ x i • v₂ - v₁)

private noncomputable def data2Dec3Cell {F : Type*} [Field F] [DecidableEq F] {n k s L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F) (t : Fin n) (ht : t.1 < k)
    (p : Fin (s - ((phiPartOf hL1 (⟨t.1, ht⟩ : Fin k)).1 + 1)) × Fin (n - k)) :
    (Fin (data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht).length → F) →ₗ[F] F :=
  let r := n - k
  let u := phiPartOf hL1 (⟨t.1, ht⟩ : Fin k)
  let j := data2PiggybackIdx n k s L hs2 hsr hL1 t ht p.1 p.2
  let x := (offDiagInv r j).1
  let i := (offDiagInv r j).2
  have hr_pos : 1 ≤ r := (by decide : 1 ≤ 2).trans (hs2.trans hsr)
  let fPrimeMap := (data2Dec2FPrime hs2 hsr hL1 θ t ht p).comp
    (data2To2 F n k s L hk hs2 hsr hL1 hLs t ht)
  let baseMap := (paritySym hMDS hdim (cyclicShiftIdx r hr_pos x i)).comp
    (data2Dec1Col hMDS hdim hk hs2 hsr hL1 hLs t ht ⟨0, Nat.zero_lt_succ _⟩ i)
  let ps := (List.finRange (s - (u.1 + 1))).product (List.finRange r)
  have hp : p ∈ ps := List.mem_product.mpr ⟨List.mem_finRange p.1, List.mem_finRange p.2⟩
  let pIdx := findListIdx ps p hp
  let restMap : (Fin (data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht).length → F) →ₗ[F]
      (Fin (data2Step3PairReqs F n k s L hk hs2 hsr hL1 hLs t ht ps[pIdx]).length → F) :=
    (LinearMap.proj pIdx).comp
      ((splitFlatMap ps (data2Step3PairReqs F n k s L hk hs2 hsr hL1 hLs t ht)).comp
        (data2To3 F n k s L hk hs2 hsr hL1 hLs t ht))
  let restSumMap : (Fin (data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht).length → F) →ₗ[F] F :=
    ∑ idx : Fin (data2Step3PairReqs F n k s L hk hs2 hsr hL1 hLs t ht ps[pIdx]).length,
      (LinearMap.proj idx).comp restMap
  fPrimeMap - baseMap - restSumMap

private noncomputable def data2Dec {F : Type*} [Field F] [DecidableEq F] {n k s L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F) (t : Fin n) (ht : t.1 < k) :
    (Fin (data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht).length → F) →ₗ[F]
      (Fin (s * (n - k)) → F) :=
  let u := phiPartOf hL1 (⟨t.1, ht⟩ : Fin k)
  let r := n - k
  let t₀ : Fin k := ⟨t.1, ht⟩
  evalBranchMap fun col ↦
    let p := (col2Equiv s r).symm col
    if hℓ : p.1.1 < s - (u.1 + 1) then
      data2Dec3Cell hMDS hdim hk hs2 hsr hL1 hLs θ t ht (⟨p.1.1, hℓ⟩, p.2)
    else
      (colProj F t₀).comp
        (data2Dec1Col hMDS hdim hk hs2 hsr hL1 hLs t ht
          ⟨p.1.1 - (s - (u.1 + 1)), by have := p.1.2; omega⟩ p.2)

private lemma data2Dec1Col_spec {F : Type*} [Field F] [DecidableEq F] {n k s L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F) (a : Fin (s * (n - k)) → (Fin k → F))
    (t : Fin n) (ht : t.1 < k)
    (obs : Fin (data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht).length → F)
    (hobs : ∀ idx : Fin (data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht).length,
      obs idx = ((data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht)[idx]).2
        (code2Encode hMDS hdim hs2 hsr hL1 hLs θ a
          ((data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht)[idx]).1))
    (b : Fin ((phiPartOf hL1 (⟨t.1, ht⟩ : Fin k)).1 + 1)) (i : Fin (n - k)) :
    let u := phiPartOf hL1 (⟨t.1, ht⟩ : Fin k)
    let ℓ : Fin s := ⟨s - (u.1 + 1) + b.1, by have := u.2; have := b.2; omega⟩
    data2Dec1Col hMDS hdim hk hs2 hsr hL1 hLs t ht b i obs =
      a (col2Idx s (n - k) ℓ i) := by
  intro u ℓ
  let reqs1 := data2Reqs1 F n k s L hk hs2 hsr hL1 hLs t ht
  let reqs2 := data2Reqs2 F n k s L hk hs2 hsr hL1 hLs t ht
  let reqs3 := data2Reqs3 F n k s L hk hs2 hsr hL1 hLs t ht
  let bis := (List.finRange (u.1 + 1)).product (List.finRange (n - k))
  have hbi : (b, i) ∈ bis := List.mem_product.mpr ⟨List.mem_finRange b, List.mem_finRange i⟩
  let biIdx := findListIdx bis (b, i) hbi
  have hbis_get : bis[biIdx] = (b, i) := getElem_findListIdx bis (b, i) hbi
  let col := col2Idx s (n - k) ℓ i
  let hlen : ∀ q : Fin bis.length,
      (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u bis[q]).length = k :=
    fun q ↦ length_data2Step1ColReqs F n k s L hk hs2 hsr hLs t ht u bis[q]
  have hflat_val : ∀ kj : Fin (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u bis[biIdx]).length,
      splitFlatMap bis (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u)
          (data2To1 F n k s L hk hs2 hsr hL1 hLs t ht obs) biIdx kj =
        ((data2Step1ColReqs F n k s L hk hs2 hsr hLs t u bis[biIdx])[kj]).2
          (code2Encode hMDS hdim hs2 hsr hL1 hLs θ a
            ((data2Step1ColReqs F n k s L hk hs2 hsr hLs t u bis[biIdx])[kj]).1) := by
    intro kj
    let g := data2Step1ColReqs F n k s L hk hs2 hsr hLs t u
    let off := flatMapOffset bis g biIdx + kj.1
    have hreqs1_eq : bis.flatMap g = reqs1 := rfl
    have hoff_lt : off < (bis.flatMap g).length := flatMapOffset_lt bis g biIdx kj
    have hoff_lt1 : off < reqs1.length := hreqs1_eq ▸ hoff_lt
    have hfull_lt2 : off < (reqs1 ++ (reqs2 ++ reqs3)).length := by
      rw [List.length_append]
      exact Nat.lt_of_lt_of_le hoff_lt1 (Nat.le_add_right _ _)
    have hfull_lt : off < (data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht).length := hfull_lt2
    let fullPos : Fin (data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht).length := ⟨off, hfull_lt⟩
    have hval : splitFlatMap bis g (data2To1 F n k s L hk hs2 hsr hL1 hLs t ht obs) biIdx kj =
        obs fullPos := rfl
    rw [hval, hobs fullPos]
    have hget_req :
        (data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht)[fullPos] = (g bis[biIdx])[kj] := by
      refine (list_getElem_heq (show data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht =
          reqs1 ++ (reqs2 ++ reqs3) from rfl) off hfull_lt hfull_lt2).trans ?_
      rw [List.getElem_append_left hoff_lt1]
      refine (list_getElem_heq hreqs1_eq.symm off hoff_lt1 hoff_lt).trans ?_
      exact flatMap_get_offset bis g biIdx kj
    rw [hget_req]
  have hpull : data2Pull1 F n k hk t ht
      (castBlockVec bis (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u) hlen biIdx
        (splitFlatMap bis (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u)
          (data2To1 F n k s L hk hs2 hsr hL1 hLs t ht obs) biIdx)) =
      fun x : data2Step1Set n k t ↦ encodeMDS hMDS hdim (a col) x.1 := by
    ext x
    dsimp [data2Pull1, castBlockVec]
    split_ifs with hxk
    · let rows := data2Step1Rows n k hk t
      let rowIdx := findRowIdx rows x.1 (mem_data2Step1Rows hk t hxk x.2.2)
      have hrow_lt : rowIdx.1 + 1 < k := by
        have hlt : rowIdx.1 < k - 1 := rowIdx.2.trans_eq (length_data2Step1Rows hk ht)
        omega
      let kj : Fin (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u bis[biIdx]).length :=
        ⟨rowIdx.1 + 1, Nat.lt_of_lt_of_eq hrow_lt (hlen biIdx).symm⟩
      have hstep_get : (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u bis[biIdx])[kj] =
          (x.1, colProj F col) := by
        have hlt_bi : rowIdx.1 + 1 <
            (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u (b, i)).length := by
          rw [length_data2Step1ColReqs F n k s L hk hs2 hsr hLs t ht u (b, i)]
          exact hrow_lt
        have hk_get :
            (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u bis[biIdx])[kj] =
              (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u (b, i))[rowIdx.1 + 1]'hlt_bi :=
          list_getElem_heq (congrArg (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u) hbis_get)
            (rowIdx.1 + 1) kj.2 hlt_bi
        rw [hk_get]
        dsimp [data2Step1ColReqs]
        refine (List.getElem_cons_succ _ _ _ _).trans ((List.getElem_map _).trans ?_)
        congr 1
        exact getElem_findRowIdx rows x.1 (mem_data2Step1Rows hk t hxk x.2.2)
      refine (hflat_val kj).trans ?_
      rw [hstep_get, colProj_apply, code2Encode_data hMDS hdim hs2 hsr hL1 hLs θ a x.1 hxk col,
        encodeMDS_data hMDS hdim (a col) x.1 hxk]
    · let kj : Fin (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u bis[biIdx]).length :=
        ⟨0, Nat.lt_of_lt_of_eq (by omega) (hlen biIdx).symm⟩
      have hlt_bi : 0 < (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u (b, i)).length := by
        rw [length_data2Step1ColReqs F n k s L hk hs2 hsr hLs t ht u (b, i)]
        omega
      have hk_get :
          (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u bis[biIdx])[kj] =
            (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u (b, i))[0]'hlt_bi :=
        list_getElem_heq (congrArg (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u) hbis_get)
          0 kj.2 hlt_bi
      have hstep_get : (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u bis[biIdx])[kj] =
          (⟨k + i.1, by have := i.2; omega⟩, colProj F col) := hk_get
      refine (hflat_val kj).trans ?_
      have hxk_eq : x.1.1 = k := by
        have := x.2.1
        omega
      rw [hstep_get, colProj_apply, code2Encode_parity hMDS hdim hs2 hsr hL1 hLs θ a ℓ i i
        (by have := i.2; omega), fDoublePrime2_self, fPrime2_self,
        encodeMDS_parity hMDS hdim (a col) x.1 (by omega)]
      exact congrArg (fun idx ↦ paritySym hMDS hdim idx (a col)) (Fin.ext (by dsimp; omega))
  change (mdsRecoverLinear hMDS hdim (ncard_data2Step1Set (by have := i.2; omega) ht))
      ((data2Pull1 F n k hk t ht)
        ((castBlockVec bis (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u) hlen biIdx)
          ((splitFlatMap bis (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u))
            ((data2To1 F n k s L hk hs2 hsr hL1 hLs t ht) obs) biIdx))) =
      a (col2Idx s (n - k) ℓ i)
  rw [hpull, mdsRecoverLinear_apply]

private lemma data2Dec2FPrime_spec {F : Type*} [Field F] [DecidableEq F] {n k s L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (hθ : ∀ x i : Fin (n - k), x ≠ i → θ x i ≠ 0 ∧ θ x i ≠ 1)
    (a : Fin (s * (n - k)) → (Fin k → F)) (t : Fin n) (ht : t.1 < k)
    (obs : Fin (data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht).length → F)
    (hobs : ∀ idx : Fin (data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht).length,
      obs idx = ((data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht)[idx]).2
        (code2Encode hMDS hdim hs2 hsr hL1 hLs θ a
          ((data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht)[idx]).1))
    (p : Fin (s - ((phiPartOf hL1 (⟨t.1, ht⟩ : Fin k)).1 + 1)) × Fin (n - k)) :
    let u := phiPartOf hL1 (⟨t.1, ht⟩ : Fin k)
    let ℓu : Fin s := ⟨s - (u.1 + 1), by have := u.2; omega⟩
    let j := data2PiggybackIdx n k s L hs2 hsr hL1 t ht p.1 p.2
    let x := (offDiagInv (n - k) j).1
    let i := (offDiagInv (n - k) j).2
    data2Dec2FPrime hs2 hsr hL1 θ t ht p (data2To2 F n k s L hk hs2 hsr hL1 hLs t ht obs) =
      fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓu x i := by
  intro u ℓu j x i
  let reqs1 := data2Reqs1 F n k s L hk hs2 hsr hL1 hLs t ht
  let reqs2 := data2Reqs2 F n k s L hk hs2 hsr hL1 hLs t ht
  let reqs3 := data2Reqs3 F n k s L hk hs2 hsr hL1 hLs t ht
  let v2 := data2To2 F n k s L hk hs2 hsr hL1 hLs t ht obs
  let cl := data2ClosureList n k s L hs2 hsr hL1 t ht
  have hv2_spec : ∀ (q : Fin ((n - k) * (n - k - 1))) (hq : q ∈ cl),
      v2 (findListIdx cl q hq) =
        fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a ℓu
          (offDiagInv (n - k) q).1 (offDiagInv (n - k) q).2 := by
    intro q hq
    let idx := findListIdx cl q hq
    have hq_get : cl[idx] = q := getElem_findListIdx cl q hq
    have hlen_lt : idx.1 < reqs2.length := by
      dsimp [reqs2, data2Reqs2]
      rw [List.length_map]
      exact idx.2
    have hfull_lt2 : reqs1.length + idx.1 < (reqs1 ++ (reqs2 ++ reqs3)).length := by
      rw [List.length_append, List.length_append]
      exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le hlen_lt (Nat.le_add_right _ _)) _
    have hfull_lt : reqs1.length + idx.1 <
        (data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht).length := hfull_lt2
    let fullPos : Fin (data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht).length :=
      ⟨reqs1.length + idx.1, hfull_lt⟩
    have hv2_eq : v2 idx = obs fullPos := rfl
    have hget_req : (data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht)[fullPos] =
        (⟨k + (offDiagInv (n - k) q).1.1, by have := (offDiagInv (n - k) q).1.2; omega⟩,
          colProj F (col2Idx s (n - k) ℓu (offDiagInv (n - k) q).2)) := by
      have hidx_map : idx.1 < (cl.map fun j ↦
          ((⟨k + (offDiagInv (n - k) j).1.1,
              by have := (offDiagInv (n - k) j).1.2; omega⟩ : Fin n),
            colProj F (col2Idx s (n - k) ℓu (offDiagInv (n - k) j).2))).length := by
        rw [List.length_map]
        exact idx.2
      refine (list_getElem_heq (show data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht =
          reqs1 ++ (reqs2 ++ reqs3) from rfl) _ hfull_lt hfull_lt2).trans ?_
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
      rw [List.getElem_append_left hlen_lt]
      have hq_get' : cl[idx.1] = q := hq_get
      refine (list_getElem_heq (show reqs2 = cl.map _ from rfl) idx.1 hlen_lt hidx_map).trans ?_
      rw [List.getElem_map]
      simp only [hq_get']
      rfl
    rw [hv2_eq, hobs fullPos, hget_req, colProj_apply, code2Encode_parity hMDS hdim hs2 hsr hL1 hLs
      θ a ℓu (offDiagInv (n - k) q).1 (offDiagInv (n - k) q).2
      (by have := (offDiagInv (n - k) q).1.2; omega)]
  have hj_mem : j ∈ cl := by
    change j ∈ data2ClosureListAux k s (n - k) L hs2 hsr _ _
    rw [mem_data2ClosureListAux_iff]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  have hj'_mem : offDiagSwap (n - k) j ∈ cl := by
    change offDiagSwap (n - k) j ∈ data2ClosureListAux k s (n - k) L hs2 hsr _ _
    rw [mem_data2ClosureListAux_iff]
    refine Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
  have hv1 := hv2_spec j hj_mem
  have hv2 := hv2_spec (offDiagSwap (n - k) j) hj'_mem
  rw [offDiagInv_offDiagSwap] at hv2
  dsimp [data2Dec2FPrime]
  have hxi : x ≠ i := offDiagInv_ne (n - k) j
  split_ifs with hlt
  · rw [fPrime2_pair_recover_left hMDS hdim hs2 hsr hL1 hLs θ hθ a ℓu hlt]
    change (θ i x - 1)⁻¹ * (v2 (findListIdx cl (offDiagSwap (n - k) j) hj'_mem) -
      v2 (findListIdx cl j hj_mem)) = _
    rw [hv1, hv2]
  · have hne : x.1 ≠ i.1 := Fin.val_ne_of_ne hxi
    have hnot : ¬ (x.1 < i.1) := hlt
    have hgt : i.1 < x.1 := by omega
    rw [fPrime2_pair_recover_right hMDS hdim hs2 hsr hL1 hLs θ hθ a ℓu hgt]
    change (θ x i - 1)⁻¹ * (θ x i * v2 (findListIdx cl (offDiagSwap (n - k) j) hj'_mem) -
      v2 (findListIdx cl j hj_mem)) = _
    rw [hv1, hv2]

private lemma data2Dec3Cell_spec {F : Type*} [Field F] [DecidableEq F] {n k s L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (hθ : ∀ x i : Fin (n - k), x ≠ i → θ x i ≠ 0 ∧ θ x i ≠ 1)
    (a : Fin (s * (n - k)) → (Fin k → F)) (t : Fin n) (ht : t.1 < k)
    (obs : Fin (data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht).length → F)
    (hobs : ∀ idx : Fin (data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht).length,
      obs idx = ((data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht)[idx]).2
        (code2Encode hMDS hdim hs2 hsr hL1 hLs θ a
          ((data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht)[idx]).1))
    (p : Fin (s - ((phiPartOf hL1 (⟨t.1, ht⟩ : Fin k)).1 + 1)) × Fin (n - k)) :
    data2Dec3Cell hMDS hdim hk hs2 hsr hL1 hLs θ t ht p obs =
      a (col2Idx s (n - k) ⟨p.1.1, by have := p.1.2; omega⟩ p.2) ⟨t.1, ht⟩ := by
  let r := n - k
  let u := phiPartOf hL1 (⟨t.1, ht⟩ : Fin k)
  let ℓu : Fin s := ⟨s - (u.1 + 1), by have := u.2; omega⟩
  let j := data2PiggybackIdx n k s L hs2 hsr hL1 t ht p.1 p.2
  let x := (offDiagInv r j).1
  let i := (offDiagInv r j).2
  have hxi : x ≠ i := offDiagInv_ne r j
  let reqs1 := data2Reqs1 F n k s L hk hs2 hsr hL1 hLs t ht
  let reqs2 := data2Reqs2 F n k s L hk hs2 hsr hL1 hLs t ht
  let reqs3 := data2Reqs3 F n k s L hk hs2 hsr hL1 hLs t ht
  have hfPrime := data2Dec2FPrime_spec hMDS hdim hk hs2 hsr hL1 hLs θ hθ a t ht obs hobs p
  have hbase_col : data2Dec1Col hMDS hdim hk hs2 hsr hL1 hLs t ht ⟨0, Nat.zero_lt_succ _⟩ i obs =
      a (col2Idx s r ℓu i) := by
    have h1 := data2Dec1Col_spec hMDS hdim hk hs2 hsr hL1 hLs θ a t ht obs hobs
      ⟨0, Nat.zero_lt_succ _⟩ i
    dsimp only at h1
    exact h1
  let ps := (List.finRange (s - (u.1 + 1))).product (List.finRange r)
  have hp : p ∈ ps := List.mem_product.mpr ⟨List.mem_finRange p.1, List.mem_finRange p.2⟩
  let pIdx := findListIdx ps p hp
  have hp_get : ps[pIdx] = p := getElem_findListIdx ps p hp
  let rest := restCells (piggyback2Cells n k s L hk hs2 hsr hL1 hLs u j) t
  let g := data2Step3PairReqs F n k s L hk hs2 hsr hL1 hLs t ht
  have hstep_len : (g ps[pIdx]).length = rest.length := by
    dsimp [g, data2Step3PairReqs]
    rw [List.length_map]
    exact congrArg (fun q : Fin (s - (u.1 + 1)) × Fin r ↦
      (restCells (piggyback2Cells n k s L hk hs2 hsr hL1 hLs u
        (data2PiggybackIdx n k s L hs2 hsr hL1 t ht q.1 q.2)) t).length) hp_get
  have hrest_sum :
      (∑ idx : Fin (g ps[pIdx]).length,
        ((LinearMap.proj idx).comp
          ((LinearMap.proj pIdx).comp
            ((splitFlatMap ps g).comp
              (data2To3 F n k s L hk hs2 hsr hL1 hLs t ht)))) obs) =
      (rest.map fun cell ↦ code2Encode hMDS hdim hs2 hsr hL1 hLs θ a cell.1 cell.2).sum := by
    rw [← list_map_finRange_sum]
    have hlen_list :
        ((List.finRange (g ps[pIdx]).length).map fun idx ↦
          ((LinearMap.proj idx).comp
            ((LinearMap.proj pIdx).comp
              ((splitFlatMap ps g).comp
                (data2To3 F n k s L hk hs2 hsr hL1 hLs t ht)))) obs).length =
        (rest.map fun cell ↦ code2Encode hMDS hdim hs2 hsr hL1 hLs θ a cell.1 cell.2).length := by
      rw [List.length_map, List.length_finRange, List.length_map]
      exact hstep_len
    have hlist_eq :
        ((List.finRange (g ps[pIdx]).length).map fun idx ↦
          ((LinearMap.proj idx).comp
            ((LinearMap.proj pIdx).comp
              ((splitFlatMap ps g).comp
                (data2To3 F n k s L hk hs2 hsr hL1 hLs t ht)))) obs) =
        rest.map fun cell ↦ code2Encode hMDS hdim hs2 hsr hL1 hLs θ a cell.1 cell.2 := by
      refine List.ext_getElem hlen_list fun idx h1 h2 ↦ ?_
      rw [List.getElem_map, List.getElem_finRange, List.getElem_map]
      have hidx_lt : idx < (g ps[pIdx]).length := by
        rw [List.length_map, List.length_finRange] at h1
        exact h1
      let kIdx : Fin (g ps[pIdx]).length := ⟨idx, hidx_lt⟩
      let off := flatMapOffset ps g pIdx + kIdx.1
      have hoff_lt : off < (ps.flatMap g).length := flatMapOffset_lt ps g pIdx kIdx
      have hreqs3_eq : ps.flatMap g = reqs3 := rfl
      have hoff_lt3 : off < reqs3.length := hreqs3_eq ▸ hoff_lt
      have hfull_lt2 : reqs1.length + reqs2.length + off < (reqs1 ++ (reqs2 ++ reqs3)).length := by
        rw [List.length_append, List.length_append]
        omega
      have hfull_lt : reqs1.length + reqs2.length + off <
          (data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht).length := hfull_lt2
      let fullPos : Fin (data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht).length :=
        ⟨reqs1.length + reqs2.length + off, hfull_lt⟩
      have hflat_eq : splitFlatMap ps g
          (data2To3 F n k s L hk hs2 hsr hL1 hLs t ht obs) pIdx kIdx = obs fullPos := rfl
      have hidx_rest : idx < rest.length := by rw [← hstep_len]; exact hidx_lt
      have hk_get : (g ps[pIdx])[kIdx] = (g p)[idx]'(by
          dsimp [g, data2Step3PairReqs]; rw [List.length_map]; exact hidx_rest) :=
        list_getElem_heq (congrArg g hp_get) idx kIdx.2 (by
          dsimp [g, data2Step3PairReqs]; rw [List.length_map]; exact hidx_rest)
      have hreq_get : (data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht)[fullPos] =
          (rest[idx]'hidx_rest |>.1, colProj F (rest[idx]'hidx_rest |>.2)) := by
        refine (list_getElem_heq (show data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht =
            reqs1 ++ (reqs2 ++ reqs3) from rfl) _ hfull_lt hfull_lt2).trans ?_
        have hsum_add : reqs1.length + reqs2.length + off = reqs1.length + (reqs2.length + off) :=
          Nat.add_assoc _ _ _
        simp_rw [hsum_add]
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left]
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left]
        refine (list_getElem_heq hreqs3_eq.symm off hoff_lt3 hoff_lt).trans ?_
        refine (flatMap_get_offset ps g pIdx kIdx).trans (hk_get.trans ?_)
        dsimp [g, data2Step3PairReqs]
        rw [List.getElem_map]
      change splitFlatMap ps g
          (data2To3 F n k s L hk hs2 hsr hL1 hLs t ht obs) pIdx kIdx = _
      rw [hflat_eq, hobs fullPos, hreq_get, colProj_apply]
    exact congrArg List.sum hlist_eq
  have hmem_p : (t, col2Idx s r ⟨p.1.1, by have := p.1.2; omega⟩ p.2) ∈
      piggyback2Cells n k s L hk hs2 hsr hL1 hLs u j :=
    mem_piggyback2Cells_of_data hk hs2 hsr hL1 hLs t ht p.1 p.2
  have hnodup_p := nodup_row_piggyback2Cells hk hs2 hsr hL1 hLs u j
  have hrest_eq := (restCells_props_of_nodup (piggyback2Cells n k s L hk hs2 hsr hL1 hLs u j)
    hnodup_p t (col2Idx s r ⟨p.1.1, by have := p.1.2; omega⟩ p.2) hmem_p
    (fun cell ↦ code2Encode hMDS hdim hs2 hsr hL1 hLs θ a cell.1 cell.2)).2
  rw [sum_piggyback2Cells hMDS hdim hs2 hsr hL1 hLs θ a u j] at hrest_eq
  have hr_pos : 1 ≤ r := (by decide : 1 ≤ 2).trans (hs2.trans hsr)
  have hf_eq : fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓu x i =
      paritySym hMDS hdim (cyclicShiftIdx r hr_pos x i) (a (col2Idx s r ℓu i)) +
        piggyback2 hs2 hsr hL1 hLs a u j := by
    have hℓ_le : s - L ≤ ℓu.1 := by
      have := u.2
      dsimp [ℓu]
      omega
    rw [fPrime2_of_ne_of_le hMDS hdim hs2 hsr hL1 hLs a ℓu hxi hℓ_le]
    congr 1
    congr 1
    · ext
      dsimp [ℓu]
      have := u.2
      omega
    · exact offDiagIdx_offDiagInv r j
  simp only [data2Dec3Cell, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  have hsub_eq : (data2Dec2FPrime hs2 hsr hL1 θ t ht p)
      ((data2To2 F n k s L hk hs2 hsr hL1 hLs t ht) obs) -
      (paritySym hMDS hdim (cyclicShiftIdx r hr_pos x i))
        ((data2Dec1Col hMDS hdim hk hs2 hsr hL1 hLs t ht ⟨0, Nat.zero_lt_succ _⟩ i) obs) -
      (∑ idx : Fin (g ps[pIdx]).length,
        ((LinearMap.proj idx).comp
          ((LinearMap.proj pIdx).comp
            ((splitFlatMap ps g).comp
              (data2To3 F n k s L hk hs2 hsr hL1 hLs t ht)))) obs) =
      a (col2Idx s r ⟨p.1.1, by have := p.1.2; omega⟩ p.2) ⟨t.1, ht⟩ := by
    rw [hfPrime, hbase_col, hrest_sum, hf_eq, ← hrest_eq,
      code2Encode_data hMDS hdim hs2 hsr hL1 hLs θ a t ht]
    ring
  exact hsub_eq

/-- Every systematic data node `t` (`ht : t.1 < k`) of `\mathcal{C}_2(n, k, s \cdot r, L)` admits
an explicit linear exact-repair scheme downloading `data2RepairBandwidth n k s L hs2 hsr hL1 t ht`
field symbols. -/
theorem data2Node_hasLinearRepair {F : Type*} [Field F] [DecidableEq F] {n k s L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (hθ : ∀ x i : Fin (n - k), x ≠ i → θ x i ≠ 0 ∧ θ x i ≠ 1)
    (t : Fin n) (ht : t.1 < k) :
    ∃ β : ({t}ᶜ : Set (Fin n)) → ℕ,
      TauCeti.HasLinearRepair (code2 hMDS hdim hs2 hsr hL1 hLs θ) t {t}ᶜ β ∧
      ∑ i : ({t}ᶜ : Set (Fin n)), β i = data2RepairBandwidth n k s L hs2 hsr hL1 t ht := by
  have hk : k ≤ n := by
    simpa [hdim, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C₀
  let r := n - k
  let u := phiPartOf hL1 (⟨t.1, ht⟩ : Fin k)
  let reqs1 := data2Reqs1 F n k s L hk hs2 hsr hL1 hLs t ht
  let reqs2 := data2Reqs2 F n k s L hk hs2 hsr hL1 hLs t ht
  let reqs3 := data2Reqs3 F n k s L hk hs2 hsr hL1 hLs t ht
  let reqs := data2Reqs F n k s L hk hs2 hsr hL1 hLs t ht
  have hsurv : ∀ req ∈ reqs, req.1 ≠ t := by
    intro req hreq
    dsimp [reqs, data2Reqs, reqs1, data2Reqs1, reqs2, data2Reqs2, reqs3, data2Reqs3] at hreq
    rw [List.mem_append, List.mem_append] at hreq
    rcases hreq with hr1 | hr2 | hr3
    · rw [List.mem_flatMap] at hr1
      rcases hr1 with ⟨bi, _, hbi⟩
      dsimp [data2Step1ColReqs] at hbi
      rcases List.mem_cons.mp hbi with rfl | hrest
      · exact Fin.ne_of_val_ne (by dsimp; omega)
      · rw [List.mem_map] at hrest
        rcases hrest with ⟨d, hd, rfl⟩
        exact mem_data2Step1Rows_ne hk t hd
    · rw [List.mem_map] at hr2
      rcases hr2 with ⟨j, _, rfl⟩
      exact Fin.ne_of_val_ne (by dsimp; omega)
    · rw [List.mem_flatMap] at hr3
      rcases hr3 with ⟨p, _, hp⟩
      dsimp [data2Step3PairReqs] at hp
      rw [List.mem_map] at hp
      rcases hp with ⟨cell, hcell, rfl⟩
      exact mem_restCells_row_ne _ t hcell
  have hlen1 : reqs1.length = k * (u.1 + 1) * r := by
    dsimp [reqs1, data2Reqs1]
    rw [List.length_flatMap, list_map_product_finRange_sum]
    have hsum : (∑ bi : Fin (u.1 + 1) × Fin r,
        (data2Step1ColReqs F n k s L hk hs2 hsr hLs t u bi).length) =
        ∑ _ : Fin (u.1 + 1) × Fin r, k :=
      Finset.sum_congr rfl fun bi _ ↦ length_data2Step1ColReqs F n k s L hk hs2 hsr hLs t ht u bi
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, smul_eq_mul]
    ring
  have hlen2 : reqs2.length = (data2ClosureSet n k s L hs2 hsr hL1 t ht).card := by
    dsimp [reqs2, data2Reqs2, data2ClosureList, data2ClosureSet]
    rw [List.length_map, length_data2ClosureListAux]
  have hlen3 : reqs3.length = ∑ p : Fin (s - (u.1 + 1)) × Fin r,
      (piggyback2Count k s r L u (data2PiggybackIdx n k s L hs2 hsr hL1 t ht p.1 p.2) - 1) := by
    dsimp [reqs3, data2Reqs3]
    rw [List.length_flatMap, list_map_product_finRange_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp [data2Step3PairReqs]
    rw [List.length_map]
    let j := data2PiggybackIdx n k s L hs2 hsr hL1 t ht p.1 p.2
    have hmem := mem_piggyback2Cells_of_data hk hs2 hsr hL1 hLs t ht p.1 p.2
    have hnodup := nodup_row_piggyback2Cells hk hs2 hsr hL1 hLs u j
    have hrest := (restCells_props_of_nodup (piggyback2Cells n k s L hk hs2 hsr hL1 hLs u j)
      hnodup t (col2Idx s r ⟨p.1.1, by have := p.1.2; omega⟩ p.2) hmem
      (fun _ ↦ (0 : ℕ))).1
    rw [hrest, ← length_piggyback2Cells n k s L hk hs2 hsr hL1 hLs u j]
  have hlen_total : reqs.length = data2RepairBandwidth n k s L hs2 hsr hL1 t ht := by
    rw [data2RepairBandwidth_def]
    dsimp [reqs, data2Reqs]
    rw [List.length_append, List.length_append, hlen1, hlen2, hlen3, add_assoc]
  refine (hasLinearRepair_of_requests (code2 hMDS hdim hs2 hsr hL1 hLs θ) t reqs hsurv
    (data2Dec hMDS hdim hk hs2 hsr hL1 hLs θ t ht) ?_).imp
    fun β_map h ↦ ⟨h.1, h.2.trans hlen_total⟩
  intro c hc
  rw [mem_code2_iff] at hc
  obtain ⟨a, rfl⟩ := hc
  let obs : Fin reqs.length → F :=
    fun idx ↦ (reqs[idx]).2 (code2Encode hMDS hdim hs2 hsr hL1 hLs θ a (reqs[idx]).1)
  have hobs : ∀ idx : Fin reqs.length,
      obs idx = (reqs[idx]).2 (code2Encode hMDS hdim hs2 hsr hL1 hLs θ a (reqs[idx]).1) :=
    fun _ ↦ rfl
  ext col
  change data2Dec hMDS hdim hk hs2 hsr hL1 hLs θ t ht obs col =
    code2Encode hMDS hdim hs2 hsr hL1 hLs θ a t col
  rw [code2Encode_data hMDS hdim hs2 hsr hL1 hLs θ a t ht col]
  dsimp only [data2Dec, evalBranchMap, LinearMap.coe_mk, AddHom.coe_mk]
  let p := (col2Equiv s r).symm col
  have hcol_eq : col2Idx s r p.1 p.2 = col := (col2Equiv s r).apply_symm_apply col
  split_ifs with hℓ
  · rw [data2Dec3Cell_spec hMDS hdim hk hs2 hsr hL1 hLs θ hθ a t ht obs hobs]
    exact congrArg (fun c' ↦ a c' ⟨t.1, ht⟩) hcol_eq
  · have hge : s - (u.1 + 1) ≤ col.1 / (n - k) := Nat.not_lt.mp hℓ
    have hdiv : col.1 / (n - k) < s := (Nat.div_lt_iff_lt_mul (by omega)).mpr col.2
    have hu_lt : u.1 < L := u.2
    have h1 := data2Dec1Col_spec hMDS hdim hk hs2 hsr hL1 hLs θ a t ht obs hobs
      ⟨col.1 / (n - k) - (s - (u.1 + 1)), by omega⟩ p.2
    have hval := congrFun h1 ⟨t.1, ht⟩
    refine hval.trans ?_
    have hℓ_eq : (⟨s - (u.1 + 1) + (col.1 / (n - k) - (s - (u.1 + 1))),
        by omega⟩ : Fin s) = p.1 := by
      ext
      change s - (u.1 + 1) + (col.1 / (n - k) - (s - (u.1 + 1))) = col.1 / (n - k)
      exact Nat.add_sub_cancel' hge
    rw [hℓ_eq]
    exact congrArg (fun c' ↦ a c' ⟨t.1, ht⟩) hcol_eq

end DataRepair2Scheme

/-! ### Example 5 data-node repair bandwidths -/

section Example2Data

private lemma data2RepairBandwidth_example2_aux (t : Fin 8) (u : Fin 2)
    (hu : t ∈ phiSet 8 2 u) (q : Fin (phiSize 8 2 u))
    (hq : q.1 = t.1 - phiOffset 8 2 u.1) :
    data2RepairBandwidth 12 8 4 2 (by decide) (by decide) (by decide)
      ⟨t.1, by have := t.2; omega⟩ t.2 =
      data2RepairBandwidthAux 8 4 (12 - 8) 2 (by decide) (by decide) u q := by
  rw [data2RepairBandwidth_eq_aux (n := 12) (k := 8) (s := 4) (L := 2) _ _ _ _ _ hu]
  congr 1
  exact Fin.ext ((localIndexOf_val hu).trans hq.symm)

/-- Exact single-node data repair bandwidths (`80, 80, 80, 80, 90, 86, 86, 90`) for all eight
data nodes of `\mathcal{C}_2(12, 8, 16, 2)`. -/
theorem example2_dataRepairBandwidths :
    data2RepairBandwidth 12 8 4 2 (by decide) (by decide) (by decide)
      ⟨0, by decide⟩ (by decide) = 80 ∧
    data2RepairBandwidth 12 8 4 2 (by decide) (by decide) (by decide)
      ⟨1, by decide⟩ (by decide) = 80 ∧
    data2RepairBandwidth 12 8 4 2 (by decide) (by decide) (by decide)
      ⟨2, by decide⟩ (by decide) = 80 ∧
    data2RepairBandwidth 12 8 4 2 (by decide) (by decide) (by decide)
      ⟨3, by decide⟩ (by decide) = 80 ∧
    data2RepairBandwidth 12 8 4 2 (by decide) (by decide) (by decide)
      ⟨4, by decide⟩ (by decide) = 90 ∧
    data2RepairBandwidth 12 8 4 2 (by decide) (by decide) (by decide)
      ⟨5, by decide⟩ (by decide) = 86 ∧
    data2RepairBandwidth 12 8 4 2 (by decide) (by decide) (by decide)
      ⟨6, by decide⟩ (by decide) = 86 ∧
    data2RepairBandwidth 12 8 4 2 (by decide) (by decide) (by decide)
      ⟨7, by decide⟩ (by decide) = 90 := by
  have hmem0 : (⟨0, by decide⟩ : Fin 8) ∈ phiSet 8 2 ⟨0, by decide⟩ := by
    rw [mem_phiSet_iff]; decide
  have hmem1 : (⟨1, by decide⟩ : Fin 8) ∈ phiSet 8 2 ⟨0, by decide⟩ := by
    rw [mem_phiSet_iff]; decide
  have hmem2 : (⟨2, by decide⟩ : Fin 8) ∈ phiSet 8 2 ⟨0, by decide⟩ := by
    rw [mem_phiSet_iff]; decide
  have hmem3 : (⟨3, by decide⟩ : Fin 8) ∈ phiSet 8 2 ⟨0, by decide⟩ := by
    rw [mem_phiSet_iff]; decide
  have hmem4 : (⟨4, by decide⟩ : Fin 8) ∈ phiSet 8 2 ⟨1, by decide⟩ := by
    rw [mem_phiSet_iff]; decide
  have hmem5 : (⟨5, by decide⟩ : Fin 8) ∈ phiSet 8 2 ⟨1, by decide⟩ := by
    rw [mem_phiSet_iff]; decide
  have hmem6 : (⟨6, by decide⟩ : Fin 8) ∈ phiSet 8 2 ⟨1, by decide⟩ := by
    rw [mem_phiSet_iff]; decide
  have hmem7 : (⟨7, by decide⟩ : Fin 8) ∈ phiSet 8 2 ⟨1, by decide⟩ := by
    rw [mem_phiSet_iff]; decide
  rw [data2RepairBandwidth_example2_aux _ _ hmem0 ⟨0, by decide⟩ (by decide),
    data2RepairBandwidth_example2_aux _ _ hmem1 ⟨1, by decide⟩ (by decide),
    data2RepairBandwidth_example2_aux _ _ hmem2 ⟨2, by decide⟩ (by decide),
    data2RepairBandwidth_example2_aux _ _ hmem3 ⟨3, by decide⟩ (by decide),
    data2RepairBandwidth_example2_aux _ _ hmem4 ⟨0, by decide⟩ (by decide),
    data2RepairBandwidth_example2_aux _ _ hmem5 ⟨1, by decide⟩ (by decide),
    data2RepairBandwidth_example2_aux _ _ hmem6 ⟨2, by decide⟩ (by decide),
    data2RepairBandwidth_example2_aux _ _ hmem7 ⟨3, by decide⟩ (by decide)]
  refine ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

end Example2Data

end Papers.arxiv_2209_09691
