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

public import Papers.arxiv_2209_09691.Code2
public import Papers.arxiv_2209_09691.Repair1

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Active Piggyback Cell Decomposition for `\mathcal{C}_2(n, k, s \cdot r, L)`

This module provides the active cell decomposition and Protect-Symbol index map for the piggyback
functions `piggyback2` of `\mathcal{C}_2(n, k, s \cdot r, L)` (Section IV and Section V of Shi,
Jiang, Huang, Bai, and Hou, `arXiv:2209.09691v1`).

## Main declarations

* `Papers.arxiv_2209_09691.piggyback2Cells`,
  `Papers.arxiv_2209_09691.length_piggyback2Cells`,
  `Papers.arxiv_2209_09691.sum_piggyback2Cells`:
  explicit list of `(row, col)` cells whose codeword entries sum to `piggyback2 hs2 hsr hL1 hLs a
  u j`, with exact length `piggyback2Count k s (n - k) L u j`.
* `Papers.arxiv_2209_09691.nodup_row_piggyback2Cells`,
  `Papers.arxiv_2209_09691.piggyback2Cells_nodup`,
  `Papers.arxiv_2209_09691.mem_piggyback2Cells_row_lt_k`,
  `Papers.arxiv_2209_09691.mem_piggyback2Cells_col_mod`:
  row uniqueness (`(s - (u + 1)) * r \le r * (r - 1)`), containment in data rows `< k`, and
  column modular residue `col % r = j % r`.
* `Papers.arxiv_2209_09691.data2PiggybackIdx`,
  `Papers.arxiv_2209_09691.data2PiggybackIdx_injective`,
  `Papers.arxiv_2209_09691.mem_piggyback2Cells_of_data`,
  `Papers.arxiv_2209_09691.mem_piggyback2Cells_iff`:
  injective assignment of Protect Symbols of data node `t` to off-diagonal piggyback slots `j`
  and complete membership characterization of `piggyback2Cells`.

## Source correspondence

* `piggyback-v9.tex`:
  * Section IV (, Eq. `\eqref{gx}`, lines 550–573): Protect Symbols
    `t_{i, j}` and piggyback sums `g(j, s - i + 1)`.
  * Section V (, lines 651–733): surviving cell extraction for single-node
    data and parity repair of `\mathcal{C}_2(n, k, s \cdot r, L)`.

## Formalization Notes

* None in this module (see `DataRepair2.lean`, `ParityRepair2.lean`, and `Bandwidth2.lean` for
  Section V repair schemes and errata).
-/

public section

namespace Papers.arxiv_2209_09691

open TauCeti

/-! ### Active cells of `piggyback2` -/

section Piggyback2Cells

private lemma piggyback2Cells_hjP {k s r L : ℕ} {u : Fin L}
    {j : Fin (r * (r - 1))} (ℓ : Fin (piggyback2Count k s r L u j)) :
    j.1 < psSize2 k s r L u := by
  have hcnt : 0 < piggyback2Count k s r L u j := Nat.zero_lt_of_lt ℓ.2
  by_contra hn
  simp only [piggyback2Count_def, hn, ite_false] at hcnt
  exact Nat.lt_irrefl 0 hcnt

private lemma piggyback2Cells_idx_lt {k s r L : ℕ} {u : Fin L}
    {j : Fin (r * (r - 1))} (ℓ : Fin (piggyback2Count k s r L u j)) :
    ℓ.1 * (r * (r - 1)) + j.1 < psSize2 k s r L u := by
  have hjP : j.1 < psSize2 k s r L u := piggyback2Cells_hjP ℓ
  have h2 := ℓ.2
  simp only [piggyback2Count_def, hjP, ite_true] at h2
  have hℓ_le : ℓ.1 ≤ (psSize2 k s r L u - (j.1 + 1)) / (r * (r - 1)) := by omega
  have hmul : ℓ.1 * (r * (r - 1)) ≤ psSize2 k s r L u - (j.1 + 1) :=
    (Nat.mul_le_mul_right _ hℓ_le).trans (Nat.div_mul_le_self _ _)
  omega

/-- Active data cell `(row, col)` corresponding to local index `ℓ` in `piggyback2`. -/
def piggyback2CellOf (n k s L : ℕ) (hk_le : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) (hLs : L < s) (u : Fin L) (j : Fin ((n - k) * (n - k - 1)))
    (ℓ : Fin (piggyback2Count k s (n - k) L u j)) :
    Fin n × Fin (s * (n - k)) :=
  let r := n - k
  let idx := ℓ.1 * (r * (r - 1)) + j.1
  let blk := (s - (u.1 + 1)) * r
  let rem := idx % blk
  have hidx : idx < psSize2 k s r L u := piggyback2Cells_idx_lt ℓ
  have hr : 0 < r := Nat.lt_of_lt_of_le (by decide : 0 < 2) (hs2.trans hsr)
  have hblock : 0 < blk :=
    Nat.mul_pos (Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt u.2 hLs)) hr
  have hdiv : idx / blk < phiSize k L u := by
    rw [Nat.div_lt_iff_lt_mul hblock]
    simpa [psSize2_def] using hidx
  have hrow_k : phiOffset k L u.1 + idx / blk < k := by
    have h1 : phiOffset k L u.1 + idx / blk < phiOffset k L (u.1 + 1) := by
      rw [phiOffset_succ]
      exact Nat.add_lt_add_left hdiv _
    exact h1.trans_le (phiOffset_le_self k hL1 u.2)
  have hrem : rem < blk := Nat.mod_lt idx hblock
  have hcol_sr : rem < s * r :=
    hrem.trans_le (Nat.mul_le_mul_right r (Nat.sub_le _ _))
  (⟨phiOffset k L u.1 + idx / blk, hrow_k.trans_le hk_le⟩,
   col2Idx s r ⟨rem / r, (Nat.div_lt_iff_lt_mul hr).mpr hcol_sr⟩ ⟨rem % r, Nat.mod_lt rem hr⟩)

/-- Active data cell list `(row, col)` whose codeword entries sum to
`piggyback2 hs2 hsr hL1 hLs a u j`. -/
@[expose] def piggyback2Cells (n k s L : ℕ) (hk_le : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) (hLs : L < s) (u : Fin L) (j : Fin ((n - k) * (n - k - 1))) :
    List (Fin n × Fin (s * (n - k))) :=
  (List.finRange (piggyback2Count k s (n - k) L u j)).map
    (piggyback2CellOf n k s L hk_le hs2 hsr hL1 hLs u j)

/-- Defining equation for `piggyback2Cells`. -/
theorem piggyback2Cells_def (n k s L : ℕ) (hk_le : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) (hLs : L < s) (u : Fin L) (j : Fin ((n - k) * (n - k - 1))) :
    piggyback2Cells n k s L hk_le hs2 hsr hL1 hLs u j =
      (List.finRange (piggyback2Count k s (n - k) L u j)).map
        (piggyback2CellOf n k s L hk_le hs2 hsr hL1 hLs u j) := rfl

/-- The number of cells in `piggyback2Cells` equals `piggyback2Count k s (n - k) L u j`. -/
@[simp]
theorem length_piggyback2Cells (n k s L : ℕ) (hk_le : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) (hLs : L < s) (u : Fin L) (j : Fin ((n - k) * (n - k - 1))) :
    (piggyback2Cells n k s L hk_le hs2 hsr hL1 hLs u j).length =
      piggyback2Count k s (n - k) L u j := by
  rw [piggyback2Cells_def, List.length_map, List.length_finRange]

/-- Every cell in `piggyback2Cells` lies in a data node (`p.1.1 < k`) belonging to group `u`, in
column `< (s - (u.1 + 1)) * (n - k)`, with column residue `p.2.1 % (n - k) = j.1 % (n - k)`. -/
theorem mem_piggyback2Cells_props {n k s L : ℕ} (hk_le : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) (hLs : L < s) (u : Fin L) (j : Fin ((n - k) * (n - k - 1)))
    {p : Fin n × Fin (s * (n - k))}
    (hp : p ∈ piggyback2Cells n k s L hk_le hs2 hsr hL1 hLs u j) :
    ∃ ht : p.1.1 < k,
      (⟨p.1.1, ht⟩ : Fin k) ∈ phiSet k L u ∧
      p.2.1 < (s - (u.1 + 1)) * (n - k) ∧
      p.2.1 % (n - k) = j.1 % (n - k) := by
  rw [piggyback2Cells_def, List.mem_map] at hp
  rcases hp with ⟨ℓ, _, rfl⟩
  let r := n - k
  let idx := ℓ.1 * (r * (r - 1)) + j.1
  let blk := (s - (u.1 + 1)) * r
  let rem := idx % blk
  have hr : 0 < r := Nat.lt_of_lt_of_le (by decide : 0 < 2) (hs2.trans hsr)
  have hblock : 0 < blk :=
    Nat.mul_pos (Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt u.2 hLs)) hr
  have hrem : rem < blk := Nat.mod_lt idx hblock
  have hidx : idx < psSize2 k s r L u := piggyback2Cells_idx_lt ℓ
  have hdiv : idx / blk < phiSize k L u := by
    rw [Nat.div_lt_iff_lt_mul hblock]
    simpa [psSize2_def] using hidx
  have hrow_k : phiOffset k L u.1 + idx / blk < k := by
    have h1 : phiOffset k L u.1 + idx / blk < phiOffset k L (u.1 + 1) := by
      rw [phiOffset_succ]
      exact Nat.add_lt_add_left hdiv _
    exact h1.trans_le (phiOffset_le_self k hL1 u.2)
  have hcol_val : (col2Idx s r
      ⟨rem / r, (Nat.div_lt_iff_lt_mul hr).mpr
        (hrem.trans_le (Nat.mul_le_mul_right r (Nat.sub_le _ _)))⟩
      ⟨rem % r, Nat.mod_lt rem hr⟩).1 = rem := by
    rw [col2Idx_val]
    dsimp only
    rw [mul_comm]
    exact Nat.div_add_mod rem r
  refine ⟨hrow_k, ?_, ?_, ?_⟩
  · rw [mem_phiSet_iff, phiOffset_succ]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hdiv _⟩
  · dsimp only [piggyback2CellOf]
    rw [hcol_val]
    exact hrem
  · dsimp only [piggyback2CellOf]
    rw [hcol_val]
    have hdvd : r ∣ blk := ⟨s - (u.1 + 1), by dsimp [blk]; ring⟩
    rw [Nat.mod_mod_of_dvd idx hdvd]
    have hidx_eq : idx = (ℓ.1 * (r - 1)) * r + j.1 := by
      dsimp [idx]
      ring
    rw [hidx_eq, Nat.mul_add_mod_self_right]

/-- Every cell in `piggyback2Cells` lies in a data row (`p.1.1 < k`). -/
theorem mem_piggyback2Cells_row_lt_k {n k s L : ℕ} (hk_le : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) (hLs : L < s) (u : Fin L) (j : Fin ((n - k) * (n - k - 1)))
    {p : Fin n × Fin (s * (n - k))}
    (hp : p ∈ piggyback2Cells n k s L hk_le hs2 hsr hL1 hLs u j) :
    p.1.1 < k :=
  (mem_piggyback2Cells_props hk_le hs2 hsr hL1 hLs u j hp).1

/-- Every cell in `piggyback2Cells` has column residue `p.2.1 % (n - k) = j.1 % (n - k)`. -/
theorem mem_piggyback2Cells_col_mod {n k s L : ℕ} (hk_le : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) (hLs : L < s) (u : Fin L) (j : Fin ((n - k) * (n - k - 1)))
    {p : Fin n × Fin (s * (n - k))}
    (hp : p ∈ piggyback2Cells n k s L hk_le hs2 hsr hL1 hLs u j) :
    p.2.1 % (n - k) = j.1 % (n - k) :=
  (mem_piggyback2Cells_props hk_le hs2 hsr hL1 hLs u j hp).2.2.2

/-- Summing `code2Encode` entries over `piggyback2Cells` equals `piggyback2 hs2 hsr hL1 hLs a u
j`. -/
theorem sum_piggyback2Cells {F : Type*} [Field F] [DecidableEq F] {n k s L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (a : Fin (s * (n - k)) → (Fin k → F)) (u : Fin L) (j : Fin ((n - k) * (n - k - 1))) :
    let hk_le : k ≤ n := by
      simpa [hdim, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C₀
    ((piggyback2Cells n k s L hk_le hs2 hsr hL1 hLs u j).map
        fun p ↦ code2Encode hMDS hdim hs2 hsr hL1 hLs θ a p.1 p.2).sum =
      piggyback2 hs2 hsr hL1 hLs a u j := by
  intro hk_le
  rw [piggyback2Cells_def, List.map_map, list_map_finRange_sum, piggyback2_def]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  dsimp only [Function.comp_apply, piggyback2CellOf]
  let r := n - k
  let idx := ℓ.1 * (r * (r - 1)) + j.1
  let blk := (s - (u.1 + 1)) * r
  let rem := idx % blk
  have hr : 0 < r := Nat.lt_of_lt_of_le (by decide : 0 < 2) (hs2.trans hsr)
  have hblock : 0 < blk :=
    Nat.mul_pos (Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt u.2 hLs)) hr
  have hidx : idx < psSize2 k s r L u := piggyback2Cells_idx_lt ℓ
  have hdiv : idx / blk < phiSize k L u := by
    rw [Nat.div_lt_iff_lt_mul hblock]
    simpa [psSize2_def] using hidx
  have hrow_k : phiOffset k L u.1 + idx / blk < k := by
    have h1 : phiOffset k L u.1 + idx / blk < phiOffset k L (u.1 + 1) := by
      rw [phiOffset_succ]
      exact Nat.add_lt_add_left hdiv _
    exact h1.trans_le (phiOffset_le_self k hL1 u.2)
  rw [code2Encode_data hMDS hdim hs2 hsr hL1 hLs θ a _ hrow_k, psTable2_def]

private lemma div_eq_imp_lt2 {a b w : ℕ} (hw : 0 < w) (h : a / w = b / w) : a < b + w := by
  calc
    a = w * (a / w) + a % w := (Nat.div_add_mod a w).symm
    _ = w * (b / w) + a % w := by rw [h]
    _ < w * (b / w) + w := Nat.add_lt_add_left (Nat.mod_lt a hw) _
    _ ≤ (w * (b / w) + b % w) + w := Nat.add_le_add_right (Nat.le_add_right _ _) _
    _ = b + w := by rw [Nat.div_add_mod b w]

/-- Every cell in `piggyback2Cells` has a distinct row coordinate. -/
theorem nodup_row_piggyback2Cells {n k s L : ℕ} (hk_le : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) (hLs : L < s) (u : Fin L) (j : Fin ((n - k) * (n - k - 1))) :
    ((piggyback2Cells n k s L hk_le hs2 hsr hL1 hLs u j).map Prod.fst).Nodup := by
  rw [piggyback2Cells_def, List.map_map]
  refine (List.nodup_finRange _).map_on fun ℓ₁ _ ℓ₂ _ heq ↦ ?_
  dsimp only [Function.comp_apply, piggyback2CellOf] at heq
  have hv := congrArg Fin.val heq
  let r := n - k
  let blk := (s - (u.1 + 1)) * r
  let idx₁ := ℓ₁.1 * (r * (r - 1)) + j.1
  let idx₂ := ℓ₂.1 * (r * (r - 1)) + j.1
  have hr : 0 < r := Nat.lt_of_lt_of_le (by decide : 0 < 2) (hs2.trans hsr)
  have hblk_pos : 0 < blk :=
    Nat.mul_pos (Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt u.2 hLs)) hr
  have hblk_le : blk ≤ r * (r - 1) := by
    have hsub : s - (u.1 + 1) ≤ r - 1 := by omega
    calc
      blk = (s - (u.1 + 1)) * r := rfl
      _ ≤ (r - 1) * r := Nat.mul_le_mul_right r hsub
      _ = r * (r - 1) := mul_comm _ _
  change phiOffset k L u.1 + idx₁ / blk = phiOffset k L u.1 + idx₂ / blk at hv
  have hdiv_eq : idx₁ / blk = idx₂ / blk := Nat.add_left_cancel hv
  have h12 := div_eq_imp_lt2 hblk_pos hdiv_eq
  have h21 := div_eq_imp_lt2 hblk_pos hdiv_eq.symm
  have hℓ_eq : ℓ₁.1 = ℓ₂.1 := by
    rcases lt_trichotomy ℓ₁.1 ℓ₂.1 with hlt | heq' | hgt
    · have hmul : (ℓ₁.1 + 1) * (r * (r - 1)) ≤ ℓ₂.1 * (r * (r - 1)) :=
        Nat.mul_le_mul_right _ hlt
      have hring : (ℓ₁.1 + 1) * (r * (r - 1)) = ℓ₁.1 * (r * (r - 1)) + r * (r - 1) := by ring
      dsimp [idx₁, idx₂] at h21
      omega
    · exact heq'
    · have hmul : (ℓ₂.1 + 1) * (r * (r - 1)) ≤ ℓ₁.1 * (r * (r - 1)) :=
        Nat.mul_le_mul_right _ hgt
      have hring : (ℓ₂.1 + 1) * (r * (r - 1)) = ℓ₂.1 * (r * (r - 1)) + r * (r - 1) := by ring
      dsimp [idx₁, idx₂] at h12
      omega
  exact Fin.ext hℓ_eq

/-- Every cell in `piggyback2Cells` is distinct. -/
theorem piggyback2Cells_nodup {n k s L : ℕ} (hk_le : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) (hLs : L < s) (u : Fin L) (j : Fin ((n - k) * (n - k - 1))) :
    (piggyback2Cells n k s L hk_le hs2 hsr hL1 hLs u j).Nodup :=
  (nodup_row_piggyback2Cells hk_le hs2 hsr hL1 hLs u j).of_map Prod.fst

end Piggyback2Cells

/-! ### Data-node Protect Symbol assignment and `piggyback2Cells` membership -/

section DataAssignment2

/-- Piggyback slot `j : Fin ((n - k) * (n - k - 1))` containing the Protect Symbol of data node
`t` (`ht : t.1 < k`) in block `ℓ' : Fin (s - ((phiPartOf hL1 ⟨t.1, ht⟩).1 + 1))` and column
offset `i' : Fin (n - k)`. -/
@[expose] noncomputable def data2PiggybackIdx (n k s L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L)
    (t : Fin n) (ht : t.1 < k)
    (ℓ' : Fin (s - ((phiPartOf hL1 (⟨t.1, ht⟩ : Fin k)).1 + 1))) (i' : Fin (n - k)) :
    Fin ((n - k) * (n - k - 1)) :=
  let t₀ : Fin k := ⟨t.1, ht⟩
  let u := phiPartOf hL1 t₀
  let q := localIndexOf (mem_phiSet_phiPartOf hL1 t₀)
  let r := n - k
  let blk := (s - (u.1 + 1)) * r
  let pos := q.1 * blk + (ℓ'.1 * r + i'.1)
  have hr2 : 2 ≤ r := hs2.trans hsr
  have hM : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
  ⟨pos % (r * (r - 1)), Nat.mod_lt pos hM⟩

/-- Defining equation for `data2PiggybackIdx`. -/
theorem data2PiggybackIdx_def (n k s L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L)
    (t : Fin n) (ht : t.1 < k)
    (ℓ' : Fin (s - ((phiPartOf hL1 (⟨t.1, ht⟩ : Fin k)).1 + 1))) (i' : Fin (n - k)) :
    data2PiggybackIdx n k s L hs2 hsr hL1 t ht ℓ' i' =
      let t₀ : Fin k := ⟨t.1, ht⟩
      let u := phiPartOf hL1 t₀
      let q := localIndexOf (mem_phiSet_phiPartOf hL1 t₀)
      let r := n - k
      let blk := (s - (u.1 + 1)) * r
      let pos := q.1 * blk + (ℓ'.1 * r + i'.1)
      have hr2 : 2 ≤ r := hs2.trans hsr
      have hM : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
      ⟨pos % (r * (r - 1)), Nat.mod_lt pos hM⟩ := rfl

private lemma eq_of_mod_eq_of_diff_lt {A B M : ℕ} (hmod : A % M = B % M)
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

/-- For any fixed data node `t` (`ht : t.1 < k`), `(ℓ', i') ↦ data2PiggybackIdx ... t ht ℓ' i'` is
injective because `(s - (u + 1)) * r ≤ r * (r - 1)`. -/
theorem data2PiggybackIdx_injective {n k s L : ℕ} (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L)
    (t : Fin n) (ht : t.1 < k) :
    Function.Injective (fun p : Fin (s - ((phiPartOf hL1 (⟨t.1, ht⟩ : Fin k)).1 + 1)) ×
        Fin (n - k) ↦ data2PiggybackIdx n k s L hs2 hsr hL1 t ht p.1 p.2) := by
  intro p₁ p₂ h
  have hv := congrArg Fin.val h
  dsimp only at hv
  rw [data2PiggybackIdx_def, data2PiggybackIdx_def] at hv
  dsimp only at hv
  let r := n - k
  let t₀ : Fin k := ⟨t.1, ht⟩
  let u := phiPartOf hL1 t₀
  let q := localIndexOf (mem_phiSet_phiPartOf hL1 t₀)
  let blk := (s - (u.1 + 1)) * r
  let x₁ := p₁.1.1 * r + p₁.2.1
  let x₂ := p₂.1.1 * r + p₂.2.1
  have hr2 : 2 ≤ r := hs2.trans hsr
  have hM : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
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
  change (q.1 * blk + x₁) % (r * (r - 1)) = (q.1 * blk + x₂) % (r * (r - 1)) at hv
  have hx_eq : x₁ = x₂ := by
    rcases le_total x₁ x₂ with hle | hle
    · have htot := eq_of_mod_eq_of_diff_lt hv (Nat.add_le_add_left hle _) (by omega)
      exact Nat.add_left_cancel htot
    · have htot := eq_of_mod_eq_of_diff_lt hv.symm (Nat.add_le_add_left hle _) (by omega)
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

/-- Data cell `(t, col2Idx s (n - k) ⟨ℓ'.1, _⟩ i')` belongs to `piggyback2Cells` for
`u = phiPartOf hL1 ⟨t.1, ht⟩` at slot `j = data2PiggybackIdx ... t ht ℓ' i'`. -/
theorem mem_piggyback2Cells_of_data {n k s L : ℕ} (hk_le : k ≤ n)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (t : Fin n) (ht : t.1 < k)
    (ℓ' : Fin (s - ((phiPartOf hL1 (⟨t.1, ht⟩ : Fin k)).1 + 1))) (i' : Fin (n - k)) :
    (t, col2Idx s (n - k) ⟨ℓ'.1, by omega⟩ i') ∈
      piggyback2Cells n k s L hk_le hs2 hsr hL1 hLs
        (phiPartOf hL1 (⟨t.1, ht⟩ : Fin k))
        (data2PiggybackIdx n k s L hs2 hsr hL1 t ht ℓ' i') := by
  let t₀ : Fin k := ⟨t.1, ht⟩
  let u := phiPartOf hL1 t₀
  let q := localIndexOf (mem_phiSet_phiPartOf hL1 t₀)
  let r := n - k
  let blk := (s - (u.1 + 1)) * r
  let pos := q.1 * blk + (ℓ'.1 * r + i'.1)
  let M := r * (r - 1)
  let j := data2PiggybackIdx n k s L hs2 hsr hL1 t ht ℓ' i'
  have hr2 : 2 ≤ r := hs2.trans hsr
  have hM : 0 < M := Nat.mul_pos (by omega) (by omega)
  have hr : 0 < r := by omega
  have hblk_pos : 0 < blk :=
    Nat.mul_pos (Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt u.2 hLs)) hr
  have hx_lt : ℓ'.1 * r + i'.1 < blk := by
    calc
      ℓ'.1 * r + i'.1 < ℓ'.1 * r + r := Nat.add_lt_add_left i'.2 _
      _ = (ℓ'.1 + 1) * r := by ring
      _ ≤ (s - (u.1 + 1)) * r := Nat.mul_le_mul_right r ℓ'.2
  have hpos_lt : pos < psSize2 k s r L u := by
    rw [psSize2_def]
    calc
      pos = q.1 * blk + (ℓ'.1 * r + i'.1) := rfl
      _ < q.1 * blk + blk := Nat.add_lt_add_left hx_lt _
      _ = (q.1 + 1) * blk := by ring
      _ ≤ phiSize k L u * blk := Nat.mul_le_mul_right blk q.2
  have hj_val : j.1 = pos % M := rfl
  have hj_lt : j.1 < psSize2 k s r L u := by
    rw [hj_val]
    exact (Nat.mod_le pos M).trans_lt hpos_lt
  have hdiv_add : (pos / M) * M + j.1 = pos := by
    have hdm := Nat.div_add_mod pos M
    rw [hj_val, mul_comm]
    exact hdm
  have hℓ_lt : pos / M < piggyback2Count k s r L u j := by
    rw [piggyback2Count_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hj_lt hn)]
    have h1 : (pos / M) * M ≤ psSize2 k s r L u - (j.1 + 1) := by
      have hpos1 : (pos / M) * M + j.1 < psSize2 k s r L u := hdiv_add.symm ▸ hpos_lt
      omega
    have h2 : pos / M ≤ (psSize2 k s r L u - (j.1 + 1)) / M :=
      (Nat.le_div_iff_mul_le hM).mpr h1
    exact Nat.lt_succ_of_le h2
  rw [piggyback2Cells_def, List.mem_map]
  refine ⟨⟨pos / M, hℓ_lt⟩, List.mem_finRange _, ?_⟩
  dsimp only [piggyback2CellOf]
  have hidx_eq : (pos / M) * M + j.1 = pos := hdiv_add
  have hdiv_blk : pos / blk = q.1 := by
    dsimp [pos]
    rw [mul_comm q.1 blk, Nat.mul_add_div hblk_pos, Nat.div_eq_of_lt hx_lt, add_zero]
  have hmod_blk : pos % blk = ℓ'.1 * r + i'.1 := by
    dsimp [pos]
    rw [mul_comm q.1 blk, Nat.mul_add_mod, Nat.mod_eq_of_lt hx_lt]
  have hrem_div : (pos % blk) / r = ℓ'.1 := by
    rw [hmod_blk, mul_comm ℓ'.1 r, Nat.mul_add_div hr, Nat.div_eq_of_lt i'.2, add_zero]
  have hrem_mod : (pos % blk) % r = i'.1 := by
    rw [hmod_blk, mul_comm ℓ'.1 r, Nat.mul_add_mod, Nat.mod_eq_of_lt i'.2]
  have hoff := offset_add_localIndexOf (mem_phiSet_phiPartOf hL1 t₀)
  ext
  · dsimp only
    change phiOffset k L u.1 + ((pos / M) * M + j.1) / blk = t.1
    rw [hidx_eq, hdiv_blk]
    exact hoff
  · change (col2Idx s r _ _).1 = (col2Idx s r ⟨ℓ'.1, by omega⟩ i').1
    rw [col2Idx_val, col2Idx_val]
    dsimp only
    change (((pos / M) * M + j.1) % blk) / r * r + (((pos / M) * M + j.1) % blk) % r =
      ℓ'.1 * r + i'.1
    rw [hidx_eq, hrem_div, hrem_mod]

/-- Complete membership characterization for `piggyback2Cells`: `(t, col)` lies in
`piggyback2Cells ... u j` iff `t` is a data node in group `u`, `col` lies in the first
`s - (u + 1)` blocks, and `data2PiggybackIdx` maps `(t, col)` to `j`. -/
theorem mem_piggyback2Cells_iff {n k s L : ℕ} (hk_le : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) (hLs : L < s) (u : Fin L) (j : Fin ((n - k) * (n - k - 1)))
    (t : Fin n) (col : Fin (s * (n - k))) :
    (t, col) ∈ piggyback2Cells n k s L hk_le hs2 hsr hL1 hLs u j ↔
      ∃ (ht : t.1 < k)
        (hℓ : col.1 / (n - k) < s - ((phiPartOf hL1 (⟨t.1, ht⟩ : Fin k)).1 + 1)),
        u = phiPartOf hL1 (⟨t.1, ht⟩ : Fin k) ∧
        j = data2PiggybackIdx n k s L hs2 hsr hL1 t ht
          ⟨col.1 / (n - k), hℓ⟩ ⟨col.1 % (n - k),
            Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) (hs2.trans hsr))⟩ := by
  let r := n - k
  have hr : 0 < r := Nat.lt_of_lt_of_le (by decide : 0 < 2) (hs2.trans hsr)
  constructor
  · intro hp
    rcases mem_piggyback2Cells_props hk_le hs2 hsr hL1 hLs u j hp with ⟨ht, hmem, hcol_lt, _⟩
    have hu : u = phiPartOf hL1 (⟨t.1, ht⟩ : Fin k) := (phiPartOf_eq_of_mem hL1 hmem).symm
    have hℓ : col.1 / r < s - ((phiPartOf hL1 (⟨t.1, ht⟩ : Fin k)).1 + 1) := by
      rw [← hu, Nat.div_lt_iff_lt_mul hr]
      exact hcol_lt
    rw [piggyback2Cells_def, List.mem_map] at hp
    rcases hp with ⟨ℓ, _, hpair⟩
    let blk := (s - (u.1 + 1)) * r
    let idx := ℓ.1 * (r * (r - 1)) + j.1
    let rem := idx % blk
    have hblk_pos : 0 < blk :=
      Nat.mul_pos (Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt u.2 hLs)) hr
    have ht_eq : t.1 = phiOffset k L u.1 + idx / blk := by
      have := congrArg (fun p : Fin n × Fin (s * r) ↦ p.1.1) hpair
      exact this.symm
    have hcol_eq : col.1 = rem := by
      have := congrArg (fun p : Fin n × Fin (s * r) ↦ p.2.1) hpair
      dsimp only [piggyback2CellOf] at this
      rw [col2Idx_val] at this
      dsimp only at this
      rw [mul_comm, Nat.div_add_mod rem r] at this
      exact this.symm
    let t₀ : Fin k := ⟨t.1, ht⟩
    have hoff := offset_add_localIndexOf (mem_phiSet_phiPartOf hL1 t₀)
    have hphi_eq : phiOffset k L u.1 = phiOffset k L (phiPartOf hL1 t₀).1 :=
      congrArg (fun b : Fin L ↦ phiOffset k L b.1) hu
    have hq_eq : (localIndexOf (mem_phiSet_phiPartOf hL1 t₀)).1 = idx / blk := by
      have hsum_eq :
          phiOffset k L (phiPartOf hL1 t₀).1 + (localIndexOf (mem_phiSet_phiPartOf hL1 t₀)).1 =
            phiOffset k L (phiPartOf hL1 t₀).1 + idx / blk := by
        rw [hoff, ht_eq, hphi_eq]
      exact Nat.add_left_cancel hsum_eq
    have hu_blk : (s - ((phiPartOf hL1 t₀).1 + 1)) * r = blk := by
      rw [← hu]
    have hpos_eq : (localIndexOf (mem_phiSet_phiPartOf hL1 t₀)).1 *
        ((s - ((phiPartOf hL1 t₀).1 + 1)) * r) +
        ((col.1 / r) * r + col.1 % r) = idx := by
      rw [hq_eq, hu_blk, mul_comm (col.1 / r) r, Nat.div_add_mod col.1 r, hcol_eq,
        mul_comm (idx / blk) blk, Nat.div_add_mod idx blk]
    refine ⟨ht, hℓ, hu, ?_⟩
    ext
    rw [data2PiggybackIdx_def]
    dsimp only
    rw [hpos_eq]
    dsimp [idx]
    rw [mul_comm ℓ.1 (r * (r - 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  · rintro ⟨ht, hℓ, rfl, rfl⟩
    have hm := mem_piggyback2Cells_of_data hk_le hs2 hsr hL1 hLs t ht
      ⟨col.1 / r, hℓ⟩ ⟨col.1 % r, Nat.mod_lt _ hr⟩
    have hℓs : col.1 / r < s :=
      hℓ.trans_le (Nat.sub_le _ _)
    have hcol : col2Idx s r ⟨col.1 / r, hℓs⟩ ⟨col.1 % r, Nat.mod_lt _ hr⟩ = col := by
      ext
      rw [col2Idx_val, mul_comm]
      exact Nat.div_add_mod col.1 r
    rwa [hcol] at hm

end DataAssignment2

end Papers.arxiv_2209_09691
