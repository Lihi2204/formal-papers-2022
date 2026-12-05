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

public import Papers.arxiv_2209_09691.Repair1

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Data-Node Linear Repair for `C₁(n, k, m, L)`

This module formalizes Section III.A of Shi, Jiang, Huang, Bai, and Hou
(`arXiv:2209.09691v1`), proving that every systematic data node `t` (`t.1 < k`) of the first
piggybacking code `\mathcal{C}_1(n, k, m, L)` is linearly exact-repairable with total download
`dataRepairBandwidth n k m L hr hL1 t`.

## Main declarations

* `Papers.arxiv_2209_09691.dataPiggybackIdx`:
  unique piggyback row index `\alpha(t, y) \in \{0, \dots, n - k - 2\}` whose piggyback function
  `g(\alpha, \beta)` protects symbol `a_{t, y}` of data node `t` in subset `\Phi_\beta`.
* `Papers.arxiv_2209_09691.dataRepairBandwidth`:
  exact single-node repair bandwidth `k(\beta + 1) + \sum_{y=0}^{m - (\beta + 1) - 1}
  n_{\alpha(t, y) + 1, \beta + 1}` for data node `t`.
* `Papers.arxiv_2209_09691.dataNode_hasLinearRepair`:
  explicit `F`-linear exact-repair scheme `TauCeti.HasLinearRepair` for any data node `t`
  (`t.1 < k`) achieving download `dataRepairBandwidth n k m L hr hL1 t`.

## Source correspondence

* `piggyback-v9.tex`:
  * Section III.A (, lines 348–387): two-step data-node repair algorithm and
    Example 1 data-node repair walkthrough.

## Formalization Notes

* None in Section III.A.
-/

@[expose] public section

namespace Papers.arxiv_2209_09691

open TauCeti

/-! ### Repair method for data nodes -/

section DataNodeRepair

/-- Unique piggyback row index `α : Fin (n - k - 1)` containing symbol `(t, y)` of data node
`t` (`t.1 < k`). -/
noncomputable def dataPiggybackIdx (n k m L : ℕ) (hr : 4 ≤ n - k) (hL1 : 1 ≤ L) (t : Fin n)
    (y : Fin (m - ((phiPartOf hL1 t).1 + 1))) : Fin (n - k - 1) :=
  let β := phiPartOf hL1 t
  let ℓ₀ := localIndexOf (mem_phiSet_phiPartOf hL1 t)
  if β.1 < L - 1 then
    ⟨(ℓ₀.1 * (m - (β.1 + 1)) + y.1) % (n - k - 1), Nat.mod_lt _ (by omega)⟩
  else
    let c := ((m - L) * (n - k)) % (n - k - 1)
    ⟨(ℓ₀.1 * (m - L) + y.1 + c) % (n - k - 1), Nat.mod_lt _ (by omega)⟩

/-- Defining equation for `dataPiggybackIdx`. -/
theorem dataPiggybackIdx_def (n k m L : ℕ) (hr : 4 ≤ n - k) (hL1 : 1 ≤ L) (t : Fin n)
    (y : Fin (m - ((phiPartOf hL1 t).1 + 1))) :
    dataPiggybackIdx n k m L hr hL1 t y =
      let β := phiPartOf hL1 t
      let ℓ₀ := localIndexOf (mem_phiSet_phiPartOf hL1 t)
      if β.1 < L - 1 then
        ⟨(ℓ₀.1 * (m - (β.1 + 1)) + y.1) % (n - k - 1), Nat.mod_lt _ (by omega)⟩
      else
        let c := ((m - L) * (n - k)) % (n - k - 1)
        ⟨(ℓ₀.1 * (m - L) + y.1 + c) % (n - k - 1), Nat.mod_lt _ (by omega)⟩ := rfl

/-- Symbol `(t, y)` of data node `t` (`t.1 < k`) belongs to the active cell list of
`piggyback1` at `(dataPiggybackIdx n k m L hr hL1 t y, phiPartOf hL1 t)`. -/
lemma mem_piggyback1Cells_of_data {n k m L : ℕ}
    (hr : 4 ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m) (hnL : n - k ≤ n / L)
    (t : Fin n) (ht : t.1 < k) (y : Fin (m - ((phiPartOf hL1 t).1 + 1))) :
    (t, ⟨y.1, by have := y.2; omega⟩) ∈
      piggyback1Cells n k m L (by omega) (dataPiggybackIdx n k m L hr hL1 t y)
        (phiPartOf hL1 t) := by
  let β := phiPartOf hL1 t
  have hmem : t ∈ phiSet n L β := mem_phiSet_phiPartOf hL1 t
  let ℓ₀ := localIndexOf hmem
  have hoff : phiOffset n L β.1 + ℓ₀.1 = t.1 := offset_add_localIndexOf hmem
  rw [piggyback1Cells_def]
  split_ifs with hlt
  · dsimp [dataPiggybackIdx]
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot]
    rw [piggyback1CellsLt_def, List.mem_map]
    let w := m - (β.1 + 1)
    have hw : 0 < w := by omega
    let lin := ℓ₀.1 * w + y.1
    let α : Fin (n - k - 1) := ⟨lin % (n - k - 1), Nat.mod_lt _ (by omega)⟩
    have hlin_lt : lin < phiSize n L β * w := by
      have h1 : (ℓ₀.1 + 1) * w ≤ phiSize n L β * w := Nat.mul_le_mul_right _ ℓ₀.2
      have hring : (ℓ₀.1 + 1) * w = ℓ₀.1 * w + w := by ring
      have hy : y.1 < w := y.2
      dsimp [lin]
      omega
    have hdm := Nat.div_add_mod lin (n - k - 1)
    have hcnt : piggyback1Count n k m L α β =
        (phiSize n L β * w - (α.1 + 1)) / (n - k - 1) + 1 := by
      rw [piggyback1Count_def]
      change (if (phiPartOf hL1 t).1 < L - 1 then _ else _) = _
      simp only [hlt, ite_true]
      rfl
    have hqd_le : (lin / (n - k - 1)) * (n - k - 1) ≤ phiSize n L β * w - (α.1 + 1) := by
      have hα_val : α.1 = lin % (n - k - 1) := rfl
      rw [mul_comm] at hdm
      omega
    have hq_le : lin / (n - k - 1) ≤ (phiSize n L β * w - (α.1 + 1)) / (n - k - 1) := by
      calc
        lin / (n - k - 1) = ((lin / (n - k - 1)) * (n - k - 1)) / (n - k - 1) :=
          (Nat.mul_div_cancel _ (by omega)).symm
        _ ≤ (phiSize n L β * w - (α.1 + 1)) / (n - k - 1) :=
          Nat.div_le_div_right hqd_le
    refine ⟨⟨lin / (n - k - 1), by
      change lin / (n - k - 1) < piggyback1Count n k m L α β
      rw [hcnt]
      exact Nat.lt_succ_of_le hq_le⟩, List.mem_finRange _, ?_⟩
    have hidx_eq : (lin / (n - k - 1)) * (n - k - 1) + α.1 = lin := by
      have hα_val : α.1 = lin % (n - k - 1) := rfl
      rw [hα_val, mul_comm]
      exact hdm
    have hdiv_w : lin / w = ℓ₀.1 := by
      dsimp [lin]
      rw [mul_comm ℓ₀.1 w, Nat.mul_add_div hw, Nat.div_eq_of_lt y.2, add_zero]
    have hmod_w : lin % w = y.1 := by
      dsimp [lin]
      rw [mul_comm ℓ₀.1 w, Nat.mul_add_mod, Nat.mod_eq_of_lt y.2]
    ext
    · dsimp
      change (phiOffset n L β.1 + ((lin / (n - k - 1)) * (n - k - 1) + α.1) / w) % n = t.1
      rw [hidx_eq, hdiv_w, hoff, Nat.mod_eq_of_lt t.2]
    · dsimp
      change (((lin / (n - k - 1)) * (n - k - 1) + α.1) % w) % m = y.1
      rw [hidx_eq, hmod_w, Nat.mod_eq_of_lt (by have := y.2; omega)]
  · rw [List.mem_append]
    left
    dsimp [dataPiggybackIdx]
    rw [ite_eq_right_iff.mpr fun hlt' ↦ absurd hlt' hlt]
    generalize hα_gen : (⟨((t.1 - phiOffset n L (phiPartOf hL1 t).1) * (m - L) + y.1 +
        (m - L) * (n - k) % (n - k - 1)) % (n - k - 1),
        Nat.mod_lt _ (by omega)⟩ : Fin (n - k - 1)) = α
    have hβ_eq : β = ⟨L - 1, Nat.sub_lt hL1 Nat.one_pos⟩ := by
      ext
      dsimp
      have := β.2
      omega
    have hlast_off : phiOffset n L β.1 + phiSize n L β = n := by
      rw [← phiOffset_succ, hβ_eq, Nat.sub_add_cancel hL1, phiOffset_last n hL1]
    have hℓ₀_sub : ℓ₀.1 < phiSize n L β - (n - k) := by omega
    let w := m - L
    have hw : 0 < w := by omega
    have hw_eq : m - (β.1 + 1) = w := by
      have : β.1 = L - 1 := congrArg Fin.val hβ_eq
      dsimp [w]
      omega
    let c := ((m - L) * (n - k)) % (n - k - 1)
    let lin := ℓ₀.1 * w + y.1
    have hsub_t : t.1 - phiOffset n L (phiPartOf hL1 t).1 = ℓ₀.1 := by
      change t.1 - phiOffset n L β.1 = ℓ₀.1
      omega
    have hα_val : α.1 = (lin + c) % (n - k - 1) := by
      rw [← hα_gen]
      dsimp [lin, w, c]
      rw [hsub_t]
    rw [piggyback1ProtectCellsLast_def, List.mem_map]
    have hlin_lt : lin < (phiSize n L β - (n - k)) * w := by
      have h1 : (ℓ₀.1 + 1) * w ≤ (phiSize n L β - (n - k)) * w :=
        Nat.mul_le_mul_right _ hℓ₀_sub
      have hring : (ℓ₀.1 + 1) * w = ℓ₀.1 * w + w := by ring
      have hy : y.1 < w := hw_eq ▸ y.2
      dsimp [lin]
      omega
    have hdm := Nat.div_add_mod (lin + c) (n - k - 1)
    have hα_le : α.1 + 1 ≤ n - k - 1 := α.2
    have hcnt : piggyback1Count n k m L α β =
        ((phiSize n L β - (n - k)) * w + (n - k - 1 - (α.1 + 1)) + c) / (n - k - 1) :=
      piggyback1Count_last_nat_eq (m := m) hr hL1 hnL α β hlt
    have hq_lt : (lin + c) / (n - k - 1) < piggyback1Count n k m L α β := by
      rw [hcnt]
      have hmul : ((lin + c) / (n - k - 1) + 1) * (n - k - 1) ≤
          (phiSize n L β - (n - k)) * w + (n - k - 1 - (α.1 + 1)) + c := by
        have hring : ((lin + c) / (n - k - 1) + 1) * (n - k - 1) =
            (n - k - 1) * ((lin + c) / (n - k - 1)) + (n - k - 1) := by ring
        omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
    let q : Fin (piggyback1Count n k m L α β) := ⟨(lin + c) / (n - k - 1), hq_lt⟩
    have hidx_eq : q.1 * (n - k - 1) + α.1 = lin + c := by
      dsimp [q]
      rw [hα_val, mul_comm]
      exact hdm
    have hfilt : q ∈ (List.finRange (piggyback1Count n k m L α β)).filter fun ℓ ↦
        decide ((1 : ℤ) ≤ ((ℓ.1 * (n - k - 1) + (α.1 + 1) : ℕ) : ℤ) - (c : ℤ)) := by
      rw [List.mem_filter]
      refine ⟨List.mem_finRange q, decide_eq_true ?_⟩
      omega
    have hdiv_w : lin / w = ℓ₀.1 := by
      dsimp [lin]
      rw [mul_comm ℓ₀.1 w, Nat.mul_add_div hw, Nat.div_eq_of_lt (hw_eq ▸ y.2), add_zero]
    have hmod_w : lin % w = y.1 := by
      dsimp [lin]
      rw [mul_comm ℓ₀.1 w, Nat.mul_add_mod, Nat.mod_eq_of_lt (hw_eq ▸ y.2)]
    refine ⟨q, hfilt, ?_⟩
    ext
    · dsimp
      change (phiOffset n L β.1 + (q.1 * (n - k - 1) + α.1 - c) / w) % n = t.1
      have hsub : q.1 * (n - k - 1) + α.1 - c = lin := by omega
      rw [hsub, hdiv_w, hoff, Nat.mod_eq_of_lt t.2]
    · dsimp
      change ((q.1 * (n - k - 1) + α.1 - c) % w) % m = y.1
      have hsub : q.1 * (n - k - 1) + α.1 - c = lin := by omega
      rw [hsub, hmod_w, Nat.mod_eq_of_lt (by have := y.2; omega)]

/-- Exact single-node repair bandwidth (in field symbols) for a data node `t` (`t.1 < k`) of
`\mathcal{C}_1(n, k, m, L)` under the two-phase data-node linear repair algorithm. -/
noncomputable def dataRepairBandwidth (n k m L : ℕ) (hr : 4 ≤ n - k) (hL1 : 1 ≤ L)
    (t : Fin n) : ℕ :=
  let β := phiPartOf hL1 t
  k * (β.1 + 1) +
    ∑ y : Fin (m - (β.1 + 1)), piggyback1TermCount n k m L (dataPiggybackIdx n k m L hr hL1 t y) β

/-- Defining equation for `dataRepairBandwidth`. -/
theorem dataRepairBandwidth_def (n k m L : ℕ) (hr : 4 ≤ n - k) (hL1 : 1 ≤ L)
    (t : Fin n) :
    dataRepairBandwidth n k m L hr hL1 t =
      let β := phiPartOf hL1 t
      k * (β.1 + 1) +
        ∑ y : Fin (m - (β.1 + 1)),
          piggyback1TermCount n k m L (dataPiggybackIdx n k m L hr hL1 t y) β := rfl

/-- Closed-form expression for `dataRepairBandwidth` using `piggyback1TermCount_eq`. -/
theorem dataRepairBandwidth_eq {n k m L : ℕ}
    (hr : 4 ≤ n - k) (hmr : m ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m) (hnL : n - k ≤ n / L)
    (t : Fin n) :
    dataRepairBandwidth n k m L hr hL1 t =
      let β := phiPartOf hL1 t
      k * (β.1 + 1) +
        ∑ y : Fin (m - (β.1 + 1)),
          ((phiSize n L β * (m - (β.1 + 1)) -
            ((dataPiggybackIdx n k m L hr hL1 t y).1 + 1)) / (n - k - 1) + 1) := by
  dsimp [dataRepairBandwidth]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  exact piggyback1TermCount_eq hr hmr hL1 hLm hnL _ _

private def dataStep1Set (n k : ℕ) (t : Fin n) : Set (Fin n) :=
  { i : Fin n | i.1 < k + 1 ∧ i ≠ t }

private lemma ncard_dataStep1Set {n k : ℕ} (hk : k + 1 ≤ n) {t : Fin n} (ht : t.1 < k) :
    (dataStep1Set n k t).ncard = k := by
  have heq : dataStep1Set n k t = dataCoordSet n (k + 1) \ {t} := by
    ext i
    simp [dataStep1Set, dataCoordSet_def, Set.mem_sdiff, Set.mem_singleton_iff]
  have ht_sub : ({t} : Set (Fin n)) ⊆ dataCoordSet n (k + 1) := by
    rw [Set.singleton_subset_iff, mem_dataCoordSet_iff]
    omega
  rw [heq, Set.ncard_sdiff ht_sub, ncard_dataCoordSet hk, Set.ncard_singleton, Nat.add_sub_cancel]

private def dataStep1Rows (n k : ℕ) (hk : k + 1 ≤ n) (t : Fin n) : List (Fin n) :=
  ((List.finRange (k + 1)).map (fun r ↦ ⟨r.1, r.2.trans_le hk⟩)).filter (fun i ↦ decide (i ≠ t))

private lemma length_dataStep1Rows {n k : ℕ} (hk : k + 1 ≤ n) {t : Fin n} (ht : t.1 < k) :
    (dataStep1Rows n k hk t).length = k := by
  dsimp [dataStep1Rows]
  rw [List.filter_map, List.length_map]
  let l := (List.finRange (k + 1)).filter
    (fun r : Fin (k + 1) ↦ decide ((⟨r.1, r.2.trans_le hk⟩ : Fin n) ≠ t))
  change l.length = k
  have hnodup : l.Nodup := (List.nodup_finRange (k + 1)).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  have hset : l.toFinset = Finset.univ.erase ⟨t.1, by omega⟩ := by
    ext r
    simp only [l, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, Nat.add_sub_cancel]

private def dataStep1ColReqs (F : Type*) [Field F] (n k m L : ℕ)
    (hk : k + 1 ≤ n) (hLm : L < m) (t : Fin n) (β : Fin L) (col : Fin (β.1 + 1)) :
    List (Fin n × ((Fin m → F) →ₗ[F] F)) :=
  let colFin : Fin m := ⟨m - (β.1 + 1) + col.1, by have := col.2; have := β.2; omega⟩
  (dataStep1Rows n k hk t).map fun i ↦ (i, colProj F colFin)

private noncomputable def dataStep2YReqs (F : Type*) [Field F] (n k m L : ℕ)
    (hr : 4 ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m) (t : Fin n)
    (y : Fin (m - ((phiPartOf hL1 t).1 + 1))) :
    List (Fin n × ((Fin m → F) →ₗ[F] F)) :=
  let β := phiPartOf hL1 t
  let α := dataPiggybackIdx n k m L hr hL1 t y
  let pRow : Fin n := ⟨k + 1 + α.1, by have := α.2; omega⟩
  let pCol : Fin m := ⟨m - (β.1 + 1), by have := β.2; omega⟩
  let rest := restCells (piggyback1Cells n k m L (by omega) α β) t
  (pRow, colProj F pCol) :: rest.map fun p ↦ (p.1, colProj F p.2)

private noncomputable def dataReqs1 (F : Type*) [Field F] (n k m L : ℕ)
    (hk : k + 1 ≤ n) (hL1 : 1 ≤ L) (hLm : L < m) (t : Fin n) :
    List (Fin n × ((Fin m → F) →ₗ[F] F)) :=
  let β := phiPartOf hL1 t
  (List.finRange (β.1 + 1)).flatMap (dataStep1ColReqs F n k m L hk hLm t β)

private noncomputable def dataReqs2 (F : Type*) [Field F] (n k m L : ℕ)
    (hr : 4 ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m) (t : Fin n) :
    List (Fin n × ((Fin m → F) →ₗ[F] F)) :=
  let β := phiPartOf hL1 t
  (List.finRange (m - (β.1 + 1))).flatMap (dataStep2YReqs F n k m L hr hL1 hLm t)

private noncomputable def dataReqs (F : Type*) [Field F] (n k m L : ℕ)
    (hr : 4 ≤ n - k) (hk : k + 1 ≤ n) (hL1 : 1 ≤ L) (hLm : L < m) (t : Fin n) :
    List (Fin n × ((Fin m → F) →ₗ[F] F)) :=
  dataReqs1 F n k m L hk hL1 hLm t ++ dataReqs2 F n k m L hr hL1 hLm t

private lemma mem_dataStep1Rows {n k : ℕ} (hk : k + 1 ≤ n) (t : Fin n)
    (x : dataStep1Set n k t) : x.1 ∈ dataStep1Rows n k hk t := by
  rcases x with ⟨x, hxlt, hxne⟩
  dsimp [dataStep1Rows]
  rw [List.mem_filter]
  refine ⟨?_, decide_eq_true hxne⟩
  rw [List.mem_map]
  exact ⟨⟨x, hxlt⟩, List.mem_finRange _, Fin.ext rfl⟩

private lemma length_dataStep1ColReqs (F : Type*) [Field F] (n k m L : ℕ)
    (hk : k + 1 ≤ n) (hLm : L < m) (t : Fin n) {ht : t.1 < k} (β : Fin L)
    (col : Fin (β.1 + 1)) :
    (dataStep1ColReqs F n k m L hk hLm t β col).length = k := by
  dsimp [dataStep1ColReqs]
  rw [List.length_map]
  exact length_dataStep1Rows hk ht

private lemma length_dataStep2YReqs (F : Type*) [Field F] (n k m L : ℕ)
    (hr : 4 ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m) (t : Fin n)
    (y : Fin (m - ((phiPartOf hL1 t).1 + 1))) :
    (dataStep2YReqs F n k m L hr hL1 hLm t y).length =
      (restCells (piggyback1Cells n k m L (by omega)
        (dataPiggybackIdx n k m L hr hL1 t y) (phiPartOf hL1 t)) t).length + 1 := by
  simp only [dataStep2YReqs, List.length_cons, List.length_map]

private def dataPull1 (F : Type*) [Field F] (n k : ℕ) (hk : k + 1 ≤ n) (t : Fin n)
    (ht : t.1 < k) : (Fin k → F) →ₗ[F] (dataStep1Set n k t → F) where
  toFun v x := v ⟨(findRowIdx (dataStep1Rows n k hk t) x.1 (mem_dataStep1Rows hk t x)).1,
    Nat.lt_of_lt_of_eq (findRowIdx (dataStep1Rows n k hk t) x.1 (mem_dataStep1Rows hk t x)).2
      (length_dataStep1Rows hk ht)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def dataDec1 {F : Type*} [Field F] [DecidableEq F] {n k m L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hk : k + 1 ≤ n) (hL1 : 1 ≤ L) (hLm : L < m) (t : Fin n) (ht : t.1 < k) :
    (Fin (dataReqs1 F n k m L hk hL1 hLm t).length → F) →ₗ[F]
      (∀ _ : Fin ((phiPartOf hL1 t).1 + 1), Fin k → F) :=
  let β := phiPartOf hL1 t
  let recCol : (Fin k → F) →ₗ[F] (Fin k → F) :=
    (mdsRecoverLinear hMDS hdim (ncard_dataStep1Set hk ht)).comp (dataPull1 F n k hk t ht)
  { toFun := fun v col ↦
      let col' : Fin (List.finRange (β.1 + 1)).length :=
        ⟨col.1, Nat.lt_of_lt_of_eq col.2 List.length_finRange.symm⟩
      recCol (fun idx ↦
        let idx' : Fin (dataStep1ColReqs F n k m L hk hLm t β
            (List.finRange (β.1 + 1))[col']).length :=
          ⟨idx.1, Nat.lt_of_lt_of_eq idx.2 (length_dataStep1ColReqs F n k m L hk hLm t
            (ht := ht) β _).symm⟩
        splitFlatMap (List.finRange (β.1 + 1)) (dataStep1ColReqs F n k m L hk hLm t β)
          v col' idx')
    map_add' := fun v₁ v₂ ↦ by
      ext col j
      let col' : Fin (List.finRange (β.1 + 1)).length :=
        ⟨col.1, Nat.lt_of_lt_of_eq col.2 List.length_finRange.symm⟩
      have hfun : (fun idx : Fin k ↦ splitFlatMap (List.finRange (β.1 + 1))
          (dataStep1ColReqs F n k m L hk hLm t β) (v₁ + v₂) col'
          ⟨idx.1, Nat.lt_of_lt_of_eq idx.2 (length_dataStep1ColReqs F n k m L hk hLm t
            (ht := ht) β _).symm⟩) =
          (fun idx : Fin k ↦ splitFlatMap (List.finRange (β.1 + 1))
            (dataStep1ColReqs F n k m L hk hLm t β) v₁ col'
            ⟨idx.1, Nat.lt_of_lt_of_eq idx.2 (length_dataStep1ColReqs F n k m L hk hLm t
              (ht := ht) β _).symm⟩) +
          (fun idx : Fin k ↦ splitFlatMap (List.finRange (β.1 + 1))
            (dataStep1ColReqs F n k m L hk hLm t β) v₂ col'
            ⟨idx.1, Nat.lt_of_lt_of_eq idx.2 (length_dataStep1ColReqs F n k m L hk hLm t
              (ht := ht) β _).symm⟩) := rfl
      exact congrFun (hfun ▸ recCol.map_add _ _) j
    map_smul' := fun c v ↦ by
      ext col j
      let col' : Fin (List.finRange (β.1 + 1)).length :=
        ⟨col.1, Nat.lt_of_lt_of_eq col.2 List.length_finRange.symm⟩
      have hfun : (fun idx : Fin k ↦ splitFlatMap (List.finRange (β.1 + 1))
          (dataStep1ColReqs F n k m L hk hLm t β) (c • v) col'
          ⟨idx.1, Nat.lt_of_lt_of_eq idx.2 (length_dataStep1ColReqs F n k m L hk hLm t
            (ht := ht) β _).symm⟩) =
          c • (fun idx : Fin k ↦ splitFlatMap (List.finRange (β.1 + 1))
            (dataStep1ColReqs F n k m L hk hLm t β) v col'
            ⟨idx.1, Nat.lt_of_lt_of_eq idx.2 (length_dataStep1ColReqs F n k m L hk hLm t
              (ht := ht) β _).symm⟩) := rfl
      exact congrFun (hfun ▸ recCol.map_smul c _) j }

private noncomputable def dataDec2 {F : Type*} [Field F] [DecidableEq F] {n k m L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hr : 4 ≤ n - k) (hk : k + 1 ≤ n) (hL1 : 1 ≤ L) (hLm : L < m) (t : Fin n) (ht : t.1 < k) :
    (Fin (dataReqs1 F n k m L hk hL1 hLm t ++ dataReqs2 F n k m L hr hL1 hLm t).length → F) →ₗ[F]
      (Fin (m - ((phiPartOf hL1 t).1 + 1)) → F) :=
  let β := phiPartOf hL1 t
  { toFun := fun v y ↦
      let α := dataPiggybackIdx n k m L hr hL1 t y
      let y' : Fin (List.finRange (m - (β.1 + 1))).length :=
        ⟨y.1, Nat.lt_of_lt_of_eq y.2 List.length_finRange.symm⟩
      let hy_get : (List.finRange (m - (β.1 + 1)))[y'] = y := List.getElem_finRange y'.2
      let rest := restCells (piggyback1Cells n k m L (by omega) α β) t
      let parityCell := splitFlatMap (List.finRange (m - (β.1 + 1)))
        (dataStep2YReqs F n k m L hr hL1 hLm t)
        (splitAppendRight (dataReqs1 F n k m L hk hL1 hLm t)
          (dataReqs2 F n k m L hr hL1 hLm t) v) y'
        ⟨0, by rw [hy_get, length_dataStep2YReqs]; exact Nat.zero_lt_succ _⟩
      let baseParity := paritySym hMDS hdim ⟨α.1 + 1, by have := α.2; omega⟩
        (dataDec1 hMDS hdim hk hL1 hLm t ht
          (splitAppendLeft (dataReqs1 F n k m L hk hL1 hLm t)
            (dataReqs2 F n k m L hr hL1 hLm t) v) ⟨0, by omega⟩)
      let restSum := ∑ j : Fin rest.length,
        splitFlatMap (List.finRange (m - (β.1 + 1)))
          (dataStep2YReqs F n k m L hr hL1 hLm t)
          (splitAppendRight (dataReqs1 F n k m L hk hL1 hLm t)
            (dataReqs2 F n k m L hr hL1 hLm t) v) y'
          ⟨j.1 + 1, by rw [hy_get, length_dataStep2YReqs]; exact Nat.add_lt_add_right j.2 1⟩
      parityCell - baseParity - restSum
    map_add' := fun v₁ v₂ ↦ by
      ext y
      have h0 : splitFlatMap (List.finRange (m - (β.1 + 1)))
          (dataStep2YReqs F n k m L hr hL1 hLm t)
          (splitAppendRight (dataReqs1 F n k m L hk hL1 hLm t)
            (dataReqs2 F n k m L hr hL1 hLm t) (v₁ + v₂))
          ⟨y.1, Nat.lt_of_lt_of_eq y.2 List.length_finRange.symm⟩
          ⟨0, by simp only [Fin.getElem_fin, List.getElem_finRange, length_dataStep2YReqs]
                 exact Nat.zero_lt_succ _⟩ =
          splitFlatMap (List.finRange (m - (β.1 + 1)))
            (dataStep2YReqs F n k m L hr hL1 hLm t)
            (splitAppendRight (dataReqs1 F n k m L hk hL1 hLm t)
              (dataReqs2 F n k m L hr hL1 hLm t) v₁)
            ⟨y.1, Nat.lt_of_lt_of_eq y.2 List.length_finRange.symm⟩
            ⟨0, by simp only [Fin.getElem_fin, List.getElem_finRange, length_dataStep2YReqs]
                   exact Nat.zero_lt_succ _⟩ +
          splitFlatMap (List.finRange (m - (β.1 + 1)))
            (dataStep2YReqs F n k m L hr hL1 hLm t)
            (splitAppendRight (dataReqs1 F n k m L hk hL1 hLm t)
              (dataReqs2 F n k m L hr hL1 hLm t) v₂)
            ⟨y.1, Nat.lt_of_lt_of_eq y.2 List.length_finRange.symm⟩
            ⟨0, by simp only [Fin.getElem_fin, List.getElem_finRange, length_dataStep2YReqs]
                   exact Nat.zero_lt_succ _⟩ :=
        rfl
      have hdec_add : dataDec1 hMDS hdim hk hL1 hLm t ht
          (splitAppendLeft (dataReqs1 F n k m L hk hL1 hLm t)
            (dataReqs2 F n k m L hr hL1 hLm t) (v₁ + v₂)) ⟨0, by omega⟩ =
          dataDec1 hMDS hdim hk hL1 hLm t ht
            (splitAppendLeft (dataReqs1 F n k m L hk hL1 hLm t)
              (dataReqs2 F n k m L hr hL1 hLm t) v₁) ⟨0, by omega⟩ +
          dataDec1 hMDS hdim hk hL1 hLm t ht
            (splitAppendLeft (dataReqs1 F n k m L hk hL1 hLm t)
              (dataReqs2 F n k m L hr hL1 hLm t) v₂) ⟨0, by omega⟩ :=
        congrFun ((dataDec1 hMDS hdim hk hL1 hLm t ht).map_add _ _) ⟨0, by omega⟩
      have hj : ∀ j : Fin (restCells (piggyback1Cells n k m L (by omega)
          (dataPiggybackIdx n k m L hr hL1 t y) β) t).length,
          splitFlatMap (List.finRange (m - (β.1 + 1)))
            (dataStep2YReqs F n k m L hr hL1 hLm t)
            (splitAppendRight (dataReqs1 F n k m L hk hL1 hLm t)
              (dataReqs2 F n k m L hr hL1 hLm t) (v₁ + v₂))
            ⟨y.1, Nat.lt_of_lt_of_eq y.2 List.length_finRange.symm⟩
            ⟨j.1 + 1, by simp only [Fin.getElem_fin, List.getElem_finRange,
                           length_dataStep2YReqs]
                         exact Nat.add_lt_add_right j.2 1⟩ =
          splitFlatMap (List.finRange (m - (β.1 + 1)))
            (dataStep2YReqs F n k m L hr hL1 hLm t)
            (splitAppendRight (dataReqs1 F n k m L hk hL1 hLm t)
              (dataReqs2 F n k m L hr hL1 hLm t) v₁)
            ⟨y.1, Nat.lt_of_lt_of_eq y.2 List.length_finRange.symm⟩
            ⟨j.1 + 1, by simp only [Fin.getElem_fin, List.getElem_finRange,
                           length_dataStep2YReqs]
                         exact Nat.add_lt_add_right j.2 1⟩ +
          splitFlatMap (List.finRange (m - (β.1 + 1)))
            (dataStep2YReqs F n k m L hr hL1 hLm t)
            (splitAppendRight (dataReqs1 F n k m L hk hL1 hLm t)
              (dataReqs2 F n k m L hr hL1 hLm t) v₂)
            ⟨y.1, Nat.lt_of_lt_of_eq y.2 List.length_finRange.symm⟩
            ⟨j.1 + 1, by simp only [Fin.getElem_fin, List.getElem_finRange,
                           length_dataStep2YReqs]
                         exact Nat.add_lt_add_right j.2 1⟩ := fun _ ↦ rfl
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
      rw [h0, hdec_add, (paritySym hMDS hdim _).map_add]
      simp_rw [hj, Finset.sum_add_distrib]
      ring
    map_smul' := fun c v ↦ by
      ext y
      have h0 : splitFlatMap (List.finRange (m - (β.1 + 1)))
          (dataStep2YReqs F n k m L hr hL1 hLm t)
          (splitAppendRight (dataReqs1 F n k m L hk hL1 hLm t)
            (dataReqs2 F n k m L hr hL1 hLm t) (c • v))
          ⟨y.1, Nat.lt_of_lt_of_eq y.2 List.length_finRange.symm⟩
          ⟨0, by simp only [Fin.getElem_fin, List.getElem_finRange, length_dataStep2YReqs]
                 exact Nat.zero_lt_succ _⟩ =
          c * splitFlatMap (List.finRange (m - (β.1 + 1)))
            (dataStep2YReqs F n k m L hr hL1 hLm t)
            (splitAppendRight (dataReqs1 F n k m L hk hL1 hLm t)
              (dataReqs2 F n k m L hr hL1 hLm t) v)
            ⟨y.1, Nat.lt_of_lt_of_eq y.2 List.length_finRange.symm⟩
            ⟨0, by simp only [Fin.getElem_fin, List.getElem_finRange, length_dataStep2YReqs]
                   exact Nat.zero_lt_succ _⟩ :=
        rfl
      have hdec_smul : dataDec1 hMDS hdim hk hL1 hLm t ht
          (splitAppendLeft (dataReqs1 F n k m L hk hL1 hLm t)
            (dataReqs2 F n k m L hr hL1 hLm t) (c • v)) ⟨0, by omega⟩ =
          c • dataDec1 hMDS hdim hk hL1 hLm t ht
            (splitAppendLeft (dataReqs1 F n k m L hk hL1 hLm t)
              (dataReqs2 F n k m L hr hL1 hLm t) v) ⟨0, by omega⟩ :=
        congrFun ((dataDec1 hMDS hdim hk hL1 hLm t ht).map_smul c _) ⟨0, by omega⟩
      have hj : ∀ j : Fin (restCells (piggyback1Cells n k m L (by omega)
          (dataPiggybackIdx n k m L hr hL1 t y) β) t).length,
          splitFlatMap (List.finRange (m - (β.1 + 1)))
            (dataStep2YReqs F n k m L hr hL1 hLm t)
            (splitAppendRight (dataReqs1 F n k m L hk hL1 hLm t)
              (dataReqs2 F n k m L hr hL1 hLm t) (c • v))
            ⟨y.1, Nat.lt_of_lt_of_eq y.2 List.length_finRange.symm⟩
            ⟨j.1 + 1, by simp only [Fin.getElem_fin, List.getElem_finRange,
                           length_dataStep2YReqs]
                         exact Nat.add_lt_add_right j.2 1⟩ =
          c * splitFlatMap (List.finRange (m - (β.1 + 1)))
            (dataStep2YReqs F n k m L hr hL1 hLm t)
            (splitAppendRight (dataReqs1 F n k m L hk hL1 hLm t)
              (dataReqs2 F n k m L hr hL1 hLm t) v)
            ⟨y.1, Nat.lt_of_lt_of_eq y.2 List.length_finRange.symm⟩
            ⟨j.1 + 1, by simp only [Fin.getElem_fin, List.getElem_finRange,
                           length_dataStep2YReqs]
                         exact Nat.add_lt_add_right j.2 1⟩ := fun _ ↦ rfl
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [h0, hdec_smul, (paritySym hMDS hdim _).map_smul, smul_eq_mul]
      simp_rw [hj, ← Finset.mul_sum]
      ring }

private noncomputable def dataDec {F : Type*} [Field F] [DecidableEq F] {n k m L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hr : 4 ≤ n - k) (hk : k + 1 ≤ n) (hL1 : 1 ≤ L) (hLm : L < m) (t : Fin n) (ht : t.1 < k) :
    (Fin (dataReqs1 F n k m L hk hL1 hLm t ++ dataReqs2 F n k m L hr hL1 hLm t).length → F) →ₗ[F]
      (Fin m → F) :=
  let β := phiPartOf hL1 t
  { toFun := fun v j ↦
      if hj : j.1 < m - (β.1 + 1) then
        dataDec2 hMDS hdim hr hk hL1 hLm t ht v ⟨j.1, hj⟩
      else
        dataDec1 hMDS hdim hk hL1 hLm t ht
          (splitAppendLeft (dataReqs1 F n k m L hk hL1 hLm t)
            (dataReqs2 F n k m L hr hL1 hLm t) v)
          ⟨j.1 - (m - (β.1 + 1)), by have := j.2; omega⟩ ⟨t.1, ht⟩
    map_add' := fun v₁ v₂ ↦ by
      ext j
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
      split_ifs <;> simp only [map_add, Pi.add_apply]
    map_smul' := fun c v ↦ by
      ext j
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> simp only [map_smul, Pi.smul_apply, smul_eq_mul] }

/-- Every data node `t` (`t.1 < k`) of `\mathcal{C}_1(n, k, m, L)` admits an explicit linear
exact-repair scheme downloading `dataRepairBandwidth n k m L hr hL1 t` field symbols. -/
theorem dataNode_hasLinearRepair {F : Type*} [Field F] [DecidableEq F] {n k m L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hr : 4 ≤ n - k) (hmr : m ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m) (hnL : n - k ≤ n / L)
    (t : Fin n) (ht : t.1 < k) :
    ∃ β : ({t}ᶜ : Set (Fin n)) → ℕ,
      TauCeti.HasLinearRepair (code1 m L hMDS hdim) t {t}ᶜ β ∧
      ∑ i : ({t}ᶜ : Set (Fin n)), β i = dataRepairBandwidth n k m L hr hL1 t := by
  let β := phiPartOf hL1 t
  have hk_add : k + 1 ≤ n := by omega
  let reqs1 := dataReqs1 F n k m L hk_add hL1 hLm t
  let reqs2 := dataReqs2 F n k m L hr hL1 hLm t
  let reqs := dataReqs F n k m L hr hk_add hL1 hLm t
  have hsurv : ∀ r ∈ reqs, r.1 ≠ t := by
    intro r hr_mem
    dsimp [reqs, dataReqs, reqs1, dataReqs1, reqs2, dataReqs2] at hr_mem
    rw [List.mem_append] at hr_mem
    rcases hr_mem with hr1 | hr2
    · rw [List.mem_flatMap] at hr1
      rcases hr1 with ⟨col, _, hcol⟩
      dsimp [dataStep1ColReqs] at hcol
      rw [List.mem_map] at hcol
      rcases hcol with ⟨i, hi, rfl⟩
      exact of_decide_eq_true (List.mem_filter.mp hi).2
    · rw [List.mem_flatMap] at hr2
      rcases hr2 with ⟨y, _, hy⟩
      dsimp [dataStep2YReqs] at hy
      rcases List.mem_cons.mp hy with rfl | hrest
      · exact Fin.ne_of_val_ne (by dsimp; omega)
      · rw [List.mem_map] at hrest
        rcases hrest with ⟨p, hp, rfl⟩
        exact mem_restCells_row_ne _ t hp
  have hlen1 : reqs1.length = k * (β.1 + 1) := by
    dsimp [reqs1, dataReqs1]
    rw [List.length_flatMap]
    have hmap : ((List.finRange (β.1 + 1)).map
        (fun col ↦ (dataStep1ColReqs F n k m L hk_add hLm t β col).length)) =
        List.replicate (β.1 + 1) k := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      rw [List.getElem_map, List.getElem_replicate]
      have hi_lt : i < β.1 + 1 := by
        rw [List.length_map, List.length_finRange] at hi1
        exact hi1
      have hfin : (List.finRange (β.1 + 1))[i]'(by rw [List.length_finRange]; exact hi_lt) =
          ⟨i, hi_lt⟩ := List.getElem_finRange (by rw [List.length_finRange]; exact hi_lt)
      rw [hfin]
      exact length_dataStep1ColReqs F n k m L hk_add hLm t (ht := ht) β ⟨i, hi_lt⟩
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
  have hlen2 : reqs2.length =
      ∑ y : Fin (m - (β.1 + 1)),
        piggyback1TermCount n k m L (dataPiggybackIdx n k m L hr hL1 t y) β := by
    dsimp [reqs2, dataReqs2]
    rw [List.length_flatMap, list_map_finRange_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [length_dataStep2YReqs]
    let α := dataPiggybackIdx n k m L hr hL1 t y
    have hmem_y := mem_piggyback1Cells_of_data hr hL1 hLm hnL t ht y
    have hnodup_y := nodup_row_piggyback1Cells hr hmr hL1 hLm hnL α β
    have hrest_len := (restCells_props_of_nodup (piggyback1Cells n k m L (by omega) α β)
      hnodup_y t ⟨y.1, by have := y.2; omega⟩ hmem_y (fun _ ↦ (0 : ℕ))).1
    have hpos_len : 1 ≤ (piggyback1Cells n k m L (by omega) α β).length :=
      List.length_pos_of_mem hmem_y
    rw [hrest_len, ← length_piggyback1Cells n k m L (by omega) α β]
    omega
  have hlen_total : reqs.length = dataRepairBandwidth n k m L hr hL1 t := by
    dsimp [reqs, dataReqs, dataRepairBandwidth]
    rw [List.length_append, hlen1, hlen2]
  refine (hasLinearRepair_of_requests (code1 m L hMDS hdim) t reqs hsurv
    (dataDec hMDS hdim hr hk_add hL1 hLm t ht) ?_).imp
    fun β_map h ↦ ⟨h.1, h.2.trans hlen_total⟩
  intro c hc
  rw [mem_code1_iff] at hc
  obtain ⟨a, rfl⟩ := hc
  let obs : Fin reqs.length → F :=
    fun idx ↦ (reqs[idx]).2 (code1Encode m L hMDS hdim a (reqs[idx]).1)
  have hobs : ∀ idx : Fin reqs.length,
      obs idx = (reqs[idx]).2 (code1Encode m L hMDS hdim a (reqs[idx]).1) := fun _ ↦ rfl
  have hdec1 : ∀ col : Fin (β.1 + 1),
      dataDec1 hMDS hdim hk_add hL1 hLm t ht (splitAppendLeft reqs1 reqs2 obs) col =
        a ⟨m - (β.1 + 1) + col.1, by have := col.2; have := β.2; omega⟩ := by
    intro col
    let colFin : Fin m := ⟨m - (β.1 + 1) + col.1, by have := col.2; have := β.2; omega⟩
    let col' : Fin (List.finRange (β.1 + 1)).length :=
      ⟨col.1, Nat.lt_of_lt_of_eq col.2 List.length_finRange.symm⟩
    have hcol_get : (List.finRange (β.1 + 1))[col'] = col := List.getElem_finRange col'.2
    have hpull : dataPull1 F n k hk_add t ht (fun idx ↦
        let idx' : Fin (dataStep1ColReqs F n k m L hk_add hLm t β
            (List.finRange (β.1 + 1))[col']).length :=
          ⟨idx.1, Nat.lt_of_lt_of_eq idx.2 (length_dataStep1ColReqs F n k m L hk_add hLm t
            (ht := ht) β _).symm⟩
        splitFlatMap (List.finRange (β.1 + 1)) (dataStep1ColReqs F n k m L hk_add hLm t β)
          (splitAppendLeft reqs1 reqs2 obs) col' idx') =
        fun x : dataStep1Set n k t ↦ encodeMDS hMDS hdim (a colFin) x.1 := by
      ext x
      dsimp [dataPull1]
      let idx' : Fin (dataStep1ColReqs F n k m L hk_add hLm t β
          (List.finRange (β.1 + 1))[col']).length :=
        ⟨(findRowIdx (dataStep1Rows n k hk_add t) x.1 (mem_dataStep1Rows hk_add t x)).1,
          Nat.lt_of_lt_of_eq
            (findRowIdx (dataStep1Rows n k hk_add t) x.1 (mem_dataStep1Rows hk_add t x)).2
            ((length_dataStep1Rows hk_add ht).trans
              (length_dataStep1ColReqs F n k m L hk_add hLm t (ht := ht) β _).symm)⟩
      have hflat := splitFlatMap_obs_left (List.finRange (β.1 + 1))
        (dataStep1ColReqs F n k m L hk_add hLm t β) reqs2
        (code1Encode m L hMDS hdim a) obs hobs col' idx'
      have hstep_get : (dataStep1ColReqs F n k m L hk_add hLm t β
          (List.finRange (β.1 + 1))[col'])[idx'] = (x.1, colProj F colFin) := by
        rw [Fin.getElem_fin]
        refine (List.getElem_map _).trans ?_
        congr 1
        · exact getElem_findRowIdx _ x.1 (mem_dataStep1Rows hk_add t x)
        · simp [hcol_get, colFin]
      have hval : splitFlatMap (List.finRange (β.1 + 1))
          (dataStep1ColReqs F n k m L hk_add hLm t β)
          (splitAppendLeft reqs1 reqs2 obs) col'
          ⟨(findRowIdx (dataStep1Rows n k hk_add t) x.1 (mem_dataStep1Rows hk_add t x)).1,
            Nat.lt_of_lt_of_eq
              (findRowIdx (dataStep1Rows n k hk_add t) x.1 (mem_dataStep1Rows hk_add t x)).2
              ((length_dataStep1Rows hk_add ht).trans
                (length_dataStep1ColReqs F n k m L hk_add hLm t (ht := ht) β _).symm)⟩ =
          encodeMDS hMDS hdim (a colFin) x.1 := by
        refine hflat.trans ?_
        rw [hstep_get, colProj_apply]
        rcases x.2 with ⟨hxlt, _⟩
        by_cases hxk : x.1.1 < k
        · rw [code1Encode_data m L hMDS hdim a x.1 hxk colFin,
            encodeMDS_data hMDS hdim (a colFin) x.1 hxk]
        · have hxk_eq : x.1.1 = k := by omega
          rw [code1Encode_first_parity m L hMDS hdim a x.1 hxk_eq colFin,
            encodeMDS_parity hMDS hdim (a colFin) x.1 (by omega)]
          exact congrArg (fun idx ↦ paritySym hMDS hdim idx (a colFin))
            (Fin.ext (by dsimp; omega))
      exact hval
    dsimp [dataDec1]
    change mdsRecoverLinear hMDS hdim (ncard_dataStep1Set hk_add ht) (dataPull1 _ _ _ _ _ _ _) =
      a colFin
    rw [hpull, mdsRecoverLinear_apply]
  have hdec2 : ∀ y : Fin (m - (β.1 + 1)),
      dataDec2 hMDS hdim hr hk_add hL1 hLm t ht obs y =
        a ⟨y.1, by have := y.2; omega⟩ ⟨t.1, ht⟩ := by
    intro y
    let α := dataPiggybackIdx n k m L hr hL1 t y
    let y' : Fin (List.finRange (m - (β.1 + 1))).length :=
      ⟨y.1, Nat.lt_of_lt_of_eq y.2 List.length_finRange.symm⟩
    have hy_get : (List.finRange (m - (β.1 + 1)))[y'] = y := List.getElem_finRange y'.2
    let rest := restCells (piggyback1Cells n k m L (by omega) α β) t
    let pRow : Fin n := ⟨k + 1 + α.1, by have := α.2; omega⟩
    let pCol : Fin m := ⟨m - (β.1 + 1), by have := β.2; omega⟩
    have hpar_cell : splitFlatMap (List.finRange (m - (β.1 + 1)))
        (dataStep2YReqs F n k m L hr hL1 hLm t)
        (splitAppendRight reqs1 reqs2 obs) y'
        ⟨0, by rw [hy_get, length_dataStep2YReqs]; exact Nat.zero_lt_succ _⟩ =
        code1Encode m L hMDS hdim a pRow pCol := by
      let k₀ : Fin (dataStep2YReqs F n k m L hr hL1 hLm t
          (List.finRange (m - (β.1 + 1)))[y']).length :=
        ⟨0, by rw [hy_get, length_dataStep2YReqs]; exact Nat.zero_lt_succ _⟩
      have hflat := splitFlatMap_obs_right reqs1 (List.finRange (m - (β.1 + 1)))
        (dataStep2YReqs F n k m L hr hL1 hLm t) (code1Encode m L hMDS hdim a) obs hobs y' k₀
      have hstep_get : (dataStep2YReqs F n k m L hr hL1 hLm t
          (List.finRange (m - (β.1 + 1)))[y'])[k₀] = (pRow, colProj F pCol) := by
        simp only [hy_get]
        rfl
      refine hflat.trans ?_
      rw [hstep_get, colProj_apply]
    have hbase : paritySym hMDS hdim ⟨α.1 + 1, by have := α.2; omega⟩
        (dataDec1 hMDS hdim hk_add hL1 hLm t ht (splitAppendLeft reqs1 reqs2 obs) ⟨0, by omega⟩) =
        paritySym hMDS hdim ⟨α.1 + 1, by have := α.2; omega⟩ (a pCol) := by
      rw [hdec1 ⟨0, by omega⟩]
      congr 2
    have hrest_sum : (∑ j : Fin rest.length,
        splitFlatMap (List.finRange (m - (β.1 + 1)))
          (dataStep2YReqs F n k m L hr hL1 hLm t)
          (splitAppendRight reqs1 reqs2 obs) y'
          ⟨j.1 + 1, by rw [hy_get, length_dataStep2YReqs]; exact Nat.add_lt_add_right j.2 1⟩) =
        (rest.map fun p ↦ code1Encode m L hMDS hdim a p.1 p.2).sum := by
      rw [← list_map_finRange_sum]
      congr 1
      refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
      rw [List.getElem_map, List.getElem_finRange]
      have hj_lt : j < rest.length := by simpa using hj2
      let kj : Fin (dataStep2YReqs F n k m L hr hL1 hLm t
          (List.finRange (m - (β.1 + 1)))[y']).length :=
        ⟨j + 1, by rw [hy_get, length_dataStep2YReqs]; exact Nat.add_lt_add_right hj_lt 1⟩
      have hflat := splitFlatMap_obs_right reqs1 (List.finRange (m - (β.1 + 1)))
        (dataStep2YReqs F n k m L hr hL1 hLm t) (code1Encode m L hMDS hdim a) obs hobs y' kj
      have hstep_get : (dataStep2YReqs F n k m L hr hL1 hLm t
          (List.finRange (m - (β.1 + 1)))[y'])[kj] = (rest[j].1, colProj F rest[j].2) := by
        rw [Fin.getElem_fin]
        refine (List.getElem_cons_succ _ _ _ _).trans ((List.getElem_map _).trans ?_)
        simp only [hy_get, α, rest]
        rfl
      refine hflat.trans ?_
      rw [hstep_get, colProj_apply, List.getElem_map]
    have hmem_y := mem_piggyback1Cells_of_data hr hL1 hLm hnL t ht y
    have hnodup_y := nodup_row_piggyback1Cells hr hmr hL1 hLm hnL α β
    have hrest_eq := (restCells_props_of_nodup (piggyback1Cells n k m L (by omega) α β)
      hnodup_y t ⟨y.1, by have := y.2; omega⟩ hmem_y
      (fun p ↦ code1Encode m L hMDS hdim a p.1 p.2)).2
    rw [sum_piggyback1Cells hMDS hdim hr hL1 hLm hnL a α β] at hrest_eq
    have hpig : code1Encode m L hMDS hdim a pRow pCol =
        paritySym hMDS hdim ⟨α.1 + 1, by have := α.2; omega⟩ (a pCol) +
          piggyback1 hMDS hdim a α β := by
      rw [code1Encode_parity_piggybacked m L hMDS hdim a pRow (by dsimp [pRow]; omega) pCol
        (by dsimp [pCol]; have := β.2; omega)]
      congr 1
      · exact congrArg (fun idx ↦ paritySym hMDS hdim idx (a pCol))
          (Fin.ext (by dsimp [pRow]; omega))
      · congr 1
        · exact Fin.ext (by dsimp [pRow]; omega)
        · exact Fin.ext (by dsimp [pCol]; have := β.2; omega)
    dsimp [dataDec2]
    change splitFlatMap (List.finRange (m - (β.1 + 1)))
        (dataStep2YReqs F n k m L hr hL1 hLm t)
        (splitAppendRight reqs1 reqs2 obs) y'
        ⟨0, by rw [hy_get, length_dataStep2YReqs]; exact Nat.zero_lt_succ _⟩ -
      paritySym hMDS hdim ⟨α.1 + 1, by have := α.2; omega⟩
        (dataDec1 hMDS hdim hk_add hL1 hLm t ht (splitAppendLeft reqs1 reqs2 obs) ⟨0, by omega⟩) -
      (∑ j : Fin rest.length,
        splitFlatMap (List.finRange (m - (β.1 + 1)))
          (dataStep2YReqs F n k m L hr hL1 hLm t)
          (splitAppendRight reqs1 reqs2 obs) y'
          ⟨j.1 + 1, by rw [hy_get, length_dataStep2YReqs]; exact Nat.add_lt_add_right j.2 1⟩) = _
    rw [hpar_cell, hbase, hrest_sum, hpig, ← hrest_eq,
      code1Encode_data m L hMDS hdim a t ht ⟨y.1, by have := y.2; omega⟩]
    ring
  ext j
  change dataDec hMDS hdim hr hk_add hL1 hLm t ht obs j = code1Encode m L hMDS hdim a t j
  rw [code1Encode_data m L hMDS hdim a t ht j]
  dsimp [dataDec]
  split_ifs with hj
  · exact hdec2 ⟨j.1, hj⟩
  · rw [hdec1 ⟨j.1 - (m - (β.1 + 1)), by have := j.2; omega⟩]
    congr 1
    exact Fin.ext (by dsimp; omega)

end DataNodeRepair

end Papers.arxiv_2209_09691
