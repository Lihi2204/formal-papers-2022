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

public import Papers.arxiv_2209_09691.DataRepair1

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parity-Node Linear Repair and Single-Node Repairability of `C₁(n, k, m, L)`

This module formalizes Section III.B of Shi, Jiang, Huang, Bai, and Hou
(`arXiv:2209.09691v1`), proving that every parity node `t` (`k ≤ t.1`) of the first piggybacking
code `\mathcal{C}_1(n, k, m, L)` is linearly exact-repairable whenever `m < n - k ∨ 2 ≤ L`, and
combining Sections III.A–B into the unified single-node linear repair theorem
`code1_hasLinearRepair`.

## Main declarations

* `Papers.arxiv_2209_09691.parityPiggybackIdx`:
  unique piggyback row index `\alpha = (x + y) \bmod (n - k - 1)` protecting unpiggybacked
  parity cell `(k + x, y)` in the final subset `L - 1`.
* `Papers.arxiv_2209_09691.step3Cells`:
  active cells of `piggyback1Cells` in columns `0, \dots, m - L - 1` downloaded in Step 3 of
  parity-node repair.
* `Papers.arxiv_2209_09691.parityRepairBandwidth`,
  `Papers.arxiv_2209_09691.parityNode_hasLinearRepair`:
  exact parity-node repair bandwidth and explicit linear exact-repair scheme for any parity
  node `t` (`k ≤ t.1`).
* `Papers.arxiv_2209_09691.nodeRepairBandwidth`,
  `Papers.arxiv_2209_09691.code1_hasLinearRepair`:
  unified single-node repair bandwidth `b(t)` and linear exact-repair theorem for every node
  `t : Fin n` of `\mathcal{C}_1(n, k, m, L)`.

## Source correspondence

* `piggyback-v9.tex`:
  * Section III.B (, lines 388–442): three-step parity-node repair algorithm and
    Example 1 parity-node repair walkthrough.

## Formalization Notes

* Section III.B (`piggyback-v9.tex`, lines 395–404): just as in Lemma 2(ii), Step 2 of parity-node
  repair requires `m < n - k ∨ 2 ≤ L` (excluding `(m, L) = (n - k, 1)`, where `g(\alpha + 1, 1)`
  both resides in failed parity node `k + 1 + \alpha` and uses an erased parity symbol from that
  same node). Also, lines 397 and 402 write `g((t - k - 1 + s) \bmod (r - 1), L)` and
  `f_{(t - k + s) \bmod (r - 1)}(\boldsymbol{a}_{m - L + 1})`, whereas `1`-based piggyback
  indices lie in `{1, \dots, r - 1}` (`((t - k - 2 + s) \bmod (r - 1)) + 1`) and `g(\alpha, L)`
  resides in parity row `\alpha + 1` (`f_{\alpha + 1}`), as used in Example 1 (line 435).
* Section III.B (`piggyback-v9.tex`, lines 436–442): in the prose walkthrough of Example 1
  (`\mathcal{C}_1(11, 6, 4, 2)`), Step 3 for Parity 2 lists `f_2(\boldsymbol{a}_2),`
  `f_3(\boldsymbol{a}_1)` (`2` symbols) instead of `f_1(\boldsymbol{a}_1), f_4(\boldsymbol{a}_2),`
  `f_5(\boldsymbol{a}_1)` (`3` symbols for `g(1, 2)`) and omits subtracting already-downloaded
  column-3 symbols in Parities 3–5, reporting individual bandwidths `23, 24, 23, 23` instead of
  the exact algorithm counts `24, 22, 21, 23` (while the general Step 3 sum `(m - L)(k + r) = 22`
  in Lemma 3 is exact).
-/

@[expose] public section

namespace Papers.arxiv_2209_09691

open TauCeti

/-! ### Repair method for parity nodes -/

section ParityNodeRepair

/-- Unique piggyback row index `α = (x + y) mod (n - k - 1)` protecting unpiggybacked parity
cell `(k + x, y)` (`x < n - k`, `y < m - L`) in the final subset `L - 1`. -/
def parityPiggybackIdx (n k m L : ℕ) (hr : 4 ≤ n - k) (x : Fin (n - k)) (y : Fin (m - L)) :
    Fin (n - k - 1) :=
  ⟨(x.1 + y.1) % (n - k - 1), Nat.mod_lt _ (by omega)⟩

/-- Defining equation for `parityPiggybackIdx`. -/
theorem parityPiggybackIdx_def (n k m L : ℕ) (hr : 4 ≤ n - k)
    (x : Fin (n - k)) (y : Fin (m - L)) :
    parityPiggybackIdx n k m L hr x y =
      ⟨(x.1 + y.1) % (n - k - 1), Nat.mod_lt _ (by omega)⟩ := rfl

/-- Unpiggybacked parity cell `(k + x, y)` belongs to `piggyback1Cells` in the final subset
`L - 1` at `parityPiggybackIdx n k m L hr x y`. -/
lemma mem_piggyback1Cells_of_parity {n k m L : ℕ}
    (hr : 4 ≤ n - k) (hmr : m ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m)
    (x : Fin (n - k)) (y : Fin (m - L)) :
    (⟨k + x.1, by omega⟩, ⟨y.1, by omega⟩) ∈
      piggyback1Cells n k m L (by omega) (parityPiggybackIdx n k m L hr x y)
        ⟨L - 1, Nat.sub_lt hL1 Nat.one_pos⟩ := by
  have hnot : ¬ ((⟨L - 1, Nat.sub_lt hL1 Nat.one_pos⟩ : Fin L).1 < L - 1) := by dsimp; omega
  rw [piggyback1Cells_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, List.mem_append]
  right
  rw [piggyback1ParityCellsLast_def, List.mem_map]
  refine ⟨(x, y), ?_, ?_⟩
  · rw [List.mem_filter]
    refine ⟨List.mem_product.mpr ⟨List.mem_finRange x, List.mem_finRange y⟩,
      decide_eq_true ?_⟩
    dsimp [parityPiggybackIdx]
    have hx : x.1 < n - k := x.2
    have hy : y.1 < m - L := y.2
    by_cases hsum : x.1 + y.1 < n - k - 1
    · left
      exact (Nat.mod_eq_of_lt hsum).symm
    · right
      have hsub_lt : x.1 + y.1 - (n - k - 1) < n - k - 1 := by omega
      have hmod : (x.1 + y.1) % (n - k - 1) = x.1 + y.1 - (n - k - 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub_lt]
      rw [hmod]
      omega
  · ext
    · dsimp
      exact Nat.mod_eq_of_lt (by omega)
    · dsimp
      exact Nat.mod_eq_of_lt (by omega)

/-- Active cells of `piggyback1Cells n k m L hm α β` residing in the first `m - L` columns
(`col < m - L`), downloaded during final-column piggyback cancellation in parity-node repair. -/
def step3Cells (n k m L : ℕ) (hm : 0 < m) (α : Fin (n - k - 1)) (β : Fin L) :
    List (Fin n × Fin m) :=
  (piggyback1Cells n k m L hm α β).filter (fun p ↦ decide (p.2.1 < m - L))

/-- Defining equation for `step3Cells`. -/
theorem step3Cells_def (n k m L : ℕ) (hm : 0 < m) (α : Fin (n - k - 1)) (β : Fin L) :
    step3Cells n k m L hm α β =
      (piggyback1Cells n k m L hm α β).filter (fun p ↦ decide (p.2.1 < m - L)) := rfl

/-- Active cells of `piggyback1Cells n k m L hm α β` residing in the last `L` columns
(`m - L ≤ col`), already recovered in the initial MDS phase of parity-node repair. -/
def step3KnownCells (n k m L : ℕ) (hm : 0 < m) (α : Fin (n - k - 1)) (β : Fin L) :
    List (Fin n × Fin m) :=
  (piggyback1Cells n k m L hm α β).filter (fun p ↦ !decide (p.2.1 < m - L))

private lemma sum_step3Cells_add_known {F : Type*} [AddCommMonoid F] {n m L : ℕ}
    (cells : List (Fin n × Fin m)) (g : Fin n × Fin m → F) :
    ((cells.filter (fun p ↦ decide (p.2.1 < m - L))).map g).sum +
      ((cells.filter (fun p ↦ !decide (p.2.1 < m - L))).map g).sum =
      (cells.map g).sum := by
  induction cells with
  | nil => simp
  | cons p ps ih =>
    by_cases hp : p.2.1 < m - L
    · rw [List.filter_cons_of_pos (by simp [hp]), List.filter_cons_of_neg (by simp [hp]),
        List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, add_assoc, ih]
    · rw [List.filter_cons_of_neg (by simp [hp]), List.filter_cons_of_pos (by simp [hp]),
        List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, add_left_comm, ih]

private lemma mem_step3Cells_row_ne {n k m L : ℕ}
    (hr : 4 ≤ n - k) (hmr : m ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m)
    (hmL : m < n - k ∨ 2 ≤ L) (hnL : n - k ≤ n / L)
    (α₀ : Fin (n - k - 1)) (β : Fin L) {p : Fin n × Fin m}
    (hp : p ∈ step3Cells n k m L (by omega) α₀ β) :
    p.1 ≠ ⟨k + 1 + α₀.1, by have := α₀.2; omega⟩ := by
  dsimp [step3Cells] at hp
  rcases List.mem_filter.mp hp with ⟨hp_mem, hp_col⟩
  have hcol_lt : p.2.1 < m - L := of_decide_eq_true hp_col
  rw [piggyback1Cells_def] at hp_mem
  split_ifs at hp_mem with hlt
  · rw [piggyback1CellsLt_def, List.mem_map] at hp_mem
    rcases hp_mem with ⟨ℓ, _, rfl⟩
    let w := m - (β.1 + 1)
    have hw : 0 < w := by omega
    have hidx_lt := (active_protect_idx_bound hr hL1 hLm hnL α₀ β ℓ).1 hlt
    have hdiv_lt : (ℓ.1 * (n - k - 1) + α₀.1) / w < phiSize n L β :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm w (phiSize n L β)]; exact hidx_lt)
    have hlast : phiOffset n L (L - 1 + 1) = n := by
      rw [Nat.sub_add_cancel hL1]
      exact phiOffset_last n hL1
    have hprev : phiOffset n L (L - 1) = n - n / L := by
      have hsucc := phiOffset_succ n L ⟨L - 1, Nat.sub_lt hL1 Nat.one_pos⟩
      dsimp at hsucc
      rw [hlast, phiSize_last n hL1] at hsucc
      omega
    have hle : phiOffset n L (β.1 + 1) ≤ phiOffset n L (L - 1) := phiOffset_mono n L (by omega)
    have hrow_lt : phiOffset n L β.1 + (ℓ.1 * (n - k - 1) + α₀.1) / w < k := by
      have h1 : phiOffset n L β.1 + (ℓ.1 * (n - k - 1) + α₀.1) / w <
          phiOffset n L (β.1 + 1) := by
        rw [phiOffset_succ]
        omega
      omega
    have hrow_n : phiOffset n L β.1 + (ℓ.1 * (n - k - 1) + α₀.1) / w < n := by omega
    intro heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    rw [Nat.mod_eq_of_lt hrow_n] at hv
    omega
  · rw [List.mem_append] at hp_mem
    rcases hp_mem with hprot | hpar
    · rw [piggyback1ProtectCellsLast_def, List.mem_map] at hprot
      rcases hprot with ⟨ℓ, hℓ, rfl⟩
      have hpos : (1 : ℤ) ≤ ((ℓ.1 * (n - k - 1) + (α₀.1 + 1) : ℕ) : ℤ) -
          ((((m - L) * (n - k)) % (n - k - 1) : ℕ) : ℤ) :=
        of_decide_eq_true (List.mem_filter.mp hℓ).2
      have hidx_lt := (active_protect_idx_bound hr hL1 hLm hnL α₀ β ℓ).2 hlt hpos
      have hdiv_lt : (ℓ.1 * (n - k - 1) + α₀.1 - ((m - L) * (n - k)) % (n - k - 1)) /
          (m - L) < phiSize n L β - (n - k) :=
        Nat.div_lt_of_lt_mul
          (by rw [mul_comm (m - L) (phiSize n L β - (n - k))]; exact hidx_lt)
      have hβ_eq : β.1 = L - 1 := by
        have := β.2
        omega
      have hlast_off : phiOffset n L β.1 + phiSize n L β = n := by
        rw [← phiOffset_succ, hβ_eq, Nat.sub_add_cancel hL1, phiOffset_last n hL1]
      have hphi_ge : n - k ≤ phiSize n L β := by
        have hdiv : n / L ≤ phiSize n L β := by
          simp only [phiSize_def]
          split_ifs <;> omega
        exact hnL.trans hdiv
      have hrow_lt : phiOffset n L β.1 +
          (ℓ.1 * (n - k - 1) + α₀.1 - ((m - L) * (n - k)) % (n - k - 1)) / (m - L) < k := by
        omega
      have hrow_n : phiOffset n L β.1 +
          (ℓ.1 * (n - k - 1) + α₀.1 - ((m - L) * (n - k)) % (n - k - 1)) / (m - L) < n := by
        omega
      intro heq
      have hv := congrArg Fin.val heq
      dsimp at hv
      rw [Nat.mod_eq_of_lt hrow_n] at hv
      omega
    · rw [piggyback1ParityCellsLast_def, List.mem_map] at hpar
      rcases hpar with ⟨⟨x, y⟩, hxy, rfl⟩
      have hcond : x.1 + y.1 = α₀.1 ∨ x.1 + y.1 + 1 = α₀.1 + (n - k) :=
        of_decide_eq_true (List.mem_filter.mp hxy).2
      have hrow_n : k + x.1 < n := by omega
      intro heq
      have hv := congrArg Fin.val heq
      dsimp at hv
      rw [Nat.mod_eq_of_lt hrow_n] at hv
      have hy : y.1 < m - L := y.2
      rcases hmL with hm_lt | hL2 <;> omega

private lemma mem_step3KnownCells_row_lt_k {n k m L : ℕ}
    (hr : 4 ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m) (hnL : n - k ≤ n / L)
    (α₀ : Fin (n - k - 1)) (β : Fin L) {p : Fin n × Fin m}
    (hp : p ∈ step3KnownCells n k m L (by omega) α₀ β) :
    p.1.1 < k ∧ m - L ≤ p.2.1 := by
  dsimp [step3KnownCells] at hp
  rcases List.mem_filter.mp hp with ⟨hp_mem, hp_col⟩
  have hcol_ge : m - L ≤ p.2.1 := by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hp_col
    exact hp_col
  refine ⟨?_, hcol_ge⟩
  rw [piggyback1Cells_def] at hp_mem
  split_ifs at hp_mem with hlt
  · rw [piggyback1CellsLt_def, List.mem_map] at hp_mem
    rcases hp_mem with ⟨ℓ, _, rfl⟩
    let w := m - (β.1 + 1)
    have hw : 0 < w := by omega
    have hidx_lt := (active_protect_idx_bound hr hL1 hLm hnL α₀ β ℓ).1 hlt
    have hdiv_lt : (ℓ.1 * (n - k - 1) + α₀.1) / w < phiSize n L β :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm w (phiSize n L β)]; exact hidx_lt)
    have hlast : phiOffset n L (L - 1 + 1) = n := by
      rw [Nat.sub_add_cancel hL1]
      exact phiOffset_last n hL1
    have hprev : phiOffset n L (L - 1) = n - n / L := by
      have hsucc := phiOffset_succ n L ⟨L - 1, Nat.sub_lt hL1 Nat.one_pos⟩
      dsimp at hsucc
      rw [hlast, phiSize_last n hL1] at hsucc
      omega
    have hle : phiOffset n L (β.1 + 1) ≤ phiOffset n L (L - 1) := phiOffset_mono n L (by omega)
    have hrow_lt : phiOffset n L β.1 + (ℓ.1 * (n - k - 1) + α₀.1) / w < k := by
      have h1 : phiOffset n L β.1 + (ℓ.1 * (n - k - 1) + α₀.1) / w <
          phiOffset n L (β.1 + 1) := by
        rw [phiOffset_succ]
        omega
      omega
    have hrow_n : phiOffset n L β.1 + (ℓ.1 * (n - k - 1) + α₀.1) / w < n := by omega
    dsimp
    rw [Nat.mod_eq_of_lt hrow_n]
    exact hrow_lt
  · rw [List.mem_append] at hp_mem
    rcases hp_mem with hprot | hpar
    · rw [piggyback1ProtectCellsLast_def, List.mem_map] at hprot
      rcases hprot with ⟨ℓ, hℓ, rfl⟩
      have hpos : (1 : ℤ) ≤ ((ℓ.1 * (n - k - 1) + (α₀.1 + 1) : ℕ) : ℤ) -
          ((((m - L) * (n - k)) % (n - k - 1) : ℕ) : ℤ) :=
        of_decide_eq_true (List.mem_filter.mp hℓ).2
      have hidx_lt := (active_protect_idx_bound hr hL1 hLm hnL α₀ β ℓ).2 hlt hpos
      have hdiv_lt : (ℓ.1 * (n - k - 1) + α₀.1 - ((m - L) * (n - k)) % (n - k - 1)) /
          (m - L) < phiSize n L β - (n - k) :=
        Nat.div_lt_of_lt_mul
          (by rw [mul_comm (m - L) (phiSize n L β - (n - k))]; exact hidx_lt)
      have hβ_eq : β.1 = L - 1 := by
        have := β.2
        omega
      have hlast_off : phiOffset n L β.1 + phiSize n L β = n := by
        rw [← phiOffset_succ, hβ_eq, Nat.sub_add_cancel hL1, phiOffset_last n hL1]
      have hphi_ge : n - k ≤ phiSize n L β := by
        have hdiv : n / L ≤ phiSize n L β := by
          simp only [phiSize_def]
          split_ifs <;> omega
        exact hnL.trans hdiv
      have hrow_n : phiOffset n L β.1 +
          (ℓ.1 * (n - k - 1) + α₀.1 - ((m - L) * (n - k)) % (n - k - 1)) / (m - L) < n := by
        omega
      dsimp
      rw [Nat.mod_eq_of_lt hrow_n]
      omega
    · rw [piggyback1ParityCellsLast_def, List.mem_map] at hpar
      rcases hpar with ⟨⟨x, y⟩, _, rfl⟩
      dsimp at hcol_ge
      have hy_m : y.1 < m := by have := y.2; omega
      rw [Nat.mod_eq_of_lt hy_m] at hcol_ge
      have hy : y.1 < m - L := y.2
      omega

/-- Piggyback row index `\alpha_0 = (t - k - 1) \bmod (n - k - 1)` used to recover the last `L`
symbols of parity node `t` when `t > k`. -/
def parityAlpha0 (n k : ℕ) (hr : 4 ≤ n - k) (t : Fin n) : Fin (n - k - 1) :=
  ⟨(t.1 - k - 1) % (n - k - 1), Nat.mod_lt _ (by omega)⟩

/-- Defining equation for `parityAlpha0`. -/
theorem parityAlpha0_def (n k : ℕ) (hr : 4 ≤ n - k) (t : Fin n) :
    parityAlpha0 n k hr t = ⟨(t.1 - k - 1) % (n - k - 1), Nat.mod_lt _ (by omega)⟩ := rfl

/-- Exact single-node repair bandwidth (in field symbols) for a parity node `t` (`k ≤ t.1`) of
`\mathcal{C}_1(n, k, m, L)` under the three-phase parity-node linear repair algorithm. -/
def parityRepairBandwidth (n k m L : ℕ) (hr : 4 ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m)
    (t : Fin n) : ℕ :=
  let x₀ : Fin (n - k) := ⟨(t.1 - k) % (n - k), Nat.mod_lt _ (by omega)⟩
  let βL : Fin L := ⟨L - 1, Nat.sub_lt hL1 Nat.one_pos⟩
  k * L +
    (∑ y : Fin (m - L), piggyback1TermCount n k m L (parityPiggybackIdx n k m L hr x₀ y) βL) +
    if t.1 = k then 0
    else ∑ β : Fin L, (step3Cells n k m L (by omega) (parityAlpha0 n k hr t) β).length

/-- Defining equation for `parityRepairBandwidth`. -/
theorem parityRepairBandwidth_def (n k m L : ℕ) (hr : 4 ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m)
    (t : Fin n) :
    parityRepairBandwidth n k m L hr hL1 hLm t =
      let x₀ : Fin (n - k) := ⟨(t.1 - k) % (n - k), Nat.mod_lt _ (by omega)⟩
      let βL : Fin L := ⟨L - 1, Nat.sub_lt hL1 Nat.one_pos⟩
      k * L +
        (∑ y : Fin (m - L),
          piggyback1TermCount n k m L (parityPiggybackIdx n k m L hr x₀ y) βL) +
        if t.1 = k then 0
        else ∑ β : Fin L, (step3Cells n k m L (by omega) (parityAlpha0 n k hr t) β).length := rfl

private def parityStep1ColReqs (F : Type*) [Field F] (n k m L : ℕ)
    (hk : k ≤ n) (hLm : L < m) (col : Fin L) :
    List (Fin n × ((Fin m → F) →ₗ[F] F)) :=
  let colFin : Fin m := ⟨m - L + col.1, by have := col.2; omega⟩
  (List.finRange k).map fun j ↦ (⟨j.1, j.2.trans_le hk⟩, colProj F colFin)

private def parityStep2YReqs (F : Type*) [Field F] (n k m L : ℕ)
    (hr : 4 ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m) (t : Fin n) (y : Fin (m - L)) :
    List (Fin n × ((Fin m → F) →ₗ[F] F)) :=
  let x₀ : Fin (n - k) := ⟨(t.1 - k) % (n - k), Nat.mod_lt _ (by omega)⟩
  let βL : Fin L := ⟨L - 1, Nat.sub_lt hL1 Nat.one_pos⟩
  let α := parityPiggybackIdx n k m L hr x₀ y
  let pRow : Fin n := ⟨k + 1 + α.1, by have := α.2; omega⟩
  let pCol : Fin m := ⟨m - L, by omega⟩
  let rest := restCells (piggyback1Cells n k m L (by omega) α βL) t
  (pRow, colProj F pCol) :: rest.map fun p ↦ (p.1, colProj F p.2)

private def parityStep3BetaReqs (F : Type*) [Field F] (n k m L : ℕ)
    (hLm : L < m) (α₀ : Fin (n - k - 1)) (β : Fin L) :
    List (Fin n × ((Fin m → F) →ₗ[F] F)) :=
  (step3Cells n k m L (by omega) α₀ β).map fun p ↦ (p.1, colProj F p.2)

private def parityReqs1 (F : Type*) [Field F] (n k m L : ℕ)
    (hk : k ≤ n) (hLm : L < m) :
    List (Fin n × ((Fin m → F) →ₗ[F] F)) :=
  (List.finRange L).flatMap (parityStep1ColReqs F n k m L hk hLm)

private def parityReqs2 (F : Type*) [Field F] (n k m L : ℕ)
    (hr : 4 ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m) (t : Fin n) :
    List (Fin n × ((Fin m → F) →ₗ[F] F)) :=
  (List.finRange (m - L)).flatMap (parityStep2YReqs F n k m L hr hL1 hLm t)

private def parityReqs3 (F : Type*) [Field F] (n k m L : ℕ)
    (hr : 4 ≤ n - k) (hLm : L < m) (t : Fin n) :
    List (Fin n × ((Fin m → F) →ₗ[F] F)) :=
  if t.1 = k then []
  else (List.finRange L).flatMap (parityStep3BetaReqs F n k m L hLm (parityAlpha0 n k hr t))

private def parityReqs (F : Type*) [Field F] (n k m L : ℕ)
    (hr : 4 ≤ n - k) (hk : k ≤ n) (hL1 : 1 ≤ L) (hLm : L < m) (t : Fin n) :
    List (Fin n × ((Fin m → F) →ₗ[F] F)) :=
  parityReqs1 F n k m L hk hLm ++
    (parityReqs2 F n k m L hr hL1 hLm t ++ parityReqs3 F n k m L hr hLm t)

private lemma length_parityStep1ColReqs (F : Type*) [Field F] (n k m L : ℕ)
    (hk : k ≤ n) (hLm : L < m) (col : Fin L) :
    (parityStep1ColReqs F n k m L hk hLm col).length = k := by
  simp only [parityStep1ColReqs, List.length_map, List.length_finRange]

private lemma length_parityStep2YReqs (F : Type*) [Field F] (n k m L : ℕ)
    (hr : 4 ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m) (t : Fin n) (y : Fin (m - L)) :
    (parityStep2YReqs F n k m L hr hL1 hLm t y).length =
      (restCells (piggyback1Cells n k m L (by omega)
        (parityPiggybackIdx n k m L hr ⟨(t.1 - k) % (n - k), Nat.mod_lt _ (by omega)⟩ y)
        ⟨L - 1, Nat.sub_lt hL1 Nat.one_pos⟩) t).length + 1 := by
  simp only [parityStep2YReqs, List.length_cons, List.length_map]

private lemma length_parityStep3BetaReqs (F : Type*) [Field F] (n k m L : ℕ)
    (hLm : L < m) (α₀ : Fin (n - k - 1)) (β : Fin L) :
    (parityStep3BetaReqs F n k m L hLm α₀ β).length =
      (step3Cells n k m L (by omega) α₀ β).length := by
  simp only [parityStep3BetaReqs, List.length_map]

private def parityDec1 {F : Type*} [Field F] (n k m L : ℕ)
    (hk : k ≤ n) (hLm : L < m) :
    (Fin (parityReqs1 F n k m L hk hLm).length → F) →ₗ[F] (∀ _ : Fin L, Fin k → F) where
  toFun v col j :=
    let col' : Fin (List.finRange L).length :=
      ⟨col.1, Nat.lt_of_lt_of_eq col.2 List.length_finRange.symm⟩
    let j' : Fin (parityStep1ColReqs F n k m L hk hLm (List.finRange L)[col']).length :=
      ⟨j.1, Nat.lt_of_lt_of_eq j.2 (length_parityStep1ColReqs F n k m L hk hLm _).symm⟩
    splitFlatMap (List.finRange L) (parityStep1ColReqs F n k m L hk hLm) v col' j'
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def parityDec2 {F : Type*} [Field F] [DecidableEq F] {n k m L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hr : 4 ≤ n - k) (hk : k ≤ n) (hL1 : 1 ≤ L) (hLm : L < m) (t : Fin n) :
    (Fin (parityReqs1 F n k m L hk hLm ++
      (parityReqs2 F n k m L hr hL1 hLm t ++ parityReqs3 F n k m L hr hLm t)).length → F) →ₗ[F]
      (Fin (m - L) → F) :=
  let x₀ : Fin (n - k) := ⟨(t.1 - k) % (n - k), Nat.mod_lt _ (by omega)⟩
  let βL : Fin L := ⟨L - 1, Nat.sub_lt hL1 Nat.one_pos⟩
  let reqs1 := parityReqs1 F n k m L hk hLm
  let reqs2 := parityReqs2 F n k m L hr hL1 hLm t
  let reqs3 := parityReqs3 F n k m L hr hLm t
  { toFun := fun v y ↦
      let α := parityPiggybackIdx n k m L hr x₀ y
      let y' : Fin (List.finRange (m - L)).length :=
        ⟨y.1, Nat.lt_of_lt_of_eq y.2 List.length_finRange.symm⟩
      let hy_get : (List.finRange (m - L))[y'] = y := List.getElem_finRange y'.2
      let rest := restCells (piggyback1Cells n k m L (by omega) α βL) t
      let parityCell := splitFlatMap (List.finRange (m - L))
        (parityStep2YReqs F n k m L hr hL1 hLm t)
        (splitAppendLeft reqs2 reqs3 (splitAppendRight reqs1 (reqs2 ++ reqs3) v)) y'
        ⟨0, by rw [hy_get, length_parityStep2YReqs]; exact Nat.zero_lt_succ _⟩
      let baseParity := paritySym hMDS hdim ⟨α.1 + 1, by have := α.2; omega⟩
        (parityDec1 n k m L hk hLm (splitAppendLeft reqs1 (reqs2 ++ reqs3) v) ⟨0, hL1⟩)
      let restSum := ∑ j : Fin rest.length,
        splitFlatMap (List.finRange (m - L))
          (parityStep2YReqs F n k m L hr hL1 hLm t)
          (splitAppendLeft reqs2 reqs3 (splitAppendRight reqs1 (reqs2 ++ reqs3) v)) y'
          ⟨j.1 + 1, by rw [hy_get, length_parityStep2YReqs]; exact Nat.add_lt_add_right j.2 1⟩
      parityCell - baseParity - restSum
    map_add' := fun v₁ v₂ ↦ by
      ext y
      have h0 : splitFlatMap (List.finRange (m - L)) (parityStep2YReqs F n k m L hr hL1 hLm t)
          (splitAppendLeft reqs2 reqs3 (splitAppendRight reqs1 (reqs2 ++ reqs3) (v₁ + v₂)))
          ⟨y.1, Nat.lt_of_lt_of_eq y.2 List.length_finRange.symm⟩
          ⟨0, by simp only [Fin.getElem_fin, List.getElem_finRange, length_parityStep2YReqs]
                 exact Nat.zero_lt_succ _⟩ =
          splitFlatMap (List.finRange (m - L)) (parityStep2YReqs F n k m L hr hL1 hLm t)
            (splitAppendLeft reqs2 reqs3 (splitAppendRight reqs1 (reqs2 ++ reqs3) v₁))
            ⟨y.1, Nat.lt_of_lt_of_eq y.2 List.length_finRange.symm⟩
            ⟨0, by simp only [Fin.getElem_fin, List.getElem_finRange, length_parityStep2YReqs]
                   exact Nat.zero_lt_succ _⟩ +
          splitFlatMap (List.finRange (m - L)) (parityStep2YReqs F n k m L hr hL1 hLm t)
            (splitAppendLeft reqs2 reqs3 (splitAppendRight reqs1 (reqs2 ++ reqs3) v₂))
            ⟨y.1, Nat.lt_of_lt_of_eq y.2 List.length_finRange.symm⟩
            ⟨0, by simp only [Fin.getElem_fin, List.getElem_finRange, length_parityStep2YReqs]
                   exact Nat.zero_lt_succ _⟩ :=
        rfl
      have hdec_add : parityDec1 n k m L hk hLm
          (splitAppendLeft reqs1 (reqs2 ++ reqs3) (v₁ + v₂)) ⟨0, hL1⟩ =
          parityDec1 n k m L hk hLm (splitAppendLeft reqs1 (reqs2 ++ reqs3) v₁) ⟨0, hL1⟩ +
          parityDec1 n k m L hk hLm (splitAppendLeft reqs1 (reqs2 ++ reqs3) v₂) ⟨0, hL1⟩ :=
        congrFun ((parityDec1 n k m L hk hLm).map_add _ _) ⟨0, hL1⟩
      have hj : ∀ j : Fin (restCells (piggyback1Cells n k m L (by omega)
          (parityPiggybackIdx n k m L hr x₀ y) βL) t).length,
          splitFlatMap (List.finRange (m - L)) (parityStep2YReqs F n k m L hr hL1 hLm t)
            (splitAppendLeft reqs2 reqs3 (splitAppendRight reqs1 (reqs2 ++ reqs3) (v₁ + v₂)))
            ⟨y.1, Nat.lt_of_lt_of_eq y.2 List.length_finRange.symm⟩
            ⟨j.1 + 1, by simp only [Fin.getElem_fin, List.getElem_finRange,
                           length_parityStep2YReqs]
                         exact Nat.add_lt_add_right j.2 1⟩ =
          splitFlatMap (List.finRange (m - L)) (parityStep2YReqs F n k m L hr hL1 hLm t)
            (splitAppendLeft reqs2 reqs3 (splitAppendRight reqs1 (reqs2 ++ reqs3) v₁))
            ⟨y.1, Nat.lt_of_lt_of_eq y.2 List.length_finRange.symm⟩
            ⟨j.1 + 1, by simp only [Fin.getElem_fin, List.getElem_finRange,
                           length_parityStep2YReqs]
                         exact Nat.add_lt_add_right j.2 1⟩ +
          splitFlatMap (List.finRange (m - L)) (parityStep2YReqs F n k m L hr hL1 hLm t)
            (splitAppendLeft reqs2 reqs3 (splitAppendRight reqs1 (reqs2 ++ reqs3) v₂))
            ⟨y.1, Nat.lt_of_lt_of_eq y.2 List.length_finRange.symm⟩
            ⟨j.1 + 1, by simp only [Fin.getElem_fin, List.getElem_finRange,
                           length_parityStep2YReqs]
                         exact Nat.add_lt_add_right j.2 1⟩ := fun _ ↦ rfl
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
      rw [h0, hdec_add, (paritySym hMDS hdim _).map_add]
      simp_rw [hj, Finset.sum_add_distrib]
      ring
    map_smul' := fun c v ↦ by
      ext y
      have h0 : splitFlatMap (List.finRange (m - L)) (parityStep2YReqs F n k m L hr hL1 hLm t)
          (splitAppendLeft reqs2 reqs3 (splitAppendRight reqs1 (reqs2 ++ reqs3) (c • v)))
          ⟨y.1, Nat.lt_of_lt_of_eq y.2 List.length_finRange.symm⟩
          ⟨0, by simp only [Fin.getElem_fin, List.getElem_finRange, length_parityStep2YReqs]
                 exact Nat.zero_lt_succ _⟩ =
          c * splitFlatMap (List.finRange (m - L)) (parityStep2YReqs F n k m L hr hL1 hLm t)
            (splitAppendLeft reqs2 reqs3 (splitAppendRight reqs1 (reqs2 ++ reqs3) v))
            ⟨y.1, Nat.lt_of_lt_of_eq y.2 List.length_finRange.symm⟩
            ⟨0, by simp only [Fin.getElem_fin, List.getElem_finRange, length_parityStep2YReqs]
                   exact Nat.zero_lt_succ _⟩ :=
        rfl
      have hdec_smul : parityDec1 n k m L hk hLm
          (splitAppendLeft reqs1 (reqs2 ++ reqs3) (c • v)) ⟨0, hL1⟩ =
          c • parityDec1 n k m L hk hLm (splitAppendLeft reqs1 (reqs2 ++ reqs3) v) ⟨0, hL1⟩ :=
        congrFun ((parityDec1 n k m L hk hLm).map_smul c _) ⟨0, hL1⟩
      have hj : ∀ j : Fin (restCells (piggyback1Cells n k m L (by omega)
          (parityPiggybackIdx n k m L hr x₀ y) βL) t).length,
          splitFlatMap (List.finRange (m - L)) (parityStep2YReqs F n k m L hr hL1 hLm t)
            (splitAppendLeft reqs2 reqs3 (splitAppendRight reqs1 (reqs2 ++ reqs3) (c • v)))
            ⟨y.1, Nat.lt_of_lt_of_eq y.2 List.length_finRange.symm⟩
            ⟨j.1 + 1, by simp only [Fin.getElem_fin, List.getElem_finRange,
                           length_parityStep2YReqs]
                         exact Nat.add_lt_add_right j.2 1⟩ =
          c * splitFlatMap (List.finRange (m - L)) (parityStep2YReqs F n k m L hr hL1 hLm t)
            (splitAppendLeft reqs2 reqs3 (splitAppendRight reqs1 (reqs2 ++ reqs3) v))
            ⟨y.1, Nat.lt_of_lt_of_eq y.2 List.length_finRange.symm⟩
            ⟨j.1 + 1, by simp only [Fin.getElem_fin, List.getElem_finRange,
                           length_parityStep2YReqs]
                         exact Nat.add_lt_add_right j.2 1⟩ := fun _ ↦ rfl
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [h0, hdec_smul, (paritySym hMDS hdim _).map_smul, smul_eq_mul]
      simp_rw [hj, ← Finset.mul_sum]
      ring }

private noncomputable def parityDec3 {F : Type*} [Field F] [DecidableEq F] {n k m L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hr : 4 ≤ n - k) (hk : k ≤ n) (hL1 : 1 ≤ L) (hLm : L < m) (hnL : n - k ≤ n / L)
    (t : Fin n) :
    (Fin (parityReqs1 F n k m L hk hLm ++
      (parityReqs2 F n k m L hr hL1 hLm t ++ parityReqs3 F n k m L hr hLm t)).length → F) →ₗ[F]
      (Fin L → F) :=
  let x₀ : Fin (n - k) := ⟨(t.1 - k) % (n - k), Nat.mod_lt _ (by omega)⟩
  let reqs1 := parityReqs1 F n k m L hk hLm
  let reqs2 := parityReqs2 F n k m L hr hL1 hLm t
  let reqs3 := parityReqs3 F n k m L hr hLm t
  if htk : t.1 = k then
    { toFun := fun v β ↦
        paritySym hMDS hdim x₀
          (parityDec1 n k m L hk hLm (splitAppendLeft reqs1 (reqs2 ++ reqs3) v)
            ⟨L - 1 - β.1, by have := β.2; omega⟩)
      map_add' := fun v₁ v₂ ↦ by
        ext β
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
        simp only [map_add, Pi.add_apply]
      map_smul' := fun c v ↦ by
        ext β
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp only [map_smul, Pi.smul_apply, smul_eq_mul] }
  else
    let α₀ := parityAlpha0 n k hr t
    let step3Beta := parityStep3BetaReqs F n k m L hLm α₀
    have hreqs3_eq : reqs3 = (List.finRange L).flatMap step3Beta := by
      dsimp [reqs3, parityReqs3, step3Beta, α₀]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h htk]
    { toFun := fun v β ↦
        let β' : Fin (List.finRange L).length :=
          ⟨β.1, Nat.lt_of_lt_of_eq β.2 List.length_finRange.symm⟩
        let hβ_get : (List.finRange L)[β'] = β := List.getElem_finRange β'.2
        let v3 : Fin ((List.finRange L).flatMap step3Beta).length → F :=
          fun idx ↦ splitAppendRight reqs2 reqs3 (splitAppendRight reqs1 (reqs2 ++ reqs3) v)
            ⟨idx.1, by rw [hreqs3_eq]; exact idx.2⟩
        let baseParity := paritySym hMDS hdim x₀
          (parityDec1 n k m L hk hLm (splitAppendLeft reqs1 (reqs2 ++ reqs3) v)
            ⟨L - 1 - β.1, by have := β.2; omega⟩)
        let step3Sum := ∑ j : Fin (step3Cells n k m L (by omega) α₀ β).length,
          splitFlatMap (List.finRange L) step3Beta v3 β'
            ⟨j.1, by rw [hβ_get, length_parityStep3BetaReqs]; exact j.2⟩
        let knownCells := step3KnownCells n k m L (by omega) α₀ β
        let knownSum := ∑ j : Fin knownCells.length,
          let hp := mem_step3KnownCells_row_lt_k hr hL1 hLm hnL α₀ β (List.getElem_mem j.2)
          parityDec1 n k m L hk hLm (splitAppendLeft reqs1 (reqs2 ++ reqs3) v)
            ⟨knownCells[j].2.1 - (m - L), by have := knownCells[j].2.2; omega⟩
            ⟨knownCells[j].1.1, hp.1⟩
        baseParity + step3Sum + knownSum
      map_add' := fun v₁ v₂ ↦ by
        ext β
        have hdec_add : parityDec1 n k m L hk hLm
            (splitAppendLeft reqs1 (reqs2 ++ reqs3) (v₁ + v₂))
            ⟨L - 1 - β.1, by have := β.2; omega⟩ =
            parityDec1 n k m L hk hLm (splitAppendLeft reqs1 (reqs2 ++ reqs3) v₁)
              ⟨L - 1 - β.1, by have := β.2; omega⟩ +
            parityDec1 n k m L hk hLm (splitAppendLeft reqs1 (reqs2 ++ reqs3) v₂)
              ⟨L - 1 - β.1, by have := β.2; omega⟩ :=
          congrFun ((parityDec1 n k m L hk hLm).map_add _ _) _
        have hs1 : ∀ j : Fin (step3Cells n k m L (by omega) α₀ β).length,
            splitFlatMap (List.finRange L) step3Beta
              (fun idx ↦ splitAppendRight reqs2 reqs3
                (splitAppendRight reqs1 (reqs2 ++ reqs3) (v₁ + v₂))
                ⟨idx.1, by rw [hreqs3_eq]; exact idx.2⟩)
              ⟨β.1, Nat.lt_of_lt_of_eq β.2 List.length_finRange.symm⟩
              ⟨j.1, by rw [Fin.getElem_fin, List.getElem_finRange, length_parityStep3BetaReqs]
                       exact j.2⟩ =
            splitFlatMap (List.finRange L) step3Beta
              (fun idx ↦ splitAppendRight reqs2 reqs3
                (splitAppendRight reqs1 (reqs2 ++ reqs3) v₁)
                ⟨idx.1, by rw [hreqs3_eq]; exact idx.2⟩)
              ⟨β.1, Nat.lt_of_lt_of_eq β.2 List.length_finRange.symm⟩
              ⟨j.1, by rw [Fin.getElem_fin, List.getElem_finRange, length_parityStep3BetaReqs]
                       exact j.2⟩ +
            splitFlatMap (List.finRange L) step3Beta
              (fun idx ↦ splitAppendRight reqs2 reqs3
                (splitAppendRight reqs1 (reqs2 ++ reqs3) v₂)
                ⟨idx.1, by rw [hreqs3_eq]; exact idx.2⟩)
              ⟨β.1, Nat.lt_of_lt_of_eq β.2 List.length_finRange.symm⟩
              ⟨j.1, by rw [Fin.getElem_fin, List.getElem_finRange, length_parityStep3BetaReqs]
                       exact j.2⟩ :=
          fun _ ↦ rfl
        have hknown_add : ∀ j : Fin (step3KnownCells n k m L (by omega) α₀ β).length,
            let hp := mem_step3KnownCells_row_lt_k hr hL1 hLm hnL α₀ β (List.getElem_mem j.2)
            parityDec1 n k m L hk hLm (splitAppendLeft reqs1 (reqs2 ++ reqs3) (v₁ + v₂))
              ⟨(step3KnownCells n k m L (by omega) α₀ β)[j].2.1 - (m - L),
                by have := (step3KnownCells n k m L (by omega) α₀ β)[j].2.2; omega⟩
              ⟨(step3KnownCells n k m L (by omega) α₀ β)[j].1.1, hp.1⟩ =
            parityDec1 n k m L hk hLm (splitAppendLeft reqs1 (reqs2 ++ reqs3) v₁)
              ⟨(step3KnownCells n k m L (by omega) α₀ β)[j].2.1 - (m - L),
                by have := (step3KnownCells n k m L (by omega) α₀ β)[j].2.2; omega⟩
              ⟨(step3KnownCells n k m L (by omega) α₀ β)[j].1.1, hp.1⟩ +
            parityDec1 n k m L hk hLm (splitAppendLeft reqs1 (reqs2 ++ reqs3) v₂)
              ⟨(step3KnownCells n k m L (by omega) α₀ β)[j].2.1 - (m - L),
                by have := (step3KnownCells n k m L (by omega) α₀ β)[j].2.2; omega⟩
              ⟨(step3KnownCells n k m L (by omega) α₀ β)[j].1.1, hp.1⟩ := by
          intro j
          dsimp only
          have hsp : splitAppendLeft reqs1 (reqs2 ++ reqs3) (v₁ + v₂) =
              splitAppendLeft reqs1 (reqs2 ++ reqs3) v₁ +
                splitAppendLeft reqs1 (reqs2 ++ reqs3) v₂ := rfl
          rw [hsp, (parityDec1 n k m L hk hLm).map_add]
          rfl
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
        rw [hdec_add, (paritySym hMDS hdim _).map_add]
        simp_rw [hs1, hknown_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c v ↦ by
        ext β
        have hdec_smul : parityDec1 n k m L hk hLm
            (splitAppendLeft reqs1 (reqs2 ++ reqs3) (c • v))
            ⟨L - 1 - β.1, by have := β.2; omega⟩ =
            c • parityDec1 n k m L hk hLm (splitAppendLeft reqs1 (reqs2 ++ reqs3) v)
              ⟨L - 1 - β.1, by have := β.2; omega⟩ :=
          congrFun ((parityDec1 n k m L hk hLm).map_smul c _) _
        have hs1 : ∀ j : Fin (step3Cells n k m L (by omega) α₀ β).length,
            splitFlatMap (List.finRange L) step3Beta
              (fun idx ↦ splitAppendRight reqs2 reqs3
                (splitAppendRight reqs1 (reqs2 ++ reqs3) (c • v))
                ⟨idx.1, by rw [hreqs3_eq]; exact idx.2⟩)
              ⟨β.1, Nat.lt_of_lt_of_eq β.2 List.length_finRange.symm⟩
              ⟨j.1, by rw [Fin.getElem_fin, List.getElem_finRange, length_parityStep3BetaReqs]
                       exact j.2⟩ =
            c * splitFlatMap (List.finRange L) step3Beta
              (fun idx ↦ splitAppendRight reqs2 reqs3
                (splitAppendRight reqs1 (reqs2 ++ reqs3) v)
                ⟨idx.1, by rw [hreqs3_eq]; exact idx.2⟩)
              ⟨β.1, Nat.lt_of_lt_of_eq β.2 List.length_finRange.symm⟩
              ⟨j.1, by rw [Fin.getElem_fin, List.getElem_finRange, length_parityStep3BetaReqs]
                       exact j.2⟩ :=
          fun _ ↦ rfl
        have hknown_smul : ∀ j : Fin (step3KnownCells n k m L (by omega) α₀ β).length,
            let hp := mem_step3KnownCells_row_lt_k hr hL1 hLm hnL α₀ β (List.getElem_mem j.2)
            parityDec1 n k m L hk hLm (splitAppendLeft reqs1 (reqs2 ++ reqs3) (c • v))
              ⟨(step3KnownCells n k m L (by omega) α₀ β)[j].2.1 - (m - L),
                by have := (step3KnownCells n k m L (by omega) α₀ β)[j].2.2; omega⟩
              ⟨(step3KnownCells n k m L (by omega) α₀ β)[j].1.1, hp.1⟩ =
            c * parityDec1 n k m L hk hLm (splitAppendLeft reqs1 (reqs2 ++ reqs3) v)
              ⟨(step3KnownCells n k m L (by omega) α₀ β)[j].2.1 - (m - L),
                by have := (step3KnownCells n k m L (by omega) α₀ β)[j].2.2; omega⟩
              ⟨(step3KnownCells n k m L (by omega) α₀ β)[j].1.1, hp.1⟩ := by
          intro j
          dsimp only
          have hsp : splitAppendLeft reqs1 (reqs2 ++ reqs3) (c • v) =
              c • splitAppendLeft reqs1 (reqs2 ++ reqs3) v := rfl
          rw [hsp, (parityDec1 n k m L hk hLm).map_smul]
          rfl
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [hdec_smul, (paritySym hMDS hdim _).map_smul, smul_eq_mul]
        simp_rw [hs1, hknown_smul, ← Finset.mul_sum]
        ring }

private noncomputable def parityDec {F : Type*} [Field F] [DecidableEq F] {n k m L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hr : 4 ≤ n - k) (hk : k ≤ n) (hL1 : 1 ≤ L) (hLm : L < m) (hnL : n - k ≤ n / L)
    (t : Fin n) :
    (Fin (parityReqs1 F n k m L hk hLm ++
      (parityReqs2 F n k m L hr hL1 hLm t ++ parityReqs3 F n k m L hr hLm t)).length → F) →ₗ[F]
      (Fin m → F) :=
  { toFun := fun v j ↦
      if hj : j.1 < m - L then
        parityDec2 hMDS hdim hr hk hL1 hLm t v ⟨j.1, hj⟩
      else
        parityDec3 hMDS hdim hr hk hL1 hLm hnL t v ⟨m - 1 - j.1, by have := j.2; omega⟩
    map_add' := fun v₁ v₂ ↦ by
      ext j
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
      split_ifs <;> simp only [map_add, Pi.add_apply]
    map_smul' := fun c v ↦ by
      ext j
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> simp only [map_smul, Pi.smul_apply, smul_eq_mul] }

private lemma parityDec1_spec {F : Type*} [Field F] [DecidableEq F] {n k m L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hk_le : k ≤ n) (hLm : L < m)
    (reqs23 : List (Fin n × ((Fin m → F) →ₗ[F] F)))
    (a : Fin m → (Fin k → F))
    (obs : Fin (parityReqs1 F n k m L hk_le hLm ++ reqs23).length → F)
    (hobs : ∀ idx : Fin (parityReqs1 F n k m L hk_le hLm ++ reqs23).length,
      obs idx = ((parityReqs1 F n k m L hk_le hLm ++ reqs23)[idx]).2
        (code1Encode m L hMDS hdim a ((parityReqs1 F n k m L hk_le hLm ++ reqs23)[idx]).1))
    (col : Fin L) (j : Fin k) :
    parityDec1 n k m L hk_le hLm
      (splitAppendLeft (parityReqs1 F n k m L hk_le hLm) reqs23 obs) col j =
      a ⟨m - L + col.1, by have := col.2; omega⟩ j := by
  let colFin : Fin m := ⟨m - L + col.1, by have := col.2; omega⟩
  let rowFin : Fin n := ⟨j.1, j.2.trans_le hk_le⟩
  let col' : Fin (List.finRange L).length :=
    ⟨col.1, Nat.lt_of_lt_of_eq col.2 List.length_finRange.symm⟩
  let j' : Fin (parityStep1ColReqs F n k m L hk_le hLm (List.finRange L)[col']).length :=
    ⟨j.1, Nat.lt_of_lt_of_eq j.2 (length_parityStep1ColReqs F n k m L hk_le hLm _).symm⟩
  have hcol_get : (List.finRange L)[col'] = col := List.getElem_finRange col'.2
  have hflat := splitFlatMap_obs_left (List.finRange L)
    (parityStep1ColReqs F n k m L hk_le hLm) reqs23
    (code1Encode m L hMDS hdim a) obs hobs col' j'
  have hstep_get : (parityStep1ColReqs F n k m L hk_le hLm (List.finRange L)[col'])[j'] =
      (rowFin, colProj F colFin) := by
    rw [Fin.getElem_fin]
    refine (List.getElem_map _).trans ?_
    congr 1
    · ext
      dsimp [rowFin]
      rw [List.getElem_finRange]
      rfl
    · simp [hcol_get, colFin]
  dsimp [parityDec1]
  refine hflat.trans ?_
  rw [hstep_get, colProj_apply, code1Encode_data m L hMDS hdim a rowFin j.2 colFin]

private lemma parityDec2_spec {F : Type*} [Field F] [DecidableEq F] {n k m L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hr : 4 ≤ n - k) (hmr : m ≤ n - k) (hk_le : k ≤ n) (hL1 : 1 ≤ L) (hLm : L < m)
    (hnL : n - k ≤ n / L) (t : Fin n) (ht : k ≤ t.1)
    (a : Fin m → (Fin k → F))
    (obs : Fin (parityReqs1 F n k m L hk_le hLm ++
      (parityReqs2 F n k m L hr hL1 hLm t ++ parityReqs3 F n k m L hr hLm t)).length → F)
    (hobs : ∀ idx, obs idx = ((parityReqs1 F n k m L hk_le hLm ++
      (parityReqs2 F n k m L hr hL1 hLm t ++ parityReqs3 F n k m L hr hLm t))[idx]).2
        (code1Encode m L hMDS hdim a ((parityReqs1 F n k m L hk_le hLm ++
          (parityReqs2 F n k m L hr hL1 hLm t ++ parityReqs3 F n k m L hr hLm t))[idx]).1))
    (y : Fin (m - L)) :
    parityDec2 hMDS hdim hr hk_le hL1 hLm t obs y =
      code1Encode m L hMDS hdim a t ⟨y.1, by omega⟩ := by
  let x₀ : Fin (n - k) := ⟨(t.1 - k) % (n - k), Nat.mod_lt _ (by omega)⟩
  let βL : Fin L := ⟨L - 1, Nat.sub_lt hL1 Nat.one_pos⟩
  let reqs1 := parityReqs1 F n k m L hk_le hLm
  let reqs2 := parityReqs2 F n k m L hr hL1 hLm t
  let reqs3 := parityReqs3 F n k m L hr hLm t
  let reqs23 := reqs2 ++ reqs3
  let α := parityPiggybackIdx n k m L hr x₀ y
  let y' : Fin (List.finRange (m - L)).length :=
    ⟨y.1, Nat.lt_of_lt_of_eq y.2 List.length_finRange.symm⟩
  have hy_get : (List.finRange (m - L))[y'] = y := List.getElem_finRange y'.2
  let rest := restCells (piggyback1Cells n k m L (by omega) α βL) t
  let pRow : Fin n := ⟨k + 1 + α.1, by have := α.2; omega⟩
  let pCol : Fin m := ⟨m - L, by omega⟩
  have hpar_cell : splitFlatMap (List.finRange (m - L))
      (parityStep2YReqs F n k m L hr hL1 hLm t)
      (splitAppendLeft reqs2 reqs3 (splitAppendRight reqs1 reqs23 obs)) y'
      ⟨0, by rw [hy_get, length_parityStep2YReqs]; exact Nat.zero_lt_succ _⟩ =
      code1Encode m L hMDS hdim a pRow pCol := by
    let k₀ : Fin (parityStep2YReqs F n k m L hr hL1 hLm t
        (List.finRange (m - L))[y']).length :=
      ⟨0, by rw [hy_get, length_parityStep2YReqs]; exact Nat.zero_lt_succ _⟩
    have hflat := splitFlatMap_obs_mid reqs1 (List.finRange (m - L))
      (parityStep2YReqs F n k m L hr hL1 hLm t) reqs3
      (code1Encode m L hMDS hdim a) obs hobs y' k₀
    have hstep_get : (parityStep2YReqs F n k m L hr hL1 hLm t
        (List.finRange (m - L))[y'])[k₀] = (pRow, colProj F pCol) := by
      simp only [hy_get]
      rfl
    refine hflat.trans ?_
    rw [hstep_get, colProj_apply]
  have hbase : paritySym hMDS hdim ⟨α.1 + 1, by have := α.2; omega⟩
      (parityDec1 n k m L hk_le hLm (splitAppendLeft reqs1 reqs23 obs) ⟨0, hL1⟩) =
      paritySym hMDS hdim ⟨α.1 + 1, by have := α.2; omega⟩ (a pCol) := by
    congr 1
    ext j
    rw [parityDec1_spec hMDS hdim hk_le hLm reqs23 a obs hobs ⟨0, hL1⟩ j]
    exact congrFun (congrArg a (Fin.ext rfl)) j
  have hrest_sum : (∑ j : Fin rest.length,
      splitFlatMap (List.finRange (m - L))
        (parityStep2YReqs F n k m L hr hL1 hLm t)
        (splitAppendLeft reqs2 reqs3 (splitAppendRight reqs1 reqs23 obs)) y'
        ⟨j.1 + 1, by rw [hy_get, length_parityStep2YReqs]; exact Nat.add_lt_add_right j.2 1⟩) =
      (rest.map fun p ↦ code1Encode m L hMDS hdim a p.1 p.2).sum := by
    rw [← list_map_finRange_sum]
    congr 1
    refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
    rw [List.getElem_map, List.getElem_finRange]
    have hj_lt : j < rest.length := by simpa using hj2
    let kj : Fin (parityStep2YReqs F n k m L hr hL1 hLm t
        (List.finRange (m - L))[y']).length :=
      ⟨j + 1, by rw [hy_get, length_parityStep2YReqs]; exact Nat.add_lt_add_right hj_lt 1⟩
    have hflat := splitFlatMap_obs_mid reqs1 (List.finRange (m - L))
      (parityStep2YReqs F n k m L hr hL1 hLm t) reqs3
      (code1Encode m L hMDS hdim a) obs hobs y' kj
    have hstep_get : (parityStep2YReqs F n k m L hr hL1 hLm t
        (List.finRange (m - L))[y'])[kj] = (rest[j].1, colProj F rest[j].2) := by
      rw [Fin.getElem_fin]
      refine (List.getElem_cons_succ _ _ _ _).trans ((List.getElem_map _).trans ?_)
      simp only [hy_get, α, rest]
      rfl
    refine hflat.trans ?_
    rw [hstep_get, colProj_apply, List.getElem_map]
  have hmem_y : (t, ⟨y.1, by omega⟩) ∈ piggyback1Cells n k m L (by omega) α βL := by
    have hm := mem_piggyback1Cells_of_parity hr hmr hL1 hLm x₀ y
    have ht_eq : (⟨k + x₀.1, by omega⟩ : Fin n) = t := by
      ext
      dsimp [x₀]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rwa [ht_eq] at hm
  have hnodup_y := nodup_row_piggyback1Cells hr hmr hL1 hLm hnL α βL
  have hrest_eq := (restCells_props_of_nodup (piggyback1Cells n k m L (by omega) α βL)
    hnodup_y t ⟨y.1, by omega⟩ hmem_y
    (fun p ↦ code1Encode m L hMDS hdim a p.1 p.2)).2
  rw [sum_piggyback1Cells hMDS hdim hr hL1 hLm hnL a α βL] at hrest_eq
  have hpig : code1Encode m L hMDS hdim a pRow pCol =
      paritySym hMDS hdim ⟨α.1 + 1, by have := α.2; omega⟩ (a pCol) +
        piggyback1 hMDS hdim a α βL := by
    rw [code1Encode_parity_piggybacked m L hMDS hdim a pRow (by dsimp [pRow]; omega) pCol
      (by dsimp [pCol]; omega)]
    congr 1
    · exact congrArg (fun idx ↦ paritySym hMDS hdim idx (a pCol))
        (Fin.ext (by dsimp [pRow]; omega))
    · congr 1
      · exact Fin.ext (by dsimp [pRow]; omega)
      · exact Fin.ext (by dsimp [pCol, βL]; omega)
  dsimp [parityDec2]
  change splitFlatMap (List.finRange (m - L))
      (parityStep2YReqs F n k m L hr hL1 hLm t)
      (splitAppendLeft reqs2 reqs3 (splitAppendRight reqs1 reqs23 obs)) y'
      ⟨0, by rw [hy_get, length_parityStep2YReqs]; exact Nat.zero_lt_succ _⟩ -
    paritySym hMDS hdim ⟨α.1 + 1, by have := α.2; omega⟩
      (parityDec1 n k m L hk_le hLm (splitAppendLeft reqs1 reqs23 obs) ⟨0, hL1⟩) -
    (∑ j : Fin rest.length,
      splitFlatMap (List.finRange (m - L))
        (parityStep2YReqs F n k m L hr hL1 hLm t)
        (splitAppendLeft reqs2 reqs3 (splitAppendRight reqs1 reqs23 obs)) y'
        ⟨j.1 + 1, by rw [hy_get, length_parityStep2YReqs]; exact Nat.add_lt_add_right j.2 1⟩) = _
  rw [hpar_cell, hbase, hrest_sum, hpig, ← hrest_eq]
  ring

private lemma knownCells_sum_eq {F : Type*} [Field F] [DecidableEq F] {n k m L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hk_le : k ≤ n) (hLm : L < m)
    (reqs23 : List (Fin n × ((Fin m → F) →ₗ[F] F)))
    (a : Fin m → (Fin k → F))
    (obs : Fin (parityReqs1 F n k m L hk_le hLm ++ reqs23).length → F)
    (hobs : ∀ idx, obs idx = ((parityReqs1 F n k m L hk_le hLm ++ reqs23)[idx]).2
      (code1Encode m L hMDS hdim a ((parityReqs1 F n k m L hk_le hLm ++ reqs23)[idx]).1))
    (cells : List (Fin n × Fin m))
    (hcells : ∀ p ∈ cells, p.1.1 < k ∧ m - L ≤ p.2.1) :
    (∑ j : Fin cells.length,
      let hp := hcells cells[j] (List.getElem_mem j.2)
      parityDec1 n k m L hk_le hLm
        (splitAppendLeft (parityReqs1 F n k m L hk_le hLm) reqs23 obs)
        ⟨cells[j].2.1 - (m - L),
          Nat.sub_lt_left_of_lt_add hp.2 (by rw [Nat.sub_add_cancel hLm.le]; exact cells[j].2.2)⟩
        ⟨cells[j].1.1, hp.1⟩) =
    (cells.map fun p ↦ code1Encode m L hMDS hdim a p.1 p.2).sum := by
  have hrhs : (cells.map fun p ↦ code1Encode m L hMDS hdim a p.1 p.2).sum =
      ∑ j : Fin cells.length, code1Encode m L hMDS hdim a cells[j].1 cells[j].2 := by
    rw [← list_map_finRange_sum]
    congr 1
    refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
    simp
  rw [hrhs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  have hp := hcells cells[j] (List.getElem_mem j.2)
  rw [parityDec1_spec hMDS hdim hk_le hLm reqs23 a obs hobs,
    code1Encode_data m L hMDS hdim a cells[j].1 hp.1 cells[j].2]
  congr 1
  ext
  exact Nat.add_sub_cancel' hp.2

private lemma step3Cells_sum_eq {F : Type*} [Field F] [DecidableEq F] {n k m L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hr : 4 ≤ n - k) (hk_le : k ≤ n) (hL1 : 1 ≤ L) (hLm : L < m)
    (t : Fin n) (htk : t.1 ≠ k)
    (a : Fin m → (Fin k → F))
    (obs : Fin (parityReqs1 F n k m L hk_le hLm ++
      (parityReqs2 F n k m L hr hL1 hLm t ++ parityReqs3 F n k m L hr hLm t)).length → F)
    (hobs : ∀ idx, obs idx = ((parityReqs1 F n k m L hk_le hLm ++
      (parityReqs2 F n k m L hr hL1 hLm t ++ parityReqs3 F n k m L hr hLm t))[idx]).2
        (code1Encode m L hMDS hdim a ((parityReqs1 F n k m L hk_le hLm ++
          (parityReqs2 F n k m L hr hL1 hLm t ++ parityReqs3 F n k m L hr hLm t))[idx]).1))
    (β' : Fin (List.finRange L).length) :
    let α₀ := parityAlpha0 n k hr t
    let reqs1 := parityReqs1 F n k m L hk_le hLm
    let reqs2 := parityReqs2 F n k m L hr hL1 hLm t
    let reqs3 := parityReqs3 F n k m L hr hLm t
    let step3Beta := parityStep3BetaReqs F n k m L hLm α₀
    let hreqs3_eq : reqs3 = (List.finRange L).flatMap step3Beta := by
      dsimp [reqs3, parityReqs3, step3Beta, α₀]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h htk]
    let v3 : Fin ((List.finRange L).flatMap step3Beta).length → F :=
      fun idx ↦ splitAppendRight reqs2 reqs3 (splitAppendRight reqs1 (reqs2 ++ reqs3) obs)
        ⟨idx.1, by rw [hreqs3_eq]; exact idx.2⟩
    (∑ j : Fin (step3Cells n k m L (by omega) α₀ (List.finRange L)[β']).length,
      splitFlatMap (List.finRange L) step3Beta v3 β'
        ⟨j.1, by rw [length_parityStep3BetaReqs]; exact j.2⟩) =
      ((step3Cells n k m L (by omega) α₀ (List.finRange L)[β']).map
        fun p ↦ code1Encode m L hMDS hdim a p.1 p.2).sum := by
  dsimp only
  let α₀ := parityAlpha0 n k hr t
  let reqs1 := parityReqs1 F n k m L hk_le hLm
  let reqs2 := parityReqs2 F n k m L hr hL1 hLm t
  let reqs3 := parityReqs3 F n k m L hr hLm t
  let reqs23 := reqs2 ++ reqs3
  let reqs := reqs1 ++ reqs23
  let step3Beta := parityStep3BetaReqs F n k m L hLm α₀
  have hreqs3_eq : reqs3 = (List.finRange L).flatMap step3Beta := by
    dsimp [reqs3, parityReqs3, step3Beta, α₀]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h htk]
  let v3 : Fin ((List.finRange L).flatMap step3Beta).length → F :=
    fun idx ↦ splitAppendRight reqs2 reqs3 (splitAppendRight reqs1 reqs23 obs)
      ⟨idx.1, by rw [hreqs3_eq]; exact idx.2⟩
  rw [← list_map_finRange_sum]
  congr 1
  refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
  rw [List.getElem_map, List.getElem_finRange]
  have hj_lt : j < (step3Cells n k m L (by omega) α₀ (List.finRange L)[β']).length := by
    simpa using hj2
  let kj : Fin (step3Beta (List.finRange L)[β']).length :=
    ⟨j, by rw [length_parityStep3BetaReqs]; exact hj_lt⟩
  have hstep_get : (step3Beta (List.finRange L)[β'])[kj] =
      ((step3Cells n k m L (by omega) α₀ (List.finRange L)[β'])[j].1,
       colProj F (step3Cells n k m L (by omega) α₀ (List.finRange L)[β'])[j].2) := by
    rw [Fin.getElem_fin]
    exact List.getElem_map _
  have hval : splitFlatMap (List.finRange L) step3Beta v3 β' kj =
      ((step3Beta (List.finRange L)[β'])[kj]).2
        (code1Encode m L hMDS hdim a ((step3Beta (List.finRange L)[β'])[kj]).1) := by
    let flat := (List.finRange L).flatMap step3Beta
    have hlen_eq : reqs3.length = flat.length := congrArg List.length hreqs3_eq
    have hlen_tot : reqs.length = (reqs1 ++ (reqs2 ++ flat)).length := by
      dsimp only [reqs, reqs23]
      rw [List.length_append, List.length_append, List.length_append, List.length_append,
        hlen_eq]
    let obs' : Fin (reqs1 ++ (reqs2 ++ flat)).length → F :=
      fun idx ↦ obs ⟨idx.1, by rw [hlen_tot]; exact idx.2⟩
    have hobs' : ∀ idx : Fin (reqs1 ++ (reqs2 ++ flat)).length,
        obs' idx = ((reqs1 ++ (reqs2 ++ flat))[idx]).2
          (code1Encode m L hMDS hdim a ((reqs1 ++ (reqs2 ++ flat))[idx]).1) := by
      intro idx
      dsimp only [obs']
      rw [hobs]
      have hlist : parityReqs1 F n k m L hk_le hLm ++
          (parityReqs2 F n k m L hr hL1 hLm t ++ parityReqs3 F n k m L hr hLm t) =
          reqs1 ++ (reqs2 ++ flat) := by
        dsimp only [reqs1, reqs2, flat]
        rw [← hreqs3_eq]
      simp only [Fin.getElem_fin, hlist]
    have htail := splitFlatMap_obs_tail reqs1 reqs2 (List.finRange L) step3Beta
      (code1Encode m L hMDS hdim a) obs' hobs' β' kj
    have hv3_eq : v3 = splitAppendRight reqs2 flat
        (splitAppendRight reqs1 (reqs2 ++ flat) obs') := by
      ext idx
      dsimp only [v3, obs', flat]
      simp only [splitAppendRight_apply]
    rw [hv3_eq]
    exact htail
  change splitFlatMap (List.finRange L) step3Beta v3 β' kj = _
  rw [hval, hstep_get, colProj_apply, List.getElem_map]

private lemma parityDec3_spec {F : Type*} [Field F] [DecidableEq F] {n k m L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hr : 4 ≤ n - k) (hk_le : k ≤ n) (hL1 : 1 ≤ L) (hLm : L < m)
    (hnL : n - k ≤ n / L) (t : Fin n) (ht : k ≤ t.1)
    (a : Fin m → (Fin k → F))
    (obs : Fin (parityReqs1 F n k m L hk_le hLm ++
      (parityReqs2 F n k m L hr hL1 hLm t ++ parityReqs3 F n k m L hr hLm t)).length → F)
    (hobs : ∀ idx, obs idx = ((parityReqs1 F n k m L hk_le hLm ++
      (parityReqs2 F n k m L hr hL1 hLm t ++ parityReqs3 F n k m L hr hLm t))[idx]).2
        (code1Encode m L hMDS hdim a ((parityReqs1 F n k m L hk_le hLm ++
          (parityReqs2 F n k m L hr hL1 hLm t ++ parityReqs3 F n k m L hr hLm t))[idx]).1))
    (β : Fin L) :
    parityDec3 hMDS hdim hr hk_le hL1 hLm hnL t obs β =
      code1Encode m L hMDS hdim a t ⟨m - 1 - β.1, by have := β.2; omega⟩ := by
  let x₀ : Fin (n - k) := ⟨(t.1 - k) % (n - k), Nat.mod_lt _ (by omega)⟩
  have hx0_val : x₀.1 = t.1 - k := Nat.mod_eq_of_lt (by omega)
  let reqs1 := parityReqs1 F n k m L hk_le hLm
  let reqs2 := parityReqs2 F n k m L hr hL1 hLm t
  let reqs3 := parityReqs3 F n k m L hr hLm t
  let reqs23 := reqs2 ++ reqs3
  let colFin : Fin m := ⟨m - 1 - β.1, by have := β.2; omega⟩
  dsimp only [parityDec3]
  split_ifs with htk
  · dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [code1Encode_first_parity m L hMDS hdim a t htk colFin]
    have hcol_eq : a colFin = a ⟨m - L + (L - 1 - β.1), by have := β.2; omega⟩ :=
      congrArg a (Fin.ext (by dsimp [colFin]; omega))
    have ha_eq : parityDec1 n k m L hk_le hLm (splitAppendLeft reqs1 reqs23 obs)
        ⟨L - 1 - β.1, by have := β.2; omega⟩ = a colFin := by
      rw [hcol_eq]
      ext j
      exact parityDec1_spec hMDS hdim hk_le hLm reqs23 a obs hobs
        ⟨L - 1 - β.1, by have := β.2; omega⟩ j
    rw [ha_eq]
    exact congrArg (fun idx ↦ paritySym hMDS hdim idx (a colFin))
      (Fin.ext (by dsimp [x₀]; rw [htk, Nat.sub_self, Nat.zero_mod]))
  · dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    let α₀ := parityAlpha0 n k hr t
    obtain ⟨β', rfl⟩ : ∃ β' : Fin (List.finRange L).length, (List.finRange L)[β'] = β :=
      ⟨⟨β.1, Nat.lt_of_lt_of_eq β.2 List.length_finRange.symm⟩, List.getElem_finRange _⟩
    let knownCells := step3KnownCells n k m L (by omega) α₀ (List.finRange L)[β']
    have hcol_lt_L : L - 1 - (List.finRange L)[β'].1 < L :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hL1 Nat.one_pos)
    have hbase : paritySym hMDS hdim x₀
        (parityDec1 n k m L hk_le hLm (splitAppendLeft reqs1 reqs23 obs)
          ⟨L - 1 - (List.finRange L)[β'].1, hcol_lt_L⟩) =
        paritySym hMDS hdim x₀ (a colFin) := by
      congr 1
      have hcol_val : m - 1 - (List.finRange L)[β'].1 =
          m - L + (L - 1 - (List.finRange L)[β'].1) := by
        have h1 : (List.finRange L)[β'].1 < L := (List.finRange L)[β'].2
        have h_L : L - 1 - (List.finRange L)[β'].1 + (1 + (List.finRange L)[β'].1) = L := by
          rw [Nat.sub_sub, Nat.add_comm 1 _, Nat.sub_add_cancel h1]
        have h_m : m - L + (L - 1 - (List.finRange L)[β'].1) +
            (1 + (List.finRange L)[β'].1) = m := by
          rw [add_assoc, h_L, Nat.sub_add_cancel hLm.le]
        calc
          m - 1 - (List.finRange L)[β'].1 = m - (1 + (List.finRange L)[β'].1) :=
            Nat.sub_sub m 1 _
          _ = (m - L + (L - 1 - (List.finRange L)[β'].1) +
              (1 + (List.finRange L)[β'].1)) - (1 + (List.finRange L)[β'].1) := by rw [h_m]
          _ = m - L + (L - 1 - (List.finRange L)[β'].1) := Nat.add_sub_cancel _ _
      have hlt_m : m - L + (L - 1 - (List.finRange L)[β'].1) < m := by
        rw [← hcol_val, Nat.sub_sub]
        exact Nat.sub_lt (Nat.zero_lt_of_lt hLm) (Nat.add_pos_left Nat.one_pos _)
      have hcol_eq : a colFin =
          a ⟨m - L + (L - 1 - (List.finRange L)[β'].1), hlt_m⟩ :=
        congrArg a (Fin.ext hcol_val)
      rw [hcol_eq]
      ext j
      exact parityDec1_spec hMDS hdim hk_le hLm reqs23 a obs hobs
        ⟨L - 1 - (List.finRange L)[β'].1, hcol_lt_L⟩ j
    have hstep3_sum := step3Cells_sum_eq hMDS hdim hr hk_le hL1 hLm t htk a obs hobs β'
    have hknown_sum := knownCells_sum_eq hMDS hdim hk_le hLm reqs23 a obs hobs knownCells
      (fun p hp ↦ mem_step3KnownCells_row_lt_k hr hL1 hLm hnL α₀ (List.finRange L)[β'] hp)
    have hcells_sum :
        ((step3Cells n k m L (by omega) α₀ (List.finRange L)[β']).map
            fun p ↦ code1Encode m L hMDS hdim a p.1 p.2).sum +
          (knownCells.map fun p ↦ code1Encode m L hMDS hdim a p.1 p.2).sum =
        piggyback1 hMDS hdim a α₀ (List.finRange L)[β'] :=
      (sum_step3Cells_add_known (piggyback1Cells n k m L (by omega) α₀ (List.finRange L)[β'])
        (fun p ↦ code1Encode m L hMDS hdim a p.1 p.2)).trans
        (sum_piggyback1Cells hMDS hdim hr hL1 hLm hnL a α₀ (List.finRange L)[β'])
    have hpig : code1Encode m L hMDS hdim a t colFin =
        paritySym hMDS hdim x₀ (a colFin) + piggyback1 hMDS hdim a α₀ (List.finRange L)[β'] := by
      rw [code1Encode_parity_piggybacked m L hMDS hdim a t (by omega) colFin
        (by dsimp [colFin]; have := (List.finRange L)[β'].2; omega)]
      congr 1
      · exact congrArg (fun idx ↦ paritySym hMDS hdim idx (a colFin))
          (Fin.ext (by dsimp [x₀]; rw [Nat.mod_eq_of_lt (by omega)]))
      · congr 1
        · exact Fin.ext (by
            dsimp [α₀, parityAlpha0]
            rw [Nat.mod_eq_of_lt (by omega)]
            omega)
        · exact Fin.ext (by dsimp [colFin]; have := (List.finRange L)[β'].2; omega)
    rw [hpig, add_assoc]
    congr 1
    rw [← hcells_sum]
    congr 1
    have hβ_val : (List.finRange L)[β'].1 = β'.1 :=
      congrArg Fin.val (List.getElem_finRange β'.2)
    have hβ_fin : (⟨(List.finRange L)[β'].1,
        Nat.lt_of_lt_of_eq (List.finRange L)[β'].2 List.length_finRange.symm⟩ :
        Fin (List.finRange L).length) = β' :=
      Fin.ext hβ_val
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
      (step3Cells_sum_eq hMDS hdim hr hk_le hL1 hLm t htk a obs hobs β')
    simp only [splitFlatMap_apply, splitAppendRight_apply]
    exact congrArg obs (Fin.ext (by dsimp only; rw [hβ_fin]))

/-- Every parity node `t` (`k ≤ t.1`) of `\mathcal{C}_1(n, k, m, L)` admits an explicit linear
exact-repair scheme downloading `parityRepairBandwidth n k m L hr hL1 hLm t` field symbols,
provided `m < n - k ∨ 2 ≤ L`. -/
theorem parityNode_hasLinearRepair {F : Type*} [Field F] [DecidableEq F] {n k m L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hr : 4 ≤ n - k) (hmr : m ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m)
    (hmL : m < n - k ∨ 2 ≤ L) (hnL : n - k ≤ n / L)
    (t : Fin n) (ht : k ≤ t.1) :
    ∃ β : ({t}ᶜ : Set (Fin n)) → ℕ,
      TauCeti.HasLinearRepair (code1 m L hMDS hdim) t {t}ᶜ β ∧
      ∑ i : ({t}ᶜ : Set (Fin n)), β i = parityRepairBandwidth n k m L hr hL1 hLm t := by
  have hk_le : k ≤ n := by omega
  let x₀ : Fin (n - k) := ⟨(t.1 - k) % (n - k), Nat.mod_lt _ (by omega)⟩
  let βL : Fin L := ⟨L - 1, Nat.sub_lt hL1 Nat.one_pos⟩
  let reqs1 := parityReqs1 F n k m L hk_le hLm
  let reqs2 := parityReqs2 F n k m L hr hL1 hLm t
  let reqs3 := parityReqs3 F n k m L hr hLm t
  let reqs23 := reqs2 ++ reqs3
  let reqs := reqs1 ++ reqs23
  have hsurv : ∀ r ∈ reqs, r.1 ≠ t := by
    intro r hr_mem
    dsimp [reqs, reqs23, reqs1, parityReqs1, reqs2, parityReqs2, reqs3, parityReqs3] at hr_mem
    rw [List.mem_append, List.mem_append] at hr_mem
    rcases hr_mem with hr1 | hr2 | hr3
    · rw [List.mem_flatMap] at hr1
      rcases hr1 with ⟨col, _, hcol⟩
      dsimp [parityStep1ColReqs] at hcol
      rw [List.mem_map] at hcol
      rcases hcol with ⟨j, _, rfl⟩
      exact Fin.ne_of_val_ne (by dsimp; have := j.2; omega)
    · rw [List.mem_flatMap] at hr2
      rcases hr2 with ⟨y, _, hy⟩
      dsimp [parityStep2YReqs] at hy
      rcases List.mem_cons.mp hy with rfl | hrest
      · let α := parityPiggybackIdx n k m L hr x₀ y
        have hcond : x₀.1 + y.1 = α.1 ∨ x₀.1 + y.1 + 1 = α.1 + (n - k) := by
          dsimp [α, parityPiggybackIdx]
          have hx : x₀.1 < n - k := x₀.2
          have hy_lt : y.1 < m - L := y.2
          by_cases hsum : x₀.1 + y.1 < n - k - 1
          · left
            exact (Nat.mod_eq_of_lt hsum).symm
          · right
            have hsub_lt : x₀.1 + y.1 - (n - k - 1) < n - k - 1 := by omega
            have hmod : (x₀.1 + y.1) % (n - k - 1) = x₀.1 + y.1 - (n - k - 1) := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub_lt]
            rw [hmod]
            omega
        have hne := lemma1_part2_repaired hmr hL1 hmL α x₀ y hcond
        have hx0_val : x₀.1 = t.1 - k := Nat.mod_eq_of_lt (by omega)
        intro heq
        have hv := congrArg Fin.val heq
        change k + 1 + α.1 = t.1 at hv
        omega
      · rw [List.mem_map] at hrest
        rcases hrest with ⟨p, hp, rfl⟩
        exact mem_restCells_row_ne _ t hp
    · split_ifs at hr3 with htk
      · cases hr3
      · rw [List.mem_flatMap] at hr3
        rcases hr3 with ⟨β, _, hβ⟩
        dsimp [parityStep3BetaReqs] at hβ
        rw [List.mem_map] at hβ
        rcases hβ with ⟨p, hp, rfl⟩
        have hne := mem_step3Cells_row_ne hr hmr hL1 hLm hmL hnL (parityAlpha0 n k hr t) β hp
        intro hpt
        apply hne
        rw [hpt]
        ext
        dsimp [parityAlpha0]
        have hmod : (t.1 - k - 1) % (n - k - 1) = t.1 - k - 1 := Nat.mod_eq_of_lt (by omega)
        omega
  have hlen1 : reqs1.length = k * L := by
    dsimp [reqs1, parityReqs1]
    rw [List.length_flatMap]
    have hmap : ((List.finRange L).map
        (fun col ↦ (parityStep1ColReqs F n k m L hk_le hLm col).length)) =
        List.replicate L k := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      rw [List.getElem_map, List.getElem_replicate]
      exact length_parityStep1ColReqs F n k m L hk_le hLm _
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
  have hlen2 : reqs2.length =
      ∑ y : Fin (m - L),
        piggyback1TermCount n k m L (parityPiggybackIdx n k m L hr x₀ y) βL := by
    dsimp [reqs2, parityReqs2]
    rw [List.length_flatMap, list_map_finRange_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [length_parityStep2YReqs]
    let α := parityPiggybackIdx n k m L hr x₀ y
    have hmem_y : (t, ⟨y.1, by omega⟩) ∈ piggyback1Cells n k m L (by omega) α βL := by
      have hm := mem_piggyback1Cells_of_parity hr hmr hL1 hLm x₀ y
      have ht_eq : (⟨k + x₀.1, by omega⟩ : Fin n) = t := by
        ext
        dsimp [x₀]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rwa [ht_eq] at hm
    have hnodup_y := nodup_row_piggyback1Cells hr hmr hL1 hLm hnL α βL
    have hrest_len := (restCells_props_of_nodup (piggyback1Cells n k m L (by omega) α βL)
      hnodup_y t ⟨y.1, by omega⟩ hmem_y (fun _ ↦ (0 : ℕ))).1
    have hpos_len : 1 ≤ (piggyback1Cells n k m L (by omega) α βL).length :=
      List.length_pos_of_mem hmem_y
    rw [hrest_len, ← length_piggyback1Cells n k m L (by omega) α βL]
    omega
  have hlen3 : reqs3.length =
      if t.1 = k then 0
      else ∑ β : Fin L, (step3Cells n k m L (by omega) (parityAlpha0 n k hr t) β).length := by
    dsimp [reqs3, parityReqs3]
    split_ifs with htk
    · rfl
    · rw [List.length_flatMap, list_map_finRange_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      dsimp [parityStep3BetaReqs]
      rw [List.length_map]
  have hlen_total : reqs.length = parityRepairBandwidth n k m L hr hL1 hLm t := by
    dsimp [reqs, reqs23, parityRepairBandwidth]
    rw [List.length_append, List.length_append, hlen1, hlen2, hlen3, add_assoc]
  refine (hasLinearRepair_of_requests (code1 m L hMDS hdim) t reqs hsurv
    (parityDec hMDS hdim hr hk_le hL1 hLm hnL t) ?_).imp
    fun β_map h ↦ ⟨h.1, h.2.trans hlen_total⟩
  intro c hc
  rw [mem_code1_iff] at hc
  obtain ⟨a, rfl⟩ := hc
  let obs : Fin reqs.length → F :=
    fun idx ↦ (reqs[idx]).2 (code1Encode m L hMDS hdim a (reqs[idx]).1)
  have hobs : ∀ idx : Fin reqs.length,
      obs idx = (reqs[idx]).2 (code1Encode m L hMDS hdim a (reqs[idx]).1) := fun _ ↦ rfl
  ext j
  change parityDec hMDS hdim hr hk_le hL1 hLm hnL t obs j = code1Encode m L hMDS hdim a t j
  dsimp [parityDec]
  split_ifs with hj
  · exact parityDec2_spec hMDS hdim hr hmr hk_le hL1 hLm hnL t ht a obs hobs ⟨j.1, hj⟩
  · rw [parityDec3_spec hMDS hdim hr hk_le hL1 hLm hnL t ht a obs hobs
      ⟨m - 1 - j.1, by have := j.2; omega⟩]
    exact congrArg (code1Encode m L hMDS hdim a t)
      (Fin.ext (by dsimp only; exact Nat.sub_sub_self (Nat.le_sub_of_add_le j.2)))

/-- Unified single-node repair bandwidth `b(t)` (in field symbols) for any node `t : Fin n`
of `\mathcal{C}_1(n, k, m, L)`. -/
noncomputable def nodeRepairBandwidth (n k m L : ℕ) (hr : 4 ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m)
    (t : Fin n) : ℕ :=
  if t.1 < k then
    dataRepairBandwidth n k m L hr hL1 t
  else
    parityRepairBandwidth n k m L hr hL1 hLm t

/-- Defining equation for `nodeRepairBandwidth`. -/
theorem nodeRepairBandwidth_def (n k m L : ℕ) (hr : 4 ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m)
    (t : Fin n) :
    nodeRepairBandwidth n k m L hr hL1 hLm t =
      if t.1 < k then
        dataRepairBandwidth n k m L hr hL1 t
      else
        parityRepairBandwidth n k m L hr hL1 hLm t := rfl

/-- Every node `t : Fin n` of `\mathcal{C}_1(n, k, m, L)` admits an explicit linear exact-repair
scheme downloading `nodeRepairBandwidth n k m L hr hL1 hLm t` field symbols. -/
theorem code1_hasLinearRepair {F : Type*} [Field F] [DecidableEq F] {n k m L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hr : 4 ≤ n - k) (hmr : m ≤ n - k) (hL1 : 1 ≤ L) (hLm : L < m)
    (hmL : m < n - k ∨ 2 ≤ L) (hnL : n - k ≤ n / L) (t : Fin n) :
    ∃ β : ({t}ᶜ : Set (Fin n)) → ℕ,
      TauCeti.HasLinearRepair (code1 m L hMDS hdim) t {t}ᶜ β ∧
      ∑ i : ({t}ᶜ : Set (Fin n)), β i = nodeRepairBandwidth n k m L hr hL1 hLm t := by
  dsimp [nodeRepairBandwidth]
  split_ifs with ht
  · exact dataNode_hasLinearRepair hMDS hdim hr hmr hL1 hLm hnL t ht
  · exact parityNode_hasLinearRepair hMDS hdim hr hmr hL1 hLm hmL hnL t (by omega)

end ParityNodeRepair

end Papers.arxiv_2209_09691
