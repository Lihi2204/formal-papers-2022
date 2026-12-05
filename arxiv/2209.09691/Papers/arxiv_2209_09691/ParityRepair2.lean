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

public import Papers.arxiv_2209_09691.DataRepair2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parity-Node Linear Repair and Single-Node Repairability of `\mathcal{C}_2(n, k, s \cdot r, L)`

This module formalizes Section V.B of Shi, Jiang, Huang, Bai, and
Hou (`arXiv:2209.09691v1`), proving that every parity node `t` (`k ≤ t.1`) of the second
piggybacking code `\mathcal{C}_2(n, k, s \cdot r, L)` is linearly exact-repairable with exact
download `parity2RepairBandwidth n k s L hs2 hsr t ht`, and combining Sections V.A–B into the
unified single-node linear repair theorem `code2_hasLinearRepair`.

## Main declarations

* `Papers.arxiv_2209_09691.parity2RepairBandwidth`,
  `Papers.arxiv_2209_09691.parity2Node_hasLinearRepair`:
  exact parity-node repair bandwidth
  `s * k + s * (n - k - 1) + ∑ u, ∑ i ≠ t - k, piggyback2Count k s (n - k) L u (offDiagIdx i x₀)`
  and explicit `F`-linear exact-repair scheme `TauCeti.HasLinearRepair` for any parity node `t`
  (`k ≤ t.1`).
* `Papers.arxiv_2209_09691.node2RepairBandwidth`,
  `Papers.arxiv_2209_09691.code2_hasLinearRepair`:
  unified single-node repair bandwidth `b(t)` and linear exact-repair theorem for every node
  `t : Fin n` of `\mathcal{C}_2(n, k, s \cdot r, L)`.
* `Papers.arxiv_2209_09691.example2_parityRepairBandwidths`,
  `Papers.arxiv_2209_09691.example2_rs_hasLinearRepair`:
  exact evaluation `64` on all four parity nodes of Example 5 (`(12, 8, 4, 2)`) and concrete
  joint non-vacuity realization over `ZMod p` for every prime `p ≥ 12`.

## Source correspondence

* `piggyback-v9.tex`:
  * Section V.B (, lines 697–734): two-step parity-node repair algorithm
    and Example 5 (`t = k + 1`) walkthrough.

## Formalization Notes

* Section V.B (`piggyback-v9.tex`, lines 713–733): in the prose walkthrough for `t = k + 1` of
  Example 5 (`\mathcal{C}_2(12, 8, 16, 2)`), the final display lists only the 6 transformed
  symbols `f''_x(\boldsymbol{a}_1^{(\ell)})` for `\ell \in \{3, 4\}` (`x = 2, 3, 4`), omitting
  the 6 surviving symbols from `\ell \in \{1, 2\}` (`x = 2, 3, 4`) required for a total of
  `s(r - 1) = 12` parity downloads (`32 + 20 + 12 = 64` symbols total).
-/

public section

namespace Papers.arxiv_2209_09691

open TauCeti

/-! ### Parity-node repair bandwidth and unified bandwidth for `C₂` -/

section ParityRepair2Defs

/-- Exact single-node repair bandwidth (in field symbols) for a parity node `t` (`ht : k ≤ t.1`)
of `\mathcal{C}_2(n, k, s \cdot r, L)` under the two-phase parity-node linear repair algorithm. -/
@[expose] def parity2RepairBandwidth (n k s L : ℕ) (_hs2 : 2 ≤ s) (_hsr : s ≤ n - k)
    (t : Fin n) (_ht : k ≤ t.1) : ℕ :=
  let r := n - k
  let x₀ : Fin r := ⟨t.1 - k, by have := t.2; omega⟩
  s * k + s * (r - 1) +
    ∑ u : Fin L, ∑ i : Fin r,
      if hix : i ≠ x₀ then
        piggyback2Count k s r L u (offDiagIdx r i x₀ hix)
      else 0

/-- Defining equation for `parity2RepairBandwidth`. -/
theorem parity2RepairBandwidth_def (n k s L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (t : Fin n) (ht : k ≤ t.1) :
    parity2RepairBandwidth n k s L hs2 hsr t ht =
      let r := n - k
      let x₀ : Fin r := ⟨t.1 - k, by have := t.2; omega⟩
      s * k + s * (r - 1) +
        ∑ u : Fin L, ∑ i : Fin r,
          if hix : i ≠ x₀ then
            piggyback2Count k s r L u (offDiagIdx r i x₀ hix)
          else 0 := rfl

/-- Unified single-node repair bandwidth `b(t)` (in field symbols) for any node `t : Fin n`
of `\mathcal{C}_2(n, k, s \cdot r, L)`. -/
@[expose] noncomputable def node2RepairBandwidth (n k s L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) (t : Fin n) : ℕ :=
  if ht : t.1 < k then
    data2RepairBandwidth n k s L hs2 hsr hL1 t ht
  else
    parity2RepairBandwidth n k s L hs2 hsr t (Nat.le_of_not_lt ht)

/-- Defining equation for `node2RepairBandwidth`. -/
theorem node2RepairBandwidth_def (n k s L : ℕ) (hs2 : 2 ≤ s) (hsr : s ≤ n - k)
    (hL1 : 1 ≤ L) (t : Fin n) :
    node2RepairBandwidth n k s L hs2 hsr hL1 t =
      if ht : t.1 < k then
        data2RepairBandwidth n k s L hs2 hsr hL1 t ht
      else
        parity2RepairBandwidth n k s L hs2 hsr t (Nat.le_of_not_lt ht) := rfl

end ParityRepair2Defs

/-! ### Explicit linear exact-repair scheme for parity nodes of `C₂` -/

section ParityRepair2Scheme

private def findListIdx2 {α : Type*} [DecidableEq α] : (l : List α) → (x : α) → x ∈ l → Fin l.length
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: ys, x, hx =>
    if h : y = x then ⟨0, Nat.zero_lt_succ ys.length⟩
    else (findListIdx2 ys x ((List.mem_cons.mp hx).resolve_left (Ne.symm h))).succ

private lemma getElem_findListIdx2 {α : Type*} [DecidableEq α] :
    (l : List α) → (x : α) → (hx : x ∈ l) → l[findListIdx2 l x hx] = x
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: ys, x, hx => by
    dsimp [findListIdx2]
    split_ifs with h
    · exact h
    · exact getElem_findListIdx2 ys x ((List.mem_cons.mp hx).resolve_left (Ne.symm h))

private lemma list_getElem_heq2 {α : Type*} {l₁ l₂ : List α} (hl : l₁ = l₂) (i : ℕ)
    (h₁ : i < l₁.length) (h₂ : i < l₂.length) : l₁[i]'h₁ = l₂[i]'h₂ := by
  subst hl
  rfl

private def evalBranchMap2 {F : Type*} [Field F] {V : Type*} [AddCommMonoid V] [Module F V]
    {n : ℕ} (f : Fin n → (V →ₗ[F] F)) : V →ₗ[F] (Fin n → F) where
  toFun v j := f j v
  map_add' v₁ v₂ := by ext j; exact (f j).map_add v₁ v₂
  map_smul' c v := by ext j; exact (f j).map_smul c v

private def otherIdx (r : ℕ) (x₀ : Fin r) (m : Fin (r - 1)) : Fin r :=
  ⟨if m.1 < x₀.1 then m.1 else m.1 + 1, by
    have hm : m.1 < r - 1 := m.2
    have hx : x₀.1 < r := x₀.2
    split_ifs <;> omega⟩

private lemma otherIdx_ne (r : ℕ) (x₀ : Fin r) (m : Fin (r - 1)) :
    otherIdx r x₀ m ≠ x₀ := by
  dsimp [otherIdx]
  intro h
  have hv := congrArg Fin.val h
  dsimp at hv
  split_ifs at hv <;> omega

private lemma otherIdx_injective (r : ℕ) (x₀ : Fin r) :
    Function.Injective (otherIdx r x₀) := by
  intro m₁ m₂ h
  have hv := congrArg Fin.val h
  dsimp [otherIdx] at hv
  split_ifs at hv <;> exact Fin.ext (by omega)

private def invOtherIdx (r : ℕ) (x₀ i : Fin r) (hix : i ≠ x₀) : Fin (r - 1) :=
  ⟨if i.1 < x₀.1 then i.1 else i.1 - 1, by
    have hne : i.1 ≠ x₀.1 := Fin.val_ne_of_ne hix
    have hi : i.1 < r := i.2
    have hx : x₀.1 < r := x₀.2
    split_ifs <;> omega⟩

private lemma otherIdx_invOtherIdx (r : ℕ) (x₀ i : Fin r) (hix : i ≠ x₀) :
    otherIdx r x₀ (invOtherIdx r x₀ i hix) = i := by
  have hne : i.1 ≠ x₀.1 := Fin.val_ne_of_ne hix
  ext
  dsimp [otherIdx, invOtherIdx]
  split_ifs <;> omega

private lemma sum_otherIdx_dite {M : Type*} [AddCommMonoid M] (r : ℕ) (x₀ : Fin r)
    (f : (i : Fin r) → i ≠ x₀ → M) :
    (∑ m : Fin (r - 1), f (otherIdx r x₀ m) (otherIdx_ne r x₀ m)) =
      ∑ i : Fin r, if hix : i ≠ x₀ then f i hix else 0 := by
  have hrhs : (∑ i : Fin r, if hix : i ≠ x₀ then f i hix else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i ≠ x₀),
        if hix : i ≠ x₀ then f i hix else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    have hnot : ¬ (i ≠ x₀) := by simpa using hi
    simp [hnot]
  rw [hrhs]
  refine Finset.sum_bij (fun m _ ↦ otherIdx r x₀ m) ?_ ?_ ?_ ?_
  · intro m _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, otherIdx_ne r x₀ m⟩
  · intro m₁ _ m₂ _ h
    exact otherIdx_injective r x₀ h
  · intro i hi
    have hix : i ≠ x₀ := (Finset.mem_filter.mp hi).2
    exact ⟨invOtherIdx r x₀ i hix, Finset.mem_univ _, otherIdx_invOtherIdx r x₀ i hix⟩
  · intro m _
    simp [otherIdx_ne]

private def parity2Step1BlockReqs (F : Type*) [Field F] (n k s : ℕ)
    (hk : k ≤ n) (x₀ : Fin (n - k)) (ℓ : Fin s) :
    List (Fin n × ((Fin (s * (n - k)) → F) →ₗ[F] F)) :=
  (List.finRange k).map fun d ↦
    (⟨d.1, d.2.trans_le hk⟩, colProj F (col2Idx s (n - k) ℓ x₀))

private lemma length_parity2Step1BlockReqs (F : Type*) [Field F] (n k s : ℕ)
    (hk : k ≤ n) (x₀ : Fin (n - k)) (ℓ : Fin s) :
    (parity2Step1BlockReqs F n k s hk x₀ ℓ).length = k := by
  simp only [parity2Step1BlockReqs, List.length_map, List.length_finRange]

private def parity2Step2aBlockReqs (F : Type*) [Field F] (n k s : ℕ)
    (x₀ : Fin (n - k)) (ℓ : Fin s) :
    List (Fin n × ((Fin (s * (n - k)) → F) →ₗ[F] F)) :=
  (List.finRange (n - k - 1)).map fun m ↦
    let i := otherIdx (n - k) x₀ m
    (⟨k + i.1, by have := i.2; omega⟩, colProj F (col2Idx s (n - k) ℓ x₀))

private lemma length_parity2Step2aBlockReqs (F : Type*) [Field F] (n k s : ℕ)
    (x₀ : Fin (n - k)) (ℓ : Fin s) :
    (parity2Step2aBlockReqs F n k s x₀ ℓ).length = n - k - 1 := by
  simp only [parity2Step2aBlockReqs, List.length_map, List.length_finRange]

private def parity2Step2bPairReqs (F : Type*) [Field F] (n k s L : ℕ)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (x₀ : Fin (n - k)) (p : Fin L × Fin (n - k - 1)) :
    List (Fin n × ((Fin (s * (n - k)) → F) →ₗ[F] F)) :=
  let i := otherIdx (n - k) x₀ p.2
  let j := offDiagIdx (n - k) i x₀ (otherIdx_ne (n - k) x₀ p.2)
  (piggyback2Cells n k s L hk hs2 hsr hL1 hLs p.1 j).map fun cell ↦
    (cell.1, colProj F cell.2)

private lemma length_parity2Step2bPairReqs (F : Type*) [Field F] (n k s L : ℕ)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (x₀ : Fin (n - k)) (p : Fin L × Fin (n - k - 1)) :
    (parity2Step2bPairReqs F n k s L hk hs2 hsr hL1 hLs x₀ p).length =
      piggyback2Count k s (n - k) L p.1
        (offDiagIdx (n - k) (otherIdx (n - k) x₀ p.2) x₀ (otherIdx_ne (n - k) x₀ p.2)) := by
  simp only [parity2Step2bPairReqs, List.length_map, length_piggyback2Cells]

private def parity2Reqs1 (F : Type*) [Field F] (n k s : ℕ)
    (hk : k ≤ n) (x₀ : Fin (n - k)) :
    List (Fin n × ((Fin (s * (n - k)) → F) →ₗ[F] F)) :=
  (List.finRange s).flatMap (parity2Step1BlockReqs F n k s hk x₀)

private def parity2Reqs2a (F : Type*) [Field F] (n k s : ℕ)
    (x₀ : Fin (n - k)) :
    List (Fin n × ((Fin (s * (n - k)) → F) →ₗ[F] F)) :=
  (List.finRange s).flatMap (parity2Step2aBlockReqs F n k s x₀)

private def parity2Reqs2b (F : Type*) [Field F] (n k s L : ℕ)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (x₀ : Fin (n - k)) :
    List (Fin n × ((Fin (s * (n - k)) → F) →ₗ[F] F)) :=
  ((List.finRange L).product (List.finRange (n - k - 1))).flatMap
    (parity2Step2bPairReqs F n k s L hk hs2 hsr hL1 hLs x₀)

private def parity2Reqs (F : Type*) [Field F] (n k s L : ℕ)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (x₀ : Fin (n - k)) :
    List (Fin n × ((Fin (s * (n - k)) → F) →ₗ[F] F)) :=
  parity2Reqs1 F n k s hk x₀ ++
    (parity2Reqs2a F n k s x₀ ++ parity2Reqs2b F n k s L hk hs2 hsr hL1 hLs x₀)

private def parity2To1 (F : Type*) [Field F] (n k s L : ℕ)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (x₀ : Fin (n - k)) :
    (Fin (parity2Reqs F n k s L hk hs2 hsr hL1 hLs x₀).length → F) →ₗ[F]
      (Fin (parity2Reqs1 F n k s hk x₀).length → F) :=
  splitAppendLeft (parity2Reqs1 F n k s hk x₀)
    (parity2Reqs2a F n k s x₀ ++ parity2Reqs2b F n k s L hk hs2 hsr hL1 hLs x₀)

private def parity2To2a (F : Type*) [Field F] (n k s L : ℕ)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (x₀ : Fin (n - k)) :
    (Fin (parity2Reqs F n k s L hk hs2 hsr hL1 hLs x₀).length → F) →ₗ[F]
      (Fin (parity2Reqs2a F n k s x₀).length → F) :=
  (splitAppendLeft (parity2Reqs2a F n k s x₀)
    (parity2Reqs2b F n k s L hk hs2 hsr hL1 hLs x₀)).comp
    (splitAppendRight (parity2Reqs1 F n k s hk x₀)
      (parity2Reqs2a F n k s x₀ ++ parity2Reqs2b F n k s L hk hs2 hsr hL1 hLs x₀))

private def parity2To2b (F : Type*) [Field F] (n k s L : ℕ)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (x₀ : Fin (n - k)) :
    (Fin (parity2Reqs F n k s L hk hs2 hsr hL1 hLs x₀).length → F) →ₗ[F]
      (Fin (parity2Reqs2b F n k s L hk hs2 hsr hL1 hLs x₀).length → F) :=
  (splitAppendRight (parity2Reqs2a F n k s x₀)
    (parity2Reqs2b F n k s L hk hs2 hsr hL1 hLs x₀)).comp
    (splitAppendRight (parity2Reqs1 F n k s hk x₀)
      (parity2Reqs2a F n k s x₀ ++ parity2Reqs2b F n k s L hk hs2 hsr hL1 hLs x₀))

private def parity2Dec1Col (F : Type*) [Field F] (n k s L : ℕ)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (x₀ : Fin (n - k)) (ℓ : Fin s) :
    (Fin (parity2Reqs F n k s L hk hs2 hsr hL1 hLs x₀).length → F) →ₗ[F] (Fin k → F) :=
  let g1 := parity2Step1BlockReqs F n k s hk x₀
  let ℓ' : Fin (List.finRange s).length :=
    ⟨ℓ.1, Nat.lt_of_lt_of_eq ℓ.2 List.length_finRange.symm⟩
  { toFun := fun v d ↦
      let d' : Fin (g1 (List.finRange s)[ℓ']).length :=
        ⟨d.1, by simp only [g1, length_parity2Step1BlockReqs]; exact d.2⟩
      splitFlatMap (List.finRange s) g1
        (parity2To1 F n k s L hk hs2 hsr hL1 hLs x₀ v) ℓ' d'
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

private def parity2Dec2a (F : Type*) [Field F] (n k s L : ℕ)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (x₀ : Fin (n - k)) (ℓ : Fin s) (i : Fin (n - k)) (hix : i ≠ x₀) :
    (Fin (parity2Reqs F n k s L hk hs2 hsr hL1 hLs x₀).length → F) →ₗ[F] F :=
  let g2a := parity2Step2aBlockReqs F n k s x₀
  let ℓ' : Fin (List.finRange s).length :=
    ⟨ℓ.1, Nat.lt_of_lt_of_eq ℓ.2 List.length_finRange.symm⟩
  let m := invOtherIdx (n - k) x₀ i hix
  let m' : Fin (g2a (List.finRange s)[ℓ']).length :=
    ⟨m.1, by simp only [g2a, length_parity2Step2aBlockReqs]; exact m.2⟩
  { toFun := fun v ↦
      splitFlatMap (List.finRange s) g2a
        (parity2To2a F n k s L hk hs2 hsr hL1 hLs x₀ v) ℓ' m'
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

private noncomputable def parity2DecFPrime {F : Type*} [Field F] [DecidableEq F] {n k s L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (x₀ : Fin (n - k)) (ℓ : Fin s) (i : Fin (n - k)) (hix : i ≠ x₀) :
    (Fin (parity2Reqs F n k s L hk hs2 hsr hL1 hLs x₀).length → F) →ₗ[F] F :=
  have hr_pos : 1 ≤ n - k := (by decide : 1 ≤ 2).trans (hs2.trans hsr)
  let baseMap : (Fin (parity2Reqs F n k s L hk hs2 hsr hL1 hLs x₀).length → F) →ₗ[F] F :=
    (paritySym hMDS hdim (cyclicShiftIdx (n - k) hr_pos i x₀)).comp
      (parity2Dec1Col F n k s L hk hs2 hsr hL1 hLs x₀ ℓ)
  if hℓ : ℓ.1 < s - L then
    baseMap
  else
    let u : Fin L := ⟨s - 1 - ℓ.1, by omega⟩
    let m := invOtherIdx (n - k) x₀ i hix
    let ps := (List.finRange L).product (List.finRange (n - k - 1))
    let g2b := parity2Step2bPairReqs F n k s L hk hs2 hsr hL1 hLs x₀
    have hp : (u, m) ∈ ps := List.mem_product.mpr ⟨List.mem_finRange u, List.mem_finRange m⟩
    let pIdx := findListIdx2 ps (u, m) hp
    let pbSum : (Fin (parity2Reqs F n k s L hk hs2 hsr hL1 hLs x₀).length → F) →ₗ[F] F :=
      { toFun := fun v ↦
          ∑ idx : Fin (g2b ps[pIdx]).length,
            splitFlatMap ps g2b (parity2To2b F n k s L hk hs2 hsr hL1 hLs x₀ v) pIdx idx
        map_add' := fun v₁ v₂ ↦ Finset.sum_add_distrib
        map_smul' := fun c v ↦ (Finset.mul_sum _ _ _).symm }
    baseMap + pbSum

private noncomputable def parity2DecCell {F : Type*} [Field F] [DecidableEq F] {n k s L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (x₀ : Fin (n - k)) (ℓ : Fin s) (i : Fin (n - k)) :
    (Fin (parity2Reqs F n k s L hk hs2 hsr hL1 hLs x₀).length → F) →ₗ[F] F :=
  if hix : i = x₀ then
    have hr_pos : 1 ≤ n - k := (by decide : 1 ≤ 2).trans (hs2.trans hsr)
    (paritySym hMDS hdim ⟨0, hr_pos⟩).comp (parity2Dec1Col F n k s L hk hs2 hsr hL1 hLs x₀ ℓ)
  else
    let d2a := parity2Dec2a F n k s L hk hs2 hsr hL1 hLs x₀ ℓ i hix
    let fp := parity2DecFPrime hMDS hdim hk hs2 hsr hL1 hLs x₀ ℓ i hix
    if x₀.1 < i.1 then
      (θ i x₀)⁻¹ • (d2a - fp) + fp
    else
      d2a + (θ x₀ i - 1) • fp

private noncomputable def parity2Dec {F : Type*} [Field F] [DecidableEq F] {n k s L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F) (x₀ : Fin (n - k)) :
    (Fin (parity2Reqs F n k s L hk hs2 hsr hL1 hLs x₀).length → F) →ₗ[F]
      (Fin (s * (n - k)) → F) :=
  evalBranchMap2 fun col ↦
    let p := (col2Equiv s (n - k)).symm col
    parity2DecCell hMDS hdim hk hs2 hsr hL1 hLs θ x₀ p.1 p.2

private lemma parity2Dec1Col_spec {F : Type*} [Field F] [DecidableEq F] {n k s L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F) (a : Fin (s * (n - k)) → (Fin k → F))
    (x₀ : Fin (n - k))
    (obs : Fin (parity2Reqs F n k s L hk hs2 hsr hL1 hLs x₀).length → F)
    (hobs : ∀ idx : Fin (parity2Reqs F n k s L hk hs2 hsr hL1 hLs x₀).length,
      obs idx = ((parity2Reqs F n k s L hk hs2 hsr hL1 hLs x₀)[idx]).2
        (code2Encode hMDS hdim hs2 hsr hL1 hLs θ a
          ((parity2Reqs F n k s L hk hs2 hsr hL1 hLs x₀)[idx]).1))
    (ℓ : Fin s) :
    parity2Dec1Col F n k s L hk hs2 hsr hL1 hLs x₀ ℓ obs = a (col2Idx s (n - k) ℓ x₀) := by
  ext d
  let reqs2a := parity2Reqs2a F n k s x₀
  let reqs2b := parity2Reqs2b F n k s L hk hs2 hsr hL1 hLs x₀
  let g1 := parity2Step1BlockReqs F n k s hk x₀
  let ℓ' : Fin (List.finRange s).length :=
    ⟨ℓ.1, Nat.lt_of_lt_of_eq ℓ.2 List.length_finRange.symm⟩
  let d' : Fin (g1 (List.finRange s)[ℓ']).length :=
    ⟨d.1, by simp only [g1, length_parity2Step1BlockReqs]; exact d.2⟩
  have hℓ_get : (List.finRange s)[ℓ'] = ℓ := List.getElem_finRange ℓ'.2
  have hd_lt : d.1 < (g1 ℓ).length := by
    rw [length_parity2Step1BlockReqs]
    exact d.2
  have hd_map : d.1 < ((List.finRange k).map fun d : Fin k ↦
      ((⟨d.1, d.2.trans_le hk⟩ : Fin n), colProj F (col2Idx s (n - k) ℓ x₀))).length := by
    rw [List.length_map, List.length_finRange]
    exact d.2
  have hget_map : (g1 ℓ)[d.1]'hd_lt = ((List.finRange k).map fun d : Fin k ↦
      ((⟨d.1, d.2.trans_le hk⟩ : Fin n), colProj F (col2Idx s (n - k) ℓ x₀)))[d.1]'hd_map :=
    rfl
  have hflat := splitFlatMap_obs_left (List.finRange s) g1 (reqs2a ++ reqs2b)
    (code2Encode hMDS hdim hs2 hsr hL1 hLs θ a) obs hobs ℓ' d'
  have hget : (g1 (List.finRange s)[ℓ'])[d'] =
      ((⟨d.1, d.2.trans_le hk⟩ : Fin n), colProj F (col2Idx s (n - k) ℓ x₀)) := by
    refine (list_getElem_heq2 (congrArg g1 hℓ_get) d.1 d'.2 hd_lt).trans (hget_map.trans ?_)
    rw [List.getElem_map, List.getElem_finRange]
    rfl
  change splitFlatMap (List.finRange s) g1
      (splitAppendLeft ((List.finRange s).flatMap g1) (reqs2a ++ reqs2b) obs) ℓ' d' = _
  rw [hflat, hget, colProj_apply, code2Encode_data hMDS hdim hs2 hsr hL1 hLs θ a _ d.2]

private lemma parity2Dec2a_spec {F : Type*} [Field F] [DecidableEq F] {n k s L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F) (a : Fin (s * (n - k)) → (Fin k → F))
    (x₀ : Fin (n - k))
    (obs : Fin (parity2Reqs F n k s L hk hs2 hsr hL1 hLs x₀).length → F)
    (hobs : ∀ idx : Fin (parity2Reqs F n k s L hk hs2 hsr hL1 hLs x₀).length,
      obs idx = ((parity2Reqs F n k s L hk hs2 hsr hL1 hLs x₀)[idx]).2
        (code2Encode hMDS hdim hs2 hsr hL1 hLs θ a
          ((parity2Reqs F n k s L hk hs2 hsr hL1 hLs x₀)[idx]).1))
    (ℓ : Fin s) (i : Fin (n - k)) (hix : i ≠ x₀) :
    parity2Dec2a F n k s L hk hs2 hsr hL1 hLs x₀ ℓ i hix obs =
      fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a ℓ i x₀ := by
  let reqs1 := parity2Reqs1 F n k s hk x₀
  let reqs2b := parity2Reqs2b F n k s L hk hs2 hsr hL1 hLs x₀
  let g2a := parity2Step2aBlockReqs F n k s x₀
  let ℓ' : Fin (List.finRange s).length :=
    ⟨ℓ.1, Nat.lt_of_lt_of_eq ℓ.2 List.length_finRange.symm⟩
  let m := invOtherIdx (n - k) x₀ i hix
  let m' : Fin (g2a (List.finRange s)[ℓ']).length :=
    ⟨m.1, by simp only [g2a, length_parity2Step2aBlockReqs]; exact m.2⟩
  have hℓ_get : (List.finRange s)[ℓ'] = ℓ := List.getElem_finRange ℓ'.2
  have hm_lt : m.1 < (g2a ℓ).length := by
    rw [length_parity2Step2aBlockReqs]
    exact m.2
  have hm_map : m.1 < ((List.finRange (n - k - 1)).map fun m : Fin (n - k - 1) ↦
      ((⟨k + (otherIdx (n - k) x₀ m).1, by have := (otherIdx (n - k) x₀ m).2; omega⟩ : Fin n),
        colProj F (col2Idx s (n - k) ℓ x₀))).length := by
    rw [List.length_map, List.length_finRange]
    exact m.2
  have hget_map : (g2a ℓ)[m.1]'hm_lt = ((List.finRange (n - k - 1)).map fun m : Fin (n - k - 1) ↦
      ((⟨k + (otherIdx (n - k) x₀ m).1, by have := (otherIdx (n - k) x₀ m).2; omega⟩ : Fin n),
        colProj F (col2Idx s (n - k) ℓ x₀)))[m.1]'hm_map :=
    rfl
  have hflat := splitFlatMap_obs_mid reqs1 (List.finRange s) g2a reqs2b
    (code2Encode hMDS hdim hs2 hsr hL1 hLs θ a) obs hobs ℓ' m'
  have hget : (g2a (List.finRange s)[ℓ'])[m'] =
      ((⟨k + i.1, by have := i.2; omega⟩ : Fin n),
        colProj F (col2Idx s (n - k) ℓ x₀)) := by
    refine (list_getElem_heq2 (congrArg g2a hℓ_get) m.1 m'.2 hm_lt).trans (hget_map.trans ?_)
    rw [List.getElem_map, List.getElem_finRange]
    have him : otherIdx (n - k) x₀ m = i := otherIdx_invOtherIdx (n - k) x₀ i hix
    exact congrArg (fun q : Fin (n - k) ↦
      ((⟨k + q.1, by have := q.2; omega⟩ : Fin n), colProj F (col2Idx s (n - k) ℓ x₀))) him
  change splitFlatMap (List.finRange s) g2a
    (splitAppendLeft ((List.finRange s).flatMap g2a) reqs2b
      (splitAppendRight reqs1 ((List.finRange s).flatMap g2a ++ reqs2b) obs)) ℓ' m' = _
  rw [hflat, hget, colProj_apply,
    code2Encode_parity hMDS hdim hs2 hsr hL1 hLs θ a ℓ i x₀ (by have := i.2; omega)]

private lemma parity2DecFPrime_spec {F : Type*} [Field F] [DecidableEq F] {n k s L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hk : k ≤ n) (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F) (a : Fin (s * (n - k)) → (Fin k → F))
    (x₀ : Fin (n - k))
    (obs : Fin (parity2Reqs F n k s L hk hs2 hsr hL1 hLs x₀).length → F)
    (hobs : ∀ idx : Fin (parity2Reqs F n k s L hk hs2 hsr hL1 hLs x₀).length,
      obs idx = ((parity2Reqs F n k s L hk hs2 hsr hL1 hLs x₀)[idx]).2
        (code2Encode hMDS hdim hs2 hsr hL1 hLs θ a
          ((parity2Reqs F n k s L hk hs2 hsr hL1 hLs x₀)[idx]).1))
    (ℓ : Fin s) (i : Fin (n - k)) (hix : i ≠ x₀) :
    parity2DecFPrime hMDS hdim hk hs2 hsr hL1 hLs x₀ ℓ i hix obs =
      fPrime2 hMDS hdim hs2 hsr hL1 hLs a ℓ i x₀ := by
  have hr_pos : 1 ≤ n - k := (by decide : 1 ≤ 2).trans (hs2.trans hsr)
  have hbase : paritySym hMDS hdim (cyclicShiftIdx (n - k) hr_pos i x₀)
      (parity2Dec1Col F n k s L hk hs2 hsr hL1 hLs x₀ ℓ obs) =
      paritySym hMDS hdim (cyclicShiftIdx (n - k) hr_pos i x₀)
        (a (col2Idx s (n - k) ℓ x₀)) := by
    rw [parity2Dec1Col_spec hMDS hdim hk hs2 hsr hL1 hLs θ a x₀ obs hobs ℓ]
  dsimp only [parity2DecFPrime]
  split_ifs with hℓ
  · rw [fPrime2_of_ne_of_lt hMDS hdim hs2 hsr hL1 hLs a ℓ hix hℓ]
    exact hbase
  · let reqs1 := parity2Reqs1 F n k s hk x₀
    let reqs2a := parity2Reqs2a F n k s x₀
    let u : Fin L := ⟨s - 1 - ℓ.1, by omega⟩
    let m := invOtherIdx (n - k) x₀ i hix
    let ps := (List.finRange L).product (List.finRange (n - k - 1))
    let g2b := parity2Step2bPairReqs F n k s L hk hs2 hsr hL1 hLs x₀
    have hp : (u, m) ∈ ps := List.mem_product.mpr ⟨List.mem_finRange u, List.mem_finRange m⟩
    let pIdx := findListIdx2 ps (u, m) hp
    let j := offDiagIdx (n - k) i x₀ hix
    let cells := piggyback2Cells n k s L hk hs2 hsr hL1 hLs u j
    have hp_get : ps[pIdx] = (u, m) := getElem_findListIdx2 ps (u, m) hp
    have him : otherIdx (n - k) x₀ m = i := otherIdx_invOtherIdx (n - k) x₀ i hix
    have hj_eq : offDiagIdx (n - k) (otherIdx (n - k) x₀ m) x₀
        (otherIdx_ne (n - k) x₀ m) = j := by
      have hcongr : ∀ (a : Fin (n - k)) (ha : a ≠ x₀), a = i →
          offDiagIdx (n - k) a x₀ ha = offDiagIdx (n - k) i x₀ hix := by
        rintro a ha rfl
        rfl
      exact hcongr _ _ him
    have hcells_eq : g2b ps[pIdx] = cells.map fun cell ↦ (cell.1, colProj F cell.2) := by
      rw [hp_get]
      dsimp [g2b, parity2Step2bPairReqs, cells]
      rw [hj_eq]
    have hlen_cells : (g2b ps[pIdx]).length = cells.length := by
      rw [hcells_eq, List.length_map]
    have hpb_sum : (∑ idx : Fin (g2b ps[pIdx]).length,
        splitFlatMap ps g2b (parity2To2b F n k s L hk hs2 hsr hL1 hLs x₀ obs) pIdx idx) =
        (cells.map fun cell ↦ code2Encode hMDS hdim hs2 hsr hL1 hLs θ a cell.1 cell.2).sum := by
      rw [← list_map_finRange_sum]
      have hlen_list :
          ((List.finRange (g2b ps[pIdx]).length).map fun idx ↦
            splitFlatMap ps g2b
              (parity2To2b F n k s L hk hs2 hsr hL1 hLs x₀ obs) pIdx idx).length =
          (cells.map fun cell ↦
            code2Encode hMDS hdim hs2 hsr hL1 hLs θ a cell.1 cell.2).length := by
        rw [List.length_map, List.length_finRange, List.length_map, hlen_cells]
      congr 1
      refine List.ext_getElem hlen_list fun idx h1 h2 ↦ ?_
      rw [List.getElem_map, List.getElem_finRange, List.getElem_map]
      have hidx_lt : idx < (g2b ps[pIdx]).length := by
        rw [List.length_map, List.length_finRange] at h1
        exact h1
      have hidx_cells : idx < cells.length := by rw [← hlen_cells]; exact hidx_lt
      let kIdx : Fin (g2b ps[pIdx]).length := ⟨idx, hidx_lt⟩
      have hflat := splitFlatMap_obs_tail reqs1 reqs2a ps g2b
        (code2Encode hMDS hdim hs2 hsr hL1 hLs θ a) obs hobs pIdx kIdx
      have hk_get : (g2b ps[pIdx])[kIdx] =
          ((cells[idx]'hidx_cells).1, colProj F (cells[idx]'hidx_cells).2) := by
        refine (list_getElem_heq2 hcells_eq idx kIdx.2
          (by rw [List.length_map]; exact hidx_cells)).trans ?_
        rw [List.getElem_map]
      change splitFlatMap ps g2b
          (splitAppendRight reqs2a (ps.flatMap g2b)
            (splitAppendRight reqs1 (reqs2a ++ ps.flatMap g2b) obs)) pIdx kIdx = _
      rw [hflat, hk_get, colProj_apply]
    dsimp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [fPrime2_of_ne_of_le hMDS hdim hs2 hsr hL1 hLs a ℓ hix (Nat.not_lt.mp hℓ)]
    have hpb_val := sum_piggyback2Cells hMDS hdim hs2 hsr hL1 hLs θ a u j
    dsimp only [cells] at hpb_sum
    change paritySym hMDS hdim (cyclicShiftIdx (n - k) hr_pos i x₀)
        (parity2Dec1Col F n k s L hk hs2 hsr hL1 hLs x₀ ℓ obs) +
      ∑ idx : Fin (g2b ps[pIdx]).length,
        splitFlatMap ps g2b (parity2To2b F n k s L hk hs2 hsr hL1 hLs x₀ obs) pIdx idx = _
    rw [hbase, hpb_sum, hpb_val]

/-- Every parity node `t` (`ht : k ≤ t.1`) of `\mathcal{C}_2(n, k, s \cdot r, L)` admits an
explicit linear exact-repair scheme downloading `parity2RepairBandwidth n k s L hs2 hsr t ht`
field symbols. -/
theorem parity2Node_hasLinearRepair {F : Type*} [Field F] [DecidableEq F] {n k s L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (hθ : ∀ x i : Fin (n - k), x ≠ i → θ x i ≠ 0 ∧ θ x i ≠ 1)
    (t : Fin n) (ht : k ≤ t.1) :
    ∃ β : ({t}ᶜ : Set (Fin n)) → ℕ,
      TauCeti.HasLinearRepair (code2 hMDS hdim hs2 hsr hL1 hLs θ) t {t}ᶜ β ∧
      ∑ i : ({t}ᶜ : Set (Fin n)), β i = parity2RepairBandwidth n k s L hs2 hsr t ht := by
  have hk : k ≤ n := by
    simpa [hdim, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C₀
  let r := n - k
  let x₀ : Fin r := ⟨t.1 - k, by have := t.2; omega⟩
  let reqs1 := parity2Reqs1 F n k s hk x₀
  let reqs2a := parity2Reqs2a F n k s x₀
  let reqs2b := parity2Reqs2b F n k s L hk hs2 hsr hL1 hLs x₀
  let reqs := parity2Reqs F n k s L hk hs2 hsr hL1 hLs x₀
  have hsurv : ∀ req ∈ reqs, req.1 ≠ t := by
    intro req hreq
    dsimp [reqs, parity2Reqs, reqs1, parity2Reqs1, reqs2a, parity2Reqs2a,
      reqs2b, parity2Reqs2b] at hreq
    rw [List.mem_append, List.mem_append] at hreq
    rcases hreq with hr1 | hr2 | hr3
    · rw [List.mem_flatMap] at hr1
      rcases hr1 with ⟨ℓ, _, hℓ⟩
      dsimp [parity2Step1BlockReqs] at hℓ
      rw [List.mem_map] at hℓ
      rcases hℓ with ⟨d, _, rfl⟩
      exact Fin.ne_of_val_ne (by dsimp; have := d.2; omega)
    · rw [List.mem_flatMap] at hr2
      rcases hr2 with ⟨ℓ, _, hℓ⟩
      dsimp [parity2Step2aBlockReqs] at hℓ
      rw [List.mem_map] at hℓ
      rcases hℓ with ⟨m, _, rfl⟩
      have hne := otherIdx_ne r x₀ m
      have hval : (otherIdx r x₀ m).1 ≠ x₀.1 := Fin.val_ne_of_ne hne
      have hx₀ : x₀.1 = t.1 - k := rfl
      exact Fin.ne_of_val_ne (show k + (otherIdx r x₀ m).1 ≠ t.1 by omega)
    · rw [List.mem_flatMap] at hr3
      rcases hr3 with ⟨p, _, hp⟩
      dsimp [parity2Step2bPairReqs] at hp
      rw [List.mem_map] at hp
      rcases hp with ⟨cell, hcell, rfl⟩
      have hlt := mem_piggyback2Cells_row_lt_k hk hs2 hsr hL1 hLs _ _ hcell
      exact Fin.ne_of_val_ne (show cell.1.1 ≠ t.1 by omega)
  have hlen1 : reqs1.length = s * k := by
    dsimp [reqs1, parity2Reqs1]
    rw [List.length_flatMap, list_map_finRange_sum]
    have hsum : (∑ ℓ : Fin s, (parity2Step1BlockReqs F n k s hk x₀ ℓ).length) =
        ∑ _ : Fin s, k :=
      Finset.sum_congr rfl fun ℓ _ ↦ length_parity2Step1BlockReqs F n k s hk x₀ ℓ
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hlen2a : reqs2a.length = s * (r - 1) := by
    dsimp [reqs2a, parity2Reqs2a]
    rw [List.length_flatMap, list_map_finRange_sum]
    have hsum : (∑ ℓ : Fin s, (parity2Step2aBlockReqs F n k s x₀ ℓ).length) =
        ∑ _ : Fin s, (r - 1) :=
      Finset.sum_congr rfl fun ℓ _ ↦ length_parity2Step2aBlockReqs F n k s x₀ ℓ
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hlen2b : reqs2b.length = ∑ u : Fin L, ∑ i : Fin r,
      if hix : i ≠ x₀ then piggyback2Count k s r L u (offDiagIdx r i x₀ hix) else 0 := by
    dsimp [reqs2b, parity2Reqs2b]
    rw [List.length_flatMap, list_map_product_finRange_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hterm : ∀ m : Fin (r - 1),
        (parity2Step2bPairReqs F n k s L hk hs2 hsr hL1 hLs x₀ (u, m)).length =
          piggyback2Count k s r L u
            (offDiagIdx r (otherIdx r x₀ m) x₀ (otherIdx_ne r x₀ m)) :=
      fun m ↦ length_parity2Step2bPairReqs F n k s L hk hs2 hsr hL1 hLs x₀ (u, m)
    simp_rw [hterm]
    exact sum_otherIdx_dite r x₀ fun i hix ↦ piggyback2Count k s r L u (offDiagIdx r i x₀ hix)
  have hlen_total : reqs.length = parity2RepairBandwidth n k s L hs2 hsr t ht := by
    rw [parity2RepairBandwidth_def]
    dsimp [reqs, parity2Reqs]
    rw [List.length_append, List.length_append, hlen1, hlen2a, hlen2b, add_assoc]
  refine (hasLinearRepair_of_requests (code2 hMDS hdim hs2 hsr hL1 hLs θ) t reqs hsurv
    (parity2Dec hMDS hdim hk hs2 hsr hL1 hLs θ x₀) ?_).imp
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
  change parity2Dec hMDS hdim hk hs2 hsr hL1 hLs θ x₀ obs col =
    code2Encode hMDS hdim hs2 hsr hL1 hLs θ a t col
  rw [code2Encode_parity_of_ge hMDS hdim hs2 hsr hL1 hLs θ a t ht col]
  let p := (col2Equiv s r).symm col
  have hx_eq : (⟨t.1 - k, by omega⟩ : Fin r) = x₀ := Fin.ext rfl
  rw [hx_eq]
  change parity2DecCell hMDS hdim hk hs2 hsr hL1 hLs θ x₀ p.1 p.2 obs =
    fDoublePrime2 hMDS hdim hs2 hsr hL1 hLs θ a p.1 x₀ p.2
  dsimp only [parity2DecCell]
  split_ifs with hix hlt
  · rw [hix]
    simp only [LinearMap.comp_apply]
    rw [parity2Dec1Col_spec hMDS hdim hk hs2 hsr hL1 hLs θ a x₀ obs hobs p.1,
      fDoublePrime2_self, fPrime2_self]
  · have h2a := parity2Dec2a_spec hMDS hdim hk hs2 hsr hL1 hLs θ a x₀ obs hobs p.1 p.2 hix
    have hfp := parity2DecFPrime_spec hMDS hdim hk hs2 hsr hL1 hLs θ a x₀ obs hobs p.1 p.2 hix
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    rw [h2a, hfp, fDoublePrime2_recover_from_fPrime2 hMDS hdim hs2 hsr hL1 hLs θ hθ a p.1 hix]
    simp only [hlt, ↓reduceIte]
  · have h2a := parity2Dec2a_spec hMDS hdim hk hs2 hsr hL1 hLs θ a x₀ obs hobs p.1 p.2 hix
    have hfp := parity2DecFPrime_spec hMDS hdim hk hs2 hsr hL1 hLs θ a x₀ obs hobs p.1 p.2 hix
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [h2a, hfp, fDoublePrime2_recover_from_fPrime2 hMDS hdim hs2 hsr hL1 hLs θ hθ a p.1 hix]
    simp only [hlt, ↓reduceIte]

/-- Every node `t : Fin n` of `\mathcal{C}_2(n, k, s \cdot r, L)` admits an explicit linear
exact-repair scheme downloading `node2RepairBandwidth n k s L hs2 hsr hL1 t` field symbols. -/
theorem code2_hasLinearRepair {F : Type*} [Field F] [DecidableEq F] {n k s L : ℕ}
    {C₀ : LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (hs2 : 2 ≤ s) (hsr : s ≤ n - k) (hL1 : 1 ≤ L) (hLs : L < s)
    (θ : Fin (n - k) → Fin (n - k) → F)
    (hθ : ∀ x i : Fin (n - k), x ≠ i → θ x i ≠ 0 ∧ θ x i ≠ 1)
    (t : Fin n) :
    ∃ β : ({t}ᶜ : Set (Fin n)) → ℕ,
      TauCeti.HasLinearRepair (code2 hMDS hdim hs2 hsr hL1 hLs θ) t {t}ᶜ β ∧
      ∑ i : ({t}ᶜ : Set (Fin n)), β i = node2RepairBandwidth n k s L hs2 hsr hL1 t := by
  dsimp [node2RepairBandwidth]
  split_ifs with ht
  · exact data2Node_hasLinearRepair hMDS hdim hs2 hsr hL1 hLs θ hθ t ht
  · exact parity2Node_hasLinearRepair hMDS hdim hs2 hsr hL1 hLs θ hθ t (Nat.le_of_not_lt ht)

end ParityRepair2Scheme

/-! ### Example 5 parity-node repair bandwidths and joint non-vacuity realization -/

section Example2Parity

/-- Exact single-node parity repair bandwidth (`64`) for all four parity nodes (`8, 9, 10, 11`) of
`\mathcal{C}_2(12, 8, 16, 2)`. -/
theorem example2_parityRepairBandwidths :
    parity2RepairBandwidth 12 8 4 2 (by decide) (by decide) ⟨8, by decide⟩ (by decide) = 64 ∧
    parity2RepairBandwidth 12 8 4 2 (by decide) (by decide) ⟨9, by decide⟩ (by decide) = 64 ∧
    parity2RepairBandwidth 12 8 4 2 (by decide) (by decide) ⟨10, by decide⟩ (by decide) = 64 ∧
    parity2RepairBandwidth 12 8 4 2 (by decide) (by decide) ⟨11, by decide⟩ (by decide) = 64 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Joint non-vacuity realization of `\mathcal{C}_2(12, 8, 16, 2)` over `ZMod p` for every prime
`p ≥ 12` using `rsBaseCode p 12 8` and `θ _ _ = 2`: establishes `(12, 8)` MDS array code
property, dimension `128`, and linear exact repairability for all 12 nodes with exact bandwidths
`80, 80, 80, 80, 90, 86, 86, 90` (data) and `64, 64, 64, 64` (parity). -/
theorem example2_rs_hasLinearRepair {p : ℕ} [Fact (Nat.Prime p)] (hnp : 12 ≤ p) :
    let hMDS : TauCeti.IsMDS (rsBaseCode p 12 8) :=
      isMDS_rsBaseCode (by decide) (by decide) hnp
    let hdim : Module.finrank (ZMod p) (rsBaseCode p 12 8) = 8 :=
      finrank_rsBaseCode (by decide) hnp
    let θ : Fin (12 - 8) → Fin (12 - 8) → ZMod p := fun _ _ ↦ 2
    let C := code2 (s := 4) (L := 2) hMDS hdim (by decide) (by decide) (by decide) (by decide) θ
    TauCeti.IsMDSArrayCode C 8 ∧
      Module.finrank (ZMod p) C = 128 ∧
      ∀ t : Fin 12,
        ∃ β : ({t}ᶜ : Set (Fin 12)) → ℕ,
          TauCeti.HasLinearRepair C t {t}ᶜ β ∧
          ∑ i : ({t}ᶜ : Set (Fin 12)), β i =
            node2RepairBandwidth 12 8 4 2 (by decide) (by decide) (by decide) t := by
  intro hMDS hdim θ C
  have hθ : ∀ x i : Fin (12 - 8), x ≠ i → θ x i ≠ 0 ∧ θ x i ≠ 1 := by
    intro x i _
    dsimp [θ]
    refine ⟨?_, ?_⟩
    · intro h0
      have hv : ZMod.val ((2 : ℕ) : ZMod p) = ZMod.val (0 : ZMod p) := congrArg ZMod.val h0
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega : 2 < p)] at hv
      omega
    · intro h1
      have hv : ZMod.val ((2 : ℕ) : ZMod p) = ZMod.val ((1 : ℕ) : ZMod p) :=
        congrArg ZMod.val (by simpa using h1)
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 < p),
        Nat.mod_eq_of_lt (by omega : 1 < p)] at hv
      omega
  refine ⟨(isMDSArrayCode_code2_example2 hnp).1, (isMDSArrayCode_code2_example2 hnp).2,
    fun t ↦ ?_⟩
  exact code2_hasLinearRepair hMDS hdim (by decide) (by decide) (by decide) (by decide) θ hθ t

end Example2Parity

end Papers.arxiv_2209_09691
