module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinrui Jia, Ola Svensson, Weiqiang Yuan,
   "The Exact Bipartite Matching Polytope Has Exponential Extension Complexity",
   arXiv:2211.09106, https://arxiv.org/abs/2211.09106. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09106.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partitions, Distributions `μ₃` and `μ_{4k+3}`, and Classification of Triples

This module formalizes Sections 4.2, 4.3, and 4.4 of `arXiv:2211.09106` (`parts/proof.tex:59-408`):

* Ambient dimension `nParam k m = 8 * k * m + 4 * k + 3 = 4 * k * (2 * m + 1) + 3`.
* Canonical slot bijection `slotEquiv` decomposing `Fin (nParam k m)` into `m` blocks of `4k` pairs
  for `A`, `m` blocks of `4k` pairs for `B`, and `4k + 3` pairs for `C = H ⊔ D = F ⊔ D₂`.
* Constructive parameterization `buildMatching` and `buildLabeling` of `M_all(T, M')` and
  `L_all(T, L')`, with exact proofs that violations occur solely inside `C`.
* Distributions `mu3` and `mu4k3` on `OddRedMatching (nParam k m) × ValidLabeling (nParam k m)`,
  supported on `3`-violation and `(4k+3)`-violation pairs respectively.
* Triple classification (`IsLGood`, `IsMGood`, `IsGood`, `IsSmall`, `IsBad`, `IsLBad`, `IsMBad`)
  and the one-line small-triples bound (`eqn:small`).

## Main definitions

* `Papers.arxiv_2211_09106.nParam`, `slotA`, `slotB`, `slotC`, `slotEquiv`.
* `Papers.arxiv_2211_09106.flipHalf`, `lbBit`, `lbColor`, `m3Local`, `l3Local`,
  `m4k3Local`, `l4k3Local`.
* `Papers.arxiv_2211_09106.buildMatching`, `buildLabeling`.
* `Papers.arxiv_2211_09106.pM`, `pL`, `mu3`, `mu4k3`, `rectProb`.
* `Papers.arxiv_2211_09106.IsConsistentLocalM`, `IsConsistentLocalL`, `IsLGood`, `IsMGood`,
  `IsGood`, `IsSmall`, `IsBad`, `IsLBad`, `IsMBad`.

## Main results

* `Papers.arxiv_2211_09106.violationCount_build`: violations occur exclusively inside `C`.
* `Papers.arxiv_2211_09106.mu3_sum_eq_one`, `mu3_support`, `rectProb_mu3_eq`.
* `Papers.arxiv_2211_09106.mu4k3_sum_eq_one`, `mu4k3_support`, `rectProb_mu4k3_eq`.
* `Papers.arxiv_2211_09106.small_triples_bound`: Equation `eqn:small` (`parts/proof.tex:394`).
-/

public section

namespace Papers.arxiv_2211_09106

open Finset

/-- Ambient vertex count `n = 4 * k * (2 * m + 1) + 3 = 8 * k * m + 4 * k + 3`
(`parts/proof.tex:3`). -/
@[expose] def nParam (k m : ℕ) : ℕ :=
  8 * k * m + 4 * k + 3

/-- Formula for `nParam k m`. -/
theorem nParam_eq (k m : ℕ) : nParam k m = 8 * k * m + 4 * k + 3 := by rfl

/-- Canonical slot index in `Fin (nParam k m)` for the `j`-th pair of block `A_i`. -/
def slotA (k m : ℕ) (i : Fin m) (j : Fin (4 * k)) : Fin (nParam k m) :=
  ⟨i.val * (4 * k) + j.val, by
    have h1 : (i.val + 1) * (4 * k) ≤ m * (4 * k) := Nat.mul_le_mul_right _ i.isLt
    simp only [nParam]
    nlinarith [j.isLt]⟩

/-- Canonical slot index in `Fin (nParam k m)` for the `j`-th pair of block `B_i`. -/
def slotB (k m : ℕ) (i : Fin m) (j : Fin (4 * k)) : Fin (nParam k m) :=
  ⟨4 * k * m + i.val * (4 * k) + j.val, by
    have h1 : (i.val + 1) * (4 * k) ≤ m * (4 * k) := Nat.mul_le_mul_right _ i.isLt
    simp only [nParam]
    nlinarith [j.isLt]⟩

/-- Canonical slot index in `Fin (nParam k m)` for the `j`-th pair of `C`. -/
def slotC (k m : ℕ) (j : Fin (4 * k + 3)) : Fin (nParam k m) :=
  ⟨8 * k * m + j.val, by simp only [nParam]; omega⟩

/-- Sum type classifying every canonical slot of `Fin (nParam k m)` into `A`, `B`, or `C`. -/
abbrev SlotSum (k m : ℕ) : Type :=
  (Fin m × Fin (4 * k)) ⊕ (Fin m × Fin (4 * k)) ⊕ Fin (4 * k + 3)

/-- Forward map from `SlotSum k m` to `Fin (nParam k m)`. -/
def slotOfSum (k m : ℕ) : SlotSum k m → Fin (nParam k m)
  | .inl (i, j) => slotA k m i j
  | .inr (.inl (i, j)) => slotB k m i j
  | .inr (.inr j) => slotC k m j

/-- Inverse map decomposing any index in `Fin (nParam k m)` into its `A`/`B`/`C` slot. -/
def sumOfSlot {k : ℕ} (hk : 0 < k) (m : ℕ) (x : Fin (nParam k m)) : SlotSum k m :=
  if hA : x.val < 4 * k * m then
    .inl (⟨x.val / (4 * k), by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 4 * k)]
      linarith⟩,
      ⟨x.val % (4 * k), Nat.mod_lt _ (by omega)⟩)
  else if hB : x.val < 8 * k * m then
    .inr (.inl (⟨(x.val - 4 * k * m) / (4 * k), by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 4 * k)]
      have hge : 4 * k * m ≤ x.val := Nat.le_of_not_lt hA
      have hsub : x.val - 4 * k * m < 4 * k * m := by
        have hadd : x.val - 4 * k * m + 4 * k * m = x.val := Nat.sub_add_cancel hge
        nlinarith
      nlinarith⟩,
      ⟨(x.val - 4 * k * m) % (4 * k), Nat.mod_lt _ (by omega)⟩))
  else
    .inr (.inr ⟨x.val - 8 * k * m, by have := x.isLt; simp only [nParam] at this; omega⟩)

/-- Explicit bijection `SlotSum k m ≃ Fin (nParam k m)` for `0 < k`. -/
def slotEquiv {k : ℕ} (hk : 0 < k) (m : ℕ) : SlotSum k m ≃ Fin (nParam k m) where
  toFun := slotOfSum k m
  invFun := sumOfSlot hk m
  left_inv s := by
    have h4k : 0 < 4 * k := by omega
    rcases s with ⟨i, j⟩ | ⟨i, j⟩ | j
    · simp only [slotOfSum, sumOfSlot, slotA]
      have hlt : i.val * (4 * k) + j.val < 4 * k * m := by
        have h1 : (i.val + 1) * (4 * k) ≤ m * (4 * k) := Nat.mul_le_mul_right _ i.isLt
        nlinarith [j.isLt]
      simp only [hlt, ↓reduceDIte]
      congr 1
      ext
      · change (i.val * (4 * k) + j.val) / (4 * k) = i.val
        rw [mul_comm i.val (4 * k), Nat.mul_add_div h4k, Nat.div_eq_of_lt j.isLt, add_zero]
      · change (i.val * (4 * k) + j.val) % (4 * k) = j.val
        rw [mul_comm i.val (4 * k), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    · simp only [slotOfSum, sumOfSlot, slotB]
      have hge : ¬ (4 * k * m + i.val * (4 * k) + j.val < 4 * k * m) := by omega
      have hlt : 4 * k * m + i.val * (4 * k) + j.val < 8 * k * m := by
        have h1 : (i.val + 1) * (4 * k) ≤ m * (4 * k) := Nat.mul_le_mul_right _ i.isLt
        nlinarith [j.isLt]
      simp only [hge, hlt, ↓reduceDIte]
      congr 2
      have hsub : 4 * k * m + i.val * (4 * k) + j.val - 4 * k * m = i.val * (4 * k) + j.val := by
        omega
      ext
      · change (4 * k * m + i.val * (4 * k) + j.val - 4 * k * m) / (4 * k) = i.val
        rw [hsub, mul_comm i.val (4 * k), Nat.mul_add_div h4k, Nat.div_eq_of_lt j.isLt, add_zero]
      · change (4 * k * m + i.val * (4 * k) + j.val - 4 * k * m) % (4 * k) = j.val
        rw [hsub, mul_comm i.val (4 * k), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    · simp only [slotOfSum, sumOfSlot, slotC]
      have h1 : ¬ (8 * k * m + j.val < 4 * k * m) := by nlinarith
      have h2 : ¬ (8 * k * m + j.val < 8 * k * m) := by nlinarith
      simp only [h1, h2, ↓reduceDIte]
      congr 2
      ext
      change 8 * k * m + j.val - 8 * k * m = j.val
      omega
  right_inv x := by
    have h4k : 0 < 4 * k := by omega
    simp only [sumOfSlot]
    split_ifs with hA hB
    · simp only [slotOfSum, slotA]
      ext
      change x.val / (4 * k) * (4 * k) + x.val % (4 * k) = x.val
      rw [mul_comm, Nat.div_add_mod]
    · simp only [slotOfSum, slotB]
      ext
      change 4 * k * m + (x.val - 4 * k * m) / (4 * k) * (4 * k) +
        (x.val - 4 * k * m) % (4 * k) = x.val
      have hdm : (x.val - 4 * k * m) / (4 * k) * (4 * k) + (x.val - 4 * k * m) % (4 * k) =
          x.val - 4 * k * m := by
        rw [mul_comm, Nat.div_add_mod]
      omega
    · simp only [slotOfSum, slotC]
      ext
      change 8 * k * m + (x.val - 8 * k * m) = x.val
      omega

/-- Involution on `Fin (4 * k)` exchanging index `j` with `(j + 2k) mod 4k`, used in `M_A(D)`
(`parts/proof.tex:150`). -/
def flipHalf (k : ℕ) : Equiv.Perm (Fin (4 * k)) where
  toFun j := if h : j.val < 2 * k then ⟨j.val + 2 * k, by omega⟩ else ⟨j.val - 2 * k, by omega⟩
  invFun j := if h : j.val < 2 * k then ⟨j.val + 2 * k, by omega⟩ else ⟨j.val - 2 * k, by omega⟩
  left_inv j := by
    ext
    by_cases h : j.val < 2 * k
    · simp only [h, ↓reduceDIte]
      have h2 : ¬ (j.val + 2 * k < 2 * k) := by omega
      simp only [h2, ↓reduceDIte]
      omega
    · simp only [h, ↓reduceDIte]
      have h2 : j.val - 2 * k < 2 * k := by omega
      simp only [h2, ↓reduceDIte]
      omega
  right_inv j := by
    ext
    by_cases h : j.val < 2 * k
    · simp only [h, ↓reduceDIte]
      have h2 : ¬ (j.val + 2 * k < 2 * k) := by omega
      simp only [h2, ↓reduceDIte]
      omega
    · simp only [h, ↓reduceDIte]
      have h2 : j.val - 2 * k < 2 * k := by omega
      simp only [h2, ↓reduceDIte]
      omega

/-- `flipHalf k` is an involution. -/
theorem flipHalf_involutive (k : ℕ) (j : Fin (4 * k)) :
    flipHalf k (flipHalf k j) = j :=
  (flipHalf k).left_inv j

/-- The canonical `L_B` bit pattern on a `4k`-block (`parts/proof.tex:156-157`):
`true` (`1`) on `[0, k) ∪ [2k, 3k)` and `false` (`0`) on `[k, 2k) ∪ [3k, 4k)`. -/
def lbBit (k : ℕ) (j : Fin (4 * k)) : Bool :=
  decide (j.val < k ∨ (2 * k ≤ j.val ∧ j.val < 3 * k))

/-- `lbBit k` is invariant under `flipHalf k`, ensuring `M_A(D)` is consistent with `L_B(D)`. -/
theorem lbBit_flipHalf (k : ℕ) (j : Fin (4 * k)) :
    lbBit k (flipHalf k j) = lbBit k j := by
  simp only [lbBit, flipHalf, Equiv.coe_fn_mk]
  by_cases h : j.val < 2 * k
  · simp only [h, ↓reduceDIte, decide_eq_decide]
    constructor <;> intro hj <;> omega
  · simp only [h, ↓reduceDIte, decide_eq_decide]
    constructor <;> intro hj <;> omega

/-- Consistent edge color for `L_B` matching position `j` to `j'`: `red` if
`lbBit k j = lbBit k j'`, and `blue` otherwise. -/
def lbColor (k : ℕ) (j j' : Fin (4 * k)) : Color :=
  if lbBit k j = lbBit k j' then .red else .blue

/-- Number of `true` entries in `lbBit k` is `2 * k`. -/
theorem card_lbBit_true (k : ℕ) :
    (Finset.univ.filter fun j : Fin (4 * k) ↦ lbBit k j = true).card = 2 * k := by
  have h1 : (Finset.univ.filter fun j : Fin (4 * k) ↦ lbBit k j = true) =
      (Finset.univ.filter fun j : Fin (4 * k) ↦ j.val < k) ∪
      (Finset.univ.filter fun j : Fin (4 * k) ↦ 2 * k ≤ j.val ∧ j.val < 3 * k) := by
    ext j
    simp [lbBit]
  have hdisj : Disjoint
      (Finset.univ.filter fun j : Fin (4 * k) ↦ j.val < k)
      (Finset.univ.filter fun j : Fin (4 * k) ↦ 2 * k ≤ j.val ∧ j.val < 3 * k) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    omega
  rw [h1, Finset.card_union_of_disjoint hdisj]
  have hc1 : (Finset.univ.filter fun j : Fin (4 * k) ↦ j.val < k).card = k := by
    refine Eq.trans ?_ (Finset.card_range k)
    refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro a _ b _ h; exact Fin.ext h
    · intro a ha
      have ha' : a < k := Finset.mem_range.mp ha
      exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩, rfl⟩
  have hc2 : (Finset.univ.filter fun j : Fin (4 * k) ↦ 2 * k ≤ j.val ∧ j.val < 3 * k).card = k := by
    refine Eq.trans ?_ (Finset.card_range k)
    refine Finset.card_bij (fun j _ ↦ j.val - 2 * k) ?_ ?_ ?_
    · intro j hj
      have := (Finset.mem_filter.mp hj).2
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb h
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by omega)
    · intro a ha
      have ha' : a < k := Finset.mem_range.mp ha
      exact ⟨⟨2 * k + a, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
        by dsimp; omega⟩
  rw [hc1, hc2]
  omega

/-- Every permutation `π` of a `4k`-block equipped with `L_B`-consistent colors `lbColor k j (π j)`
has an even number of red edges (`parts/proof.tex:227`). -/
theorem even_red_lbColor (k : ℕ) (π : Equiv.Perm (Fin (4 * k))) :
    Even (Finset.univ.filter fun j : Fin (4 * k) ↦ lbColor k j (π j) = .red).card := by
  let M : PerfectMatching (4 * k) := ⟨π, fun j ↦ lbColor k j (π j)⟩
  let L : Labeling (4 * k) := ⟨lbBit k, lbBit k⟩
  have hviol0 : violationCount M L = 0 := by
    rw [violationCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    simp only [Labeling.violates_iff, M, L, PerfectMatching.edge_u, PerfectMatching.edge_v,
      PerfectMatching.edge_c, lbColor]
    by_cases h : lbBit k j = lbBit k (π j) <;> simp [h]
  have hmod := violationCount_mod_two M L
  rw [hviol0] at hmod
  have hL : L.onesCount = 4 * k := by
    rw [Labeling.onesCount_eq]
    simp only [L, card_lbBit_true]
    omega
  rw [hL] at hmod
  rw [Nat.even_iff]
  have hMred : M.redCount =
      (Finset.univ.filter fun j : Fin (4 * k) ↦ lbColor k j (π j) = .red).card :=
    M.redCount_eq_card
  rw [← hMred]
  omega

/-- Canonical `3`-violation matching `M_3(H ∪ D)` on `C` (`Fin (4 * k + 3)`): red self-pairs on `H`
(`0, 1, 2`) and `M_A` on `D` (`3, …, 4k + 2`) (`parts/proof.tex:246-248`). -/
def m3Local (k : ℕ) : PerfectMatching (4 * k + 3) where
  perm :=
    let f : Fin (4 * k + 3) → Fin (4 * k + 3) := fun j ↦
      if h : j.val < 3 then j else ⟨3 + (flipHalf k ⟨j.val - 3, by omega⟩).val, by omega⟩
    have hf : Function.Involutive f := fun j ↦ by
      dsimp only [f]
      by_cases h : j.val < 3
      · simp [h]
      · simp only [h, ↓reduceDIte, show ¬ (3 + (flipHalf k ⟨j.val - 3, by omega⟩).val < 3) by omega]
        ext
        have hfin : (⟨3 + (flipHalf k ⟨j.val - 3, by omega⟩).val - 3, by omega⟩ : Fin (4 * k)) =
            flipHalf k ⟨j.val - 3, by omega⟩ := Fin.ext (by dsimp; omega)
        simp only [hfin, flipHalf_involutive]
        omega
    hf.toPerm f
  color := fun _ ↦ .red

/-- `m3Local k` has `4 * k + 3` red edges, hence is odd-red. -/
theorem m3Local_isOddRed (k : ℕ) : (m3Local k).IsOddRed := by
  rw [PerfectMatching.isOddRed_iff, PerfectMatching.redCount_eq_card]
  simp only [m3Local, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  exact ⟨2 * k + 1, by omega⟩

/-- Canonical `3`-violation labeling `L_3(H ∪ D)` on `C` (`Fin (4 * k + 3)`): `(1, 0)` on `H`
(`0, 1, 2`) and `L_B` on `D` (`3, …, 4k + 2`) (`parts/proof.tex:246-248`). -/
def l3Local (k : ℕ) : Labeling (4 * k + 3) where
  u j := if h : j.val < 3 then true else lbBit k ⟨j.val - 3, by omega⟩
  v j := if h : j.val < 3 then false else lbBit k ⟨j.val - 3, by omega⟩

/-- Auxiliary reindexing lemma for filtered cardinalities along an equivalence. -/
private theorem card_filter_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : β → Prop) [DecidablePred P] [DecidablePred fun a ↦ P (e a)] :
    (Finset.univ.filter P).card = (Finset.univ.filter fun a ↦ P (e a)).card := by
  refine Finset.card_bij (fun b _ ↦ e.symm b) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_
  · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; simpa using hb
  · intro a ha
    exact ⟨e a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩,
      e.symm_apply_apply a⟩

/-- Cardinality of `{j : Fin (4 * k + 3) | j.val < 3}` is `3`. -/
private theorem card_filter_lt_three (k : ℕ) :
    (Finset.univ.filter fun j : Fin (4 * k + 3) ↦ j.val < 3).card = 3 := by
  refine Eq.trans ?_ (Finset.card_range 3)
  refine Finset.card_bij (fun j _ ↦ j.val)
    (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Fin.ext h) fun a ha ↦ ?_
  have ha' : a < 3 := Finset.mem_range.mp ha
  exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩, rfl⟩

/-- `l3Local k` has an odd number of `1`-labeled vertices (`4 * k + 3`). -/
theorem l3Local_isOddParityValid (k : ℕ) : (l3Local k).IsOddParityValid := by
  have hu : (Finset.univ.filter fun j : Fin (4 * k + 3) ↦ (l3Local k).u j = true).card =
      3 + 2 * k := by
    have hsplit : (Finset.univ.filter fun j : Fin (4 * k + 3) ↦ (l3Local k).u j = true) =
        (Finset.univ.filter fun j : Fin (4 * k + 3) ↦ j.val < 3) ∪
        (Finset.univ.filter fun j : Fin (4 * k + 3) ↦ ¬ j.val < 3 ∧ (l3Local k).u j = true) := by
      ext j
      by_cases h : j.val < 3
      · simp [l3Local, h]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, h, false_or,
          not_false_eq_true]
    have hdisj : Disjoint
        (Finset.univ.filter fun j : Fin (4 * k + 3) ↦ j.val < 3)
        (Finset.univ.filter fun j : Fin (4 * k + 3) ↦ ¬ j.val < 3 ∧ (l3Local k).u j = true) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1
    rw [hsplit, Finset.card_union_of_disjoint hdisj, card_filter_lt_three k]
    have hc2 : (Finset.univ.filter fun j : Fin (4 * k + 3) ↦
        ¬ j.val < 3 ∧ (l3Local k).u j = true).card = 2 * k := by
      rw [← card_lbBit_true k]
      refine Finset.card_bij
        (fun j hj ↦ ⟨j.val - 3, by have := j.isLt; have := (Finset.mem_filter.mp hj).2.1; omega⟩)
        ?_ ?_ ?_
      · intro j hj
        have h := (Finset.mem_filter.mp hj).2
        simp only [l3Local, h.1, ↓reduceDIte] at h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩
      · intro a ha b hb h
        have ha' := (Finset.mem_filter.mp ha).2.1
        have hb' := (Finset.mem_filter.mp hb).2.1
        have hval := congrArg Fin.val h
        dsimp at hval
        exact Fin.ext (by omega)
      · intro r hr
        refine ⟨⟨3 + r.val, by have := r.isLt; omega⟩, ?_, by ext; simp⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩
        simp only [l3Local, show ¬ (3 + r.val < 3) by omega, ↓reduceDIte]
        have hfin : (⟨3 + r.val - 3, by have := r.isLt; omega⟩ : Fin (4 * k)) = r :=
          Fin.ext (by dsimp; omega)
        rw [hfin]
        exact (Finset.mem_filter.mp hr).2
    rw [hc2]
  have hv : (Finset.univ.filter fun j : Fin (4 * k + 3) ↦ (l3Local k).v j = true).card =
      2 * k := by
    rw [← card_lbBit_true k]
    refine Finset.card_bij
      (fun j hj ↦ ⟨j.val - 3, by
        have := j.isLt
        have h := (Finset.mem_filter.mp hj).2
        have hge : ¬ j.val < 3 := fun hlt ↦ by simp [l3Local, hlt] at h
        omega⟩) ?_ ?_ ?_
    · intro j hj
      have h := (Finset.mem_filter.mp hj).2
      have hge : ¬ j.val < 3 := fun hlt ↦ by simp [l3Local, hlt] at h
      simp only [l3Local, hge, ↓reduceDIte] at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · intro a ha b hb h
      have ha' : ¬ a.val < 3 := fun hlt ↦ by
        have := (Finset.mem_filter.mp ha).2; simp [l3Local, hlt] at this
      have hb' : ¬ b.val < 3 := fun hlt ↦ by
        have := (Finset.mem_filter.mp hb).2; simp [l3Local, hlt] at this
      have hval := congrArg Fin.val h
      dsimp at hval
      exact Fin.ext (by omega)
    · intro r hr
      refine ⟨⟨3 + r.val, by have := r.isLt; omega⟩, ?_, by ext; simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [l3Local, show ¬ (3 + r.val < 3) by omega, ↓reduceDIte]
      have hfin : (⟨3 + r.val - 3, by have := r.isLt; omega⟩ : Fin (4 * k)) = r :=
        Fin.ext (by dsimp; omega)
      rw [hfin]
      exact (Finset.mem_filter.mp hr).2
  rw [Labeling.isOddParityValid_iff, Labeling.onesCount_eq, hu, hv]
  omega

/-- `(m3Local k, l3Local k)` has exactly `3` violating edges (precisely the `3` edges of `H`). -/
theorem violationCount_m3_l3 (k : ℕ) : violationCount (m3Local k) (l3Local k) = 3 := by
  have hfilt : (Finset.univ.filter fun j : Fin (4 * k + 3) ↦
      (l3Local k).violates ((m3Local k).edge j)) =
      Finset.univ.filter fun j : Fin (4 * k + 3) ↦ j.val < 3 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Labeling.violates_iff,
      PerfectMatching.edge_u, PerfectMatching.edge_v, PerfectMatching.edge_c, m3Local, l3Local,
      Function.Involutive.toPerm, Equiv.coe_fn_mk]
    by_cases h : j.val < 3
    · simp [h]
    · simp only [h, ↓reduceDIte, reduceCtorEq, and_false, false_or, and_true]
      have h2 : ¬ (3 + (flipHalf k ⟨j.val - 3, by have := j.isLt; omega⟩).val < 3) := by omega
      simp only [h2, ↓reduceDIte]
      have hfin : (⟨3 + (flipHalf k ⟨j.val - 3, by have := j.isLt; omega⟩).val - 3,
          by have := (flipHalf k ⟨j.val - 3, by have := j.isLt; omega⟩).isLt; omega⟩ :
          Fin (4 * k)) = flipHalf k ⟨j.val - 3, by have := j.isLt; omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin, lbBit_flipHalf]
      simp
  rw [violationCount_eq_card, hfilt, card_filter_lt_three k]

/-- Canonical `(4k + 3)`-violation matching `M_{4k+3}(C)` on `Fin (4 * k + 3)`: all `4k + 3`
self-pairs matched by red edges (`parts/proof.tex:260`). -/
def m4k3Local (k : ℕ) : PerfectMatching (4 * k + 3) where
  perm := Equiv.refl (Fin (4 * k + 3))
  color := fun _ ↦ .red

/-- `m4k3Local k` is odd-red. -/
theorem m4k3Local_isOddRed (k : ℕ) : (m4k3Local k).IsOddRed := by
  rw [PerfectMatching.isOddRed_iff, PerfectMatching.redCount_eq_card]
  simp only [m4k3Local, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  exact ⟨2 * k + 1, by omega⟩

/-- Canonical `(4k + 3)`-violation labeling `L_{4k+3}(C)` on `Fin (4 * k + 3)`: `(1, 0)` on `F`
(`j < 2k + 3`) and `(0, 1)` on `D₂` (`2k + 3 ≤ j`) (`parts/proof.tex:263-267`, Figure 4). -/
def l4k3Local (k : ℕ) : Labeling (4 * k + 3) where
  u j := decide (j.val < 2 * k + 3)
  v j := decide (2 * k + 3 ≤ j.val)

/-- `l4k3Local k` has `4 * k + 3` ones, hence is odd-parity valid. -/
theorem l4k3Local_isOddParityValid (k : ℕ) : (l4k3Local k).IsOddParityValid := by
  have hsum : (l4k3Local k).onesCount = 4 * k + 3 := by
    rw [Labeling.onesCount_eq]
    have hcomp : (Finset.univ.filter fun j : Fin (4 * k + 3) ↦ (l4k3Local k).v j = true) =
        Finset.univ.filter fun j : Fin (4 * k + 3) ↦ ¬ ((l4k3Local k).u j = true) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, l4k3Local, decide_eq_true_eq]
      omega
    rw [hcomp, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  rw [Labeling.isOddParityValid_iff, hsum]

/-- `(m4k3Local k, l4k3Local k)` has exactly `4 * k + 3` violating edges. -/
theorem violationCount_m4k3_l4k3 (k : ℕ) :
    violationCount (m4k3Local k) (l4k3Local k) = 4 * k + 3 := by
  have hfilt : (Finset.univ.filter fun j : Fin (4 * k + 3) ↦
      (l4k3Local k).violates ((m4k3Local k).edge j)) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Labeling.violates_iff,
      PerfectMatching.edge_u, PerfectMatching.edge_v, PerfectMatching.edge_c, m4k3Local, l4k3Local,
      Equiv.refl_apply, reduceCtorEq, and_false, false_or, and_true]
    by_cases h : j.val < 2 * k + 3
    · simp [h, show ¬ (2 * k + 3 ≤ j.val) by omega]
    · simp [h, show 2 * k + 3 ≤ j.val by omega]
  rw [violationCount_eq_card, hfilt, Finset.card_univ, Fintype.card_fin]

/-- Block-diagonal permutation on `SlotSum k m` acting as `flipHalf k` on every `A`-block,
`πB i` on each `B`-block, and `MC.perm` on `C`. -/
def slotPerm {k m : ℕ} (πB : Fin m → Equiv.Perm (Fin (4 * k)))
    (MC : PerfectMatching (4 * k + 3)) : Equiv.Perm (SlotSum k m) :=
  Equiv.sumCongr
    (Equiv.prodCongr (Equiv.refl (Fin m)) (flipHalf k))
    (Equiv.sumCongr
      { toFun := fun p ↦ (p.1, πB p.1 p.2)
        invFun := fun p ↦ (p.1, (πB p.1).symm p.2)
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun ⟨_, _⟩ ↦ by simp }
      MC.perm)

/-- Canonical matching on `Fin (nParam k m)` induced by an ordered partition `τ`, `B`-block
permutations `πB : Fin m → Equiv.Perm (Fin (4 * k))`, and a local matching `MC` on `C`. -/
def buildMatching {k : ℕ} (hk : 0 < k) {m : ℕ} (τ : Equiv.Perm (Fin (nParam k m)))
    (πB : Fin m → Equiv.Perm (Fin (4 * k))) (MC : PerfectMatching (4 * k + 3)) :
    PerfectMatching (nParam k m) where
  perm := τ.symm.trans ((slotEquiv hk m).symm.trans
    ((slotPerm πB MC).trans ((slotEquiv hk m).trans τ)))
  color := fun u ↦
    match (slotEquiv hk m).symm (τ.symm u) with
    | .inl _ => .red
    | .inr (.inl (i, j)) => lbColor k j (πB i j)
    | .inr (.inr j) => MC.color j

/-- Canonical labeling on `Fin (nParam k m)` induced by an ordered partition `τ`, `A`-block
bit assignments `bitsA : Fin m → Fin (4 * k) → Bool`, and a local labeling `LC` on `C`. -/
def buildLabeling {k : ℕ} (hk : 0 < k) {m : ℕ} (τ : Equiv.Perm (Fin (nParam k m)))
    (bitsA : Fin m → Fin (4 * k) → Bool) (LC : Labeling (4 * k + 3)) :
    Labeling (nParam k m) where
  u x :=
    match (slotEquiv hk m).symm (τ.symm x) with
    | .inl (i, j) => bitsA i j
    | .inr (.inl (_, j)) => lbBit k j
    | .inr (.inr j) => LC.u j
  v x :=
    match (slotEquiv hk m).symm (τ.symm x) with
    | .inl (i, j) => bitsA i (flipHalf k j)
    | .inr (.inl (_, j)) => lbBit k j
    | .inr (.inr j) => LC.v j

/-- Action of `buildMatching` on `A`, `B`, and `C` slots. -/
theorem buildMatching_perm_slot {k : ℕ} (hk : 0 < k) {m : ℕ}
    (τ : Equiv.Perm (Fin (nParam k m))) (πB : Fin m → Equiv.Perm (Fin (4 * k)))
    (MC : PerfectMatching (4 * k + 3)) (s : SlotSum k m) :
    (buildMatching hk τ πB MC).perm (τ (slotEquiv hk m s)) =
      τ (slotEquiv hk m (slotPerm πB MC s)) := by
  rcases MC with ⟨_, _⟩
  simp [buildMatching]

/-- Action of `(buildMatching ...).color` on `SlotSum k m`. -/
theorem buildMatching_color_slot {k : ℕ} (hk : 0 < k) {m : ℕ}
    (τ : Equiv.Perm (Fin (nParam k m))) (πB : Fin m → Equiv.Perm (Fin (4 * k)))
    (MC : PerfectMatching (4 * k + 3)) (s : SlotSum k m) :
    (buildMatching hk τ πB MC).color (τ (slotEquiv hk m s)) =
      match s with
      | .inl _ => .red
      | .inr (.inl (i, j)) => lbColor k j (πB i j)
      | .inr (.inr j) => MC.color j := by
  rcases MC with ⟨_, _⟩
  simp only [buildMatching, Equiv.symm_apply_apply]; rfl

/-- Action of `(buildLabeling ...).u` on `SlotSum k m`. -/
theorem buildLabeling_u_slot {k : ℕ} (hk : 0 < k) {m : ℕ}
    (τ : Equiv.Perm (Fin (nParam k m))) (bitsA : Fin m → Fin (4 * k) → Bool)
    (LC : Labeling (4 * k + 3)) (s : SlotSum k m) :
    (buildLabeling hk τ bitsA LC).u (τ (slotEquiv hk m s)) =
      match s with
      | .inl (i, j) => bitsA i j
      | .inr (.inl (_, j)) => lbBit k j
      | .inr (.inr j) => LC.u j := by
  simp only [buildLabeling, Equiv.symm_apply_apply]; rfl

/-- Action of `(buildLabeling ...).v` on `SlotSum k m`. -/
theorem buildLabeling_v_slot {k : ℕ} (hk : 0 < k) {m : ℕ}
    (τ : Equiv.Perm (Fin (nParam k m))) (bitsA : Fin m → Fin (4 * k) → Bool)
    (LC : Labeling (4 * k + 3)) (s : SlotSum k m) :
    (buildLabeling hk τ bitsA LC).v (τ (slotEquiv hk m s)) =
      match s with
      | .inl (i, j) => bitsA i (flipHalf k j)
      | .inr (.inl (_, j)) => lbBit k j
      | .inr (.inr j) => LC.v j := by
  simp only [buildLabeling, Equiv.symm_apply_apply]; rfl

/-- For fixed `τ`, `buildMatching hk τ` is injective in `(πB, MC)`. -/
theorem buildMatching_injective {k : ℕ} (hk : 0 < k) {m : ℕ}
    (τ : Equiv.Perm (Fin (nParam k m))) :
    Function.Injective fun p : (Fin m → Equiv.Perm (Fin (4 * k))) × PerfectMatching (4 * k + 3) ↦
      buildMatching hk τ p.1 p.2 := by
  rintro ⟨πB₁, MC₁⟩ ⟨πB₂, MC₂⟩ h
  have hperm : ∀ s : SlotSum k m, slotPerm πB₁ MC₁ s = slotPerm πB₂ MC₂ s := fun s ↦ by
    have hs := congrFun (congrArg (fun M : PerfectMatching (nParam k m) ↦ (M.perm : _ → _)) h)
      (τ (slotEquiv hk m s))
    rw [buildMatching_perm_slot, buildMatching_perm_slot] at hs
    exact (slotEquiv hk m).injective (τ.injective hs)
  have hcol : ∀ j : Fin (4 * k + 3), MC₁.color j = MC₂.color j := fun j ↦ by
    have hc := congrFun (congrArg PerfectMatching.color h) (τ (slotEquiv hk m (.inr (.inr j))))
    simpa [buildMatching_color_slot] using hc
  refine Prod.ext (funext fun i ↦ Equiv.ext fun j ↦ ?_)
    (PerfectMatching.ext (Equiv.ext fun j ↦ ?_) (funext hcol))
  · have := hperm (.inr (.inl (i, j)))
    simpa [slotPerm] using this
  · have := hperm (.inr (.inr j))
    simpa [slotPerm] using this

/-- For fixed `τ`, `buildLabeling hk τ` is injective in `(bitsA, LC)`. -/
theorem buildLabeling_injective {k : ℕ} (hk : 0 < k) {m : ℕ}
    (τ : Equiv.Perm (Fin (nParam k m))) :
    Function.Injective fun p : (Fin m → Fin (4 * k) → Bool) × Labeling (4 * k + 3) ↦
      buildLabeling hk τ p.1 p.2 := by
  rintro ⟨bits₁, LC₁⟩ ⟨bits₂, LC₂⟩ h
  have hu : ∀ s : SlotSum k m,
      (buildLabeling hk τ bits₁ LC₁).u (τ (slotEquiv hk m s)) =
      (buildLabeling hk τ bits₂ LC₂).u (τ (slotEquiv hk m s)) :=
    fun s ↦ congrFun (congrArg Labeling.u h) (τ (slotEquiv hk m s))
  have hv : ∀ s : SlotSum k m,
      (buildLabeling hk τ bits₁ LC₁).v (τ (slotEquiv hk m s)) =
      (buildLabeling hk τ bits₂ LC₂).v (τ (slotEquiv hk m s)) :=
    fun s ↦ congrFun (congrArg Labeling.v h) (τ (slotEquiv hk m s))
  refine Prod.ext (funext fun i ↦ funext fun j ↦ ?_)
    (Labeling.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_))
  · simpa [buildLabeling_u_slot] using hu (.inl (i, j))
  · simpa [buildLabeling_u_slot] using hu (.inr (.inr j))
  · simpa [buildLabeling_v_slot] using hv (.inr (.inr j))

/-- Every `buildMatching hk τ πB MC` with `MC.IsOddRed` is odd-red (`parts/proof.tex:227`). -/
theorem buildMatching_isOddRed {k : ℕ} (hk : 0 < k) {m : ℕ}
    (τ : Equiv.Perm (Fin (nParam k m))) (πB : Fin m → Equiv.Perm (Fin (4 * k)))
    {MC : PerfectMatching (4 * k + 3)} (hMC : MC.IsOddRed) :
    (buildMatching hk τ πB MC).IsOddRed := by
  let e : SlotSum k m ≃ Fin (nParam k m) := (slotEquiv hk m).trans τ
  have hcount : (buildMatching hk τ πB MC).redCount =
      m * (4 * k) + (∑ i : Fin m, (Finset.univ.filter fun j : Fin (4 * k) ↦
        lbColor k j (πB i j) = .red).card) + MC.redCount := by
    rw [PerfectMatching.redCount_eq_card,
      card_filter_equiv e (fun u ↦ (buildMatching hk τ πB MC).color u = .red),
      Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hA : ∑ i : Fin m, ∑ j : Fin (4 * k),
        (if (buildMatching hk τ πB MC).color (e (.inl (i, j))) = .red then 1 else 0) =
        m * (4 * k) := by
      have : ∀ i j, (buildMatching hk τ πB MC).color (e (.inl (i, j))) = .red := fun i j ↦
        buildMatching_color_slot hk τ πB MC (.inl (i, j))
      simp [this]
    have hB : ∑ i : Fin m, ∑ j : Fin (4 * k),
        (if (buildMatching hk τ πB MC).color (e (.inr (.inl (i, j)))) = .red then 1 else 0) =
        ∑ i : Fin m,
          (Finset.univ.filter fun j : Fin (4 * k) ↦ lbColor k j (πB i j) = .red).card := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have := buildMatching_color_slot hk τ πB MC (.inr (.inl (i, j)))
      simp [e, this]
    have hC : ∑ j : Fin (4 * k + 3),
        (if (buildMatching hk τ πB MC).color (e (.inr (.inr j))) = .red then 1 else 0) =
        MC.redCount := by
      rw [PerfectMatching.redCount_eq_card, Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have := buildMatching_color_slot hk τ πB MC (.inr (.inr j))
      simp [e, this]
    rw [hA, hB, hC, add_assoc]
  rw [PerfectMatching.isOddRed_iff, hcount]
  have hBeven : Even (∑ i : Fin m, (Finset.univ.filter fun j : Fin (4 * k) ↦
      lbColor k j (πB i j) = .red).card) := by
    rw [Nat.even_iff]
    have hsum_mod : (∑ i : Fin m, (Finset.univ.filter fun j : Fin (4 * k) ↦
        lbColor k j (πB i j) = .red).card) % 2 =
        (∑ i : Fin m, ((Finset.univ.filter fun j : Fin (4 * k) ↦
          lbColor k j (πB i j) = .red).card % 2)) % 2 := by
      rw [Finset.sum_nat_mod]
    have hzero : ∀ i : Fin m, (Finset.univ.filter fun j : Fin (4 * k) ↦
        lbColor k j (πB i j) = .red).card % 2 = 0 :=
      fun i ↦ Nat.even_iff.mp (even_red_lbColor k (πB i))
    simp [hsum_mod, hzero]
  have hAeven : Even (m * (4 * k)) := ⟨m * (2 * k), by ring⟩
  exact (hAeven.add hBeven).add_odd (MC.isOddRed_iff.mp hMC)

/-- Every `buildLabeling hk τ bitsA LC` with `LC.IsOddParityValid` is odd-parity valid
(`parts/proof.tex:227`). -/
theorem buildLabeling_isOddParityValid {k : ℕ} (hk : 0 < k) {m : ℕ}
    (τ : Equiv.Perm (Fin (nParam k m))) (bitsA : Fin m → Fin (4 * k) → Bool)
    {LC : Labeling (4 * k + 3)} (hLC : LC.IsOddParityValid) :
    (buildLabeling hk τ bitsA LC).IsOddParityValid := by
  let e : SlotSum k m ≃ Fin (nParam k m) := (slotEquiv hk m).trans τ
  have hu : (Finset.univ.filter fun x : Fin (nParam k m) ↦
      (buildLabeling hk τ bitsA LC).u x = true).card =
      (∑ i : Fin m, (Finset.univ.filter fun j : Fin (4 * k) ↦ bitsA i j = true).card) +
      m * (2 * k) + (Finset.univ.filter fun j : Fin (4 * k + 3) ↦ LC.u j = true).card := by
    rw [card_filter_equiv e (fun x ↦ (buildLabeling hk τ bitsA LC).u x = true),
      Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hA : ∑ i : Fin m, ∑ j : Fin (4 * k),
        (if (buildLabeling hk τ bitsA LC).u (e (.inl (i, j))) = true then 1 else 0) =
        ∑ i : Fin m, (Finset.univ.filter fun j : Fin (4 * k) ↦ bitsA i j = true).card := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have := buildLabeling_u_slot hk τ bitsA LC (.inl (i, j))
      simp [e, this]
    have hB : ∑ i : Fin m, ∑ j : Fin (4 * k),
        (if (buildLabeling hk τ bitsA LC).u (e (.inr (.inl (i, j)))) = true then 1 else 0) =
        m * (2 * k) := by
      have : ∀ i : Fin m, ∑ j : Fin (4 * k),
          (if (buildLabeling hk τ bitsA LC).u (e (.inr (.inl (i, j)))) = true then 1 else 0) =
          2 * k := fun i ↦ by
        rw [← card_lbBit_true k, Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have := buildLabeling_u_slot hk τ bitsA LC (.inr (.inl (i, j)))
        simp [e, this]
      simp [this]
    have hC : ∑ j : Fin (4 * k + 3),
        (if (buildLabeling hk τ bitsA LC).u (e (.inr (.inr j))) = true then 1 else 0) =
        (Finset.univ.filter fun j : Fin (4 * k + 3) ↦ LC.u j = true).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have := buildLabeling_u_slot hk τ bitsA LC (.inr (.inr j))
      simp [e, this]
    rw [hA, hB, hC, add_assoc]
  have hv : (Finset.univ.filter fun x : Fin (nParam k m) ↦
      (buildLabeling hk τ bitsA LC).v x = true).card =
      (∑ i : Fin m, (Finset.univ.filter fun j : Fin (4 * k) ↦ bitsA i j = true).card) +
      m * (2 * k) + (Finset.univ.filter fun j : Fin (4 * k + 3) ↦ LC.v j = true).card := by
    rw [card_filter_equiv e (fun x ↦ (buildLabeling hk τ bitsA LC).v x = true),
      Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hA : ∑ i : Fin m, ∑ j : Fin (4 * k),
        (if (buildLabeling hk τ bitsA LC).v (e (.inl (i, j))) = true then 1 else 0) =
        ∑ i : Fin m, (Finset.univ.filter fun j : Fin (4 * k) ↦ bitsA i j = true).card := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_filter]
      have hcomp := Equiv.sum_comp (flipHalf k)
        (fun j : Fin (4 * k) ↦ if bitsA i j = true then 1 else 0)
      rw [← hcomp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have := buildLabeling_v_slot hk τ bitsA LC (.inl (i, j))
      simp [e, this]
    have hB : ∑ i : Fin m, ∑ j : Fin (4 * k),
        (if (buildLabeling hk τ bitsA LC).v (e (.inr (.inl (i, j)))) = true then 1 else 0) =
        m * (2 * k) := by
      have : ∀ i : Fin m, ∑ j : Fin (4 * k),
          (if (buildLabeling hk τ bitsA LC).v (e (.inr (.inl (i, j)))) = true then 1 else 0) =
          2 * k := fun i ↦ by
        rw [← card_lbBit_true k, Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have := buildLabeling_v_slot hk τ bitsA LC (.inr (.inl (i, j)))
        simp [e, this]
      simp [this]
    have hC : ∑ j : Fin (4 * k + 3),
        (if (buildLabeling hk τ bitsA LC).v (e (.inr (.inr j))) = true then 1 else 0) =
        (Finset.univ.filter fun j : Fin (4 * k + 3) ↦ LC.v j = true).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have := buildLabeling_v_slot hk τ bitsA LC (.inr (.inr j))
      simp [e, this]
    rw [hA, hB, hC, add_assoc]
  rw [Labeling.isOddParityValid_iff, Labeling.onesCount_eq, hu, hv]
  have hLC' : LC.onesCount % 2 = (4 * k + 3) % 2 := LC.isOddParityValid_iff.mp hLC
  rw [Labeling.onesCount_eq] at hLC'
  simp only [nParam]
  have h8km : 8 * k * m = 2 * (4 * k * m) := by ring
  rw [h8km]
  omega

/-- Violations of `(buildMatching hk τ πB MC, buildLabeling hk τ bitsA LC)` occur exclusively on `C`
and equal `violationCount MC LC` (`parts/proof.tex:228`). -/
theorem violationCount_build {k : ℕ} (hk : 0 < k) {m : ℕ}
    (τ : Equiv.Perm (Fin (nParam k m)))
    (πB : Fin m → Equiv.Perm (Fin (4 * k))) (MC : PerfectMatching (4 * k + 3))
    (bitsA : Fin m → Fin (4 * k) → Bool) (LC : Labeling (4 * k + 3)) :
    violationCount (buildMatching hk τ πB MC) (buildLabeling hk τ bitsA LC) =
      violationCount MC LC := by
  let M := buildMatching hk τ πB MC
  let L := buildLabeling hk τ bitsA LC
  let e : SlotSum k m ≃ Fin (nParam k m) := (slotEquiv hk m).trans τ
  rw [violationCount_eq_card, card_filter_equiv e (fun x ↦ L.violates (M.edge x))]
  simp_rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hA : ∀ i j, ¬ L.violates (M.edge (e (.inl (i, j)))) := fun i j ↦ by
    simp only [Labeling.violates_iff, PerfectMatching.edge_u, PerfectMatching.edge_v,
      PerfectMatching.edge_c, e, Equiv.trans_apply, M, L,
      buildMatching_perm_slot, buildMatching_color_slot, buildLabeling_u_slot, slotPerm,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
    rw [buildLabeling_v_slot]
    dsimp only
    rw [flipHalf_involutive]
    simp
  have hB : ∀ i j, ¬ L.violates (M.edge (e (.inr (.inl (i, j))))) := fun i j ↦ by
    simp only [Labeling.violates_iff, PerfectMatching.edge_u, PerfectMatching.edge_v,
      PerfectMatching.edge_c, e, Equiv.trans_apply, M, L,
      buildMatching_perm_slot, buildMatching_color_slot, buildLabeling_u_slot, slotPerm,
      Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, Equiv.coe_fn_mk]
    rw [buildLabeling_v_slot]
    simp only [lbColor]
    by_cases h : lbBit k j = lbBit k (πB i j) <;> simp [h]
  have hC : ∀ j : Fin (4 * k + 3),
      L.violates (M.edge (e (.inr (.inr j)))) ↔ LC.violates (MC.edge j) := fun j ↦ by
    simp only [Labeling.violates_iff, PerfectMatching.edge_u, PerfectMatching.edge_v,
      PerfectMatching.edge_c, e, Equiv.trans_apply, M, L,
      buildMatching_perm_slot, buildMatching_color_slot, buildLabeling_u_slot, slotPerm,
      Equiv.sumCongr_apply, Sum.map_inr]
    rw [buildLabeling_v_slot]
  have hsumA : ∑ i : Fin m, ∑ j : Fin (4 * k),
      (if L.violates (M.edge (e (.inl (i, j)))) then 1 else 0) = 0 := by
    simp [hA]
  have hsumB : ∑ i : Fin m, ∑ j : Fin (4 * k),
      (if L.violates (M.edge (e (.inr (.inl (i, j))))) then 1 else 0) = 0 := by
    simp [hB]
  rw [hsumA, hsumB, zero_add, zero_add, violationCount_eq_card, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [hC j]

/-- Conditional matching probability `p_{M, T}(MC)` (`parts/proof.tex:235`): fraction of `B`-block
completions `πB` for which `buildMatching hk τ πB MC` belongs to `uM`. -/
noncomputable def pM {k : ℕ} (hk : 0 < k) {m : ℕ}
    (uM : OddRedMatching (nParam k m) → Bool)
    (τ : Equiv.Perm (Fin (nParam k m)))
    (MC : PerfectMatching (4 * k + 3)) (hMC : MC.IsOddRed) : ℝ :=
  ((Finset.univ.filter fun πB : Fin m → Equiv.Perm (Fin (4 * k)) ↦
      uM ⟨buildMatching hk τ πB MC, buildMatching_isOddRed hk τ πB hMC⟩ = true).card : ℝ) /
    (((Nat.factorial (4 * k)) ^ m : ℕ) : ℝ)

/-- Conditional labeling probability `p_{L, T}(LC)` (`parts/proof.tex:240`): fraction of `A`-block
completions `bitsA` for which `buildLabeling hk τ bitsA LC` belongs to `vL`. -/
noncomputable def pL {k : ℕ} (hk : 0 < k) {m : ℕ}
    (vL : ValidLabeling (nParam k m) → Bool)
    (τ : Equiv.Perm (Fin (nParam k m)))
    (LC : Labeling (4 * k + 3)) (hLC : LC.IsOddParityValid) : ℝ :=
  ((Finset.univ.filter fun bitsA : Fin m → Fin (4 * k) → Bool ↦
      vL ⟨buildLabeling hk τ bitsA LC,
        buildLabeling_isOddParityValid hk τ bitsA hLC⟩ = true).card : ℝ) /
    (((2 ^ (4 * k)) ^ m : ℕ) : ℝ)

/-- `0 ≤ pM` and `pM ≤ 1`. -/
theorem pM_bounds {k : ℕ} (hk : 0 < k) {m : ℕ}
    (uM : OddRedMatching (nParam k m) → Bool)
    (τ : Equiv.Perm (Fin (nParam k m)))
    (MC : PerfectMatching (4 * k + 3)) (hMC : MC.IsOddRed) :
    0 ≤ pM hk uM τ MC hMC ∧ pM hk uM τ MC hMC ≤ 1 := by
  have hden : (0 : ℝ) < (((Nat.factorial (4 * k)) ^ m : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (Nat.factorial_pos (4 * k)) m
  refine ⟨div_nonneg (Nat.cast_nonneg _) hden.le, (div_le_one hden).mpr ?_⟩
  have hcard : Fintype.card (Fin m → Equiv.Perm (Fin (4 * k))) = (Nat.factorial (4 * k)) ^ m := by
    simp [Fintype.card_perm]
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, hcard])

/-- `0 ≤ pL` and `pL ≤ 1`. -/
theorem pL_bounds {k : ℕ} (hk : 0 < k) {m : ℕ}
    (vL : ValidLabeling (nParam k m) → Bool)
    (τ : Equiv.Perm (Fin (nParam k m)))
    (LC : Labeling (4 * k + 3)) (hLC : LC.IsOddParityValid) :
    0 ≤ pL hk vL τ LC hLC ∧ pL hk vL τ LC hLC ≤ 1 := by
  have hden : (0 : ℝ) < (((2 ^ (4 * k)) ^ m : ℕ) : ℝ) := by positivity
  refine ⟨div_nonneg (Nat.cast_nonneg _) hden.le, (div_le_one hden).mpr ?_⟩
  have hcard : Fintype.card (Fin m → Fin (4 * k) → Bool) = (2 ^ (4 * k)) ^ m := by
    simp
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, hcard])

/-- Total cardinality of the sampling space `(τ, πB, bitsA)` generating `μ₃` and `μ_{4k+3}`. -/
def sampleSpaceCard (k m : ℕ) : ℕ :=
  (Nat.factorial (nParam k m)) * ((Nat.factorial (4 * k)) ^ m) * ((2 ^ (4 * k)) ^ m)

/-- `sampleSpaceCard k m` is strictly positive. -/
theorem sampleSpaceCard_pos (k m : ℕ) : 0 < sampleSpaceCard k m := by
  unfold sampleSpaceCard
  exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.factorial_pos _) m))
    (pow_pos (by positivity) m)

/-- Distribution `μ₃` on `OddRedMatching (nParam k m) × ValidLabeling (nParam k m)`
(`parts/proof.tex:244-254`). -/
noncomputable def mu3 {k : ℕ} (hk : 0 < k) (m : ℕ) :
    Matrix (OddRedMatching (nParam k m)) (ValidLabeling (nParam k m)) ℝ :=
  Matrix.of fun M L ↦
    ((Finset.univ.filter fun p : Equiv.Perm (Fin (nParam k m)) ×
        (Fin m → Equiv.Perm (Fin (4 * k))) × (Fin m → Fin (4 * k) → Bool) ↦
        buildMatching hk p.1 p.2.1 (m3Local k) = M.1 ∧
        buildLabeling hk p.1 p.2.2 (l3Local k) = L.1).card : ℝ) /
      (sampleSpaceCard k m : ℝ)

/-- Distribution `μ_{4k+3}` on `OddRedMatching (nParam k m) × ValidLabeling (nParam k m)`
(`parts/proof.tex:256-363`). -/
noncomputable def mu4k3 {k : ℕ} (hk : 0 < k) (m : ℕ) :
    Matrix (OddRedMatching (nParam k m)) (ValidLabeling (nParam k m)) ℝ :=
  Matrix.of fun M L ↦
    ((Finset.univ.filter fun p : Equiv.Perm (Fin (nParam k m)) ×
        (Fin m → Equiv.Perm (Fin (4 * k))) × (Fin m → Fin (4 * k) → Bool) ↦
        buildMatching hk p.1 p.2.1 (m4k3Local k) = M.1 ∧
        buildLabeling hk p.1 p.2.2 (l4k3Local k) = L.1).card : ℝ) /
      (sampleSpaceCard k m : ℝ)

/-- Measure of a rectangle `(uM, vL)` under a matrix `μ`. -/
def rectProb {l r : Type*} [Fintype l] [Fintype r]
    (μ : Matrix l r ℝ) (uM : l → Bool) (vL : r → Bool) : ℝ :=
  ∑ M : l, ∑ L : r, if uM M = true ∧ vL L = true then μ M L else 0

/-- Generic pushforward probability normalization and rectangle-expectation identity for
`(MC, LC)`. -/
private theorem genDist_properties {k : ℕ} (hk : 0 < k) (m : ℕ)
    (MC : PerfectMatching (4 * k + 3)) (hMC : MC.IsOddRed)
    (LC : Labeling (4 * k + 3)) (hLC : LC.IsOddParityValid) :
    let μ : Matrix (OddRedMatching (nParam k m)) (ValidLabeling (nParam k m)) ℝ :=
      Matrix.of fun M L ↦
        ((Finset.univ.filter fun p : Equiv.Perm (Fin (nParam k m)) ×
            (Fin m → Equiv.Perm (Fin (4 * k))) × (Fin m → Fin (4 * k) → Bool) ↦
            buildMatching hk p.1 p.2.1 MC = M.1 ∧
            buildLabeling hk p.1 p.2.2 LC = L.1).card : ℝ) / (sampleSpaceCard k m : ℝ)
    (∀ M L, 0 ≤ μ M L) ∧
    (∀ M L, μ M L ≠ 0 → violationCount M.1 L.1 = violationCount MC LC) ∧
    (∑ M, ∑ L, μ M L = 1) ∧
    (∀ uM vL, rectProb μ uM vL =
      (∑ τ : Equiv.Perm (Fin (nParam k m)),
        pM hk uM τ MC hMC * pL hk vL τ LC hLC) / (Nat.factorial (nParam k m) : ℝ)) := by
  intro μ
  have hden_pos : (0 : ℝ) < (sampleSpaceCard k m : ℝ) := by
    exact_mod_cast sampleSpaceCard_pos k m
  have hcard_Ω : Fintype.card (Equiv.Perm (Fin (nParam k m)) ×
      (Fin m → Equiv.Perm (Fin (4 * k))) × (Fin m → Fin (4 * k) → Bool)) =
      sampleSpaceCard k m := by
    simp [sampleSpaceCard, Fintype.card_perm, mul_assoc]
  refine ⟨fun M L ↦ div_nonneg (Nat.cast_nonneg _) hden_pos.le,
    fun M L hne ↦ ?_, ?_, fun uM vL ↦ ?_⟩
  · have hpos : 0 < (Finset.univ.filter fun p : Equiv.Perm (Fin (nParam k m)) ×
        (Fin m → Equiv.Perm (Fin (4 * k))) × (Fin m → Fin (4 * k) → Bool) ↦
        buildMatching hk p.1 p.2.1 MC = M.1 ∧ buildLabeling hk p.1 p.2.2 LC = L.1).card := by
      by_contra h0
      have h0' : (Finset.univ.filter fun p : Equiv.Perm (Fin (nParam k m)) ×
          (Fin m → Equiv.Perm (Fin (4 * k))) × (Fin m → Fin (4 * k) → Bool) ↦
          buildMatching hk p.1 p.2.1 MC = M.1 ∧ buildLabeling hk p.1 p.2.2 LC = L.1).card = 0 := by
        omega
      apply hne
      simp [μ, h0']
    rcases Finset.card_pos.mp hpos with ⟨p, hp⟩
    rcases (Finset.mem_filter.mp hp).2 with ⟨hM, hL⟩
    rw [← hM, ← hL]
    exact violationCount_build hk p.1 p.2.1 MC p.2.2 LC
  · simp only [μ, Matrix.of_apply, ← Finset.sum_div]
    rw [div_eq_one_iff_eq hden_pos.ne']
    norm_cast
    let f : (Equiv.Perm (Fin (nParam k m)) × (Fin m → Equiv.Perm (Fin (4 * k))) ×
        (Fin m → Fin (4 * k) → Bool)) →
        OddRedMatching (nParam k m) × ValidLabeling (nParam k m) :=
      fun p ↦ (⟨buildMatching hk p.1 p.2.1 MC, buildMatching_isOddRed hk p.1 p.2.1 hMC⟩,
        ⟨buildLabeling hk p.1 p.2.2 LC, buildLabeling_isOddParityValid hk p.1 p.2.2 hLC⟩)
    have hfib := Finset.card_eq_sum_card_fiberwise (f := f)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ, hcard_Ω, Fintype.sum_prod_type] at hfib
    rw [hfib]
    refine Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr rfl fun L _ ↦ ?_
    congr 1
    ext p
    simp [f, Prod.ext_iff, Subtype.ext_iff]
  · simp only [rectProb, μ, Matrix.of_apply]
    have hite : ∀ M L, (if uM M = true ∧ vL L = true then
        ((Finset.univ.filter fun p : Equiv.Perm (Fin (nParam k m)) ×
          (Fin m → Equiv.Perm (Fin (4 * k))) × (Fin m → Fin (4 * k) → Bool) ↦
          buildMatching hk p.1 p.2.1 MC = M.1 ∧ buildLabeling hk p.1 p.2.2 LC = L.1).card : ℝ) /
          (sampleSpaceCard k m : ℝ) else 0) =
        ((if uM M = true ∧ vL L = true then
          (Finset.univ.filter fun p : Equiv.Perm (Fin (nParam k m)) ×
            (Fin m → Equiv.Perm (Fin (4 * k))) × (Fin m → Fin (4 * k) → Bool) ↦
            buildMatching hk p.1 p.2.1 MC = M.1 ∧ buildLabeling hk p.1 p.2.2 LC = L.1).card
          else 0 : ℕ) : ℝ) / (sampleSpaceCard k m : ℝ) := by
      intro M L
      split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_div]
    have hnum_nat : ∑ M : OddRedMatching (nParam k m), ∑ L : ValidLabeling (nParam k m),
        (if uM M = true ∧ vL L = true then
          (Finset.univ.filter fun p : Equiv.Perm (Fin (nParam k m)) ×
            (Fin m → Equiv.Perm (Fin (4 * k))) × (Fin m → Fin (4 * k) → Bool) ↦
            buildMatching hk p.1 p.2.1 MC = M.1 ∧ buildLabeling hk p.1 p.2.2 LC = L.1).card
          else 0) =
        ∑ τ : Equiv.Perm (Fin (nParam k m)),
          (Finset.univ.filter fun πB : Fin m → Equiv.Perm (Fin (4 * k)) ↦
            uM ⟨buildMatching hk τ πB MC, buildMatching_isOddRed hk τ πB hMC⟩ = true).card *
          (Finset.univ.filter fun bitsA : Fin m → Fin (4 * k) → Bool ↦
            vL ⟨buildLabeling hk τ bitsA LC,
              buildLabeling_isOddParityValid hk τ bitsA hLC⟩ = true).card := by
      let f : (Equiv.Perm (Fin (nParam k m)) × (Fin m → Equiv.Perm (Fin (4 * k))) ×
          (Fin m → Fin (4 * k) → Bool)) →
          OddRedMatching (nParam k m) × ValidLabeling (nParam k m) :=
        fun p ↦ (⟨buildMatching hk p.1 p.2.1 MC, buildMatching_isOddRed hk p.1 p.2.1 hMC⟩,
          ⟨buildLabeling hk p.1 p.2.2 LC, buildLabeling_isOddParityValid hk p.1 p.2.2 hLC⟩)
      let goodΩ := Finset.univ.filter fun p : Equiv.Perm (Fin (nParam k m)) ×
          (Fin m → Equiv.Perm (Fin (4 * k))) × (Fin m → Fin (4 * k) → Bool) ↦
          uM (f p).1 = true ∧ vL (f p).2 = true
      have hLHS : goodΩ.card = ∑ M : OddRedMatching (nParam k m), ∑ L : ValidLabeling (nParam k m),
          (if uM M = true ∧ vL L = true then
            (Finset.univ.filter fun p : Equiv.Perm (Fin (nParam k m)) ×
              (Fin m → Equiv.Perm (Fin (4 * k))) × (Fin m → Fin (4 * k) → Bool) ↦
              buildMatching hk p.1 p.2.1 MC = M.1 ∧ buildLabeling hk p.1 p.2.2 LC = L.1).card
            else 0) := by
        have hfib := Finset.card_eq_sum_card_fiberwise (f := f)
          (s := goodΩ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
        rw [hfib, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr rfl fun L _ ↦ ?_
        by_cases hML : uM M = true ∧ vL L = true
        · simp only [hML]
          congr 1
          ext p
          simp only [goodΩ, Finset.mem_filter, Finset.mem_univ, true_and, f, Prod.ext_iff,
            Subtype.ext_iff]
          constructor
          · exact fun h ↦ h.2
          · rintro ⟨h1, h2⟩
            refine ⟨?_, h1, h2⟩
            have hM' : (⟨buildMatching hk p.1 p.2.1 MC,
                buildMatching_isOddRed hk p.1 p.2.1 hMC⟩ : OddRedMatching (nParam k m)) = M :=
              Subtype.ext h1
            have hL' : (⟨buildLabeling hk p.1 p.2.2 LC,
                buildLabeling_isOddParityValid hk p.1 p.2.2 hLC⟩ :
                ValidLabeling (nParam k m)) = L :=
              Subtype.ext h2
            rw [hM', hL']
            exact hML
        · simp only [hML, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp hfp
          have h1 := (Finset.mem_filter.mp hp).2
          rw [hfp] at h1
          exact hML h1
      have hRHS : goodΩ.card = ∑ τ : Equiv.Perm (Fin (nParam k m)),
          (Finset.univ.filter fun πB : Fin m → Equiv.Perm (Fin (4 * k)) ↦
            uM ⟨buildMatching hk τ πB MC, buildMatching_isOddRed hk τ πB hMC⟩ = true).card *
          (Finset.univ.filter fun bitsA : Fin m → Fin (4 * k) → Bool ↦
            vL ⟨buildLabeling hk τ bitsA LC,
              buildLabeling_isOddParityValid hk τ bitsA hLC⟩ = true).card := by
        have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
          (s := goodΩ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
        rw [hfib]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [← Finset.card_product]
        refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp1, rfl⟩
          rcases (Finset.mem_filter.mp hp1).2 with ⟨hu, hv⟩
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
        · intro a ha b hb heq
          have ha' : a.1 = τ := (Finset.mem_filter.mp ha).2
          have hb' : b.1 = τ := (Finset.mem_filter.mp hb).2
          exact Prod.ext (ha'.trans hb'.symm) heq
        · rintro ⟨πB, bitsA⟩ hmem
          rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
          refine ⟨(τ, πB, bitsA), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩, rfl⟩, rfl⟩
      rw [← hLHS, hRHS]
    have hnum_real : (∑ M : OddRedMatching (nParam k m), ∑ L : ValidLabeling (nParam k m),
        ((if uM M = true ∧ vL L = true then
          (Finset.univ.filter fun p : Equiv.Perm (Fin (nParam k m)) ×
            (Fin m → Equiv.Perm (Fin (4 * k))) × (Fin m → Fin (4 * k) → Bool) ↦
            buildMatching hk p.1 p.2.1 MC = M.1 ∧ buildLabeling hk p.1 p.2.2 LC = L.1).card
          else 0 : ℕ) : ℝ)) =
        ∑ τ : Equiv.Perm (Fin (nParam k m)),
          ((Finset.univ.filter fun πB : Fin m → Equiv.Perm (Fin (4 * k)) ↦
            uM ⟨buildMatching hk τ πB MC, buildMatching_isOddRed hk τ πB hMC⟩ = true).card : ℝ) *
          ((Finset.univ.filter fun bitsA : Fin m → Fin (4 * k) → Bool ↦
            vL ⟨buildLabeling hk τ bitsA LC,
              buildLabeling_isOddParityValid hk τ bitsA hLC⟩ = true).card : ℝ) := by
      exact_mod_cast hnum_nat
    rw [hnum_real]
    simp only [pM, pL, div_mul_div_comm, ← Finset.sum_div, div_div, sampleSpaceCard, Nat.cast_mul]
    ring

/-- `mu3` is entrywise nonnegative. -/
theorem mu3_nonneg {k : ℕ} (hk : 0 < k) (m : ℕ) (M : OddRedMatching (nParam k m))
    (L : ValidLabeling (nParam k m)) : 0 ≤ mu3 hk m M L :=
  (genDist_properties hk m (m3Local k) (m3Local_isOddRed k) (l3Local k)
    (l3Local_isOddParityValid k)).1 M L

/-- `mu3` is supported strictly on `3`-violation pairs (`parts/proof.tex:249`). -/
theorem mu3_support {k : ℕ} (hk : 0 < k) (m : ℕ) {M : OddRedMatching (nParam k m)}
    {L : ValidLabeling (nParam k m)} (hne : mu3 hk m M L ≠ 0) :
    violationCount M.1 L.1 = 3 := by
  have h := (genDist_properties hk m (m3Local k) (m3Local_isOddRed k) (l3Local k)
    (l3Local_isOddParityValid k)).2.1 M L hne
  rwa [violationCount_m3_l3] at h

/-- `mu3` sums to `1`. -/
theorem mu3_sum_eq_one {k : ℕ} (hk : 0 < k) (m : ℕ) :
    ∑ M : OddRedMatching (nParam k m), ∑ L : ValidLabeling (nParam k m), mu3 hk m M L = 1 :=
  (genDist_properties hk m (m3Local k) (m3Local_isOddRed k) (l3Local k)
    (l3Local_isOddParityValid k)).2.2.1

/-- Product-expectation formula `eqn:mu3` (`parts/proof.tex:253`). -/
theorem rectProb_mu3_eq {k : ℕ} (hk : 0 < k) (m : ℕ)
    (uM : OddRedMatching (nParam k m) → Bool) (vL : ValidLabeling (nParam k m) → Bool) :
    rectProb (mu3 hk m) uM vL =
      (∑ τ : Equiv.Perm (Fin (nParam k m)),
        pM hk uM τ (m3Local k) (m3Local_isOddRed k) *
        pL hk vL τ (l3Local k) (l3Local_isOddParityValid k)) /
        (Nat.factorial (nParam k m) : ℝ) :=
  (genDist_properties hk m (m3Local k) (m3Local_isOddRed k) (l3Local k)
    (l3Local_isOddParityValid k)).2.2.2 uM vL

/-- `mu4k3` is entrywise nonnegative. -/
theorem mu4k3_nonneg {k : ℕ} (hk : 0 < k) (m : ℕ) (M : OddRedMatching (nParam k m))
    (L : ValidLabeling (nParam k m)) : 0 ≤ mu4k3 hk m M L :=
  (genDist_properties hk m (m4k3Local k) (m4k3Local_isOddRed k) (l4k3Local k)
    (l4k3Local_isOddParityValid k)).1 M L

/-- `mu4k3` is supported strictly on `(4k + 3)`-violation pairs (`parts/proof.tex:358`). -/
theorem mu4k3_support {k : ℕ} (hk : 0 < k) (m : ℕ) {M : OddRedMatching (nParam k m)}
    {L : ValidLabeling (nParam k m)} (hne : mu4k3 hk m M L ≠ 0) :
    violationCount M.1 L.1 = 4 * k + 3 := by
  have h := (genDist_properties hk m (m4k3Local k) (m4k3Local_isOddRed k) (l4k3Local k)
    (l4k3Local_isOddParityValid k)).2.1 M L hne
  rwa [violationCount_m4k3_l4k3] at h

/-- `mu4k3` sums to `1`. -/
theorem mu4k3_sum_eq_one {k : ℕ} (hk : 0 < k) (m : ℕ) :
    ∑ M : OddRedMatching (nParam k m), ∑ L : ValidLabeling (nParam k m), mu4k3 hk m M L = 1 :=
  (genDist_properties hk m (m4k3Local k) (m4k3Local_isOddRed k) (l4k3Local k)
    (l4k3Local_isOddParityValid k)).2.2.1

/-- Product-expectation formula for `μ_{4k+3}` (`parts/proof.tex:362`). -/
theorem rectProb_mu4k3_eq {k : ℕ} (hk : 0 < k) (m : ℕ)
    (uM : OddRedMatching (nParam k m) → Bool) (vL : ValidLabeling (nParam k m) → Bool) :
    rectProb (mu4k3 hk m) uM vL =
      (∑ τ : Equiv.Perm (Fin (nParam k m)),
        pM hk uM τ (m4k3Local k) (m4k3Local_isOddRed k) *
        pL hk vL τ (l4k3Local k) (l4k3Local_isOddParityValid k)) /
        (Nat.factorial (nParam k m) : ℝ) :=
  (genDist_properties hk m (m4k3Local k) (m4k3Local_isOddRed k) (l4k3Local k)
    (l4k3Local_isOddParityValid k)).2.2.2 uM vL

/-! ### Local consistency on `C` and Classification of Triples (`subsec:classes`) -/

/-- A local labeling `LC` on `C` (`Fin (4 * k + 3)`) agrees with `L_3(H)` on `H` and is consistent
with `M_A(D)` on `D` (`parts/proof.tex:370`). -/
def IsConsistentLocalL (k : ℕ) (LC : Labeling (4 * k + 3)) : Prop :=
  (∀ j : Fin 3, LC.u ⟨j.val, by omega⟩ = true ∧ LC.v ⟨j.val, by omega⟩ = false) ∧
  (∀ r : Fin (4 * k), LC.u ⟨3 + r.val, by omega⟩ = LC.v ⟨3 + (flipHalf k r).val, by omega⟩)

/-- Every `IsConsistentLocalL k LC` has odd `onesCount`, hence is odd-parity valid. -/
theorem isOddParityValid_of_consistentLocalL {k : ℕ} {LC : Labeling (4 * k + 3)}
    (hLC : IsConsistentLocalL k LC) : LC.IsOddParityValid := by
  have hviol : violationCount (m3Local k) LC = 3 := by
    have hfilt : (Finset.univ.filter fun j : Fin (4 * k + 3) ↦
        LC.violates ((m3Local k).edge j)) =
        Finset.univ.filter fun j : Fin (4 * k + 3) ↦ j.val < 3 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Labeling.violates_iff,
        PerfectMatching.edge_u, PerfectMatching.edge_v, PerfectMatching.edge_c, m3Local,
        Function.Involutive.toPerm, Equiv.coe_fn_mk]
      by_cases h : j.val < 3
      · have hH := hLC.1 ⟨j.val, h⟩
        simp [h, hH.1, hH.2]
      · simp only [h, ↓reduceDIte, reduceCtorEq, and_false, false_or, and_true]
        have hD := hLC.2 ⟨j.val - 3, by have := j.isLt; omega⟩
        have hj : (⟨3 + (j.val - 3), by have := j.isLt; omega⟩ : Fin (4 * k + 3)) = j :=
          Fin.ext (by dsimp; omega)
        rw [hj] at hD
        simp [hD]
    rw [violationCount_eq_card, hfilt, card_filter_lt_three k]
  have hmod := violationCount_mod_two (m3Local k) LC
  rw [hviol] at hmod
  have hm3 : (m3Local k).redCount % 2 = 1 :=
    Nat.odd_iff.mp ((m3Local k).isOddRed_iff.mp (m3Local_isOddRed k))
  rw [Labeling.isOddParityValid_iff]
  omega

/-- A local perfect matching `MC` on `C` (`Fin (4 * k + 3)`) agrees with `M_3(H)` on `H` and is
consistent with `L_B(D)` on `D` (`parts/proof.tex:377`). -/
def IsConsistentLocalM (k : ℕ) (MC : PerfectMatching (4 * k + 3)) : Prop :=
  (∀ j : Fin 3, MC.perm ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ ∧
    MC.color ⟨j.val, by omega⟩ = .red) ∧
  (∀ r : Fin (4 * k), ∃ r' : Fin (4 * k),
    MC.perm ⟨3 + r.val, by omega⟩ = ⟨3 + r'.val, by omega⟩ ∧
    MC.color ⟨3 + r.val, by omega⟩ = lbColor k r r')

/-- Every `IsConsistentLocalM k MC` has an odd number of red edges. -/
theorem isOddRed_of_consistentLocalM {k : ℕ} {MC : PerfectMatching (4 * k + 3)}
    (hMC : IsConsistentLocalM k MC) : MC.IsOddRed := by
  have hviol : violationCount MC (l3Local k) = 3 := by
    have hfilt : (Finset.univ.filter fun j : Fin (4 * k + 3) ↦
        (l3Local k).violates (MC.edge j)) =
        Finset.univ.filter fun j : Fin (4 * k + 3) ↦ j.val < 3 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Labeling.violates_iff,
        PerfectMatching.edge_u, PerfectMatching.edge_v, PerfectMatching.edge_c]
      by_cases h : j.val < 3
      · have hH := hMC.1 ⟨j.val, h⟩
        have hj : (⟨j.val, by omega⟩ : Fin (4 * k + 3)) = j := Fin.ext rfl
        rw [hj] at hH
        simp [hH.1, hH.2, l3Local, h]
      · rcases hMC.2 ⟨j.val - 3, by have := j.isLt; omega⟩ with ⟨r', hperm, hcol⟩
        have hj : (⟨3 + (j.val - 3), by have := j.isLt; omega⟩ : Fin (4 * k + 3)) = j :=
          Fin.ext (by dsimp; omega)
        rw [hj] at hperm hcol
        rw [hperm, hcol]
        simp only [l3Local, h, show ¬ (3 + r'.val < 3) by omega, ↓reduceDIte]
        have hr' : (⟨3 + r'.val - 3, by have := r'.isLt; omega⟩ : Fin (4 * k)) = r' :=
          Fin.ext (by dsimp; omega)
        rw [hr', lbColor]
        by_cases hbit : lbBit k ⟨j.val - 3, by have := j.isLt; omega⟩ = lbBit k r' <;>
          simp [hbit]
    rw [violationCount_eq_card, hfilt, card_filter_lt_three k]
  have hmod := violationCount_mod_two MC (l3Local k)
  rw [hviol] at hmod
  have hl3 : (l3Local k).onesCount % 2 = (4 * k + 3) % 2 :=
    (l3Local k).isOddParityValid_iff.mp (l3Local_isOddParityValid k)
  rw [PerfectMatching.isOddRed_iff, Nat.odd_iff]
  omega

/-- `l4k3Local k` satisfies `IsConsistentLocalL k` (`parts/proof.tex:441`). -/
theorem isConsistentLocalL_l4k3 (k : ℕ) : IsConsistentLocalL k (l4k3Local k) := by
  refine ⟨fun j ↦ ?_, fun r ↦ ?_⟩
  · simp [l4k3Local]; omega
  · simp only [l4k3Local, flipHalf, Equiv.coe_fn_mk]
    by_cases hr : r.val < 2 * k
    · simp only [hr, ↓reduceDIte]
      have h1 : 3 + r.val < 2 * k + 3 := by omega
      have h2 : 2 * k + 3 ≤ 3 + (r.val + 2 * k) := by omega
      simp [h1, h2]
    · simp only [hr, ↓reduceDIte]
      have h1 : ¬ (3 + r.val < 2 * k + 3) := by omega
      have h2 : ¬ (2 * k + 3 ≤ 3 + (r.val - 2 * k)) := by omega
      simp [h1, h2]

/-- `m4k3Local k` satisfies `IsConsistentLocalM k` (`parts/proof.tex:441`). -/
theorem isConsistentLocalM_m4k3 (k : ℕ) : IsConsistentLocalM k (m4k3Local k) := by
  refine ⟨fun j ↦ ⟨rfl, rfl⟩, fun r ↦ ⟨r, rfl, ?_⟩⟩
  simp [m4k3Local, lbColor]

/-- **Definition (`L`-good, `parts/proof.tex:369-374`)**:
triple `τ` is `L`-good if for every `LC` consistent with `M_A(D)` extending `L_3(H)`,
`0 < (1 / (1 + ε)) * p_L(LC) ≤ p_L(L_3) ≤ (1 + ε) * p_L(LC)`. -/
def IsLGood {k : ℕ} (hk : 0 < k) {m : ℕ}
    (vL : ValidLabeling (nParam k m) → Bool) (ε : ℝ)
    (τ : Equiv.Perm (Fin (nParam k m))) : Prop :=
  ∀ (LC : Labeling (4 * k + 3)) (hLC : IsConsistentLocalL k LC),
    0 < (1 / (1 + ε)) * pL hk vL τ LC (isOddParityValid_of_consistentLocalL hLC) ∧
    (1 / (1 + ε)) * pL hk vL τ LC (isOddParityValid_of_consistentLocalL hLC) ≤
      pL hk vL τ (l3Local k) (l3Local_isOddParityValid k) ∧
    pL hk vL τ (l3Local k) (l3Local_isOddParityValid k) ≤
      (1 + ε) * pL hk vL τ LC (isOddParityValid_of_consistentLocalL hLC)

/-- **Definition (`M`-good, `parts/proof.tex:376-381`)**:
triple `τ` is `M`-good if for every `MC` consistent with `L_B(D)` extending `M_3(H)`,
`0 < (1 / (1 + ε)) * p_M(MC) ≤ p_M(M_3) ≤ (1 + ε) * p_M(MC)`. -/
def IsMGood {k : ℕ} (hk : 0 < k) {m : ℕ}
    (uM : OddRedMatching (nParam k m) → Bool) (ε : ℝ)
    (τ : Equiv.Perm (Fin (nParam k m))) : Prop :=
  ∀ (MC : PerfectMatching (4 * k + 3)) (hMC : IsConsistentLocalM k MC),
    0 < (1 / (1 + ε)) * pM hk uM τ MC (isOddRed_of_consistentLocalM hMC) ∧
    (1 / (1 + ε)) * pM hk uM τ MC (isOddRed_of_consistentLocalM hMC) ≤
      pM hk uM τ (m3Local k) (m3Local_isOddRed k) ∧
    pM hk uM τ (m3Local k) (m3Local_isOddRed k) ≤
      (1 + ε) * pM hk uM τ MC (isOddRed_of_consistentLocalM hMC)

/-- **Definition (good triple, `parts/proof.tex:383`)**: both `M`-good and `L`-good. -/
def IsGood {k : ℕ} (hk : 0 < k) {m : ℕ}
    (uM : OddRedMatching (nParam k m) → Bool) (vL : ValidLabeling (nParam k m) → Bool)
    (ε : ℝ) (τ : Equiv.Perm (Fin (nParam k m))) : Prop :=
  IsMGood hk uM ε τ ∧ IsLGood hk vL ε τ

/-- **Definition (small triple, `parts/proof.tex:386-388`)**:
either `p_M(M_3) ≤ 2^(-δ m)` or `p_L(L_3) ≤ 2^(-δ m)`. -/
def IsSmall {k : ℕ} (hk : 0 < k) {m : ℕ}
    (uM : OddRedMatching (nParam k m) → Bool) (vL : ValidLabeling (nParam k m) → Bool)
    (δ : ℝ) (τ : Equiv.Perm (Fin (nParam k m))) : Prop :=
  pM hk uM τ (m3Local k) (m3Local_isOddRed k) ≤ (2 : ℝ) ^ (-δ * (m : ℝ)) ∨
  pL hk vL τ (l3Local k) (l3Local_isOddParityValid k) ≤ (2 : ℝ) ^ (-δ * (m : ℝ))

/-- **Definition (bad triple, `parts/proof.tex:387`)**: neither good nor small. -/
def IsBad {k : ℕ} (hk : 0 < k) {m : ℕ}
    (uM : OddRedMatching (nParam k m) → Bool) (vL : ValidLabeling (nParam k m) → Bool)
    (ε δ : ℝ) (τ : Equiv.Perm (Fin (nParam k m))) : Prop :=
  ¬ IsGood hk uM vL ε τ ∧ ¬ IsSmall hk uM vL δ τ

/-- **Definition (`L`-bad triple, `parts/proof.tex:980`)**: neither `L`-good nor small. -/
def IsLBad {k : ℕ} (hk : 0 < k) {m : ℕ}
    (uM : OddRedMatching (nParam k m) → Bool) (vL : ValidLabeling (nParam k m) → Bool)
    (ε δ : ℝ) (τ : Equiv.Perm (Fin (nParam k m))) : Prop :=
  ¬ IsLGood hk vL ε τ ∧ ¬ IsSmall hk uM vL δ τ

/-- **Definition (`M`-bad triple, `parts/proof.tex:980`)**: neither `M`-good nor small. -/
def IsMBad {k : ℕ} (hk : 0 < k) {m : ℕ}
    (uM : OddRedMatching (nParam k m) → Bool) (vL : ValidLabeling (nParam k m) → Bool)
    (ε δ : ℝ) (τ : Equiv.Perm (Fin (nParam k m))) : Prop :=
  ¬ IsMGood hk uM ε τ ∧ ¬ IsSmall hk uM vL δ τ

/-- **Equation `eqn:small` (`parts/proof.tex:394, 405`)**:
the contribution of small triples to `μ₃(R)` is at most `2^(-δ m)`. -/
theorem small_triples_bound {k : ℕ} (hk : 0 < k) (m : ℕ)
    (uM : OddRedMatching (nParam k m) → Bool) (vL : ValidLabeling (nParam k m) → Bool)
    (δ : ℝ) [DecidablePred (IsSmall hk uM vL δ)] :
    (∑ τ : Equiv.Perm (Fin (nParam k m)),
      if IsSmall hk uM vL δ τ then
        pM hk uM τ (m3Local k) (m3Local_isOddRed k) *
        pL hk vL τ (l3Local k) (l3Local_isOddParityValid k)
      else 0) / (Nat.factorial (nParam k m) : ℝ) ≤ (2 : ℝ) ^ (-δ * (m : ℝ)) := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial (nParam k m) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (nParam k m)
  rw [div_le_iff₀ hfac_pos]
  calc ∑ τ : Equiv.Perm (Fin (nParam k m)),
        (if IsSmall hk uM vL δ τ then
          pM hk uM τ (m3Local k) (m3Local_isOddRed k) *
          pL hk vL τ (l3Local k) (l3Local_isOddParityValid k)
        else 0)
      ≤ ∑ _τ : Equiv.Perm (Fin (nParam k m)), (2 : ℝ) ^ (-δ * (m : ℝ)) := by
        refine Finset.sum_le_sum fun τ _ ↦ ?_
        split_ifs with hS
        · have hM := pM_bounds hk uM τ (m3Local k) (m3Local_isOddRed k)
          have hL := pL_bounds hk vL τ (l3Local k) (l3Local_isOddParityValid k)
          rcases hS with hSm | hSl
          · calc pM hk uM τ (m3Local k) (m3Local_isOddRed k) *
                  pL hk vL τ (l3Local k) (l3Local_isOddParityValid k)
                ≤ pM hk uM τ (m3Local k) (m3Local_isOddRed k) * 1 :=
                  mul_le_mul_of_nonneg_left hL.2 hM.1
              _ = pM hk uM τ (m3Local k) (m3Local_isOddRed k) := mul_one _
              _ ≤ (2 : ℝ) ^ (-δ * (m : ℝ)) := hSm
          · calc pM hk uM τ (m3Local k) (m3Local_isOddRed k) *
                  pL hk vL τ (l3Local k) (l3Local_isOddParityValid k)
                ≤ 1 * pL hk vL τ (l3Local k) (l3Local_isOddParityValid k) :=
                  mul_le_mul_of_nonneg_right hM.2 hL.1
              _ = pL hk vL τ (l3Local k) (l3Local_isOddParityValid k) := one_mul _
              _ ≤ (2 : ℝ) ^ (-δ * (m : ℝ)) := hSl
        · positivity
    _ = (2 : ℝ) ^ (-δ * (m : ℝ)) * (Nat.factorial (nParam k m) : ℝ) := by
        simp [Finset.sum_const, Fintype.card_perm, nsmul_eq_mul, mul_comm]

/-! ### Semantic API Lemmas -/

section PartitionsAPI

/-- `slotPerm` action on `A`-slots. -/
@[simp] theorem slotPerm_inl {k m : ℕ} (πB : Fin m → Equiv.Perm (Fin (4 * k)))
    (MC : PerfectMatching (4 * k + 3)) (i : Fin m) (j : Fin (4 * k)) :
    slotPerm πB MC (.inl (i, j)) = .inl (i, flipHalf k j) := by rfl

/-- `slotPerm` action on `B`-slots. -/
@[simp] theorem slotPerm_inr_inl {k m : ℕ} (πB : Fin m → Equiv.Perm (Fin (4 * k)))
    (MC : PerfectMatching (4 * k + 3)) (i : Fin m) (j : Fin (4 * k)) :
    slotPerm πB MC (.inr (.inl (i, j))) = .inr (.inl (i, πB i j)) := by rfl

/-- `slotPerm` action on `C`-slots. -/
@[simp] theorem slotPerm_inr_inr {k m : ℕ} (πB : Fin m → Equiv.Perm (Fin (4 * k)))
    (MC : PerfectMatching (4 * k + 3)) (j : Fin (4 * k + 3)) :
    slotPerm πB MC (.inr (.inr j)) = .inr (.inr (MC.perm j)) := by rfl

/-- Characterization of `lbBit k j`. -/
theorem lbBit_eq_decide (k : ℕ) (j : Fin (4 * k)) :
    lbBit k j = decide (j.val < k ∨ (2 * k ≤ j.val ∧ j.val < 3 * k)) := by rfl

/-- Characterization of `lbColor k j j'`. -/
theorem lbColor_eq_ite (k : ℕ) (j j' : Fin (4 * k)) :
    lbColor k j j' = if lbBit k j = lbBit k j' then .red else .blue := by rfl

/-- `m3Local k` fixes indices `j < 3`. -/
theorem m3Local_perm_lt {k : ℕ} {j : Fin (4 * k + 3)} (hj : j.val < 3) :
    (m3Local k).perm j = j := by simp [m3Local, Function.Involutive.toPerm, hj]

/-- `m3Local k` acts by `flipHalf k` on `D` (`3 ≤ j.val`). -/
theorem m3Local_perm_ge {k : ℕ} {j : Fin (4 * k + 3)} (hj : ¬ j.val < 3) :
    (m3Local k).perm j = ⟨3 + (flipHalf k ⟨j.val - 3, by omega⟩).val, by omega⟩ := by
  simp [m3Local, Function.Involutive.toPerm, hj]

/-- All edges of `m3Local k` are red. -/
@[simp] theorem m3Local_color (k : ℕ) (j : Fin (4 * k + 3)) :
    (m3Local k).color j = .red := by rfl

/-- `l3Local k` on `H` (`u`-side). -/
theorem l3Local_u_lt {k : ℕ} {j : Fin (4 * k + 3)} (hj : j.val < 3) :
    (l3Local k).u j = true := by simp [l3Local, hj]

/-- `l3Local k` on `D` (`u`-side). -/
theorem l3Local_u_ge {k : ℕ} {j : Fin (4 * k + 3)} (hj : ¬ j.val < 3) :
    (l3Local k).u j = lbBit k ⟨j.val - 3, by omega⟩ := by simp [l3Local, hj]

/-- `l3Local k` on `H` (`v`-side). -/
theorem l3Local_v_lt {k : ℕ} {j : Fin (4 * k + 3)} (hj : j.val < 3) :
    (l3Local k).v j = false := by simp [l3Local, hj]

/-- `l3Local k` on `D` (`v`-side). -/
theorem l3Local_v_ge {k : ℕ} {j : Fin (4 * k + 3)} (hj : ¬ j.val < 3) :
    (l3Local k).v j = lbBit k ⟨j.val - 3, by omega⟩ := by simp [l3Local, hj]

/-- `m4k3Local k` permutation is the identity. -/
@[simp] theorem m4k3Local_perm (k : ℕ) (j : Fin (4 * k + 3)) :
    (m4k3Local k).perm j = j := by rfl

/-- All edges of `m4k3Local k` are red. -/
@[simp] theorem m4k3Local_color (k : ℕ) (j : Fin (4 * k + 3)) :
    (m4k3Local k).color j = .red := by rfl

/-- `l4k3Local k` on `u`-side. -/
theorem l4k3Local_u (k : ℕ) (j : Fin (4 * k + 3)) :
    (l4k3Local k).u j = decide (j.val < 2 * k + 3) := by rfl

/-- `l4k3Local k` on `v`-side. -/
theorem l4k3Local_v (k : ℕ) (j : Fin (4 * k + 3)) :
    (l4k3Local k).v j = decide (2 * k + 3 ≤ j.val) := by rfl

/-- Formula for `pM` as filtered cardinality divided by `(4k)!^m`. -/
theorem pM_eq_card_div {k : ℕ} (hk : 0 < k) {m : ℕ}
    (uM : OddRedMatching (nParam k m) → Bool) (τ : Equiv.Perm (Fin (nParam k m)))
    (MC : PerfectMatching (4 * k + 3)) (hMC : MC.IsOddRed) :
    pM hk uM τ MC hMC =
      ((Finset.univ.filter fun πB : Fin m → Equiv.Perm (Fin (4 * k)) ↦
          uM ⟨buildMatching hk τ πB MC, buildMatching_isOddRed hk τ πB hMC⟩ = true).card : ℝ) /
        (((Nat.factorial (4 * k)) ^ m : ℕ) : ℝ) := by rfl

/-- Formula for `pL` as filtered cardinality divided by `(2^(4k))^m`. -/
theorem pL_eq_card_div {k : ℕ} (hk : 0 < k) {m : ℕ}
    (vL : ValidLabeling (nParam k m) → Bool) (τ : Equiv.Perm (Fin (nParam k m)))
    (LC : Labeling (4 * k + 3)) (hLC : LC.IsOddParityValid) :
    pL hk vL τ LC hLC =
      ((Finset.univ.filter fun bitsA : Fin m → Fin (4 * k) → Bool ↦
          vL ⟨buildLabeling hk τ bitsA LC,
            buildLabeling_isOddParityValid hk τ bitsA hLC⟩ = true).card : ℝ) /
        (((2 ^ (4 * k)) ^ m : ℕ) : ℝ) := by rfl

/-- Formula for `sampleSpaceCard`. -/
theorem sampleSpaceCard_eq (k m : ℕ) :
    sampleSpaceCard k m =
      (Nat.factorial (nParam k m)) * ((Nat.factorial (4 * k)) ^ m) * ((2 ^ (4 * k)) ^ m) := by rfl

/-- Entry formula for `mu3`. -/
theorem mu3_apply {k : ℕ} (hk : 0 < k) (m : ℕ) (M : OddRedMatching (nParam k m))
    (L : ValidLabeling (nParam k m)) :
    mu3 hk m M L =
      ((Finset.univ.filter fun p : Equiv.Perm (Fin (nParam k m)) ×
          (Fin m → Equiv.Perm (Fin (4 * k))) × (Fin m → Fin (4 * k) → Bool) ↦
          buildMatching hk p.1 p.2.1 (m3Local k) = M.1 ∧
          buildLabeling hk p.1 p.2.2 (l3Local k) = L.1).card : ℝ) /
        (sampleSpaceCard k m : ℝ) := by rfl

/-- Formula for `rectProb`. -/
theorem rectProb_eq_sum {l r : Type*} [Fintype l] [Fintype r]
    (μ : Matrix l r ℝ) (uM : l → Bool) (vL : r → Bool) :
    rectProb μ uM vL =
      ∑ M : l, ∑ L : r, if uM M = true ∧ vL L = true then μ M L else 0 := by rfl

/-- Characterization of `IsConsistentLocalL`. -/
theorem isConsistentLocalL_iff (k : ℕ) (LC : Labeling (4 * k + 3)) :
    IsConsistentLocalL k LC ↔
      (∀ j : Fin 3, LC.u ⟨j.val, by omega⟩ = true ∧ LC.v ⟨j.val, by omega⟩ = false) ∧
      (∀ r : Fin (4 * k), LC.u ⟨3 + r.val, by omega⟩ = LC.v ⟨3 + (flipHalf k r).val, by omega⟩) :=
  by rfl

/-- Characterization of `IsConsistentLocalM`. -/
theorem isConsistentLocalM_iff (k : ℕ) (MC : PerfectMatching (4 * k + 3)) :
    IsConsistentLocalM k MC ↔
      (∀ j : Fin 3, MC.perm ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ ∧
        MC.color ⟨j.val, by omega⟩ = .red) ∧
      (∀ r : Fin (4 * k), ∃ r' : Fin (4 * k),
        MC.perm ⟨3 + r.val, by omega⟩ = ⟨3 + r'.val, by omega⟩ ∧
        MC.color ⟨3 + r.val, by omega⟩ = lbColor k r r') := by rfl

/-- Characterization of `IsLGood`. -/
theorem isLGood_iff {k : ℕ} (hk : 0 < k) {m : ℕ}
    (vL : ValidLabeling (nParam k m) → Bool) (ε : ℝ) (τ : Equiv.Perm (Fin (nParam k m))) :
    IsLGood hk vL ε τ ↔
      ∀ (LC : Labeling (4 * k + 3)) (hLC : IsConsistentLocalL k LC),
        0 < (1 / (1 + ε)) * pL hk vL τ LC (isOddParityValid_of_consistentLocalL hLC) ∧
        (1 / (1 + ε)) * pL hk vL τ LC (isOddParityValid_of_consistentLocalL hLC) ≤
          pL hk vL τ (l3Local k) (l3Local_isOddParityValid k) ∧
        pL hk vL τ (l3Local k) (l3Local_isOddParityValid k) ≤
          (1 + ε) * pL hk vL τ LC (isOddParityValid_of_consistentLocalL hLC) := by rfl

/-- Characterization of `IsMGood`. -/
theorem isMGood_iff {k : ℕ} (hk : 0 < k) {m : ℕ}
    (uM : OddRedMatching (nParam k m) → Bool) (ε : ℝ) (τ : Equiv.Perm (Fin (nParam k m))) :
    IsMGood hk uM ε τ ↔
      ∀ (MC : PerfectMatching (4 * k + 3)) (hMC : IsConsistentLocalM k MC),
        0 < (1 / (1 + ε)) * pM hk uM τ MC (isOddRed_of_consistentLocalM hMC) ∧
        (1 / (1 + ε)) * pM hk uM τ MC (isOddRed_of_consistentLocalM hMC) ≤
          pM hk uM τ (m3Local k) (m3Local_isOddRed k) ∧
        pM hk uM τ (m3Local k) (m3Local_isOddRed k) ≤
          (1 + ε) * pM hk uM τ MC (isOddRed_of_consistentLocalM hMC) := by rfl

/-- Characterization of `IsGood`. -/
theorem isGood_iff {k : ℕ} (hk : 0 < k) {m : ℕ}
    (uM : OddRedMatching (nParam k m) → Bool) (vL : ValidLabeling (nParam k m) → Bool)
    (ε : ℝ) (τ : Equiv.Perm (Fin (nParam k m))) :
    IsGood hk uM vL ε τ ↔ IsMGood hk uM ε τ ∧ IsLGood hk vL ε τ := by rfl

/-- Characterization of `IsSmall`. -/
theorem isSmall_iff {k : ℕ} (hk : 0 < k) {m : ℕ}
    (uM : OddRedMatching (nParam k m) → Bool) (vL : ValidLabeling (nParam k m) → Bool)
    (δ : ℝ) (τ : Equiv.Perm (Fin (nParam k m))) :
    IsSmall hk uM vL δ τ ↔
      pM hk uM τ (m3Local k) (m3Local_isOddRed k) ≤ (2 : ℝ) ^ (-δ * (m : ℝ)) ∨
      pL hk vL τ (l3Local k) (l3Local_isOddParityValid k) ≤ (2 : ℝ) ^ (-δ * (m : ℝ)) := by rfl

/-- Characterization of `IsBad`. -/
theorem isBad_iff {k : ℕ} (hk : 0 < k) {m : ℕ}
    (uM : OddRedMatching (nParam k m) → Bool) (vL : ValidLabeling (nParam k m) → Bool)
    (ε δ : ℝ) (τ : Equiv.Perm (Fin (nParam k m))) :
    IsBad hk uM vL ε δ τ ↔ ¬ IsGood hk uM vL ε τ ∧ ¬ IsSmall hk uM vL δ τ := by rfl

/-- Characterization of `IsLBad`. -/
theorem isLBad_iff {k : ℕ} (hk : 0 < k) {m : ℕ}
    (uM : OddRedMatching (nParam k m) → Bool) (vL : ValidLabeling (nParam k m) → Bool)
    (ε δ : ℝ) (τ : Equiv.Perm (Fin (nParam k m))) :
    IsLBad hk uM vL ε δ τ ↔ ¬ IsLGood hk vL ε τ ∧ ¬ IsSmall hk uM vL δ τ := by rfl

/-- Characterization of `IsMBad`. -/
theorem isMBad_iff {k : ℕ} (hk : 0 < k) {m : ℕ}
    (uM : OddRedMatching (nParam k m) → Bool) (vL : ValidLabeling (nParam k m) → Bool)
    (ε δ : ℝ) (τ : Equiv.Perm (Fin (nParam k m))) :
    IsMBad hk uM vL ε δ τ ↔ ¬ IsMGood hk uM ε τ ∧ ¬ IsSmall hk uM vL δ τ := by rfl

end PartitionsAPI

end Papers.arxiv_2211_09106
