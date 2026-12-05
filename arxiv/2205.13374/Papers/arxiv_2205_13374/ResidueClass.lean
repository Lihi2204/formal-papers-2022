module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Counting edges according
   to edge-type in $t$-ary trees", arXiv:2205.13374 (v1), https://arxiv.org/abs/2205.13374.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_13374.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# General $t$-Ary Down-Step Residue Classes and Level-Shift Permutations (Section 2)

Formalization of the general $t$-ary ($t \ge 2$) residue-class theory (`main.tex` line 96) of
Helmut Prodinger, *"Counting edges according to edge-type in $t$-ary trees"* (`arXiv:2205.13374v1`):

1. **Contiguous subtree blocks and $t$-Dyck step sequence (`tAryBlockStart`, `tAryChildBlock`,
   `tAryPathSteps`):**
   - Represents an ordered $t$-ary tree `tr : TAryTree t` as a lattice path of length
     `t * tr.numNodes` with $+1$ steps before subtrees $0, \dots, t - 2$ and $-(t - 1)$ before
     subtree $t - 1$.
2. **Cyclic level-shift permutations and exact residue-class formula (`tAryShiftPerm`,
   `tAryLevelStepPerm`, `tAryLevelPathPerm`, `tAryDownStepResCount_eq_permEdgeCounts`):**
   - Proves `tAryDownStepResCount t tr r = permEdgeCounts (tAryLevelPathPerm t _) tr r +
     (if tr = .nil then 0 else if r.1 = t - 1 then 1 else 0)` for all $t \ge 2$.
3. **Marginal and joint down-step residue-class enumeration
   (`card_tAryTrees_downStepRes_eq_edgeCount`, `card_tAryTrees_downStepResProfile`):**
   - Establishes equality with edge-type counts for $r < t - 1$ and the multinomial-Catalan
     profile formula $\bigl(\prod_{i=0}^{t-1} \binom{n}{a_i}\bigr) / n$.
-/

public section

open Finset Combinatorics Combinatorics.TAryTree

namespace Papers.arxiv_2205_13374

/-! ### General $t$-ary (`t ≥ 2`) lattice-path steps and level-shift permutations -/

/-- Starting index of child block `k` inside an internal node `.node cs` (`k ≤ t`). -/
@[expose] def tAryBlockStart (t : ℕ) (cs : Fin t → TAryTree t) (k : ℕ) : ℕ :=
  k + ∑ u : Fin t, if u.1 < k then t * (cs u).numNodes else 0

theorem tAryBlockStart_def (t : ℕ) (cs : Fin t → TAryTree t) (k : ℕ) :
    tAryBlockStart t cs k = k + ∑ u : Fin t, if u.1 < k then t * (cs u).numNodes else 0 := rfl

theorem tAryBlockStart_zero (t : ℕ) (cs : Fin t → TAryTree t) :
    tAryBlockStart t cs 0 = 0 := by
  simp [tAryBlockStart]

theorem tAryBlockStart_succ (t : ℕ) (cs : Fin t → TAryTree t) (j : Fin t) :
    tAryBlockStart t cs (j.1 + 1) =
      tAryBlockStart t cs j.1 + 1 + t * (cs j).numNodes := by
  simp only [tAryBlockStart]
  have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin t))
    (fun u ↦ if u.1 < j.1 + 1 then t * (cs u).numNodes else 0) (Finset.mem_univ j)
  have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin t))
    (fun u ↦ if u.1 < j.1 then t * (cs u).numNodes else 0) (Finset.mem_univ j)
  simp only [Nat.lt_succ_self, lt_irrefl, ↓reduceIte, zero_add] at h1 h2
  rw [← h1, ← h2]
  have hrest :
      (∑ u ∈ (Finset.univ : Finset (Fin t)).erase j,
        if u.1 < j.1 + 1 then t * (cs u).numNodes else 0) =
      ∑ u ∈ (Finset.univ : Finset (Fin t)).erase j,
        if u.1 < j.1 then t * (cs u).numNodes else 0 := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hne : u.1 ≠ j.1 := fun h ↦ (Finset.mem_erase.mp hu).1 (Fin.ext h)
    by_cases huk : u.1 < j.1
    · rw [ite_eq_left (by omega), ite_eq_left huk]
    · rw [ite_eq_right (by omega), ite_eq_right huk]
  rw [hrest]; omega

private theorem tAryBlockStart_mono (t : ℕ) (cs : Fin t → TAryTree t) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    tAryBlockStart t cs k₁ ≤ tAryBlockStart t cs k₂ := by
  simp only [tAryBlockStart]
  refine Nat.add_le_add hk (Finset.sum_le_sum fun u _ ↦ ?_)
  by_cases h1 : u.1 < k₁
  · rw [ite_eq_left h1, ite_eq_left (by omega)]
  · rw [ite_eq_right h1]; exact Nat.zero_le _

private theorem tAryBlockStart_eq_mul_numNodes (t : ℕ) (cs : Fin t → TAryTree t) :
    tAryBlockStart t cs t = t * (TAryTree.node cs).numNodes := by
  simp only [tAryBlockStart, numNodes_node]
  have hsum : (∑ u : Fin t, if u.1 < t then t * (cs u).numNodes else 0) =
      t * ∑ u : Fin t, (cs u).numNodes := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ ite_eq_left u.isLt
  rw [hsum]; ring

private theorem tAryBlockStart_mod_eq (t : ℕ) (cs : Fin t → TAryTree t) (k : ℕ) :
    tAryBlockStart t cs k % t = k % t := by
  simp only [tAryBlockStart]
  obtain ⟨q, hq⟩ : t ∣ ∑ u : Fin t, if u.1 < k then t * (cs u).numNodes else 0 :=
    Finset.dvd_sum fun u _ ↦ by split_ifs <;> [exact dvd_mul_right t _; exact dvd_zero t]
  rw [hq, add_comm, Nat.mul_add_mod_self_left]

/-- Child block `j : Fin t` containing step index `i` inside `.node cs`. -/
@[expose] def tAryChildBlock (t : ℕ) (cs : Fin t → TAryTree t)
    (i : Fin (t * (TAryTree.node cs).numNodes)) : Fin t :=
  let S := (Finset.univ : Finset (Fin t)).filter fun j : Fin t ↦ tAryBlockStart t cs j.1 ≤ i.1
  have hS : S.Nonempty := by
    have htpos : 0 < t := by
      by_contra h0; have ht0 : t = 0 := by omega
      subst ht0; exact Fin.elim0 (i.cast (by simp))
    exact ⟨⟨0, htpos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [tAryBlockStart_zero]; omega⟩⟩
  S.max' hS

theorem tAryBlockStart_childBlock_le (t : ℕ) (cs : Fin t → TAryTree t)
    (i : Fin (t * (TAryTree.node cs).numNodes)) :
    tAryBlockStart t cs (tAryChildBlock t cs i).1 ≤ i.1 := by
  let S := (Finset.univ : Finset (Fin t)).filter fun j : Fin t ↦ tAryBlockStart t cs j.1 ≤ i.1
  have hS : S.Nonempty := by
    have htpos : 0 < t := by
      by_contra h0; have ht0 : t = 0 := by omega
      subst ht0; exact Fin.elim0 (i.cast (by simp))
    exact ⟨⟨0, htpos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [tAryBlockStart_zero]; omega⟩⟩
  exact (Finset.mem_filter.mp (Finset.max'_mem S hS)).2

theorem lt_tAryBlockStart_childBlock_succ (t : ℕ) (cs : Fin t → TAryTree t)
    (i : Fin (t * (TAryTree.node cs).numNodes)) :
    i.1 < tAryBlockStart t cs ((tAryChildBlock t cs i).1 + 1) := by
  let S := (Finset.univ : Finset (Fin t)).filter fun u : Fin t ↦ tAryBlockStart t cs u.1 ≤ i.1
  change i.1 < tAryBlockStart t cs ((tAryChildBlock t cs i).1 + 1)
  by_cases hj1 : (tAryChildBlock t cs i).1 + 1 < t
  · by_contra hle
    have hmem : (⟨(tAryChildBlock t cs i).1 + 1, hj1⟩ : Fin t) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩
    have hle_max : (⟨(tAryChildBlock t cs i).1 + 1, hj1⟩ : Fin t) ≤ tAryChildBlock t cs i :=
      Finset.le_max' S _ hmem
    have : (tAryChildBlock t cs i).1 + 1 ≤ (tAryChildBlock t cs i).1 := hle_max
    omega
  · have heqt : (tAryChildBlock t cs i).1 + 1 = t := by omega
    rw [heqt, tAryBlockStart_eq_mul_numNodes]; exact i.isLt

private theorem tAryChildBlock_eq_of_bounds (t : ℕ) (cs : Fin t → TAryTree t)
    (i : Fin (t * (TAryTree.node cs).numNodes)) (j : Fin t)
    (hle : tAryBlockStart t cs j.1 ≤ i.1) (hlt : i.1 < tAryBlockStart t cs (j.1 + 1)) :
    tAryChildBlock t cs i = j := by
  let S := (Finset.univ : Finset (Fin t)).filter fun u : Fin t ↦ tAryBlockStart t cs u.1 ≤ i.1
  have hj_le : j ≤ tAryChildBlock t cs i :=
    Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩)
  have hj₀_le : (tAryChildBlock t cs i).1 ≤ j.1 := by
    by_contra hgt
    have hmono := tAryBlockStart_mono t cs (show j.1 + 1 ≤ (tAryChildBlock t cs i).1 by omega)
    have hle₀ := tAryBlockStart_childBlock_le t cs i
    omega
  exact Fin.ext (le_antisymm hj₀_le hj_le)

theorem tAryPathSteps_sub_lt (t : ℕ) (cs : Fin t → TAryTree t)
    (i : Fin (t * (TAryTree.node cs).numNodes))
    (hne : i.1 ≠ tAryBlockStart t cs (tAryChildBlock t cs i).1) :
    i.1 - (tAryBlockStart t cs (tAryChildBlock t cs i).1 + 1) <
      t * (cs (tAryChildBlock t cs i)).numNodes := by
  have hle := tAryBlockStart_childBlock_le t cs i
  have hlt := lt_tAryBlockStart_childBlock_succ t cs i
  have hsucc := tAryBlockStart_succ t cs (tAryChildBlock t cs i)
  omega

/-- Step sequence of length `t * tr.numNodes` representing a $t$-ary tree `tr : TAryTree t` as a
$t$-Dyck lattice path (`main.tex` line 96): at an internal node `.node cs`, the `t` subtrees
`cs 0, ..., cs (t - 1)` sit in contiguous blocks of length `t * (cs j).numNodes` preceded by
`+1` for `j < t - 1` and `-(t - 1 : ℤ)` for `j = t - 1`. -/
@[expose] def tAryPathSteps (t : ℕ) (tr : TAryTree t) : Fin (t * tr.numNodes) → ℤ :=
  match tr with
  | .nil => Fin.elim0
  | .node cs => fun i ↦
    let j := tAryChildBlock t cs i
    let start := tAryBlockStart t cs j.1
    if h : i.1 = start then
      if j.1 < t - 1 then 1 else -((t - 1 : ℕ) : ℤ)
    else
      tAryPathSteps t (cs j) ⟨i.1 - (start + 1), tAryPathSteps_sub_lt t cs i h⟩

private theorem tAryPathSteps_congr {t : ℕ} {tr₁ tr₂ : TAryTree t} (htr : tr₁ = tr₂)
    (i₁ : Fin (t * tr₁.numNodes)) (i₂ : Fin (t * tr₂.numNodes)) (hi : i₁.1 = i₂.1) :
    tAryPathSteps t tr₁ i₁ = tAryPathSteps t tr₂ i₂ := by
  subst htr; congr 1; exact Fin.ext hi

theorem tAryPathSteps_node_sep (t : ℕ) (cs : Fin t → TAryTree t) (j : Fin t)
    (hi : tAryBlockStart t cs j.1 < t * (TAryTree.node cs).numNodes) :
    tAryPathSteps t (.node cs) ⟨tAryBlockStart t cs j.1, hi⟩ =
      if j.1 < t - 1 then 1 else -((t - 1 : ℕ) : ℤ) := by
  have hsucc := tAryBlockStart_succ t cs j
  have hjb : tAryChildBlock t cs ⟨tAryBlockStart t cs j.1, hi⟩ = j :=
    tAryChildBlock_eq_of_bounds t cs _ j le_rfl (by dsimp; omega)
  have hcond : (⟨tAryBlockStart t cs j.1, hi⟩ : Fin (t * (TAryTree.node cs).numNodes)).1 =
      tAryBlockStart t cs (tAryChildBlock t cs ⟨tAryBlockStart t cs j.1, hi⟩).1 := by
    dsimp only; rw [hjb]
  dsimp only [tAryPathSteps]
  rw [dite_eq_left hcond, hjb]

theorem tAryPathSteps_node_child (t : ℕ) (cs : Fin t → TAryTree t) (j : Fin t)
    (m : Fin (t * (cs j).numNodes))
    (hi : tAryBlockStart t cs j.1 + 1 + m.1 < t * (TAryTree.node cs).numNodes) :
    tAryPathSteps t (.node cs) ⟨tAryBlockStart t cs j.1 + 1 + m.1, hi⟩ =
      tAryPathSteps t (cs j) m := by
  have hsucc := tAryBlockStart_succ t cs j
  have hjb : tAryChildBlock t cs ⟨tAryBlockStart t cs j.1 + 1 + m.1, hi⟩ = j :=
    tAryChildBlock_eq_of_bounds t cs _ j (by dsimp; omega) (by dsimp; omega)
  have hcond : ¬((⟨tAryBlockStart t cs j.1 + 1 + m.1, hi⟩ :
      Fin (t * (TAryTree.node cs).numNodes)).1 =
      tAryBlockStart t cs
        (tAryChildBlock t cs ⟨tAryBlockStart t cs j.1 + 1 + m.1, hi⟩).1) := by
    dsimp only; rw [hjb]; omega
  dsimp only [tAryPathSteps]
  rw [dite_eq_right hcond]
  refine tAryPathSteps_congr (congrArg cs hjb) _ m ?_
  dsimp only; rw [hjb]; omega

/-- Number of `-(t - 1)` down-steps in `tAryPathSteps t tr` whose step index `i` satisfies
`i ≡ r (mod t)` (`main.tex` line 96). -/
@[expose] def tAryDownStepResCount (t : ℕ) (tr : TAryTree t) (r : Fin t) : ℕ :=
  (Finset.univ.filter fun i : Fin (t * tr.numNodes) ↦
    tAryPathSteps t tr i = -((t - 1 : ℕ) : ℤ) ∧ i.1 % t = r.1).card

theorem tAryDownStepResCount_def (t : ℕ) (tr : TAryTree t) (r : Fin t) :
    tAryDownStepResCount t tr r =
      (Finset.univ.filter fun i : Fin (t * tr.numNodes) ↦
        tAryPathSteps t tr i = -((t - 1 : ℕ) : ℤ) ∧ i.1 % t = r.1).card := rfl

@[simp]
theorem tAryDownStepResCount_nil (t : ℕ) (r : Fin t) :
    tAryDownStepResCount t .nil r = 0 := by
  rw [tAryDownStepResCount_def]
  exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun i _ ↦
    Fin.elim0 (i.cast (by simp)))

/-- Cyclic shift permutation `r ↦ (r + 1) mod t` on `Fin t` for `1 ≤ t`. -/
@[expose] def tAryShiftPerm (t : ℕ) (ht : 1 ≤ t) : Equiv.Perm (Fin t) where
  toFun r := ⟨(r.1 + 1) % t, Nat.mod_lt _ (by omega)⟩
  invFun r := ⟨(r.1 + (t - 1)) % t, Nat.mod_lt _ (by omega)⟩
  left_inv r := by
    ext; dsimp; by_cases hr : r.1 + 1 < t
    · rw [Nat.mod_eq_of_lt hr, show r.1 + 1 + (t - 1) = r.1 + t by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    · rw [show r.1 + 1 = t by omega, Nat.mod_self, zero_add,
        Nat.mod_eq_of_lt (by omega : t - 1 < t)]; omega
  right_inv r := by
    ext; dsimp; by_cases hr : r.1 = 0
    · rw [hr, zero_add, Nat.mod_eq_of_lt (by omega : t - 1 < t),
        show t - 1 + 1 = t by omega, Nat.mod_self]
    · rw [show r.1 + (t - 1) = (r.1 - 1) + t by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : r.1 - 1 < t), show r.1 - 1 + 1 = r.1 by omega,
        Nat.mod_eq_of_lt r.isLt]

@[simp]
theorem tAryShiftPerm_apply (t : ℕ) (ht : 1 ≤ t) (r : Fin t) :
    (tAryShiftPerm t ht r).1 = (r.1 + 1) % t := rfl

/-- Single-step level-shift permutation `(tAryShiftPerm t ht) ^ (j + 1)` on `Fin t` induced by
entering child `j : Fin t` (`main.tex` line 96). -/
@[expose] def tAryLevelStepPerm (t : ℕ) (ht : 1 ≤ t) (j : Fin t) : Equiv.Perm (Fin t) :=
  (tAryShiftPerm t ht) ^ (j.1 + 1)

private theorem tAryShiftPerm_pow_apply (t : ℕ) (ht : 1 ≤ t) (k : ℕ) (r : Fin t) :
    ((tAryShiftPerm t ht ^ k) r).1 = (r.1 + k) % t := by
  induction k generalizing r with
  | zero => simp [Nat.mod_eq_of_lt r.isLt]
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, tAryShiftPerm_apply, Nat.mod_add_mod]; ac_rfl

@[simp]
theorem tAryLevelStepPerm_apply (t : ℕ) (ht : 1 ≤ t) (j r : Fin t) :
    (tAryLevelStepPerm t ht j r).1 = (r.1 + (j.1 + 1)) % t :=
  tAryShiftPerm_pow_apply t ht (j.1 + 1) r

/-- Cumulative node-dependent level-shift permutation along an internal-node path
`p : List (Fin t)` in a $t$-ary tree (`main.tex` line 96). -/
@[expose] def tAryLevelPathPerm (t : ℕ) (ht : 1 ≤ t) (p : List (Fin t)) : Equiv.Perm (Fin t) :=
  p.foldl (fun acc s ↦ acc.trans (tAryLevelStepPerm t ht s).symm) (Equiv.refl (Fin t))

theorem tAryLevelPathPerm_def (t : ℕ) (ht : 1 ≤ t) (p : List (Fin t)) :
    tAryLevelPathPerm t ht p =
      p.foldl (fun acc s ↦ acc.trans (tAryLevelStepPerm t ht s).symm) (Equiv.refl (Fin t)) := rfl

@[simp]
theorem tAryLevelPathPerm_nil (t : ℕ) (ht : 1 ≤ t) :
    tAryLevelPathPerm t ht [] = Equiv.refl (Fin t) := rfl

theorem tAryLevelPathPerm_append_singleton (t : ℕ) (ht : 1 ≤ t)
    (p : List (Fin t)) (j : Fin t) :
    tAryLevelPathPerm t ht (p ++ [j]) =
      (tAryLevelPathPerm t ht p).trans (tAryLevelStepPerm t ht j).symm := by
  simp [tAryLevelPathPerm]

private theorem add_add_one_mod_eq_iff (t : ℕ) (ht : 1 ≤ t) (j r : Fin t) (m : ℕ) :
    (j.1 + 1 + m) % t = r.1 ↔ m % t = ((tAryLevelStepPerm t ht j).symm r).1 := by
  let y : Fin t := ⟨m % t, Nat.mod_lt m (by omega)⟩
  have h1 : (j.1 + 1 + m) % t = (tAryLevelStepPerm t ht j y).1 := by
    simp only [tAryLevelStepPerm_apply, y, Nat.mod_add_mod]; ring_nf
  rw [h1, ← Fin.ext_iff, ← Equiv.eq_symm_apply, Fin.ext_iff]

private theorem tAryLevelStepPerm_symm_eq_last_iff (t : ℕ) (ht : 1 ≤ t) (j r : Fin t) :
    ((tAryLevelStepPerm t ht j).symm r).1 = t - 1 ↔ j = r := by
  let last : Fin t := ⟨t - 1, by omega⟩
  change ((tAryLevelStepPerm t ht j).symm r).1 = last.1 ↔ j = r
  rw [← Fin.ext_iff, Equiv.symm_apply_eq, Fin.ext_iff, tAryLevelStepPerm_apply]
  dsimp [last]
  rw [show t - 1 + (j.1 + 1) = j.1 + t by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  exact ⟨fun h ↦ Fin.ext h.symm, fun h ↦ (congrArg Fin.val h).symm⟩

private theorem tAryBlockStart_lt_mul_numNodes (t : ℕ) (cs : Fin t → TAryTree t) (j : Fin t) :
    tAryBlockStart t cs j.1 < t * (TAryTree.node cs).numNodes := by
  have hsucc := tAryBlockStart_succ t cs j
  have hmono := tAryBlockStart_mono t cs (show j.1 + 1 ≤ t by omega)
  rw [tAryBlockStart_eq_mul_numNodes] at hmono; omega

/-- Node-level decomposition of `tAryDownStepResCount` for $t$-ary trees ($t \ge 2$). -/
theorem tAryDownStepResCount_node {t : ℕ} (ht : 2 ≤ t)
    (cs : Fin t → TAryTree t) (r : Fin t) :
    tAryDownStepResCount t (.node cs) r =
      (∑ j : Fin t, tAryDownStepResCount t (cs j) ((tAryLevelStepPerm t (by omega) j).symm r)) +
        (if r.1 = t - 1 then 1 else 0) := by
  let N := t * (TAryTree.node cs).numNodes
  let E := (Finset.univ : Finset (Fin N)).filter fun i : Fin N ↦
    tAryPathSteps t (.node cs) i = -((t - 1 : ℕ) : ℤ) ∧ i.1 % t = r.1
  let isSep : Fin N → Prop := fun i ↦ i.1 = tAryBlockStart t cs (tAryChildBlock t cs i).1
  have hpart := (Finset.card_filter_add_card_filter_not (p := isSep) (s := E)).symm
  have hsep_child : ∀ i ∈ E, isSep i → (tAryChildBlock t cs i).1 = t - 1 := by
    intro i hi hsep_i
    have hstep := (Finset.mem_filter.mp hi).2.1
    let j := tAryChildBlock t cs i
    have hjltN : tAryBlockStart t cs j.1 < N := tAryBlockStart_lt_mul_numNodes t cs j
    have hstep' : tAryPathSteps t (.node cs) ⟨tAryBlockStart t cs j.1, hjltN⟩ =
        -((t - 1 : ℕ) : ℤ) := by
      convert hstep using 2; exact Fin.ext hsep_i.symm
    rw [tAryPathSteps_node_sep] at hstep'
    by_cases hjlt : j.1 < t - 1
    · rw [ite_eq_left hjlt] at hstep'; omega
    · omega
  have hsep : (E.filter isSep).card = if r.1 = t - 1 then 1 else 0 := by
    by_cases hr : r.1 = t - 1
    · rw [ite_eq_left hr]
      let jlast : Fin t := ⟨t - 1, by omega⟩
      have hltN : tAryBlockStart t cs (t - 1) < N := tAryBlockStart_lt_mul_numNodes t cs jlast
      let ilast : Fin N := ⟨tAryBlockStart t cs (t - 1), hltN⟩
      have hsingle : E.filter isSep = {ilast} := by
        ext i
        simp only [E, isSep, ilast, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hi, hsep_i⟩
          have hj_eq := hsep_child i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) hsep_i
          ext; dsimp; rw [hsep_i]; congr 1
        · intro hi_eq; subst hi_eq
          have hjb : tAryChildBlock t cs ilast = jlast :=
            tAryChildBlock_eq_of_bounds t cs ilast jlast le_rfl (by
              have hsucc := tAryBlockStart_succ t cs jlast; dsimp [ilast, jlast] at hsucc ⊢; omega)
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rw [tAryPathSteps_node_sep t cs jlast hltN, ite_eq_right (by dsimp [jlast]; omega)]
          · dsimp [ilast]; rw [tAryBlockStart_mod_eq, Nat.mod_eq_of_lt (by omega : t - 1 < t), hr]
          · dsimp [ilast]; rw [hjb]
      rw [hsingle, Finset.card_singleton]
    · rw [ite_eq_right hr]
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i hi hsep_i ↦ ?_)
      have hmod := (Finset.mem_filter.mp hi).2.2
      rw [hsep_i, hsep_child i hi hsep_i, tAryBlockStart_mod_eq,
        Nat.mod_eq_of_lt (by omega : t - 1 < t)] at hmod
      exact hr hmod.symm
  have hchild : (E.filter fun i ↦ ¬isSep i).card =
      ∑ j : Fin t, tAryDownStepResCount t (cs j) ((tAryLevelStepPerm t (by omega) j).symm r) := by
    let Sig := Σ j : Fin t, { m : Fin (t * (cs j).numNodes) //
      tAryPathSteps t (cs j) m = -((t - 1 : ℕ) : ℤ) ∧
        m.1 % t = ((tAryLevelStepPerm t (by omega) j).symm r).1 }
    let Sub := { i : Fin N // i ∈ E.filter fun i ↦ ¬isSep i }
    let toSub : Sig → Sub := fun s ↦
      have hsucc := tAryBlockStart_succ t cs s.1
      have hmono := tAryBlockStart_mono t cs (show s.1.1 + 1 ≤ t by omega)
      have hltN : tAryBlockStart t cs s.1.1 + 1 + s.2.1.1 < N := by
        rw [tAryBlockStart_eq_mul_numNodes] at hmono; omega
      let i : Fin N := ⟨tAryBlockStart t cs s.1.1 + 1 + s.2.1.1, hltN⟩
      have hjb : tAryChildBlock t cs i = s.1 :=
        tAryChildBlock_eq_of_bounds t cs i s.1 (by dsimp [i]; omega) (by dsimp [i]; omega)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        by rw [tAryPathSteps_node_child t cs s.1 s.2.1 hltN]; exact s.2.2.1,
        by
          dsimp [i]; have hm := tAryBlockStart_mod_eq t cs s.1.1
          rw [add_assoc, Nat.add_mod, hm, ← Nat.add_mod, ← add_assoc,
            add_add_one_mod_eq_iff t (by omega) s.1 r s.2.1.1]
          exact s.2.2.2⟩,
        by dsimp [isSep, i]; rw [hjb]; omega⟩⟩
    let ofSub : Sub → Sig := fun x ↦
      let j := tAryChildBlock t cs x.1
      have hle : tAryBlockStart t cs j.1 ≤ x.1.1 := tAryBlockStart_childBlock_le t cs x.1
      have hlt : x.1.1 < tAryBlockStart t cs (j.1 + 1) := lt_tAryBlockStart_childBlock_succ t cs x.1
      have hsucc := tAryBlockStart_succ t cs j
      have hx_mem := Finset.mem_filter.mp x.2
      have hne : x.1.1 ≠ tAryBlockStart t cs j.1 := hx_mem.2
      have hE := (Finset.mem_filter.mp hx_mem.1).2
      let m : Fin (t * (cs j).numNodes) := ⟨x.1.1 - (tAryBlockStart t cs j.1 + 1), by omega⟩
      have hi_val : x.1.1 = tAryBlockStart t cs j.1 + 1 + m.1 := by dsimp only [m]; omega
      have hi_eq : x.1 = ⟨tAryBlockStart t cs j.1 + 1 + m.1, hi_val ▸ x.1.isLt⟩ := Fin.ext hi_val
      have hstep_m : tAryPathSteps t (cs j) m = -((t - 1 : ℕ) : ℤ) := by
        have h1 := hE.1; rw [hi_eq, tAryPathSteps_node_child] at h1; exact h1
      have hmod_m : m.1 % t = ((tAryLevelStepPerm t (by omega) j).symm r).1 := by
        have hm := tAryBlockStart_mod_eq t cs j.1
        have h2' : (tAryBlockStart t cs j.1 + (1 + m.1)) % t = r.1 := by
          convert hE.2 using 2; dsimp only [m]; omega
        rw [Nat.add_mod, hm, ← Nat.add_mod, ← add_assoc,
          add_add_one_mod_eq_iff t (by omega) j r m.1] at h2'
        exact h2'
      ⟨j, ⟨m, hstep_m, hmod_m⟩⟩
    have hsub_heq : ∀ (j₁ j₂ : Fin t) (_ : j₁ = j₂)
        (a : { m : Fin (t * (cs j₁).numNodes) // tAryPathSteps t (cs j₁) m =
          -((t - 1 : ℕ) : ℤ) ∧ m.1 % t = ((tAryLevelStepPerm t (by omega) j₁).symm r).1 })
        (b : { m : Fin (t * (cs j₂).numNodes) // tAryPathSteps t (cs j₂) m =
          -((t - 1 : ℕ) : ℤ) ∧ m.1 % t = ((tAryLevelStepPerm t (by omega) j₂).symm r).1 }),
        a.1.1 = b.1.1 → HEq a b := by
      rintro j₁ j₂ rfl ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ hval_eq
      rw [heq_iff_eq, Subtype.ext_iff]; exact Fin.ext hval_eq
    have equivSig : Sig ≃ Sub :=
      { toFun := toSub, invFun := ofSub,
        left_inv := fun ⟨j, ⟨m, hm⟩⟩ ↦ by
          have hval : (toSub ⟨j, ⟨m, hm⟩⟩).1.1 = tAryBlockStart t cs j.1 + 1 + m.1 := rfl
          have hjb : tAryChildBlock t cs (toSub ⟨j, ⟨m, hm⟩⟩).1 = j := by
            have hsucc := tAryBlockStart_succ t cs j
            exact tAryChildBlock_eq_of_bounds t cs _ j (by omega) (by omega)
          refine Sigma.ext hjb (hsub_heq _ _ hjb _ _ ?_)
          change ((toSub ⟨j, ⟨m, hm⟩⟩).1.1 -
            (tAryBlockStart t cs (tAryChildBlock t cs (toSub ⟨j, ⟨m, hm⟩⟩).1).1 + 1)) = m.1
          rw [hjb, hval]; omega
        right_inv := fun ⟨i, hi⟩ ↦ by
          have hle := tAryBlockStart_childBlock_le t cs i
          have hne : i.1 ≠ tAryBlockStart t cs (tAryChildBlock t cs i).1 :=
            (Finset.mem_filter.mp hi).2
          ext; dsimp [toSub, ofSub]; omega }
    rw [← Fintype.card_coe, ← Fintype.card_congr equivSig, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [tAryDownStepResCount, Fintype.card_subtype]
  change E.card = _; rw [hpart, hsep, hchild, add_comm]

/-- Node-path invariant connecting `tAryDownStepResCount` along `tAryLevelPathPerm` to
`permEdgeCountAux (tAryLevelPathPerm t _) p`. -/
theorem tAryDownStepResCount_levelPathPerm {t : ℕ} (ht : 2 ≤ t)
    (p : List (Fin t)) (tr : TAryTree t) (r : Fin t) :
    tAryDownStepResCount t tr (tAryLevelPathPerm t (by omega) p r) =
      permEdgeCountAux (tAryLevelPathPerm t (by omega)) p tr r +
        (if tr = .nil then 0 else if (tAryLevelPathPerm t (by omega) p r).1 =
          t - 1 then 1 else 0) := by
  induction tr generalizing p with
  | nil => simp [permEdgeCountAux_nil]
  | node cs ih =>
    rw [tAryDownStepResCount_node ht, permEdgeCountAux_node]
    have hchild : ∀ j : Fin t,
        tAryDownStepResCount t (cs j)
          ((tAryLevelStepPerm t (by omega) j).symm (tAryLevelPathPerm t (by omega) p r)) =
        permEdgeCountAux (tAryLevelPathPerm t (by omega)) (p ++ [j]) (cs j) r +
          (if j = tAryLevelPathPerm t (by omega) p r then
            (if cs j = .nil then 0 else 1) else 0) := fun j ↦ by
      have hpj : (tAryLevelStepPerm t (by omega) j).symm (tAryLevelPathPerm t (by omega) p r) =
          tAryLevelPathPerm t (by omega) (p ++ [j]) r := by
        rw [tAryLevelPathPerm_append_singleton]; rfl
      rw [hpj, ih j (p ++ [j]), ← hpj]; congr 1
      by_cases hnil : cs j = .nil
      · simp [hnil]
      · rw [ite_eq_right hnil, ite_eq_right hnil]
        by_cases hjr : j = tAryLevelPathPerm t (by omega) p r
        · rw [ite_eq_left hjr,
            ite_eq_left ((tAryLevelStepPerm_symm_eq_last_iff t (by omega) j _).mpr hjr)]
        · rw [ite_eq_right hjr, ite_eq_right fun h ↦ hjr
            ((tAryLevelStepPerm_symm_eq_last_iff t (by omega) j _).mp h)]
    have hne : TAryTree.node cs ≠ .nil := by simp
    simp_rw [hchild, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ite_eq_right hne]; ring

/-- **General $t$-ary (`t ≥ 2`) down-step residue-class theorem (`main.tex` line 96):**
for every $t$-ary tree `tr` ($t \ge 2$) and residue class $r \in \mathrm{Fin}\,t$, the count of
`-(t - 1)` down-steps at indices $\equiv r \pmod t$ equals the node-dependent permuted edge count
`permEdgeCounts (tAryLevelPathPerm t _) tr r`, plus `1` when `tr ≠ .nil` and `r = t - 1`. -/
theorem tAryDownStepResCount_eq_permEdgeCounts {t : ℕ} (ht : 2 ≤ t)
    (tr : TAryTree t) (r : Fin t) :
    tAryDownStepResCount t tr r =
      permEdgeCounts (tAryLevelPathPerm t (by omega)) tr r +
        (if tr = .nil then 0 else if r.1 = t - 1 then 1 else 0) := by
  have h := tAryDownStepResCount_levelPathPerm ht [] tr r
  simp only [tAryLevelPathPerm_nil, Equiv.refl_apply] at h
  rw [permEdgeCounts_apply]; exact h

/-- **Equivalence of non-final down-step residue classes with edge-type counts (`t ≥ 2`):**
for `r.1 < t - 1`, the number of $t$-ary trees with `n` internal nodes and `k` down-steps in
residue class `r mod t` equals the number of $t$-ary trees with `n` internal nodes and `k` edges
of type `r`. -/
theorem card_tAryTrees_downStepRes_eq_edgeCount {t : ℕ} (ht : 2 ≤ t) {r : Fin t}
    (hr : r.1 < t - 1) (n k : ℕ) :
    Fintype.card { tr : TAryTree t // tr.numNodes = n ∧ tAryDownStepResCount t tr r = k } =
      Fintype.card { tr : TAryTree t // tr.numNodes = n ∧ tr.edgeCount r = k } := by
  let σ := tAryLevelPathPerm t (by omega)
  have hres_eq : ∀ tr : TAryTree t, tAryDownStepResCount t tr r = permEdgeCounts σ tr r :=
    fun tr ↦ by
    rw [tAryDownStepResCount_eq_permEdgeCounts ht tr r, ite_eq_right (by omega : r.1 ≠ t - 1),
      ite_self, add_zero]
  let e : { tr : TAryTree t // tr.numNodes = n ∧ tAryDownStepResCount t tr r = k } ≃
      { tr : TAryTree t // tr.numNodes = n ∧ tr.edgeCount r = k } :=
    { toFun x :=
        ⟨nodePermuteInvAux σ [] x.1,
          by
            have hinv := nodePermuteChildrenAux_nodePermuteInvAux σ [] x.1
            have hn := numNodes_nodePermuteChildren σ (nodePermuteInvAux σ [] x.1)
            rw [nodePermuteChildren_def, hinv] at hn
            exact hn.symm.trans x.2.1,
          by
            have hinv := nodePermuteChildrenAux_nodePermuteInvAux σ [] x.1
            have he := permEdgeCountAux_nodePermuteChildrenAux σ []
              (nodePermuteInvAux σ [] x.1) r
            rw [hinv, ← permEdgeCounts_apply, ← hres_eq] at he
            exact he.symm.trans x.2.2⟩
      invFun y :=
        ⟨nodePermuteChildren σ y.1, by simp [y.2.1],
          by
            have he := permEdgeCountAux_nodePermuteChildrenAux σ [] y.1 r
            rw [hres_eq, permEdgeCounts_apply, nodePermuteChildren_def, he]; exact y.2.2⟩
      left_inv x := Subtype.ext (nodePermuteChildrenAux_nodePermuteInvAux σ [] x.1)
      right_inv y := Subtype.ext (nodePermuteInvAux_nodePermuteChildrenAux σ [] y.1) }
  exact Fintype.card_congr e

/-- **Joint down-step residue-class enumeration for $t$-ary trees (`t ≥ 2`, `main.tex` line 96):**
for $n \ge 1$ and $\sum_{i=0}^{t-1} a_i = n - 1$, the number of $t$-ary trees with `n` internal
nodes whose `-(t - 1)` down-steps have residue counts $a_r + [r = t - 1]$ equals
$\bigl(\prod_{i=0}^{t-1} \binom{n}{a_i}\bigr) / n$. -/
theorem card_tAryTrees_downStepResProfile {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n)
    (a : Fin t → ℕ) (ha : ∑ i : Fin t, a i = n - 1) :
    Fintype.card { tr : TAryTree t // tr.numNodes = n ∧
        ∀ r : Fin t, tAryDownStepResCount t tr r = a r + (if r.1 = t - 1 then 1 else 0) } =
      (∏ i : Fin t, n.choose (a i)) / n := by
  let σ := tAryLevelPathPerm t (by omega)
  let e : { tr : TAryTree t // tr.numNodes = n ∧
        ∀ r : Fin t, tAryDownStepResCount t tr r = a r + (if r.1 = t - 1 then 1 else 0) } ≃
      { tr : TAryTree t // tr.numNodes = n ∧ permEdgeCounts σ tr = a } :=
    { toFun x := ⟨x.1, x.2.1, by
        have hne : x.1 ≠ .nil := (numNodes_pos_iff_ne_nil x.1).mp (by omega)
        ext r; have hr := x.2.2 r
        rw [tAryDownStepResCount_eq_permEdgeCounts ht x.1 r, ite_eq_right hne] at hr
        exact Nat.add_right_cancel hr⟩
      invFun y := ⟨y.1, y.2.1, fun r ↦ by
        have hne : y.1 ≠ .nil := (numNodes_pos_iff_ne_nil y.1).mp (by omega)
        rw [tAryDownStepResCount_eq_permEdgeCounts ht y.1 r, ite_eq_right hne, congrFun y.2.2 r]⟩
      left_inv _ := rfl, right_inv _ := rfl }
  rw [Fintype.card_congr e, card_tAryTrees_nodewise_perm_invariant σ n a,
    (card_tAryTrees_edgeProfile hn a ha).1]

end Papers.arxiv_2205_13374
