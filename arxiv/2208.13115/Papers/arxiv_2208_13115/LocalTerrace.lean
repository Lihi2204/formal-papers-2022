module

/- Source paper attribution (adapted work):
Mark Holmes and Thomas S. Salisbury, "Percolation of terraces, and enhancements for the orthant
model", Transactions of the American Mathematical Society, Series B (2025), arXiv:2208.13115,
https://arxiv.org/abs/2208.13115, https://doi.org/10.1090/btran/220.
Copyright © 2022–2025 Mark Holmes and Thomas S. Salisbury.
Source licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranty (see Section 5
of CC BY 4.0). This Lean 4 file is an AI-generated formalization adapted from the source preprint.
No endorsement by the authors is implied. -/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2208_13115.TerraceBasic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Pi
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Local Terraces in Boxes of $\mathbb{Z}^d$

This module formalizes the theory of local terraces ($Q$-terraces), $Q$-solid-above sets,
and local corner pushing from Section 2.3 of Holmes and Salisbury, *Percolation of terraces, and
enhancements for the orthant model* (`arXiv:2208.13115`).

## Main declarations

- `Papers.«arxiv-2208.13115».boxBoundary`, `Papers.«arxiv-2208.13115».boxInterior`,
  `Papers.«arxiv-2208.13115».relBoundary`, `Papers.«arxiv-2208.13115».relInterior`: box boundaries
  $\partial Q$, interiors $Q^o$, relative boundaries $\partial_R Q$, and relative interiors
  $Q^{R:o}$.
- `Papers.«arxiv-2208.13115».IsBoxTerrace`, `Papers.«arxiv-2208.13115».isBoxTerrace_empty`:
  $Q$-terraces (`def:Qterrace`).
- `Papers.«arxiv-2208.13115».upperClosureZ_inter_Icc_eq`:
  $\Lambda_+ \cap Q = \Delta_+ \cap Q$ for a nonempty $Q$-terrace $\Delta = \Lambda \cap Q$
  (`lem:plus_sets`).
- `Papers.«arxiv-2208.13115».isBoxTerrace_iInter_of_antitone`,
  `Papers.«arxiv-2208.13115».IsBoxTerrace.exists_monotone_path`,
  `Papers.«arxiv-2208.13115».exists_selfAvoiding_path_compl_upperClosureZ_in_Icc`,
  `Papers.«arxiv-2208.13115».IsBoxTerrace.exists_selfAvoiding_path_upperClosureZ_diff`:
  stability under decreasing intersections, monotone terrace paths, and self-avoiding
  complementary paths (`lem:QQresults`).
- `Papers.«arxiv-2208.13115».IsBoxSolidAbove`,
  `Papers.«arxiv-2208.13115».IsSolidAbove.isBoxSolidAbove_inter`,
  `Papers.«arxiv-2208.13115».IsBoxTerrace.isBoxSolidAbove_inter_upperClosureZ_diff`:
  $Q$-solid-above sets (`lem:Qsolid`, `lem:QL`).
- `Papers.«arxiv-2208.13115».boxTerraceOf`, `Papers.«arxiv-2208.13115».upperClosureZ_boxTerraceOf`,
  `Papers.«arxiv-2208.13115».isBoxTerrace_boxTerraceOf`: local terrace $\lambda_A^Q$
  (`lem:Qterraceproperties`).
- `Papers.«arxiv-2208.13115».boxTerraceOf_upperClosureZ_inter_subset`,
  `Papers.«arxiv-2208.13115».diff_boxTerraceOf_upperClosureZ_inter_subset_boxBoundary`,
  `Papers.«arxiv-2208.13115».upperClosureZ_boxTerraceOf_upperClosureZ_inter`,
  `Papers.«arxiv-2208.13115».boxTerraceOf_upperClosureZ_inter_idem`: comparison between $\Delta$
  and $\lambda_{\Delta_+ \cap Q}^Q$ (`lem:QterracepropertiesB`, `rem:lambdacubed`).
- `Papers.«arxiv-2208.13115».IsBoxSolidAbove.sdiff_singleton_of_corner`,
  `Papers.«arxiv-2208.13115».boxPushUp`, `Papers.«arxiv-2208.13115».isBoxTerrace_boxPushUp`,
  `Papers.«arxiv-2208.13115».boxTerraceInterior`,
  `Papers.«arxiv-2208.13115».IsBoxTerrace.corner_or_exists_sub_mem_boxTerraceInterior`,
  `Papers.«arxiv-2208.13115».boxPushUp_sandwich`,
  `Papers.«arxiv-2208.13115».upperClosureZ_boxPushUp_subset`,
  `Papers.«arxiv-2208.13115».boxPushUp_eq_sdiff_singleton_of_mem_boxTerraceInterior`:
  corner deletion, local push-up $\Delta_{(\uparrow z)}^Q$, and local terrace interior
  $H_\Delta^Q$ (`lem:Qsolidlower`, `lem:Qterraceconsequences`, `rem:pushup_subset`).

## Source correspondence

- `Enhancements_Final.tex` (`arXiv:2208.13115`, Section 2.3):
  - `\label{def:Qterrace}`: `IsBoxTerrace`, `isBoxTerrace_empty`.
  - `\label{lem:plus_sets}`: `upperClosureZ_inter_Icc_eq`.
  - `\label{lem:QQresults}`: `isBoxTerrace_iInter_of_antitone`,
    `IsBoxTerrace.exists_monotone_path`,
    `exists_selfAvoiding_path_compl_upperClosureZ_in_Icc`,
    `IsBoxTerrace.exists_selfAvoiding_path_upperClosureZ_diff`.
  - `\label{lem:Qsolid}`, `\label{lem:QL}`: `IsBoxSolidAbove`,
    `IsSolidAbove.isBoxSolidAbove_inter`,
    `IsBoxTerrace.isBoxSolidAbove_inter_upperClosureZ_diff`.
  - `\label{lem:Qterraceproperties}`: `boxTerraceOf`, `upperClosureZ_boxTerraceOf`,
    `isBoxTerrace_boxTerraceOf`.
  - `\label{lem:QterracepropertiesB}`, `\label{rem:lambdacubed}`:
    `boxTerraceOf_upperClosureZ_inter_subset`,
    `diff_boxTerraceOf_upperClosureZ_inter_subset_boxBoundary`,
    `upperClosureZ_boxTerraceOf_upperClosureZ_inter`,
    `boxTerraceOf_upperClosureZ_inter_idem`.
  - `\label{lem:Qsolidlower}`: `IsBoxSolidAbove.sdiff_singleton_of_corner`.
  - `\label{Qpushupdef}`, `\label{HQ}`, `\label{lem:Qterraceconsequences}`,
    `\label{rem:pushup_subset}`: `boxPushUp`, `isBoxTerrace_boxPushUp`, `boxTerraceInterior`,
    `IsBoxTerrace.corner_or_exists_sub_mem_boxTerraceInterior`, `boxPushUp_sandwich`,
    `upperClosureZ_boxPushUp_subset`,
    `boxPushUp_eq_sdiff_singleton_of_mem_boxTerraceInterior`.
-/

@[expose] public section

open Combinatorics.Grid SimpleGraph
open scoped Pointwise

namespace Papers.arxiv_2208_13115

/-! ### Path and Box Finiteness Helpers -/

section BoxAndPathHelpers

/-- Any lattice box `[a, b] ⊆ Fin d → ℤ` is finite. -/
lemma finite_Icc_intVec {d : ℕ} (a b : Fin d → ℤ) : (Set.Icc a b).Finite := by
  have hsub : Set.Icc a b ⊆ ↑(Fintype.piFinset fun i : Fin d ↦ Finset.Icc (a i) (b i)) := by
    intro y ⟨hay, hyb⟩
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    exact fun i ↦ ⟨hay i, hyb i⟩
  exact (Finset.finite_toSet _).subset hsub

/-- Stepping toward `y` along coordinate `k` when `y k < x k` decreases `intL1Dist` by `1`. -/
lemma intL1Dist_sub_stdBasis_of_gt' {d : ℕ} {x y : Fin d → ℤ} {k : Fin d}
    (h : y k < x k) : intL1Dist (x - stdBasis k) y + 1 = intL1Dist x y := by
  have hcast : ((intL1Dist (x - stdBasis k) y + 1 : ℕ) : ℤ) = (intL1Dist x y : ℤ) := by
    push_cast
    rw [natCast_intL1Dist, natCast_intL1Dist,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ |(x - stdBasis k) j - y j|) (Finset.mem_univ k),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ |x j - y j|) (Finset.mem_univ k)]
    have hrest : ∑ j ∈ Finset.univ.erase k, |(x - stdBasis k) j - y j| =
        ∑ j ∈ Finset.univ.erase k, |x j - y j| :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [sub_stdBasis_apply, ite_eq_right_iff.mpr fun he ↦ absurd he (Finset.ne_of_mem_erase hj)]
    rw [hrest, sub_stdBasis_apply, ite_eq_left_iff.mpr fun he ↦ absurd rfl he]
    rw [abs_of_nonneg (by omega), abs_of_pos (by omega)]; omega
  exact Int.ofNat.inj hcast

private lemma exists_decreasing_step_path {d : ℕ} {x y : Fin d → ℤ} (hyx : y ≤ x) :
    ∃ (n : ℕ) (z : Fin (n + 1) → (Fin d → ℤ)),
      z 0 = x ∧ z ⟨n, Nat.lt_succ_self n⟩ = y ∧
      (∀ k : Fin n, ∃ i : Fin d, z k.succ = z k.castSucc - stdBasis i) ∧
      (∀ k, z k ∈ Set.Icc y x) := by
  suffices hstrong : ∀ m : ℕ, ∀ x, y ≤ x → intL1Dist x y ≤ m →
      ∃ (n : ℕ) (z : Fin (n + 1) → (Fin d → ℤ)),
        z 0 = x ∧ z ⟨n, Nat.lt_succ_self n⟩ = y ∧
        (∀ k : Fin n, ∃ i : Fin d, z k.succ = z k.castSucc - stdBasis i) ∧
        (∀ k, z k ∈ Set.Icc y x) from hstrong (intL1Dist x y) x hyx le_rfl
  intro m; induction m with
  | zero =>
    intro x _ hd
    have hxy : x = y := intL1Dist_eq_zero_iff.mp (Nat.le_zero.mp hd); subst hxy
    exact ⟨0, fun _ ↦ x, rfl, rfl, fun k ↦ Fin.elim0 k, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  | succ m ih =>
    intro x hyx hd
    by_cases hxy : x = y
    · subst hxy
      exact ⟨0, fun _ ↦ x, rfl, rfl, fun k ↦ Fin.elim0 k, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
    · have hex : ∃ i : Fin d, y i < x i := by
        by_contra! hle; exact hxy (funext fun j ↦ le_antisymm (hle j) (hyx j))
      obtain ⟨i, hi⟩ := hex
      have hyx' : y ≤ x - stdBasis i := fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp; omega
        · simp [hj, hyx j]
      have hd' := intL1Dist_sub_stdBasis_of_gt' hi
      obtain ⟨n, w, hw0, hwn, hwstep, hwbox⟩ := ih (x - stdBasis i) hyx' (by omega)
      refine ⟨n + 1, Fin.cons x w, rfl,
        (Fin.cons_succ (α := fun _ ↦ Fin d → ℤ) x w ⟨n, Nat.lt_succ_self n⟩).trans hwn,
        fun k ↦ Fin.cases ⟨i, by simpa using hw0⟩ (fun k' ↦ by simpa using hwstep k') k,
        fun k ↦ Fin.cases ⟨hyx, le_rfl⟩
          (fun k' ↦ ⟨(hwbox k').1, (hwbox k').2.trans (sub_stdBasis_le x i)⟩) k⟩

/-- Discrete exit lemma along a coordinatewise decreasing path from `x ∈ S` to `y ∉ S`. -/
lemma exists_decreasing_exit {d : ℕ} {S : Set (Fin d → ℤ)} {x y : Fin d → ℤ}
    (hyx : y ≤ x) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ z ∈ Set.Icc y x, z ∈ S ∧ ∃ i : Fin d, z - stdBasis i ∈ Set.Icc y x ∧ z - stdBasis i ∉ S := by
  classical
  obtain ⟨n, w, hw0, hwn, hwstep, hwbox⟩ := exists_decreasing_step_path hyx
  have hex : ∃ m : ℕ, ∃ hm : m < n + 1, w ⟨m, hm⟩ ∉ S := ⟨n, Nat.lt_succ_self n, hwn ▸ hy⟩
  let m₀ := Nat.find hex
  obtain ⟨hm₀_lt, hm₀_out⟩ := Nat.find_spec hex
  have hm₀_pos : 0 < m₀ := by
    by_contra h0
    have hz : (⟨m₀, hm₀_lt⟩ : Fin (n + 1)) = 0 := by ext; simp; omega
    exact hm₀_out (hz ▸ hw0 ▸ hx)
  let k : Fin n := ⟨m₀ - 1, by omega⟩
  have hk_succ : k.succ = ⟨m₀, hm₀_lt⟩ := by ext; simp [k]; omega
  have hk_in : w k.castSucc ∈ S := by
    by_contra hout
    have hle : m₀ ≤ k.castSucc.val := Nat.find_min' hex ⟨k.castSucc.isLt, hout⟩
    simp only [Fin.val_castSucc, k] at hle; omega
  obtain ⟨i, hi⟩ := hwstep k
  refine ⟨w k.castSucc, hwbox k.castSucc, hk_in, i, ?_, ?_⟩
  · rw [← hi]; exact hwbox k.succ
  · rw [← hi, hk_succ]; exact hm₀_out

private lemma exists_selfAvoiding_path_of_isSolidAbove {d : ℕ} {S : Set (Fin d → ℤ)}
    (hS : IsSolidAbove S) {x y : Fin d → ℤ} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ (n : ℕ) (z : Fin (n + 1) → (Fin d → ℤ)),
      (∀ k, z k ∈ S) ∧ (∀ k, z k ∈ Set.Icc (x ⊓ y) (x ⊔ y)) ∧
      z 0 = x ∧ z ⟨n, Nat.lt_succ_self n⟩ = y ∧
      (∀ k : Fin n, (intLatticeGraph d).Adj (z k.castSucc) (z k.succ)) ∧
      Function.Injective z := by
  have hcompl : ∀ w, w ∈ S → -w ∈ (upperClosureZ (-Sᶜ))ᶜ := fun w hw ⟨u, hu, huw⟩ ↦
    hu (isSolidAbove_iff.mp hS w hw (-u) (le_neg.mp huw))
  obtain ⟨n, w, hwC, _, hwbox, hw0, hwn, hwadj, hwinj⟩ :=
    exists_selfAvoiding_path_compl_upperClosureZ (Λ := -Sᶜ)
      (hcompl x hx) (hcompl y hy)
  refine ⟨n, fun k ↦ -w k, fun k ↦ ?_, fun k ↦ ?_, by simp [hw0], by simp [hwn], fun k ↦ ?_,
    fun a b hab ↦ hwinj (neg_inj.mp hab)⟩
  · by_contra hnot
    exact hwC k ⟨w k, by simpa [Set.mem_neg] using hnot, le_rfl⟩
  · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have h := (hwbox k).2 i
      simp only [Pi.sup_apply, Pi.neg_apply, le_sup_iff] at h
      simp only [Pi.inf_apply, Pi.neg_apply, inf_le_iff]
      rcases h with h | h <;> [left; right] <;> omega
    · have h := (hwbox k).1 i
      simp only [Pi.inf_apply, Pi.neg_apply, inf_le_iff] at h
      simp only [Pi.sup_apply, Pi.neg_apply, le_sup_iff]
      rcases h with h | h <;> [left; right] <;> omega
  · have hadj := hwadj k
    rw [intLatticeGraph_adj_iff_intL1Dist_eq_one] at hadj ⊢
    simpa [intL1Dist_neg] using hadj

end BoxAndPathHelpers

/-! ### Box Boundaries, Interiors, and Relative Boundaries -/

section BoxBoundaries

/-- The boundary $\partial Q$ of a subset $Q \subseteq \mathbb{Z}^d$: sites in $Q$ adjacent to
$\mathbb{Z}^d \setminus Q$. -/
def boxBoundary {d : ℕ} (Q : Set (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {x ∈ Q | ∃ i : Fin d, x + stdBasis i ∉ Q ∨ x - stdBasis i ∉ Q}

lemma boxBoundary_def {d : ℕ} (Q : Set (Fin d → ℤ)) :
    boxBoundary Q = {x ∈ Q | ∃ i : Fin d, x + stdBasis i ∉ Q ∨ x - stdBasis i ∉ Q} := rfl

@[simp, grind =]
lemma mem_boxBoundary {d : ℕ} {Q : Set (Fin d → ℤ)} {x : Fin d → ℤ} :
    x ∈ boxBoundary Q ↔ x ∈ Q ∧ ∃ i : Fin d, x + stdBasis i ∉ Q ∨ x - stdBasis i ∉ Q := Iff.rfl

lemma boxBoundary_subset {d : ℕ} (Q : Set (Fin d → ℤ)) : boxBoundary Q ⊆ Q := fun _ hx ↦ hx.1

/-- The interior $Q^o = Q \setminus \partial Q$ of a subset $Q \subseteq \mathbb{Z}^d$. -/
def boxInterior {d : ℕ} (Q : Set (Fin d → ℤ)) : Set (Fin d → ℤ) := Q \ boxBoundary Q

lemma boxInterior_def {d : ℕ} (Q : Set (Fin d → ℤ)) : boxInterior Q = Q \ boxBoundary Q := rfl

lemma mem_boxInterior {d : ℕ} {Q : Set (Fin d → ℤ)} {x : Fin d → ℤ} :
    x ∈ boxInterior Q ↔ x ∈ Q ∧ ∀ i : Fin d, x + stdBasis i ∈ Q ∧ x - stdBasis i ∈ Q := by
  simp only [boxInterior_def, Set.mem_sdiff, mem_boxBoundary, not_and, not_exists, not_or, not_not]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, h hx⟩, fun ⟨hx, h⟩ ↦ ⟨hx, fun _ ↦ h⟩⟩

lemma boxInterior_subset {d : ℕ} (Q : Set (Fin d → ℤ)) : boxInterior Q ⊆ Q := Set.sdiff_subset

/-- Coordinate characterization of the interior of a box $[a, b]$. -/
theorem mem_boxInterior_Icc_iff {d : ℕ} {a b x : Fin d → ℤ} :
    x ∈ boxInterior (Set.Icc a b) ↔ ∀ i : Fin d, a i < x i ∧ x i < b i := by
  rw [mem_boxInterior]
  refine ⟨fun ⟨_, hall⟩ i ↦ ?_, fun h ↦ ⟨⟨fun i ↦ (h i).1.le, fun i ↦ (h i).2.le⟩, fun i ↦
    ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩⟩⟩
  · have hadd := (hall i).1.2 i; have hsub := (hall i).2.1 i
    simp only [add_stdBasis_apply, sub_stdBasis_apply, ↓reduceIte] at hadd hsub; omega
  all_goals
    by_cases hj : j = i
    · subst hj; simp; have := (h j).1; have := (h j).2; omega
    · simp [hj, (h j).1.le, (h j).2.le]

/-- Coordinate characterization of the boundary of a box $[a, b]$. -/
theorem mem_boxBoundary_Icc_iff {d : ℕ} {a b x : Fin d → ℤ} :
    x ∈ boxBoundary (Set.Icc a b) ↔ x ∈ Set.Icc a b ∧ ∃ i : Fin d, x i = a i ∨ x i = b i := by
  refine ⟨fun hx ↦ ⟨hx.1, by
    by_contra! hne
    exact (mem_boxInterior_Icc_iff.mpr fun i ↦
      ⟨lt_of_le_of_ne (hx.1.1 i) (Ne.symm (hne i).1),
        lt_of_le_of_ne (hx.1.2 i) (hne i).2⟩).2 hx⟩, ?_⟩
  rintro ⟨hx, i, ha | hb⟩
  · refine ⟨hx, i, Or.inr fun hmem ↦ ?_⟩
    have h := hmem.1 i; simp only [sub_stdBasis_apply, ↓reduceIte] at h; omega
  · refine ⟨hx, i, Or.inl fun hmem ↦ ?_⟩
    have h := hmem.2 i; simp only [add_stdBasis_apply, ↓reduceIte] at h; omega

/-- The relative boundary $\partial_R Q$ of $Q$ in $R$: sites in $Q$ adjacent to $R \setminus Q$. -/
def relBoundary {d : ℕ} (R Q : Set (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {x ∈ Q | ∃ i : Fin d, x + stdBasis i ∈ R \ Q ∨ x - stdBasis i ∈ R \ Q}

lemma relBoundary_def {d : ℕ} (R Q : Set (Fin d → ℤ)) :
    relBoundary R Q = {x ∈ Q | ∃ i : Fin d, x + stdBasis i ∈ R \ Q ∨ x - stdBasis i ∈ R \ Q} :=
  rfl

@[simp, grind =]
lemma mem_relBoundary {d : ℕ} {R Q : Set (Fin d → ℤ)} {x : Fin d → ℤ} :
    x ∈ relBoundary R Q ↔
      x ∈ Q ∧ ∃ i : Fin d, x + stdBasis i ∈ R \ Q ∨ x - stdBasis i ∈ R \ Q := Iff.rfl

lemma relBoundary_subset {d : ℕ} (R Q : Set (Fin d → ℤ)) : relBoundary R Q ⊆ Q := fun _ hx ↦ hx.1

/-- The relative interior $Q^{R:o} = Q \setminus \partial_R Q$ of $Q$ in $R$. -/
def relInterior {d : ℕ} (R Q : Set (Fin d → ℤ)) : Set (Fin d → ℤ) := Q \ relBoundary R Q

lemma relInterior_def {d : ℕ} (R Q : Set (Fin d → ℤ)) :
    relInterior R Q = Q \ relBoundary R Q := rfl

lemma mem_relInterior {d : ℕ} {R Q : Set (Fin d → ℤ)} {x : Fin d → ℤ} :
    x ∈ relInterior R Q ↔
      x ∈ Q ∧ ∀ i : Fin d,
        (x + stdBasis i ∈ R → x + stdBasis i ∈ Q) ∧
        (x - stdBasis i ∈ R → x - stdBasis i ∈ Q) := by
  simp only [relInterior_def, Set.mem_sdiff, mem_relBoundary, not_and, not_exists, not_or, not_not]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun i ↦ ⟨(h hx i).1, (h hx i).2⟩⟩,
    fun ⟨hx, h⟩ ↦ ⟨hx, fun _ i ↦ ⟨(h i).1, (h i).2⟩⟩⟩

lemma relInterior_subset {d : ℕ} (R Q : Set (Fin d → ℤ)) : relInterior R Q ⊆ Q := Set.sdiff_subset

/-- Coordinate characterization of the relative interior of a sub-box
$[a, b] \subseteq [a', b']$. -/
theorem mem_relInterior_Icc_iff {d : ℕ} {a b a' b' x : Fin d → ℤ}
    (hQR : Set.Icc a b ⊆ Set.Icc a' b') :
    x ∈ relInterior (Set.Icc a' b') (Set.Icc a b) ↔
      x ∈ Set.Icc a b ∧ ∀ i : Fin d, (a i < x i ∨ a i = a' i) ∧ (x i < b i ∨ b i = b' i) := by
  rw [mem_relInterior]
  constructor
  · intro ⟨hx, hall⟩
    refine ⟨hx, fun i ↦ ⟨?_, ?_⟩⟩
    · by_cases hlt : a i < x i
      · exact Or.inl hlt
      · right
        have hxa : x i = a i := le_antisymm (not_lt.mp hlt) (hx.1 i)
        have ha' : a' i ≤ a i := hxa ▸ (hQR hx).1 i
        by_contra hne
        have hsubR : x - stdBasis i ∈ Set.Icc a' b' := ⟨fun j ↦ by
          by_cases hj : j = i
          · subst hj; simp only [sub_stdBasis_apply, ↓reduceIte]; omega
          · simp only [sub_stdBasis_apply, hj, ↓reduceIte]; exact (hQR hx).1 j,
          (sub_stdBasis_le x i).trans (hQR hx).2⟩
        have h := ((hall i).2 hsubR).1 i
        simp only [sub_stdBasis_apply, ↓reduceIte] at h; omega
    · by_cases hlt : x i < b i
      · exact Or.inl hlt
      · right
        have hxb : x i = b i := le_antisymm (hx.2 i) (not_lt.mp hlt)
        have hb' : b i ≤ b' i := hxb ▸ (hQR hx).2 i
        by_contra hne
        have haddR : x + stdBasis i ∈ Set.Icc a' b' :=
          ⟨(hQR hx).1.trans (le_add_stdBasis x i), fun j ↦ by
            by_cases hj : j = i
            · subst hj; simp only [add_stdBasis_apply, ↓reduceIte]; omega
            · simp only [add_stdBasis_apply, hj, ↓reduceIte]; exact (hQR hx).2 j⟩
        have h := ((hall i).1 haddR).2 i
        simp only [add_stdBasis_apply, ↓reduceIte] at h; omega
  · intro ⟨hx, hall⟩
    refine ⟨hx, fun i ↦ ⟨fun haddR ↦ ⟨hx.1.trans (le_add_stdBasis x i), fun j ↦ ?_⟩,
      fun hsubR ↦ ⟨fun j ↦ ?_, (sub_stdBasis_le x i).trans hx.2⟩⟩⟩
    · by_cases hj : j = i
      · subst hj; simp only [add_stdBasis_apply, ↓reduceIte]
        have hR := haddR.2 j; simp only [add_stdBasis_apply, ↓reduceIte] at hR
        rcases (hall j).2 with hlt | heq <;> omega
      · simp only [add_stdBasis_apply, hj, ↓reduceIte]; exact hx.2 j
    · by_cases hj : j = i
      · subst hj; simp only [sub_stdBasis_apply, ↓reduceIte]
        have hR := hsubR.1 j; simp only [sub_stdBasis_apply, ↓reduceIte] at hR
        rcases (hall j).1 with hlt | heq <;> omega
      · simp only [sub_stdBasis_apply, hj, ↓reduceIte]; exact hx.1 j

end BoxBoundaries

/-! ### Local Terraces (`def:Qterrace`, `lem:plus_sets`, `lem:QQresults`) -/

section BoxTerraceBasics

/-- Definition `def:Qterrace`: a subset $\Delta \subseteq Q$ is a *$Q$-terrace* if
$\Delta = \Lambda \cap Q$ for some terrace $\Lambda \subseteq \mathbb{Z}^d$. -/
def IsBoxTerrace {d : ℕ} (Q Δ : Set (Fin d → ℤ)) : Prop :=
  ∃ Λ, IsTerrace Λ ∧ Δ = Λ ∩ Q

lemma isBoxTerrace_def {d : ℕ} (Q Δ : Set (Fin d → ℤ)) :
    IsBoxTerrace Q Δ ↔ ∃ Λ, IsTerrace Λ ∧ Δ = Λ ∩ Q := Iff.rfl

lemma IsBoxTerrace.subset {d : ℕ} {Q Δ : Set (Fin d → ℤ)} (hΔ : IsBoxTerrace Q Δ) : Δ ⊆ Q := by
  rcases hΔ with ⟨_, _, rfl⟩
  exact Set.inter_subset_right

private lemma coordSum_add_smul {d : ℕ} (y : Fin d → ℤ) (k : ℤ) (i : Fin d) :
    ∑ j : Fin d, (y + k • stdBasis i) j = (∑ j : Fin d, y j) + k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ y (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, (y + k • stdBasis i) j =
      ∑ j ∈ Finset.univ.erase i, y j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [add_smul_stdBasis_apply,
        ite_eq_right_iff.mpr fun he ↦ absurd he (Finset.ne_of_mem_erase hj)]
  rw [hrest, add_smul_stdBasis_apply, ite_eq_left_iff.mpr fun he ↦ absurd rfl he]
  omega

private lemma isGoodSet_coordSum_gt {d : ℕ} (s : ℤ) :
    IsGoodSet {z : Fin d → ℤ | s < ∑ j : Fin d, z j} := by
  refine ⟨fun y i ↦ ⟨s + 1 - ∑ j : Fin d, y j, ?_⟩,
    isSolidAbove_iff.mpr fun z hz w hzw ↦ lt_of_lt_of_le hz (Finset.sum_le_sum fun j _ ↦ hzw j),
    fun i y ↦ ⟨s + 1 - ∑ j : Fin d, y j, fun k hk ↦ ?_⟩⟩
  · change s < ∑ j : Fin d, (y + (s + 1 - ∑ l : Fin d, y l) • stdBasis i) j
    rw [coordSum_add_smul]; omega
  · change s < ∑ j : Fin d, (y + k • stdBasis i) j at hk
    rw [coordSum_add_smul] at hk; omega

/-- The empty set is a $Q$-terrace for every box $Q = [a, b]$. -/
theorem isBoxTerrace_empty {d : ℕ} (a b : Fin d → ℤ) :
    IsBoxTerrace (Set.Icc a b) ∅ := by
  let P : Set (Fin d → ℤ) := {z : Fin d → ℤ | ∑ j : Fin d, b j < ∑ j : Fin d, z j}
  have hP : IsGoodSet P := isGoodSet_coordSum_gt (∑ j : Fin d, b j)
  refine ⟨terraceOf P, ⟨P, hP, rfl⟩, ?_⟩
  ext x
  simp only [Set.mem_empty_iff_false, Set.mem_inter_iff, false_iff, not_and]
  intro hxT hxQ
  have hxP : x ∈ P := terraceOf_subset_of_isGoodSet hP hxT
  have hle : ∑ j : Fin d, x j ≤ ∑ j : Fin d, b j := Finset.sum_le_sum fun j _ ↦ hxQ.2 j
  exact not_lt_of_ge hle hxP

/-- Lemma `lem:plus_sets`: if $\Lambda$ is a terrace in positive dimension $d > 0$ and
$\Delta = \Lambda \cap [a, b]$ is nonempty, then $\Lambda_+ \cap [a, b] = \Delta_+ \cap [a, b]$. -/
theorem upperClosureZ_inter_Icc_eq {d : ℕ} [NeZero d] {a b : Fin d → ℤ} {Λ : Set (Fin d → ℤ)}
    (hΛ : IsTerrace Λ) (hne : (Λ ∩ Set.Icc a b).Nonempty) :
    upperClosureZ Λ ∩ Set.Icc a b = upperClosureZ (Λ ∩ Set.Icc a b) ∩ Set.Icc a b := by
  refine Set.Subset.antisymm ?_
    (Set.inter_subset_inter_left _ (upperClosureZ_mono Set.inter_subset_left))
  intro y ⟨hypos, hyQ⟩
  refine ⟨?_, hyQ⟩
  by_cases ha : a ∈ upperClosureZ Λ
  · obtain ⟨u, huΛ, huQ⟩ := hne
    have haΛ : a ∈ Λ := hΛ.Icc_subset_of_mem_upperClosureZ_of_mem ha huΛ ⟨le_rfl, huQ.1⟩
    exact ⟨a, ⟨haΛ, le_rfl, huQ.1.trans huQ.2⟩, hyQ.1⟩
  · obtain ⟨n, z, hz0, hzn, hzstep, hzbox⟩ := exists_decreasing_step_path hyQ.1
    have hadj : ∀ k : Fin n, (intLatticeGraph d).Adj (z k.castSucc) (z k.succ) := fun k ↦
      let ⟨i, hi⟩ := hzstep k; intLatticeGraph_adj_iff_exists_stdBasis.mpr ⟨i, Or.inr hi⟩
    obtain ⟨k, _, _, hkΛ, _⟩ :=
      hΛ.exists_exit_mem_terrace z hadj (hz0 ▸ hypos) (hzn ▸ ha)
    have hkQ : z k.castSucc ∈ Set.Icc a b :=
      ⟨(hzbox k.castSucc).1, (hzbox k.castSucc).2.trans hyQ.2⟩
    exact ⟨z k.castSucc, ⟨hkΛ, hkQ⟩, (hzbox k.castSucc).2⟩

/-- Lemma `lem:QQresults` part (i): the intersection of a decreasing sequence of $Q$-terraces in
a box $Q = [a, b]$ is a $Q$-terrace. -/
theorem isBoxTerrace_iInter_of_antitone {d : ℕ} {a b : Fin d → ℤ} {Δ : ℕ → Set (Fin d → ℤ)}
    (hT : ∀ s, IsBoxTerrace (Set.Icc a b) (Δ s)) (hanti : Antitone Δ) :
    IsBoxTerrace (Set.Icc a b) (⋂ s, Δ s) := by
  classical
  have hfin : ∀ s, (Δ s).Finite := fun s ↦ (finite_Icc_intVec a b).subset (hT s).subset
  have hex : ∃ m : ℕ, ∃ s : ℕ, (Δ s).ncard = m := ⟨(Δ 0).ncard, 0, rfl⟩
  obtain ⟨N, hN⟩ := Nat.find_spec hex
  have hEq : (⋂ s, Δ s) = Δ N := by
    refine Set.Subset.antisymm (Set.iInter_subset Δ N) (Set.subset_iInter fun s ↦ ?_)
    have hsub : Δ (max s N) ⊆ Δ N := hanti (le_max_right s N)
    have hle : (Δ N).ncard ≤ (Δ (max s N)).ncard := by
      rw [hN]; exact Nat.find_min' hex ⟨max s N, rfl⟩
    have heq : Δ (max s N) = Δ N := Set.eq_of_subset_of_ncard_le hsub hle (hfin N)
    exact heq ▸ hanti (le_max_left s N)
  rw [hEq]
  exact hT N

/-- Lemma `lem:QQresults` part (ii): between any two points $x, y$ of a $Q$-terrace $\Delta$ in a
box $Q = [a, b]$ ($d > 0$), there is a monotone path in $\Delta$ from $x$ to $y$ with strictly
increasing $\ell_1$ distance from $x$, strictly decreasing $\ell_1$ distance to $y$, steps in
`IsTerraceStep`, and coordinatewise monotonicity. -/
theorem IsBoxTerrace.exists_monotone_path {d : ℕ} [NeZero d] {a b : Fin d → ℤ}
    {Δ : Set (Fin d → ℤ)} (hΔ : IsBoxTerrace (Set.Icc a b) Δ)
    {x y : Fin d → ℤ} (hx : x ∈ Δ) (hy : y ∈ Δ) :
    ∃ (n : ℕ) (z : Fin (n + 1) → (Fin d → ℤ)),
      (∀ k, z k ∈ Δ) ∧ z 0 = x ∧ z ⟨n, Nat.lt_succ_self n⟩ = y ∧
      StrictMono (fun k ↦ intL1Dist x (z k)) ∧
      StrictAnti (fun k ↦ intL1Dist (z k) y) ∧
      (∀ k : Fin n, IsTerraceStep (z k.castSucc) (z k.succ)) ∧
      (∀ i : Fin d, Monotone (fun k ↦ z k i) ∨ Antitone (fun k ↦ z k i)) ∧
      (∀ k, z k ∈ Set.Icc (x ⊓ y) (x ⊔ y)) := by
  rcases hΔ with ⟨Λ, hΛ, rfl⟩
  obtain ⟨n, z, hzΛ, hz0, hzn, hinc, hdec, hstep, hcoord, hbox⟩ :=
    hΛ.exists_monotone_path hx.1 hy.1
  refine ⟨n, z, fun k ↦ ⟨hzΛ k, le_trans (le_inf hx.2.1 hy.2.1) (hbox k).1,
    le_trans (hbox k).2 (sup_le hx.2.2 hy.2.2)⟩, hz0, hzn, hinc, hdec, hstep, hcoord, hbox⟩

/-- For any $Q$-terrace $\Delta$ in a box $Q = [a, b]$ ($d > 0$), the set
$\Delta_+ \setminus \Delta$ is solid above in all of $\mathbb{Z}^d$. -/
theorem IsBoxTerrace.isSolidAbove_upperClosureZ_diff {d : ℕ} [NeZero d] {a b : Fin d → ℤ}
    {Δ : Set (Fin d → ℤ)} (hΔ : IsBoxTerrace (Set.Icc a b) Δ) :
    IsSolidAbove (upperClosureZ Δ \ Δ) := by
  rcases hΔ with ⟨Λ, hΛ, rfl⟩
  rw [isSolidAbove_iff]
  intro z ⟨⟨u, hu, huz⟩, hznot⟩ w hzw
  refine ⟨⟨u, hu, huz.trans hzw⟩, fun hw ↦ hznot ?_⟩
  have hzQ : z ∈ Set.Icc a b := ⟨hu.2.1.trans huz, hzw.trans hw.2.2⟩
  have hzΛ : z ∈ Λ :=
    hΛ.Icc_subset_of_mem_upperClosureZ_of_mem ⟨u, hu.1, huz⟩ hw.1 ⟨le_rfl, hzw⟩
  exact ⟨hzΛ, hzQ⟩

/-- Lemma `lem:QQresults` part (iii), first case: if $x, y \in (\Delta_+)^c$, there is a
self-avoiding nearest-neighbor path from $x$ to $y$ in $(\Delta_+)^c \cap [x \sqcap y, x \sqcup y]$
(disjoint from $\Delta$, and staying in $[a, b]$ whenever $x, y \in [a, b]$). -/
theorem exists_selfAvoiding_path_compl_upperClosureZ_in_Icc {d : ℕ} {a b : Fin d → ℤ}
    {Δ : Set (Fin d → ℤ)} {x y : Fin d → ℤ}
    (hx : x ∈ (upperClosureZ Δ)ᶜ) (hy : y ∈ (upperClosureZ Δ)ᶜ) :
    ∃ (n : ℕ) (z : Fin (n + 1) → (Fin d → ℤ)),
      (∀ k, z k ∈ (upperClosureZ Δ)ᶜ) ∧ (∀ k, z k ∉ Δ) ∧
      (∀ k, z k ∈ Set.Icc (x ⊓ y) (x ⊔ y)) ∧
      (x ∈ Set.Icc a b → y ∈ Set.Icc a b → ∀ k, z k ∈ Set.Icc a b) ∧
      z 0 = x ∧ z ⟨n, Nat.lt_succ_self n⟩ = y ∧
      (∀ k : Fin n, (intLatticeGraph d).Adj (z k.castSucc) (z k.succ)) ∧
      Function.Injective z := by
  obtain ⟨n, z, hcompl, hnot, hbox, hz0, hzn, hadj, hinj⟩ :=
    exists_selfAvoiding_path_compl_upperClosureZ hx hy
  exact ⟨n, z, hcompl, hnot, hbox,
    fun hxQ hyQ k ↦ ⟨(le_inf hxQ.1 hyQ.1).trans (hbox k).1, (hbox k).2.trans (sup_le hxQ.2 hyQ.2)⟩,
    hz0, hzn, hadj, hinj⟩

/-- Lemma `lem:QQresults` part (iii), second case: if $\Delta$ is a $Q$-terrace in $Q = [a, b]$
($d > 0$) and $x, y \in \Delta_+ \setminus \Delta$, there is a self-avoiding nearest-neighbor path
from $x$ to $y$ in $(\Delta_+ \setminus \Delta) \cap [x \sqcap y, x \sqcup y]$ (disjoint from
$\Delta$, and staying in $[a, b]$ whenever $x, y \in [a, b]$). -/
theorem IsBoxTerrace.exists_selfAvoiding_path_upperClosureZ_diff {d : ℕ} [NeZero d]
    {a b : Fin d → ℤ} {Δ : Set (Fin d → ℤ)} (hΔ : IsBoxTerrace (Set.Icc a b) Δ)
    {x y : Fin d → ℤ} (hx : x ∈ upperClosureZ Δ \ Δ) (hy : y ∈ upperClosureZ Δ \ Δ) :
    ∃ (n : ℕ) (z : Fin (n + 1) → (Fin d → ℤ)),
      (∀ k, z k ∈ upperClosureZ Δ \ Δ) ∧ (∀ k, z k ∉ Δ) ∧
      (∀ k, z k ∈ Set.Icc (x ⊓ y) (x ⊔ y)) ∧
      (x ∈ Set.Icc a b → y ∈ Set.Icc a b → ∀ k, z k ∈ Set.Icc a b) ∧
      z 0 = x ∧ z ⟨n, Nat.lt_succ_self n⟩ = y ∧
      (∀ k : Fin n, (intLatticeGraph d).Adj (z k.castSucc) (z k.succ)) ∧
      Function.Injective z := by
  obtain ⟨n, z, hmem, hbox, hz0, hzn, hadj, hinj⟩ :=
    exists_selfAvoiding_path_of_isSolidAbove hΔ.isSolidAbove_upperClosureZ_diff hx hy
  exact ⟨n, z, hmem, fun k ↦ (hmem k).2, hbox,
    fun hxQ hyQ k ↦ ⟨(le_inf hxQ.1 hyQ.1).trans (hbox k).1, (hbox k).2.trans (sup_le hxQ.2 hyQ.2)⟩,
    hz0, hzn, hadj, hinj⟩

end BoxTerraceBasics

/-! ### $Q$-Solid-Above Sets and Local Terraces $\lambda_A^Q$ (`lem:Qsolid`, `lem:QL`,
`lem:Qterraceproperties`, `lem:QterracepropertiesB`, `rem:lambdacubed`) -/

section BoxSolidAboveAndTerraceOf

/-- A subset $A \subseteq Q$ is *$Q$-solid above* if $A_+ \cap Q = A$. -/
def IsBoxSolidAbove {d : ℕ} (Q A : Set (Fin d → ℤ)) : Prop :=
  A ⊆ Q ∧ upperClosureZ A ∩ Q = A

lemma isBoxSolidAbove_def {d : ℕ} (Q A : Set (Fin d → ℤ)) :
    IsBoxSolidAbove Q A ↔ A ⊆ Q ∧ upperClosureZ A ∩ Q = A := Iff.rfl

lemma isBoxSolidAbove_iff {d : ℕ} {Q A : Set (Fin d → ℤ)} :
    IsBoxSolidAbove Q A ↔ A ⊆ Q ∧ ∀ z ∈ A, ∀ y ∈ Q, z ≤ y → y ∈ A := by
  refine ⟨fun ⟨hsub, heq⟩ ↦ ⟨hsub, fun z hz y hy hzy ↦ heq ▸ ⟨⟨z, hz, hzy⟩, hy⟩⟩,
    fun ⟨hsub, hcl⟩ ↦ ⟨hsub, Set.Subset.antisymm (fun y ⟨⟨z, hz, hzy⟩, hy⟩ ↦ hcl z hz y hy hzy)
      (fun y hy ↦ ⟨subset_upperClosureZ A hy, hsub hy⟩)⟩⟩

/-- Lemma `lem:Qsolid`: if $B$ is solid above, then $B \cap Q$ is $Q$-solid above. -/
theorem IsSolidAbove.isBoxSolidAbove_inter {d : ℕ} {B Q : Set (Fin d → ℤ)} (hB : IsSolidAbove B) :
    IsBoxSolidAbove Q (B ∩ Q) :=
  isBoxSolidAbove_iff.mpr ⟨Set.inter_subset_right,
    fun _ hz _ hy hzy ↦ ⟨isSolidAbove_iff.mp hB _ hz.1 _ hzy, hy⟩⟩

/-- Lemma `lem:QL`: if $\Delta$ is a $Q$-terrace in a box $Q = [a, b]$ ($d > 0$), then
$(Q \cap \Delta_+) \setminus \Delta$ is $Q$-solid above. -/
theorem IsBoxTerrace.isBoxSolidAbove_inter_upperClosureZ_diff {d : ℕ} [NeZero d]
    {a b : Fin d → ℤ} {Δ : Set (Fin d → ℤ)} (hΔ : IsBoxTerrace (Set.Icc a b) Δ) :
    IsBoxSolidAbove (Set.Icc a b) ((Set.Icc a b ∩ upperClosureZ Δ) \ Δ) := by
  have heq : (Set.Icc a b ∩ upperClosureZ Δ) \ Δ = (upperClosureZ Δ \ Δ) ∩ Set.Icc a b := by
    ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
  rw [heq]
  exact hΔ.isSolidAbove_upperClosureZ_diff.isBoxSolidAbove_inter

/-- The local terrace $\lambda_A^Q = \{x \in A \mid \exists i,\; x - e_i \in Q \setminus A\}$
associated with a subset $A \subseteq Q$. -/
def boxTerraceOf {d : ℕ} (Q A : Set (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {x ∈ A | ∃ i : Fin d, x - stdBasis i ∈ Q \ A}

lemma boxTerraceOf_def {d : ℕ} (Q A : Set (Fin d → ℤ)) :
    boxTerraceOf Q A = {x ∈ A | ∃ i : Fin d, x - stdBasis i ∈ Q \ A} := rfl

@[simp, grind =]
lemma mem_boxTerraceOf {d : ℕ} {Q A : Set (Fin d → ℤ)} {x : Fin d → ℤ} :
    x ∈ boxTerraceOf Q A ↔ x ∈ A ∧ ∃ i : Fin d, x - stdBasis i ∈ Q \ A := Iff.rfl

lemma boxTerraceOf_subset {d : ℕ} (Q A : Set (Fin d → ℤ)) : boxTerraceOf Q A ⊆ A := fun _ hx ↦ hx.1

/-- Lemma `lem:Qterraceproperties` part (i): if $A$ is $Q$-solid above in $Q = [a, b]$ and
$A \ne Q$, then $(\lambda_A^Q)_+ = A_+$. -/
theorem upperClosureZ_boxTerraceOf {d : ℕ} {a b : Fin d → ℤ} {A : Set (Fin d → ℤ)}
    (hA : IsBoxSolidAbove (Set.Icc a b) A) (hne : A ≠ Set.Icc a b) :
    upperClosureZ (boxTerraceOf (Set.Icc a b) A) = upperClosureZ A := by
  refine Set.Subset.antisymm (upperClosureZ_mono (boxTerraceOf_subset _ _)) ?_
  intro x ⟨y, hyA, hyx⟩
  have ha_not : a ∉ A := by
    intro haA
    apply hne
    exact Set.Subset.antisymm hA.1 fun z hzQ ↦ (isBoxSolidAbove_iff.mp hA).2 a haA z hzQ hzQ.1
  have hyQ : y ∈ Set.Icc a b := hA.1 hyA
  obtain ⟨z, hzbox, hzA, i, hsub_box, hsub_not⟩ := exists_decreasing_exit hyQ.1 hyA ha_not
  have hsubQ : z - stdBasis i ∈ Set.Icc a b := ⟨hsub_box.1, hsub_box.2.trans hyQ.2⟩
  exact ⟨z, ⟨hzA, i, hsubQ, hsub_not⟩, hzbox.2.trans hyx⟩

/-- Lemma `lem:Qterraceproperties` part (ii): if $A$ is $Q$-solid above in a box $Q = [a, b]$,
then $\lambda_A^Q$ is a $Q$-terrace. -/
theorem isBoxTerrace_boxTerraceOf {d : ℕ} {a b : Fin d → ℤ} {A : Set (Fin d → ℤ)}
    (hA : IsBoxSolidAbove (Set.Icc a b) A) :
    IsBoxTerrace (Set.Icc a b) (boxTerraceOf (Set.Icc a b) A) := by
  let Q := Set.Icc a b
  let B : Set (Fin d → ℤ) := {u | ∃ x ∈ A, ∃ i : Fin d, u = x - stdBasis i ∧ u ∉ Q}
  have hBout : upperClosureZ B ∩ Q ⊆ A := by
    rintro y ⟨⟨u, ⟨x, hxA, i, rfl, hnotQ⟩, huy⟩, hyQ⟩
    have hxQ : x ∈ Q := hA.1 hxA
    have hxi : x i = a i := by
      by_contra hne
      have hgt : a i < x i := lt_of_le_of_ne (hxQ.1 i) (Ne.symm hne)
      refine hnotQ ⟨fun j ↦ ?_, (sub_stdBasis_le x i).trans hxQ.2⟩
      by_cases hj : j = i
      · subst hj; simp only [sub_stdBasis_apply, ↓reduceIte]; omega
      · simp only [sub_stdBasis_apply, hj, ↓reduceIte]; exact hxQ.1 j
    have hxy : x ≤ y := fun j ↦ by
      by_cases hj : j = i
      · subst hj; rw [hxi]; exact hyQ.1 j
      · have h := huy j; simp only [sub_stdBasis_apply, hj, ↓reduceIte] at h; exact h
    exact (isBoxSolidAbove_iff.mp hA).2 x hxA y hyQ hxy
  let P : Set (Fin d → ℤ) := {z : Fin d → ℤ | ∑ j : Fin d, b j < ∑ j : Fin d, z j}
  have hP : IsGoodSet P := isGoodSet_coordSum_gt (∑ j : Fin d, b j)
  have hPQ : P ∩ Q = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxP hxQ
    exact not_lt_of_ge (Finset.sum_le_sum fun j _ ↦ hxQ.2 j) hxP
  have hAbdd : IsBddBelowZ (upperClosureZ A) := fun i y ↦
    ⟨a i - y i, fun k ⟨z, hzA, hzy⟩ ↦ by
      have h : z i ≤ (y + k • stdBasis i) i := hzy i
      simp only [add_smul_stdBasis_apply, ↓reduceIte] at h
      have haz : a i ≤ z i := (hA.1 hzA).1 i; omega⟩
  have hBbdd : IsBddBelowZ (upperClosureZ B) := fun i y ↦
    ⟨a i - 1 - y i, fun k hk ↦ by
      rcases hk with ⟨u, ⟨x, hxA, j, rfl, _⟩, huy⟩
      have h : (x - stdBasis j) i ≤ (y + k • stdBasis i) i := huy i
      simp only [add_smul_stdBasis_apply, ↓reduceIte] at h
      have hax : a i ≤ x i := (hA.1 hxA).1 i
      by_cases hij : i = j
      · subst hij; simp only [sub_stdBasis_apply, ↓reduceIte] at h; omega
      · simp only [sub_stdBasis_apply, hij, ↓reduceIte] at h; omega⟩
  let C : Set (Fin d → ℤ) := P ∪ upperClosureZ A ∪ upperClosureZ B
  have hC : IsGoodSet C :=
    ⟨hP.isSaturated.mono (Set.subset_union_left.trans Set.subset_union_left),
      (hP.isSolidAbove.union (isSolidAbove_upperClosureZ A)).union (isSolidAbove_upperClosureZ B),
      (hP.isBddBelowZ.union hAbdd).union hBbdd⟩
  have hCQ : C ∩ Q = A := by
    refine Set.Subset.antisymm ?_
      (fun x hxA ↦ ⟨Or.inl (Or.inr (subset_upperClosureZ A hxA)), hA.1 hxA⟩)
    rintro x ⟨(hxP | hxA) | hxB, hxQ⟩
    · exfalso; have : x ∈ P ∩ Q := ⟨hxP, hxQ⟩; rw [hPQ] at this; exact this
    · exact hA.2 ▸ ⟨hxA, hxQ⟩
    · exact hBout ⟨hxB, hxQ⟩
  refine ⟨terraceOf C, ⟨C, hC, rfl⟩, ?_⟩
  ext x
  rw [mem_boxTerraceOf, Set.mem_inter_iff, mem_terraceOf_iff_of_isGoodSet hC]
  constructor
  · rintro ⟨hxA, i, hsubQ, hsubNotA⟩
    have hxCQ : x ∈ C ∩ Q := hCQ.symm ▸ hxA
    refine ⟨⟨hxCQ.1, i, fun hsubC ↦ hsubNotA (hCQ ▸ ⟨hsubC, hsubQ⟩)⟩, hxCQ.2⟩
  · rintro ⟨⟨hxC, i, hsubNotC⟩, hxQ⟩
    have hxA : x ∈ A := hCQ ▸ ⟨hxC, hxQ⟩
    refine ⟨hxA, i, ?_, fun hsubA ↦ hsubNotC (Or.inl (Or.inr (subset_upperClosureZ A hsubA)))⟩
    by_contra hsubNotQ
    exact hsubNotC (Or.inr (subset_upperClosureZ B ⟨x, hxA, i, rfl, hsubNotQ⟩))

/-- Lemma `lem:QterracepropertiesB` part (i)(a): for a $Q$-terrace $\Delta$ in $Q = [a, b]$
($d > 0$), $\lambda_{\Delta_+ \cap Q}^Q \subseteq \Delta$. -/
theorem boxTerraceOf_upperClosureZ_inter_subset {d : ℕ} [NeZero d] {a b : Fin d → ℤ}
    {Δ : Set (Fin d → ℤ)} (hΔ : IsBoxTerrace (Set.Icc a b) Δ) :
    boxTerraceOf (Set.Icc a b) (upperClosureZ Δ ∩ Set.Icc a b) ⊆ Δ := by
  by_cases hempty : Δ = ∅
  · subst hempty; simp [boxTerraceOf]
  · rcases hΔ with ⟨Λ, hΛ, rfl⟩
    have hne : (Λ ∩ Set.Icc a b).Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
    have hplus := upperClosureZ_inter_Icc_eq hΛ hne
    intro x ⟨hxpos, i, hsubQ, hsubNot⟩
    rw [← hplus] at hxpos hsubNot
    have hxΛ : x ∈ Λ := hΛ.mem_iff_mem_upperClosureZ_and_exists_sub_notMem.mpr
      ⟨hxpos.1, i, fun h ↦ hsubNot ⟨h, hsubQ⟩⟩
    exact ⟨hxΛ, hxpos.2⟩

/-- Lemma `lem:QterracepropertiesB` part (i)(b): for a $Q$-terrace $\Delta$ in $Q = [a, b]$
($d > 0$), $\Delta \setminus \lambda_{\Delta_+ \cap Q}^Q \subseteq \partial Q$. -/
theorem diff_boxTerraceOf_upperClosureZ_inter_subset_boxBoundary {d : ℕ} [NeZero d]
    {a b : Fin d → ℤ} {Δ : Set (Fin d → ℤ)} (hΔ : IsBoxTerrace (Set.Icc a b) Δ) :
    Δ \ boxTerraceOf (Set.Icc a b) (upperClosureZ Δ ∩ Set.Icc a b) ⊆
      boxBoundary (Set.Icc a b) := by
  rcases hΔ with ⟨Λ, hΛ, rfl⟩
  intro x ⟨hx, hxnot⟩
  have hne : (Λ ∩ Set.Icc a b).Nonempty := ⟨x, hx⟩
  have hplus := upperClosureZ_inter_Icc_eq hΛ hne
  obtain ⟨i, hi⟩ := hΛ.exists_sub_stdBasis_notMem_upperClosureZ hx.1
  refine ⟨hx.2, i, Or.inr fun hsubQ ↦ hxnot ?_⟩
  refine ⟨⟨subset_upperClosureZ _ hx, hx.2⟩, i, hsubQ, fun hsub ↦ ?_⟩
  rw [← hplus] at hsub
  exact hi hsub.1

/-- Lemma `lem:QterracepropertiesB` part (ii): for a $Q$-terrace $\Delta$ in $Q = [a, b]$ with
$Q \not\subseteq \Delta_+$, the reduced terrace $\bar{\Delta} = \lambda_{\Delta_+ \cap Q}^Q$
satisfies $\bar{\Delta}_+ = \Delta_+$ (and hence $\bar{\Delta}_+ \cap Q = \Delta_+ \cap Q$). -/
theorem upperClosureZ_boxTerraceOf_upperClosureZ_inter {d : ℕ} {a b : Fin d → ℤ}
    {Δ : Set (Fin d → ℤ)} (hΔ : IsBoxTerrace (Set.Icc a b) Δ)
    (hnot : ¬ Set.Icc a b ⊆ upperClosureZ Δ) :
    upperClosureZ (boxTerraceOf (Set.Icc a b) (upperClosureZ Δ ∩ Set.Icc a b)) =
      upperClosureZ Δ := by
  have hA : IsBoxSolidAbove (Set.Icc a b) (upperClosureZ Δ ∩ Set.Icc a b) :=
    (isSolidAbove_upperClosureZ Δ).isBoxSolidAbove_inter
  have hAne : upperClosureZ Δ ∩ Set.Icc a b ≠ Set.Icc a b := fun heq ↦
    hnot fun z hz ↦ (show z ∈ upperClosureZ Δ ∩ Set.Icc a b by rw [heq]; exact hz).1
  rw [upperClosureZ_boxTerraceOf hA hAne]
  refine Set.Subset.antisymm ?_
    (upperClosureZ_mono fun z hz ↦ ⟨subset_upperClosureZ Δ hz, hΔ.subset hz⟩)
  calc upperClosureZ (upperClosureZ Δ ∩ Set.Icc a b)
      ⊆ upperClosureZ (upperClosureZ Δ) := upperClosureZ_mono Set.inter_subset_left
    _ = upperClosureZ Δ := upperClosureZ_idem Δ

/-- Remark `rem:lambdacubed`: if $\Delta$ is a $Q$-terrace in $Q = [a, b]$ with
$Q \not\subseteq \Delta_+$ and $\Delta' = \lambda_{\Delta_+ \cap Q}^Q$, then
$\Delta' = \lambda_{\Delta'_+ \cap Q}^Q$. -/
theorem boxTerraceOf_upperClosureZ_inter_idem {d : ℕ} {a b : Fin d → ℤ} {Δ : Set (Fin d → ℤ)}
    (hΔ : IsBoxTerrace (Set.Icc a b) Δ) (hnot : ¬ Set.Icc a b ⊆ upperClosureZ Δ) :
    let Δ' := boxTerraceOf (Set.Icc a b) (upperClosureZ Δ ∩ Set.Icc a b)
    Δ' = boxTerraceOf (Set.Icc a b) (upperClosureZ Δ' ∩ Set.Icc a b) := by
  intro Δ'
  rw [upperClosureZ_boxTerraceOf_upperClosureZ_inter hΔ hnot]

end BoxSolidAboveAndTerraceOf

/-! ### Corner Removal, Local Push-Up, and Local Terrace Interior
(`lem:Qsolidlower`, `Qpushupdef`, `HQ`, `lem:Qterraceconsequences`, `rem:pushup_subset`) -/

section BoxPushUpAndInterior

/-- Lemma `lem:Qsolidlower`: removing a corner $z$ from a $Q$-solid-above subset $G$ of a box
$Q = [a, b]$ yields a $Q$-solid-above set $G \setminus \{z\}$. -/
theorem IsBoxSolidAbove.sdiff_singleton_of_corner {d : ℕ} {a b : Fin d → ℤ}
    {G : Set (Fin d → ℤ)} {z : Fin d → ℤ} (hG : IsBoxSolidAbove (Set.Icc a b) G)
    (hz : z ∈ G ∧ ∀ i : Fin d, z - stdBasis i ∉ G) :
    IsBoxSolidAbove (Set.Icc a b) (G \ {z}) := by
  rw [isBoxSolidAbove_iff]
  refine ⟨Set.sdiff_subset.trans hG.1, fun x ⟨hxG, hxne⟩ y hyQ hxy ↦
    ⟨(isBoxSolidAbove_iff.mp hG).2 x hxG y hyQ hxy, fun hyz ↦ ?_⟩⟩
  rw [Set.mem_singleton_iff] at hyz; subst hyz
  have hex : ∃ i : Fin d, x i < y i := by
    by_contra! hle
    exact hxne (funext fun i ↦ le_antisymm (hxy i) (hle i))
  obtain ⟨i, hi⟩ := hex
  have hle : x ≤ y - stdBasis i := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp only [sub_stdBasis_apply, ↓reduceIte]; omega
    · simp only [sub_stdBasis_apply, hj, ↓reduceIte]; exact hxy j
  have hsubQ : y - stdBasis i ∈ Set.Icc a b :=
    ⟨(hG.1 hxG).1.trans hle, (sub_stdBasis_le y i).trans (hG.1 hz.1).2⟩
  exact hz.2 i ((isBoxSolidAbove_iff.mp hG).2 x hxG _ hsubQ hle)

/-- Equation `Qpushupdef`: the $Q$-terrace $\Delta_{(\uparrow z)}^Q =
\lambda_{(Q \cap \Delta_+) \setminus \{z\}}^Q$ resulting from pushing up $z$. -/
def boxPushUp {d : ℕ} (Q Δ : Set (Fin d → ℤ)) (z : Fin d → ℤ) : Set (Fin d → ℤ) :=
  boxTerraceOf Q ((Q ∩ upperClosureZ Δ) \ {z})

lemma boxPushUp_def {d : ℕ} (Q Δ : Set (Fin d → ℤ)) (z : Fin d → ℤ) :
    boxPushUp Q Δ z = boxTerraceOf Q ((Q ∩ upperClosureZ Δ) \ {z}) := rfl

/-- A corner of `boxTerraceOf Q G` for a `Q`-solid-above set `G` is a corner of `G`. -/
lemma corner_of_boxTerraceOf_is_corner {d : ℕ} {a b : Fin d → ℤ} {G : Set (Fin d → ℤ)}
    {z : Fin d → ℤ} (hG : IsBoxSolidAbove (Set.Icc a b) G)
    (hz : z ∈ boxTerraceOf (Set.Icc a b) G ∧
      ∀ i : Fin d, z - stdBasis i ∉ boxTerraceOf (Set.Icc a b) G) :
    z ∈ G ∧ ∀ i : Fin d, z - stdBasis i ∉ G := by
  refine ⟨hz.1.1, fun i hsubG ↦ ?_⟩
  obtain ⟨j, hjQ, hjNotG⟩ := hz.1.2
  have hij : i ≠ j := fun h ↦ hjNotG (h ▸ hsubG)
  have hwQ : z - stdBasis i - stdBasis j ∈ Set.Icc a b := by
    refine ⟨fun k ↦ ?_, (sub_stdBasis_le _ j).trans ((sub_stdBasis_le z i).trans (hG.1 hz.1.1).2)⟩
    by_cases hki : k = i
    · subst hki; have hi := (hG.1 hsubG).1 k
      simp only [Pi.sub_apply, stdBasis_apply, ↓reduceIte, hij, sub_zero] at hi ⊢; exact hi
    · by_cases hkj : k = j
      · subst hkj; have hj := hjQ.1 k
        simp only [Pi.sub_apply, stdBasis_apply, ↓reduceIte, hki, sub_zero] at hj ⊢; exact hj
      · simp only [Pi.sub_apply, stdBasis_apply, hki, hkj, ↓reduceIte, sub_zero]
        exact (hG.1 hz.1.1).1 k
  have hwNotG : z - stdBasis i - stdBasis j ∉ G := fun hwG ↦
    hjNotG ((isBoxSolidAbove_iff.mp hG).2 _ hwG _ hjQ
      (by rw [sub_right_comm]; exact sub_stdBasis_le (z - stdBasis j) i))
  exact hz.2 i ⟨hsubG, j, hwQ, hwNotG⟩

/-- Pushing up a corner $z$ of a $Q$-terrace $\Delta$ in $Q = [a, b]$ ($d > 0$) produces a
$Q$-terrace. -/
theorem isBoxTerrace_boxPushUp {d : ℕ} [NeZero d] {a b : Fin d → ℤ} {Δ : Set (Fin d → ℤ)}
    {z : Fin d → ℤ} (hΔ : IsBoxTerrace (Set.Icc a b) Δ)
    (hz : z ∈ Δ ∧ ∀ i : Fin d, z - stdBasis i ∉ Δ) :
    IsBoxTerrace (Set.Icc a b) (boxPushUp (Set.Icc a b) Δ z) := by
  have hQpos : IsBoxSolidAbove (Set.Icc a b) (Set.Icc a b ∩ upperClosureZ Δ) := by
    rw [Set.inter_comm]; exact (isSolidAbove_upperClosureZ Δ).isBoxSolidAbove_inter
  have hz_corner : z ∈ Set.Icc a b ∩ upperClosureZ Δ ∧
      ∀ i : Fin d, z - stdBasis i ∉ Set.Icc a b ∩ upperClosureZ Δ := by
    refine ⟨⟨hΔ.subset hz.1, subset_upperClosureZ Δ hz.1⟩, fun i hsub ↦ ?_⟩
    have hdiff : z - stdBasis i ∈ upperClosureZ Δ \ Δ := ⟨hsub.2, hz.2 i⟩
    exact (isSolidAbove_iff.mp hΔ.isSolidAbove_upperClosureZ_diff _ hdiff z
      (sub_stdBasis_le z i)).2 hz.1
  exact isBoxTerrace_boxTerraceOf (hQpos.sdiff_singleton_of_corner hz_corner)

/-- Equation `HQ`: the local terrace interior
$H_\Delta^Q = \{x \in \Delta \mid \forall i,\; x + e_i \in \Delta \lor x + e_i \notin Q\}$. -/
def boxTerraceInterior {d : ℕ} (Q Δ : Set (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {x ∈ Δ | ∀ i : Fin d, x + stdBasis i ∈ Δ ∨ x + stdBasis i ∉ Q}

lemma boxTerraceInterior_def {d : ℕ} (Q Δ : Set (Fin d → ℤ)) :
    boxTerraceInterior Q Δ =
      {x ∈ Δ | ∀ i : Fin d, x + stdBasis i ∈ Δ ∨ x + stdBasis i ∉ Q} := rfl

@[simp, grind =]
lemma mem_boxTerraceInterior {d : ℕ} {Q Δ : Set (Fin d → ℤ)} {x : Fin d → ℤ} :
    x ∈ boxTerraceInterior Q Δ ↔
      x ∈ Δ ∧ ∀ i : Fin d, x + stdBasis i ∈ Δ ∨ x + stdBasis i ∉ Q := Iff.rfl

/-- Compatibility between the local interior $H_{\Lambda \cap Q}^Q$ and global interior
$H_\Lambda$ on $Q^o$: $H_{\Lambda \cap Q}^Q \cap Q^o = H_\Lambda \cap Q^o$. -/
theorem boxTerraceInterior_inter_boxInterior_eq {d : ℕ} (Q Λ : Set (Fin d → ℤ)) :
    boxTerraceInterior Q (Λ ∩ Q) ∩ boxInterior Q = terraceInterior Λ ∩ boxInterior Q := by
  ext x
  simp only [Set.mem_inter_iff, mem_boxTerraceInterior, mem_terraceInterior, mem_boxInterior]
  constructor
  · rintro ⟨⟨⟨hxΛ, _⟩, hall⟩, hxQ, hnbr⟩
    refine ⟨⟨hxΛ, fun i ↦ ?_⟩, hxQ, hnbr⟩
    rcases hall i with ⟨h, _⟩ | hnot
    · exact h
    · exact absurd (hnbr i).1 hnot
  · rintro ⟨⟨hxΛ, hall⟩, hxQ, hnbr⟩
    exact ⟨⟨⟨hxΛ, hxQ⟩, fun i ↦ Or.inl ⟨hall i, (hnbr i).1⟩⟩, hxQ, hnbr⟩

/-- Lemma `lem:Qterraceconsequences` part (i): if $z \in H_\Delta^Q$ for a $Q$-terrace $\Delta$ in
a box $Q = [a, b]$ ($d > 0$), then either $z$ is a corner of $\Delta$ or $z - e_i \in H_\Delta^Q$
for some $i$. -/
theorem IsBoxTerrace.corner_or_exists_sub_mem_boxTerraceInterior {d : ℕ} [NeZero d]
    {a b : Fin d → ℤ} {Δ : Set (Fin d → ℤ)} {z : Fin d → ℤ}
    (hΔ : IsBoxTerrace (Set.Icc a b) Δ) (hz : z ∈ boxTerraceInterior (Set.Icc a b) Δ) :
    (z ∈ Δ ∧ ∀ i : Fin d, z - stdBasis i ∉ Δ) ∨
      ∃ i : Fin d, z - stdBasis i ∈ boxTerraceInterior (Set.Icc a b) Δ := by
  by_cases hcor : ∀ i : Fin d, z - stdBasis i ∉ Δ
  · exact Or.inl ⟨hz.1, hcor⟩
  · push Not at hcor
    obtain ⟨i, hi⟩ := hcor
    refine Or.inr ⟨i, hi, fun j ↦ ?_⟩
    by_cases hmem : z - stdBasis i + stdBasis j ∈ Δ
    · exact Or.inl hmem
    · right
      intro hQ
      have hij : i ≠ j := by
        rintro rfl; exact hmem (by convert hz.1 using 1; abel)
      have hzQ : z ∈ Set.Icc a b := hΔ.subset hz.1
      have hzjQ : z + stdBasis j ∈ Set.Icc a b := by
        refine ⟨hzQ.1.trans (le_add_stdBasis z j), fun k ↦ ?_⟩
        by_cases hkj : k = j
        · subst hkj
          have hk := hQ.2 k
          simp only [add_stdBasis_apply, sub_stdBasis_apply, ↓reduceIte, hij.symm] at hk ⊢
          exact hk
        · simp only [add_stdBasis_apply, hkj, ↓reduceIte]; exact hzQ.2 k
      have hpos : z - stdBasis i + stdBasis j ∈ upperClosureZ Δ \ Δ :=
        ⟨⟨z - stdBasis i, hi, le_add_stdBasis _ j⟩, hmem⟩
      have hle : z - stdBasis i + stdBasis j ≤ z + stdBasis j :=
        add_le_add_left (sub_stdBasis_le z i) _
      have hzj_diff := isSolidAbove_iff.mp hΔ.isSolidAbove_upperClosureZ_diff _ hpos _ hle
      rcases hz.2 j with hzjΔ | hzjNotQ
      · exact hzj_diff.2 hzjΔ
      · exact hzjNotQ hzjQ

/-- For a $Q$-solid-above set $G \ne Q$ in a box $Q = [a, b]$, pushing up $z$ from
$\lambda_G^Q$ equals $\lambda_{G \setminus \{z\}}^Q$. -/
theorem boxPushUp_boxTerraceOf_eq {d : ℕ} {a b : Fin d → ℤ} {G : Set (Fin d → ℤ)}
    (hG : IsBoxSolidAbove (Set.Icc a b) G) (hne : G ≠ Set.Icc a b) (z : Fin d → ℤ) :
    boxPushUp (Set.Icc a b) (boxTerraceOf (Set.Icc a b) G) z =
      boxTerraceOf (Set.Icc a b) (G \ {z}) := by
  rw [boxPushUp_def, upperClosureZ_boxTerraceOf hG hne, Set.inter_comm, hG.2]

/-- Lemma `lem:Qterraceconsequences` part (ii): if $G$ is $Q$-solid above in $Q = [a, b]$,
$\Delta = \lambda_G^Q$, and $z$ is a corner of $\Delta$, then
$\Delta \setminus \{z\} \subseteq \Delta_{(\uparrow z)}^Q \subseteq
Q \cap ((\Delta \setminus \{z\}) \cup \{z + e_j \mid j\}) \subseteq Q \cap \Delta_+$. -/
theorem boxPushUp_sandwich {d : ℕ} {a b : Fin d → ℤ} {G : Set (Fin d → ℤ)} {z : Fin d → ℤ}
    (hG : IsBoxSolidAbove (Set.Icc a b) G)
    (hz : z ∈ boxTerraceOf (Set.Icc a b) G ∧
      ∀ i : Fin d, z - stdBasis i ∉ boxTerraceOf (Set.Icc a b) G) :
    let Q := Set.Icc a b
    let Δ := boxTerraceOf Q G
    Δ \ {z} ⊆ boxPushUp Q Δ z ∧
    boxPushUp Q Δ z ⊆ Q ∩ ((Δ \ {z}) ∪ {w | ∃ j : Fin d, w = z + stdBasis j}) ∧
    Q ∩ ((Δ \ {z}) ∪ {w | ∃ j : Fin d, w = z + stdBasis j}) ⊆ Q ∩ upperClosureZ Δ := by
  intro Q Δ
  have hGne : G ≠ Q := by
    rintro rfl
    obtain ⟨_, i, hiQ, hiNot⟩ := hz.1
    exact hiNot hiQ
  have hpush : boxPushUp Q Δ z = boxTerraceOf Q (G \ {z}) := boxPushUp_boxTerraceOf_eq hG hGne z
  refine ⟨?_, ?_, ?_⟩
  · rw [hpush]
    intro x ⟨⟨hxG, i, hiQ, hiNotG⟩, hxne⟩
    exact ⟨⟨hxG, hxne⟩, i, hiQ, fun h ↦ hiNotG h.1⟩
  · rw [hpush]
    intro x ⟨⟨hxG, hxne⟩, i, hiQ, hiNot⟩
    refine ⟨hG.1 hxG, ?_⟩
    by_cases hsubG : x - stdBasis i ∈ G
    · have hsubz : x - stdBasis i = z := by
        by_contra hne; exact hiNot ⟨hsubG, hne⟩
      exact Or.inr ⟨i, by rw [← hsubz]; abel⟩
    · exact Or.inl ⟨⟨hxG, i, hiQ, hsubG⟩, hxne⟩
  · rintro x ⟨hxQ, ⟨hxΔ, _⟩ | ⟨j, rfl⟩⟩
    · exact ⟨hxQ, subset_upperClosureZ Δ hxΔ⟩
    · exact ⟨hxQ, z, hz.1, le_add_stdBasis z j⟩

/-- Remark `rem:pushup_subset`: in the setting of `boxPushUp_sandwich`,
$(\Delta_{(\uparrow z)}^Q)_+ \subseteq \Delta_+$. -/
theorem upperClosureZ_boxPushUp_subset {d : ℕ} {a b : Fin d → ℤ} {G : Set (Fin d → ℤ)}
    {z : Fin d → ℤ} (hG : IsBoxSolidAbove (Set.Icc a b) G)
    (hz : z ∈ boxTerraceOf (Set.Icc a b) G ∧
      ∀ i : Fin d, z - stdBasis i ∉ boxTerraceOf (Set.Icc a b) G) :
    upperClosureZ (boxPushUp (Set.Icc a b) (boxTerraceOf (Set.Icc a b) G) z) ⊆
      upperClosureZ (boxTerraceOf (Set.Icc a b) G) := by
  have h := boxPushUp_sandwich hG hz
  calc upperClosureZ (boxPushUp (Set.Icc a b) (boxTerraceOf (Set.Icc a b) G) z)
      ⊆ upperClosureZ (upperClosureZ (boxTerraceOf (Set.Icc a b) G)) :=
        upperClosureZ_mono (h.2.1.trans (h.2.2.trans Set.inter_subset_right))
    _ = upperClosureZ (boxTerraceOf (Set.Icc a b) G) := upperClosureZ_idem _

/-- Lemma `lem:Qterraceconsequences` part (iii): if $G$ is $Q$-solid above in $Q = [a, b]$,
$\Delta = \lambda_G^Q$, and $z$ is a corner of $\Delta$ lying in $H_\Delta^Q$, then
$\Delta_{(\uparrow z)}^Q = \Delta \setminus \{z\}$. -/
theorem boxPushUp_eq_sdiff_singleton_of_mem_boxTerraceInterior {d : ℕ} {a b : Fin d → ℤ}
    {G : Set (Fin d → ℤ)} {z : Fin d → ℤ} (hG : IsBoxSolidAbove (Set.Icc a b) G)
    (hz : z ∈ boxTerraceOf (Set.Icc a b) G ∧
      ∀ i : Fin d, z - stdBasis i ∉ boxTerraceOf (Set.Icc a b) G)
    (hzH : z ∈ boxTerraceInterior (Set.Icc a b) (boxTerraceOf (Set.Icc a b) G)) :
    boxPushUp (Set.Icc a b) (boxTerraceOf (Set.Icc a b) G) z =
      boxTerraceOf (Set.Icc a b) G \ {z} := by
  have hsand := boxPushUp_sandwich hG hz
  refine Set.Subset.antisymm (fun x hx ↦ ?_) hsand.1
  obtain ⟨hxQ, hxΔ | ⟨j, rfl⟩⟩ := hsand.2.1 hx
  · exact hxΔ
  · refine ⟨(hzH.2 j).resolve_right (not_not.mpr hxQ), fun heq ↦ ?_⟩
    have := congr_fun heq j
    simp only [add_stdBasis_apply, ↓reduceIte] at this
    omega

end BoxPushUpAndInterior

end Papers.arxiv_2208_13115
