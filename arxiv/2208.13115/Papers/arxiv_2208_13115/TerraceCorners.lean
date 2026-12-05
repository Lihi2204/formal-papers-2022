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

public import Papers.arxiv_2208_13115.TerraceBasic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Pi
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Logic.Encodable.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Corners of Terraces and Irreducible Sub-Terraces

This module formalizes Section 2.2 (Corners) of Holmes and Salisbury, *Percolation of terraces,
and enhancements for the orthant model* (`arXiv:2208.13115`): corners of subsets and terraces in
$\mathbb{Z}^d$, the pushing-up operation $\Lambda_{(\uparrow z)}$, descent in the terrace
interior $H_\Lambda$, and the existence of an irreducible sub-terrace $\Lambda' \subseteq \Lambda$
for every terrace $\Lambda$ in positive dimension $d > 0$.

## Main declarations

- `Papers.«arxiv-2208.13115».IsCorner`,
  `Papers.«arxiv-2208.13115».IsCorner.sub_stdBasis_notMem_upperClosureZ`:
  corner predicate for subsets of $\mathbb{Z}^d$ and its upper-closure consequence on terraces.
- `Papers.«arxiv-2208.13115».IsTerrace.isGoodSet_upperClosureZ_diff_singleton`,
  `Papers.«arxiv-2208.13115».pushUp`, `Papers.«arxiv-2208.13115».IsTerrace.isTerrace_pushUp`,
  `Papers.«arxiv-2208.13115».IsTerrace.upperClosureZ_pushUp`,
  `Papers.«arxiv-2208.13115».IsTerrace.diff_singleton_subset_pushUp`,
  `Papers.«arxiv-2208.13115».IsTerrace.pushUp_subset_diff_union_posNeighbors`:
  pushing up a corner of a terrace (`pushingup`).
- `Papers.«arxiv-2208.13115».IsTerrace.isCorner_or_exists_sub_mem_terraceInterior`:
  every point of the terrace interior $H_\Lambda$ is either a corner or has a lower neighbor
  $x - e_i \in H_\Lambda$ (`lem:weird`).
- `Papers.«arxiv-2208.13115».IsTerrace.pushUp_eq_diff_singleton_of_mem_terraceInterior`,
  `Papers.«arxiv-2208.13115».IsTerrace.isTerrace_diff_singleton_of_mem_terraceInterior`,
  `Papers.«arxiv-2208.13115».IsTerrace.exists_irreducibleTerrace_subset`:
  pushing up an interior corner deletes only that point, and every terrace contains an irreducible
  terrace (`lem:irreducible`).
- `Papers.«arxiv-2208.13115».pushUp_reducibleWitness_eq_shiftedDiagHyperplane`,
  `Papers.«arxiv-2208.13115».pushUp_diagHyperplane_zero`:
  concrete non-vacuity checks in $\mathbb{Z}^2$.

## Source correspondence

- `Enhancements_Final.tex` (`arXiv:2208.13115`, Section 2.2, lines 376–459):
  - Corner definition (line 377): `IsCorner`.
  - `\label{pushingup}` and $\Lambda_{(\uparrow z)}$:
    `IsTerrace.isGoodSet_upperClosureZ_diff_singleton`, `pushUp`,
    `IsTerrace.isTerrace_pushUp`, `IsTerrace.upperClosureZ_pushUp`,
    `IsTerrace.diff_singleton_subset_pushUp`,
    `IsTerrace.pushUp_subset_diff_union_posNeighbors`.
  - `\label{lem:weird}`: `IsTerrace.isCorner_or_exists_sub_mem_terraceInterior`.
  - `\label{lem:irreducible}`: `IsTerrace.pushUp_eq_diff_singleton_of_mem_terraceInterior`,
    `IsTerrace.isTerrace_diff_singleton_of_mem_terraceInterior`,
    `IsTerrace.exists_irreducibleTerrace_subset`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_13115

/-! ### Corners of Lattice Subsets and Terraces -/

section Corners

/-- A point $z \in \mathbb{Z}^d$ is a *corner* of $C \subseteq \mathbb{Z}^d$ if $z \in C$ and
$z - e_i \notin C$ for every $i : \mathrm{Fin}\,d$. -/
def IsCorner {d : ℕ} (C : Set (Fin d → ℤ)) (z : Fin d → ℤ) : Prop :=
  z ∈ C ∧ ∀ i : Fin d, z - stdBasis i ∉ C

lemma isCorner_def {d : ℕ} (C : Set (Fin d → ℤ)) (z : Fin d → ℤ) :
    IsCorner C z ↔ z ∈ C ∧ ∀ i : Fin d, z - stdBasis i ∉ C := Iff.rfl

lemma IsCorner.mem {d : ℕ} {C : Set (Fin d → ℤ)} {z : Fin d → ℤ} (h : IsCorner C z) :
    z ∈ C := h.1

lemma IsCorner.sub_stdBasis_notMem {d : ℕ} {C : Set (Fin d → ℤ)} {z : Fin d → ℤ}
    (h : IsCorner C z) (i : Fin d) : z - stdBasis i ∉ C := h.2 i

/-- If $z$ is a corner of a terrace $\Lambda$ in positive dimension $d > 0$, then
$z - e_i \notin \Lambda_+$ for every $i : \mathrm{Fin}\,d$. -/
theorem IsCorner.sub_stdBasis_notMem_upperClosureZ {d : ℕ} [NeZero d] {Λ : Set (Fin d → ℤ)}
    {z : Fin d → ℤ} (hz : IsCorner Λ z) (hΛ : IsTerrace Λ) (i : Fin d) :
    z - stdBasis i ∉ upperClosureZ Λ := by
  intro hmem
  have hdiff : z - stdBasis i ∈ upperClosureZ Λ \ Λ := ⟨hmem, hz.sub_stdBasis_notMem i⟩
  have hzdiff :=
    isSolidAbove_iff.mp hΛ.isSolidAbove_upperClosureZ_diff _ hdiff z (sub_stdBasis_le z i)
  exact hzdiff.2 hz.mem

end Corners

/-! ### Pushing Up a Corner (`pushingup`) -/

section PushingUp

/-- Part (i) of `pushingup`: if $\Lambda$ is a terrace in positive dimension $d > 0$ with a corner
at $z$, then $\Lambda_+ \setminus \{z\}$ is good. -/
theorem IsTerrace.isGoodSet_upperClosureZ_diff_singleton {d : ℕ} [NeZero d]
    {Λ : Set (Fin d → ℤ)} (hΛ : IsTerrace Λ) {z : Fin d → ℤ} (hz : IsCorner Λ z) :
    IsGoodSet (upperClosureZ Λ \ {z}) := by
  have hgood := hΛ.isGoodSet_upperClosureZ
  refine ⟨?_, ?_, hgood.isBddBelowZ.mono Set.sdiff_subset⟩
  · intro y i
    obtain ⟨k, hk⟩ := hgood.isSaturated y i
    by_cases hkz : y + k • stdBasis i = z
    · refine ⟨k + 1, ?_, ?_⟩
      · have hrew : y + (k + 1) • stdBasis i = z + stdBasis i := by
          rw [add_zsmul, one_zsmul, ← add_assoc, hkz]
        rw [hrew]
        exact isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Λ) z
          (subset_upperClosureZ Λ hz.mem) _ (le_add_stdBasis z i)
      · intro heq
        have hrew : y + (k + 1) • stdBasis i = z + stdBasis i := by
          rw [add_zsmul, one_zsmul, ← add_assoc, hkz]
        rw [Set.mem_singleton_iff, hrew] at heq
        have hi := congr_fun heq i
        simp only [add_stdBasis_apply, ↓reduceIte] at hi
        omega
    · exact ⟨k, hk, hkz⟩
  · rw [isSolidAbove_iff]
    intro x ⟨hxpos, hxne⟩ y hxy
    refine ⟨isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Λ) x hxpos y hxy, ?_⟩
    rintro rfl
    have hex : ∃ i : Fin d, x i < y i := by
      by_contra! hle
      exact hxne (funext fun j ↦ le_antisymm (hxy j) (hle j))
    obtain ⟨i, hi⟩ := hex
    have hle : x ≤ y - stdBasis i := fun j ↦ by
      by_cases hj : j = i
      · subst hj; rw [sub_stdBasis_apply]; simp; omega
      · rw [sub_stdBasis_apply, ite_eq_right (fun h ↦ absurd h hj)]; exact hxy j
    exact hz.sub_stdBasis_notMem_upperClosureZ hΛ i
      (isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Λ) x hxpos _ hle)

/-- The terrace $\Lambda_{(\uparrow z)} = \lambda_{\Lambda_+ \setminus \{z\}}$ obtained by pushing
up a corner $z$ of $\Lambda$. -/
def pushUp {d : ℕ} (Λ : Set (Fin d → ℤ)) (z : Fin d → ℤ) : Set (Fin d → ℤ) :=
  terraceOf (upperClosureZ Λ \ {z})

lemma pushUp_def {d : ℕ} (Λ : Set (Fin d → ℤ)) (z : Fin d → ℤ) :
    pushUp Λ z = terraceOf (upperClosureZ Λ \ {z}) := rfl

/-- Pushing up a corner $z$ of a terrace $\Lambda$ in positive dimension $d > 0$ produces a
terrace $\Lambda_{(\uparrow z)}$. -/
theorem IsTerrace.isTerrace_pushUp {d : ℕ} [NeZero d] {Λ : Set (Fin d → ℤ)}
    (hΛ : IsTerrace Λ) {z : Fin d → ℤ} (hz : IsCorner Λ z) :
    IsTerrace (pushUp Λ z) :=
  ⟨upperClosureZ Λ \ {z}, hΛ.isGoodSet_upperClosureZ_diff_singleton hz, rfl⟩

/-- Pushing up a corner $z$ of a terrace $\Lambda$ in positive dimension $d > 0$ removes $z$ from
the upper closure: $(\Lambda_{(\uparrow z)})_+ = \Lambda_+ \setminus \{z\}$. -/
theorem IsTerrace.upperClosureZ_pushUp {d : ℕ} [NeZero d] {Λ : Set (Fin d → ℤ)}
    (hΛ : IsTerrace Λ) {z : Fin d → ℤ} (hz : IsCorner Λ z) :
    upperClosureZ (pushUp Λ z) = upperClosureZ Λ \ {z} :=
  (IsTerrace.eq_upperClosureZ_of_eq_terraceOf
    (hΛ.isGoodSet_upperClosureZ_diff_singleton hz) rfl).symm

/-- First inclusion of `pushingup` (ii): $\Lambda \setminus \{z\} \subseteq \Lambda_{(\uparrow z)}$
whenever $z$ is a corner of a terrace $\Lambda$ in positive dimension $d > 0$. -/
theorem IsTerrace.diff_singleton_subset_pushUp {d : ℕ} [NeZero d] {Λ : Set (Fin d → ℤ)}
    (hΛ : IsTerrace Λ) {z : Fin d → ℤ} (hz : IsCorner Λ z) :
    Λ \ {z} ⊆ pushUp Λ z := by
  intro x ⟨hxΛ, hxz⟩
  rw [pushUp_def, mem_terraceOf_iff_of_isGoodSet (hΛ.isGoodSet_upperClosureZ_diff_singleton hz)]
  obtain ⟨i, hi⟩ := hΛ.exists_sub_stdBasis_notMem_upperClosureZ hxΛ
  exact ⟨⟨subset_upperClosureZ Λ hxΛ, hxz⟩, i, fun hmem ↦ hi hmem.1⟩

/-- Second inclusion of `pushingup` (ii): for a corner $z$ of a terrace $\Lambda$ in positive
dimension $d > 0$, $\Lambda_{(\uparrow z)}$ is contained in
$(\Lambda \setminus \{z\}) \cup \{z + e_j \mid j : \mathrm{Fin}\,d\}$. -/
theorem IsTerrace.pushUp_subset_diff_union_posNeighbors {d : ℕ} [NeZero d] {Λ : Set (Fin d → ℤ)}
    (hΛ : IsTerrace Λ) {z : Fin d → ℤ} (hz : IsCorner Λ z) :
    pushUp Λ z ⊆ (Λ \ {z}) ∪ {w | ∃ j : Fin d, w = z + stdBasis j} := by
  intro x hx
  have hgood := hΛ.isGoodSet_upperClosureZ_diff_singleton hz
  rw [pushUp_def, mem_terraceOf_iff_of_isGoodSet hgood] at hx
  obtain ⟨⟨hxpos, hxz⟩, j, hj⟩ := hx
  by_cases hsub : x - stdBasis j ∈ upperClosureZ Λ
  · right
    have heq : x - stdBasis j = z := by
      by_contra hne
      exact hj ⟨hsub, hne⟩
    exact ⟨j, by rw [← heq]; abel⟩
  · left
    exact ⟨hΛ.mem_iff_mem_upperClosureZ_and_exists_sub_notMem.mpr ⟨hxpos, j, hsub⟩, hxz⟩

end PushingUp

/-! ### Terrace Interior Descent (`lem:weird`) and Irreducible Sub-Terraces (`lem:irreducible`) -/

section InteriorAndIrreducibility

/-- Lemma `lem:weird`: if $\Lambda$ is a terrace in positive dimension $d > 0$ and
$x \in H_\Lambda$, then either $x$ is a corner of $\Lambda$ or $x - e_i \in H_\Lambda$ for some
$i : \mathrm{Fin}\,d$. -/
theorem IsTerrace.isCorner_or_exists_sub_mem_terraceInterior {d : ℕ} [NeZero d]
    {Λ : Set (Fin d → ℤ)} (hΛ : IsTerrace Λ) {x : Fin d → ℤ} (hx : x ∈ terraceInterior Λ) :
    IsCorner Λ x ∨ ∃ i : Fin d, x - stdBasis i ∈ terraceInterior Λ := by
  by_cases hcorner : IsCorner Λ x
  · exact Or.inl hcorner
  · right
    rw [isCorner_def] at hcorner
    push Not at hcorner
    obtain ⟨i, hi⟩ := hcorner hx.1
    refine ⟨i, hi, fun j ↦ ?_⟩
    exact hΛ.Icc_subset_of_mem_upperClosureZ_of_mem (subset_upperClosureZ Λ hi) (hx.2 j)
      ⟨le_add_stdBasis (x - stdBasis i) j, add_le_add_left (sub_stdBasis_le x i) (stdBasis j)⟩

/-- Part (i) of `lem:irreducible`: if $x \in H_\Lambda$ is a corner of a terrace $\Lambda$ in
positive dimension $d > 0$, then $\Lambda_{(\uparrow x)} = \Lambda \setminus \{x\}$. -/
theorem IsTerrace.pushUp_eq_diff_singleton_of_mem_terraceInterior {d : ℕ} [NeZero d]
    {Λ : Set (Fin d → ℤ)} (hΛ : IsTerrace Λ) {x : Fin d → ℤ}
    (hx : x ∈ terraceInterior Λ) (hcorner : IsCorner Λ x) :
    pushUp Λ x = Λ \ {x} := by
  refine Set.Subset.antisymm ?_ (hΛ.diff_singleton_subset_pushUp hcorner)
  intro w hw
  rcases hΛ.pushUp_subset_diff_union_posNeighbors hcorner hw with hdiff | ⟨j, rfl⟩
  · exact hdiff
  · refine ⟨hx.2 j, fun heq ↦ ?_⟩
    rw [Set.mem_singleton_iff] at heq
    have hj := congr_fun heq j
    simp only [add_stdBasis_apply, ↓reduceIte] at hj
    omega

/-- Corollary of `lem:irreducible` (i): removing a corner $x \in H_\Lambda$ from a terrace
$\Lambda$ in positive dimension $d > 0$ yields a terrace $\Lambda \setminus \{x\}$. -/
theorem IsTerrace.isTerrace_diff_singleton_of_mem_terraceInterior {d : ℕ} [NeZero d]
    {Λ : Set (Fin d → ℤ)} (hΛ : IsTerrace Λ) {x : Fin d → ℤ}
    (hx : x ∈ terraceInterior Λ) (hcorner : IsCorner Λ x) :
    IsTerrace (Λ \ {x}) := by
  rw [← hΛ.pushUp_eq_diff_singleton_of_mem_terraceInterior hx hcorner]
  exact hΛ.isTerrace_pushUp hcorner

private lemma terraceInterior_mono {d : ℕ} {A B : Set (Fin d → ℤ)} (hAB : A ⊆ B) :
    terraceInterior A ⊆ terraceInterior B :=
  fun _ ⟨hx, hadd⟩ ↦ ⟨hAB hx, fun i ↦ hAB (hadd i)⟩

private lemma exists_corner_mem_terraceInterior_le {d : ℕ} [NeZero d]
    {Λ : Set (Fin d → ℤ)} (hΛ : IsTerrace Λ) {x : Fin d → ℤ} (hx : x ∈ terraceInterior Λ) :
    ∃ y ∈ terraceInterior Λ, IsCorner Λ y ∧ y ≤ x := by
  let S : Set (Fin d → ℤ) := terraceInterior Λ ∩ lowerCone x
  have hS_fin : S.Finite :=
    (hΛ.finite_upperClosureZ_inter_lowerCone x).subset fun z hz ↦
      ⟨subset_upperClosureZ Λ hz.1.1, hz.2⟩
  have hS_ne : S.Nonempty := ⟨x, hx, mem_lowerCone.mpr le_rfl⟩
  obtain ⟨y, ⟨hy_int, hy_le⟩, hy_min⟩ :=
    Set.exists_min_image S (fun z ↦ ∑ j : Fin d, z j) hS_fin hS_ne
  rcases hΛ.isCorner_or_exists_sub_mem_terraceInterior hy_int with hcorner | ⟨i, hi⟩
  · exact ⟨y, hy_int, hcorner, hy_le⟩
  · exfalso
    have hsub_mem : y - stdBasis i ∈ S := ⟨hi, (sub_stdBasis_le y i).trans hy_le⟩
    have hle_sum : ∑ j : Fin d, y j ≤ ∑ j : Fin d, (y - stdBasis i) j := hy_min _ hsub_mem
    have hsum_sub : ∑ j : Fin d, (y - stdBasis i) j = (∑ j : Fin d, y j) - 1 := by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, stdBasis_apply, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    omega

private noncomputable def removeMinInteriorCorner {d : ℕ} [NeZero d]
    (T : Set (Fin d → ℤ)) : Set (Fin d → ℤ) := by
  classical
  exact if h : IsTerrace T ∧ (terraceInterior T).Nonempty then
    let hne : ∃ k : ℕ, ∃ z ∈ terraceInterior T, Encodable.encode z = k :=
      let ⟨z, hz⟩ := h.2; ⟨Encodable.encode z, z, hz, rfl⟩
    let x := Classical.choose (Nat.find_spec hne)
    have hx : x ∈ terraceInterior T := (Classical.choose_spec (Nat.find_spec hne)).1
    let y := Classical.choose (exists_corner_mem_terraceInterior_le h.1 hx)
    T \ {y}
  else T

private lemma removeMinInteriorCorner_subset {d : ℕ} [NeZero d] (T : Set (Fin d → ℤ)) :
    removeMinInteriorCorner T ⊆ T := by
  classical
  unfold removeMinInteriorCorner
  split_ifs
  · exact Set.sdiff_subset
  · exact Set.Subset.rfl

private lemma isTerrace_removeMinInteriorCorner {d : ℕ} [NeZero d] {T : Set (Fin d → ℤ)}
    (hT : IsTerrace T) : IsTerrace (removeMinInteriorCorner T) := by
  classical
  unfold removeMinInteriorCorner
  split_ifs with h
  · have hne : ∃ k : ℕ, ∃ z ∈ terraceInterior T, Encodable.encode z = k :=
      let ⟨z, hz⟩ := h.2; ⟨Encodable.encode z, z, hz, rfl⟩
    have hx : Classical.choose (Nat.find_spec hne) ∈ terraceInterior T :=
      (Classical.choose_spec (Nat.find_spec hne)).1
    have hy := Classical.choose_spec (exists_corner_mem_terraceInterior_le h.1 hx)
    exact hT.isTerrace_diff_singleton_of_mem_terraceInterior hy.1 hy.2.1
  · exact hT

private lemma removeMinInteriorCorner_spec_of_min {d : ℕ} [NeZero d] {T : Set (Fin d → ℤ)}
    (hT : IsTerrace T) {x : Fin d → ℤ} (hx : x ∈ terraceInterior T)
    (hmin : ∀ z ∈ terraceInterior T, Encodable.encode x ≤ Encodable.encode z) :
    ∃ y ∈ T, y ≤ x ∧ removeMinInteriorCorner T = T \ {y} := by
  classical
  have h : IsTerrace T ∧ (terraceInterior T).Nonempty := ⟨hT, ⟨x, hx⟩⟩
  have hne : ∃ k : ℕ, ∃ z ∈ terraceInterior T, Encodable.encode z = k :=
    ⟨Encodable.encode x, x, hx, rfl⟩
  let x₀ := Classical.choose (Nat.find_spec hne)
  have hx₀ : x₀ ∈ terraceInterior T ∧ Encodable.encode x₀ = Nat.find hne :=
    Classical.choose_spec (Nat.find_spec hne)
  have hx₀_eq : x₀ = x := by
    apply Encodable.encode_injective
    have hle1 : Encodable.encode x₀ ≤ Encodable.encode x :=
      hx₀.2.le.trans (Nat.find_min' hne ⟨x, hx, rfl⟩)
    have hle2 : Encodable.encode x ≤ Encodable.encode x₀ := hmin x₀ hx₀.1
    exact le_antisymm hle1 hle2
  have hy := Classical.choose_spec (exists_corner_mem_terraceInterior_le h.1 hx₀.1)
  refine ⟨Classical.choose (exists_corner_mem_terraceInterior_le h.1 hx₀.1),
    hy.1.1, hy.2.2.trans hx₀_eq.le, ?_⟩
  unfold removeMinInteriorCorner
  exact dite_eq_left h

/-- Part (ii) of `lem:irreducible`: every terrace $\Lambda$ in positive dimension $d > 0$ contains
an irreducible terrace $\Lambda' \subseteq \Lambda$. -/
theorem IsTerrace.exists_irreducibleTerrace_subset {d : ℕ} [NeZero d]
    {Λ : Set (Fin d → ℤ)} (hΛ : IsTerrace Λ) :
    ∃ Λ' : Set (Fin d → ℤ), IsIrreducibleTerrace Λ' ∧ Λ' ⊆ Λ := by
  classical
  let seq : ℕ → Set (Fin d → ℤ) := fun n ↦ Nat.rec Λ (fun _ T ↦ removeMinInteriorCorner T) n
  have hseq_zero : seq 0 = Λ := rfl
  have hseq_succ : ∀ n, seq (n + 1) = removeMinInteriorCorner (seq n) := fun _ ↦ rfl
  have hanti : Antitone seq :=
    antitone_nat_of_succ_le fun n ↦ removeMinInteriorCorner_subset (seq n)
  have hterrace : ∀ n, IsTerrace (seq n) := fun n ↦ by
    induction n with
    | zero => exact hΛ
    | succ n ih => exact isTerrace_removeMinInteriorCorner ih
  have heventual : ∀ k : ℕ, ∃ N : ℕ, ∀ z : Fin d → ℤ,
      Encodable.encode z < k → z ∉ terraceInterior (seq N) := by
    intro k
    induction k with
    | zero => exact ⟨0, fun _ hlt ↦ absurd hlt (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨N₀, hN₀⟩ := ih
      by_cases hex : ∃ x : Fin d → ℤ, Encodable.encode x = k
      · obtain ⟨x, hx_enc⟩ := hex
        have hx_gone : ∃ N ≥ N₀, x ∉ terraceInterior (seq N) := by
          by_contra! hall
          have hstep : ∀ m : ℕ, ∃ y ∈ seq (N₀ + m), y ≤ x ∧
              seq (N₀ + m + 1) = seq (N₀ + m) \ {y} := by
            intro m
            have hx_in : x ∈ terraceInterior (seq (N₀ + m)) := hall (N₀ + m) (Nat.le_add_right N₀ m)
            have hmin : ∀ z ∈ terraceInterior (seq (N₀ + m)),
                Encodable.encode x ≤ Encodable.encode z := by
              intro z hz
              have hz₀ : z ∈ terraceInterior (seq N₀) :=
                terraceInterior_mono (hanti (Nat.le_add_right N₀ m)) hz
              by_contra! hlt
              exact hN₀ z (hx_enc ▸ hlt) hz₀
            exact removeMinInteriorCorner_spec_of_min (hterrace (N₀ + m)) hx_in hmin
          choose y hy_mem hy_le hy_eq using hstep
          have hinj : Function.Injective y := by
            intro m₁ m₂ heq
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have hsub : seq (N₀ + m₂) ⊆ seq (N₀ + m₁ + 1) :=
                hanti (show N₀ + m₁ + 1 ≤ N₀ + m₂ by omega)
              have hmem1 : y m₂ ∈ seq (N₀ + m₁ + 1) := hsub (hy_mem m₂)
              rw [hy_eq m₁, Set.mem_sdiff, Set.mem_singleton_iff] at hmem1
              exact hmem1.2 heq.symm
            · have hsub : seq (N₀ + m₁) ⊆ seq (N₀ + m₂ + 1) :=
                hanti (show N₀ + m₂ + 1 ≤ N₀ + m₁ by omega)
              have hmem2 : y m₁ ∈ seq (N₀ + m₂ + 1) := hsub (hy_mem m₁)
              rw [hy_eq m₂, Set.mem_sdiff, Set.mem_singleton_iff] at hmem2
              exact hmem2.2 heq
          have hrange_sub : Set.range y ⊆ upperClosureZ Λ ∩ lowerCone x := by
            rintro _ ⟨m, rfl⟩
            exact ⟨subset_upperClosureZ Λ (hanti (Nat.zero_le (N₀ + m)) (hy_mem m)), hy_le m⟩
          exact Set.infinite_range_of_injective hinj
            ((hΛ.finite_upperClosureZ_inter_lowerCone x).subset hrange_sub)
        obtain ⟨N, hN_ge, hxN⟩ := hx_gone
        refine ⟨N, fun z hz ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hz with hlt | heq
        · exact fun hzN ↦ hN₀ z hlt (terraceInterior_mono (hanti hN_ge) hzN)
        · have hzx : z = x := Encodable.encode_injective (heq.trans hx_enc.symm)
          exact hzx ▸ hxN
      · refine ⟨N₀, fun z hz ↦ hN₀ z ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hz with hlt | heq
        · exact hlt
        · exact absurd ⟨z, heq⟩ hex
  refine ⟨⋂ n, seq n, ⟨isTerrace_iInter_of_antitone hterrace hanti, ?_⟩, ?_⟩
  · refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨N, hN⟩ := heventual (Encodable.encode x + 1)
    exact hN x (Nat.lt_succ_self _) (terraceInterior_mono (Set.iInter_subset seq N) hx)
  · rw [← hseq_zero]
    exact Set.iInter_subset seq 0

end InteriorAndIrreducibility

/-! ### Concrete Non-Vacuity Checks in $\mathbb{Z}^2$ -/

section ConcreteWitnesses

private lemma coordSum2_add_smul_eq (y : Fin 2 → ℤ) (k : ℤ) (i : Fin 2) :
    (y + k • stdBasis i) 0 + (y + k • stdBasis i) 1 = y 0 + y 1 + k := by
  fin_cases i
  · simp only [Fin.zero_eta, add_smul_stdBasis_apply, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff]; omega
  · simp only [Fin.mk_one, add_smul_stdBasis_apply, Fin.isValue, ↓reduceIte,
      Fin.zero_eq_one_iff]; omega

private lemma coordSum2_sub_stdBasis_eq (z : Fin 2 → ℤ) (i : Fin 2) :
    (z - stdBasis i) 0 + (z - stdBasis i) 1 = z 0 + z 1 - 1 := by
  fin_cases i
  · simp only [Fin.zero_eta, sub_stdBasis_apply, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff]; omega
  · simp only [Fin.mk_one, sub_stdBasis_apply, Fin.isValue, ↓reduceIte,
      Fin.zero_eq_one_iff]; omega

/-- Concrete non-vacuity check for `lem:irreducible` (i): on the reducible terrace
$\Lambda = \{z \in \mathbb{Z}^2 \mid z_0 + z_1 = 1\} \cup \{0\}$ (the witness construction of
`reducibleTerrace_witness`), the origin $0$ is a corner in $H_\Lambda$, and pushing up $0$ removes
$0$ to produce the irreducible shifted diagonal hyperplane
$\{z \in \mathbb{Z}^2 \mid z_0 + z_1 = 1\}$. -/
theorem pushUp_reducibleWitness_eq_shiftedDiagHyperplane :
    let Λ : Set (Fin 2 → ℤ) := {z : Fin 2 → ℤ | z 0 + z 1 = 1} ∪ {0}
    IsTerrace Λ ∧ IsCorner Λ 0 ∧ (0 : Fin 2 → ℤ) ∈ terraceInterior Λ ∧
      pushUp Λ 0 = Λ \ {0} ∧ pushUp Λ 0 = {z : Fin 2 → ℤ | z 0 + z 1 = 1} ∧
      IsIrreducibleTerrace (pushUp Λ 0) := by
  dsimp only
  let C : Set (Fin 2 → ℤ) := {z : Fin 2 → ℤ | 1 ≤ z 0 + z 1} ∪ {0}
  let Λ : Set (Fin 2 → ℤ) := {z : Fin 2 → ℤ | z 0 + z 1 = 1} ∪ {0}
  have hC : IsGoodSet C := by
    refine ⟨fun y i ↦ ⟨1 - (y 0 + y 1), Or.inl ?_⟩, isSolidAbove_iff.mpr fun z hz y hzy ↦ ?_,
      fun i y ↦ ⟨-(y 0 + y 1), fun k hk ↦ ?_⟩⟩
    · simp only [Set.mem_ofPred_eq, coordSum2_add_smul_eq]; omega
    · have h0 : z 0 ≤ y 0 := hzy 0
      have h1 : z 1 ≤ y 1 := hzy 1
      rcases hz with hsum | rfl
      · exact Or.inl (by change 1 ≤ z 0 + z 1 at hsum; change 1 ≤ y 0 + y 1; omega)
      · by_cases hy0 : y = 0
        · exact Or.inr hy0
        · refine Or.inl ?_; change 1 ≤ y 0 + y 1
          have : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
            by_contra! hb; exact hy0 (funext fun j ↦ by fin_cases j <;> simp [hb.1, hb.2])
          simp only [Pi.zero_apply] at h0 h1; omega
    · rcases hk with hsum | hzero
      · simp only [Set.mem_ofPred_eq, coordSum2_add_smul_eq] at hsum; omega
      · rw [Set.mem_singleton_iff] at hzero
        have hsum : (y + k • stdBasis i) 0 + (y + k • stdBasis i) 1 = 0 := by rw [hzero]; simp
        rw [coordSum2_add_smul_eq] at hsum; omega
  have hΛ_eq : Λ = terraceOf C := by
    ext z
    rw [mem_terraceOf_iff_of_isGoodSet hC]
    constructor
    · rintro (hsum | rfl)
      · refine ⟨Or.inl (by change 1 ≤ z 0 + z 1; change z 0 + z 1 = 1 at hsum; omega), ?_⟩
        by_cases hz0 : z = stdBasis 0
        · refine ⟨1, ?_⟩
          rintro (h1 | h0)
          · simp only [Set.mem_ofPred_eq, coordSum2_sub_stdBasis_eq] at h1
            change z 0 + z 1 = 1 at hsum; omega
          · rw [Set.mem_singleton_iff, hz0] at h0
            have := congr_fun h0 0; simp at this
        · refine ⟨0, ?_⟩
          rintro (h1 | h0)
          · simp only [Set.mem_ofPred_eq, coordSum2_sub_stdBasis_eq] at h1
            change z 0 + z 1 = 1 at hsum; omega
          · rw [Set.mem_singleton_iff] at h0
            exact hz0 (sub_eq_zero.mp h0)
      · refine ⟨Or.inr rfl, 0, ?_⟩
        rintro (h1 | h0)
        · simp only [Set.mem_ofPred_eq, coordSum2_sub_stdBasis_eq, Pi.zero_apply] at h1; omega
        · have := congr_fun h0 0; simp at this
    · rintro ⟨hge | rfl, i, hi⟩
      · left
        change 1 ≤ z 0 + z 1 at hge
        change z 0 + z 1 = 1
        by_contra hne
        exact hi (Or.inl (by
          change 1 ≤ (z - stdBasis i) 0 + (z - stdBasis i) 1
          rw [coordSum2_sub_stdBasis_eq]; omega))
      · exact Or.inr rfl
  have hΛ : IsTerrace Λ := ⟨C, hC, hΛ_eq⟩
  have hcorner : IsCorner Λ 0 := by
    refine ⟨Or.inr rfl, fun i hmem ↦ ?_⟩
    rcases hmem with hsum | hzero
    · change ((0 : Fin 2 → ℤ) - stdBasis i) 0 + ((0 : Fin 2 → ℤ) - stdBasis i) 1 = 1 at hsum
      rw [coordSum2_sub_stdBasis_eq] at hsum; simp at hsum
    · rw [Set.mem_singleton_iff] at hzero
      have := congr_fun hzero i; simp at this
  have h0_int : (0 : Fin 2 → ℤ) ∈ terraceInterior Λ := by
    refine ⟨Or.inr rfl, fun i ↦ Or.inl ?_⟩
    change ((0 : Fin 2 → ℤ) + stdBasis i) 0 + ((0 : Fin 2 → ℤ) + stdBasis i) 1 = 1
    fin_cases i <;> simp
  have hpush_diff : pushUp Λ 0 = Λ \ {0} :=
    hΛ.pushUp_eq_diff_singleton_of_mem_terraceInterior h0_int hcorner
  have hpush_plane : pushUp Λ 0 = {z : Fin 2 → ℤ | z 0 + z 1 = 1} := by
    rw [hpush_diff]
    ext z
    simp only [Λ, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h, hne⟩ ↦ h.resolve_right hne, fun hz ↦ ⟨Or.inl hz, fun h0 ↦ ?_⟩⟩
    rw [h0] at hz; simp at hz
  refine ⟨hΛ, hcorner, h0_int, hpush_diff, hpush_plane, hΛ.isTerrace_pushUp hcorner, ?_⟩
  rw [hpush_plane]
  ext x
  simp only [mem_terraceInterior, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
    not_forall]
  intro hx
  refine ⟨0, ?_⟩
  have hsum := coordSum2_add_smul_eq x 1 0
  rw [one_zsmul] at hsum; omega

/-- Concrete non-vacuity check for `pushingup` (ii) at a non-interior corner: on the irreducible
diagonal hyperplane $\Lambda = \{z \in \mathbb{Z}^2 \mid z_0 + z_1 = 0\}$, the origin $0$ is a
corner outside $H_\Lambda$, and pushing up $0$ removes $0$ while adding both $e_0$ and $e_1$. -/
theorem pushUp_diagHyperplane_zero :
    let Λ : Set (Fin 2 → ℤ) := {z : Fin 2 → ℤ | z 0 + z 1 = 0}
    IsCorner Λ 0 ∧ (0 : Fin 2 → ℤ) ∉ terraceInterior Λ ∧
      pushUp Λ 0 = (Λ \ {0}) ∪ {stdBasis 0, stdBasis 1} := by
  dsimp only
  let Λ : Set (Fin 2 → ℤ) := {z : Fin 2 → ℤ | z 0 + z 1 = 0}
  have hΛ : IsTerrace Λ := diagHyperplane_isIrreducibleTerrace.1
  have hcorner : IsCorner Λ 0 := by
    refine ⟨by simp [Λ], fun i hmem ↦ ?_⟩
    change ((0 : Fin 2 → ℤ) - stdBasis i) 0 + ((0 : Fin 2 → ℤ) - stdBasis i) 1 = 0 at hmem
    rw [coordSum2_sub_stdBasis_eq] at hmem; simp at hmem
  have hnotint : (0 : Fin 2 → ℤ) ∉ terraceInterior Λ := by
    rw [diagHyperplane_isIrreducibleTerrace.2]; simp
  have hC : IsGoodSet {z : Fin 2 → ℤ | 0 ≤ z 0 + z 1} := by
    refine ⟨fun y i ↦ ⟨-(y 0 + y 1), ?_⟩, isSolidAbove_iff.mpr fun z hz y hzy ↦ ?_,
      fun i y ↦ ⟨-(y 0 + y 1), fun k hk ↦ ?_⟩⟩
    · simp only [Set.mem_ofPred_eq, coordSum2_add_smul_eq]; omega
    · have h0 : z 0 ≤ y 0 := hzy 0
      have h1 : z 1 ≤ y 1 := hzy 1
      change 0 ≤ z 0 + z 1 at hz; change 0 ≤ y 0 + y 1; omega
    · simp only [Set.mem_ofPred_eq, coordSum2_add_smul_eq] at hk; omega
  have hΛ_eq : Λ = terraceOf {z : Fin 2 → ℤ | 0 ≤ z 0 + z 1} := by
    ext z; rw [mem_terraceOf_iff_of_isGoodSet hC]; simp only [Λ, Set.mem_ofPred_eq]
    refine ⟨fun hz ↦ ⟨by omega, 0, ?_⟩, fun ⟨hge, i, hi⟩ ↦ ?_⟩
    · rw [coordSum2_sub_stdBasis_eq]; omega
    · rw [coordSum2_sub_stdBasis_eq] at hi; omega
  have hupper : upperClosureZ Λ = {z : Fin 2 → ℤ | 0 ≤ z 0 + z 1} :=
    (IsTerrace.eq_upperClosureZ_of_eq_terraceOf hC hΛ_eq).symm
  refine ⟨hcorner, hnotint, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    rcases hΛ.pushUp_subset_diff_union_posNeighbors hcorner hx with hdiff | ⟨j, rfl⟩
    · exact Or.inl hdiff
    · right; fin_cases j <;> simp
  · rintro x (hdiff | hx)
    · exact hΛ.diff_singleton_subset_pushUp hcorner hdiff
    · rw [pushUp_def,
        mem_terraceOf_iff_of_isGoodSet (hΛ.isGoodSet_upperClosureZ_diff_singleton hcorner),
        hupper]
      rcases hx with rfl | rfl
      · refine ⟨⟨by simp, fun h0 ↦ by have := congr_fun h0 0; simp at this⟩, 0, ?_⟩
        simp
      · refine ⟨⟨by simp, fun h0 ↦ by have := congr_fun h0 1; simp at this⟩, 1, ?_⟩
        simp

end ConcreteWitnesses

end Papers.arxiv_2208_13115
