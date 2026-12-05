module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Gao, Siman Yang, "Some results on
   locally repairable codes with minimum distance $7$ and locality $2$", arXiv:2207.02994 (v1),
   https://arxiv.org/abs/2207.02994. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2207_02994.Preliminaries

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.InformationTheory.Coding.Equivalence
import TauCeti.InformationTheory.Coding.Matrix
import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

/-!
# Dimension and Length Upper Bounds for Locally Repairable Codes

This module formalizes the dimension and code-length upper bounds and literature comparisons from
Sections 3.1 and 3.2 of Yuan Gao and Siman Yang, *Some results on locally repairable codes with
minimum distance $7$ and locality $2$* (`arXiv:2207.02994v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_02994.disjointRepairBlockVec`,
  `Papers.arxiv_2207_02994.disjointRepairDiffVec`,
  `Papers.arxiv_2207_02994.disjointRepairIndexSet`: bottom-block parity-check column vectors,
  within-block difference vectors, and the index set $S_1 \cup S_2$ of size
  $L \frac{r(r + 1)}{2} - r$.
* `Papers.arxiv_2207_02994.claim1_diffVec_linearIndependent`,
  `Papers.arxiv_2207_02994.claim1_two_dim_subspaces`: Claim 1 establishing linear independence
  of triple difference vectors and pairwise intersection of the resulting two-dimensional
  subspaces in a common one-dimensional line.
* `Papers.arxiv_2207_02994.subspace_packing_inequality`: subspace-packing bound
  $(L \frac{r(r + 1)}{2} - r)(q^2 - q) \le q^u - q$ and its exact quotient forms.
* `Papers.arxiv_2207_02994.dimension_upper_bound_min_dist_ge_seven`: upper bound
  $k \le \frac{rn}{r + 1} - \lceil \log_q(q + (q - 1)q(\frac{r}{2}n - r)) \rceil$ on the dimension
  of LRCs with disjoint local repair groups and $d \ge 7$.
* `Papers.arxiv_2207_02994.wang_zhang_lin_comparison`: strict improvement of the dimension upper
  bound over the Wang--Zhang--Lin bound when $r \in \{2, 3\}$, $q \ge 2$, and $L \ge 2$.
* `Papers.arxiv_2207_02994.length_upper_bound_almost_optimal_d7_r2`: length upper bound
  $n \le 3 + q(q + 1)$ for almost optimal $(n = 3L, k = 2L - 4, d = 7, r = 2)_q$ LRCs with
  disjoint local repair groups.
* `Papers.arxiv_2207_02994.guruswami_chen_length_comparison`: strict improvement of
  $3 + q(q + 1)$ over the Guruswami--Xing--Yuan and Chen et al. length bounds at $d = 7, r = 2$.

## Source correspondence

* `Engversion,d=7,r=2.tex` (`arXiv:2207.02994v1`):
  * Claim 1 (L564--580): `Papers.arxiv_2207_02994.claim1_diffVec_linearIndependent`,
    `Papers.arxiv_2207_02994.claim1_two_dim_subspaces`.
  * `\label{eq4}` (L582--586): `Papers.arxiv_2207_02994.subspace_packing_inequality`.
  * `\label{lem3}`, `\label{eq3}` (L542--593):
    `Papers.arxiv_2207_02994.dimension_upper_bound_min_dist_ge_seven`.
  * `\label{rem2}` (L594--602): `Papers.arxiv_2207_02994.wang_zhang_lin_comparison`,
    `Papers.arxiv_2207_02994.wang_zhang_lin_comparison_of_lrc`.
  * `\label{lem4}`, `\label{eq5}` (L605--616):
    `Papers.arxiv_2207_02994.length_upper_bound_almost_optimal_d7_r2`,
    `Papers.arxiv_2207_02994.length_upper_bound_of_disjoint_d7_r2`.
  * `\label{rem3}` (L619--637): `Papers.arxiv_2207_02994.guruswami_chen_length_comparison`.

## Formalization Notes

None.
-/

public section

open scoped Matrix
open TauCeti InformationTheory
open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport card_wordSupport)

namespace Papers.arxiv_2207_02994

/-! ### 1. Parity-Check Difference Vectors, Claim 1, and Subspace Packing -/

section SubspacePacking

/-- Bottom-block vector `u_i^{(t)} ∈ F^u` of `disjointRepairParityMatrix L r u B`, equal to
`B t a` for `i = Fin.castSucc a` (`a : Fin r`) and `0` for `i = Fin.last r`. -/
@[expose] def disjointRepairBlockVec {F : Type*} [Zero F] {L r u : ℕ}
    (B : Fin L → Fin r → (Fin u → F)) (t : Fin L) (i : Fin (r + 1)) : Fin u → F :=
  Fin.lastCases 0 (fun a ↦ B t a) i

/-- Definitional expansion of `disjointRepairBlockVec`. -/
theorem disjointRepairBlockVec_def {F : Type*} [Zero F] {L r u : ℕ}
    (B : Fin L → Fin r → (Fin u → F)) :
    disjointRepairBlockVec B = fun t i ↦ Fin.lastCases 0 (fun a ↦ B t a) i :=
  rfl

/-- Evaluation of `disjointRepairBlockVec` on the first `r` columns of block `t`. -/
@[simp, grind =]
theorem disjointRepairBlockVec_castSucc {F : Type*} [Zero F] {L r u : ℕ}
    (B : Fin L → Fin r → (Fin u → F)) (t : Fin L) (a : Fin r) :
    disjointRepairBlockVec B t (Fin.castSucc a) = B t a :=
  Fin.lastCases_castSucc a

/-- Evaluation of `disjointRepairBlockVec` on the last column of block `t`. -/
@[simp, grind =]
theorem disjointRepairBlockVec_last {F : Type*} [Zero F] {L r u : ℕ}
    (B : Fin L → Fin r → (Fin u → F)) (t : Fin L) :
    disjointRepairBlockVec B t (Fin.last r) = 0 :=
  Fin.lastCases_last

/-- Within-block difference vector `u_{i, j}^{(t)} = u_j^{(t)} - u_i^{(t)} ∈ F^u`. -/
@[expose] def disjointRepairDiffVec {F : Type*} [Sub F] [Zero F] {L r u : ℕ}
    (B : Fin L → Fin r → (Fin u → F)) (t : Fin L) (i j : Fin (r + 1)) : Fin u → F :=
  disjointRepairBlockVec B t j - disjointRepairBlockVec B t i

/-- Definitional expansion of `disjointRepairDiffVec`. -/
theorem disjointRepairDiffVec_def {F : Type*} [Sub F] [Zero F] {L r u : ℕ}
    (B : Fin L → Fin r → (Fin u → F)) :
    disjointRepairDiffVec B =
      fun t i j ↦ disjointRepairBlockVec B t j - disjointRepairBlockVec B t i :=
  rfl

/-- Evaluation of `disjointRepairDiffVec`. -/
@[simp, grind =]
theorem disjointRepairDiffVec_apply {F : Type*} [Sub F] [Zero F] {L r u : ℕ}
    (B : Fin L → Fin r → (Fin u → F)) (t : Fin L) (i j : Fin (r + 1)) :
    disjointRepairDiffVec B t i j =
      disjointRepairBlockVec B t j - disjointRepairBlockVec B t i :=
  rfl

/-- First-block index set `S_1 = {(t, i, j) | t = 0, 0 < i < j}` of within-block pairs avoiding
the first coordinate of the first block. -/
def disjointRepairIndexSet₁ (L r : ℕ) : Finset (Fin L × Fin (r + 1) × Fin (r + 1)) :=
  Finset.univ.filter fun p ↦ p.1.val = 0 ∧ 0 < p.2.1.val ∧ p.2.1 < p.2.2

/-- Remaining-blocks index set `S_2 = {(t, i, j) | 0 < t, i < j}` of within-block pairs in blocks
`t > 0`. -/
def disjointRepairIndexSet₂ (L r : ℕ) : Finset (Fin L × Fin (r + 1) × Fin (r + 1)) :=
  Finset.univ.filter fun p ↦ 0 < p.1.val ∧ p.2.1 < p.2.2

/-- Combined index set `S_1 ∪ S_2` of triples `(t, i, j)` with `i < j` and `(t, i) ≠ (0, 0)`. -/
def disjointRepairIndexSet (L r : ℕ) : Finset (Fin L × Fin (r + 1) × Fin (r + 1)) :=
  disjointRepairIndexSet₁ L r ∪ disjointRepairIndexSet₂ L r

/-- Membership characterization for `disjointRepairIndexSet`. -/
@[simp, grind =]
theorem mem_disjointRepairIndexSet {L r : ℕ} {p : Fin L × Fin (r + 1) × Fin (r + 1)} :
    p ∈ disjointRepairIndexSet L r ↔
      p.2.1 < p.2.2 ∧ ¬ (p.1.val = 0 ∧ p.2.1.val = 0) := by
  rcases p with ⟨t, i, j⟩
  simp only [disjointRepairIndexSet, disjointRepairIndexSet₁, disjointRepairIndexSet₂,
    Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  omega

private lemma card_strictPairs_fin (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card = n * (n - 1) / 2 := by
  have hbij : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card =
      ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      have hij : i < j := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hij.ne⟩
    · intro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq
      have h1 : i₁ < j₁ := (Finset.mem_filter.mp hp₁).2
      have h2 : i₂ < j₂ := (Finset.mem_filter.mp hp₂).2
      have hi₁_mem : i₁ ∈ ({i₂, j₂} : Finset (Fin n)) := by
        rw [← heq]
        exact Finset.mem_insert_self i₁ {j₁}
      have hj₁_mem : j₁ ∈ ({i₂, j₂} : Finset (Fin n)) := by
        rw [← heq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
      have hi₂_mem : i₂ ∈ ({i₁, j₁} : Finset (Fin n)) := by
        rw [heq]
        exact Finset.mem_insert_self i₂ {j₂}
      have hj₂_mem : j₂ ∈ ({i₁, j₁} : Finset (Fin n)) := by
        rw [heq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁_mem hj₁_mem hi₂_mem hj₂_mem
      exact Prod.ext (Fin.ext (by change i₁.val = i₂.val; omega))
        (Fin.ext (by change j₁.val = j₂.val; omega))
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]

/-- The index set `disjointRepairIndexSet L r = S_1 ∪ S_2` has cardinality
`L * (r * (r + 1) / 2) - r` whenever `1 ≤ L`. -/
theorem card_disjointRepairIndexSet {L r : ℕ} (hL : 1 ≤ L) :
    (disjointRepairIndexSet L r).card = L * (r * (r + 1) / 2) - r := by
  let allPairs : Finset (Fin L × Fin (r + 1) × Fin (r + 1)) :=
    Finset.univ.filter fun p ↦ p.2.1 < p.2.2
  let t₀ : Fin L := ⟨0, by omega⟩
  let i₀ : Fin (r + 1) := ⟨0, Nat.succ_pos r⟩
  let badPairs : Finset (Fin L × Fin (r + 1) × Fin (r + 1)) :=
    (Finset.univ : Finset (Fin r)).map
      ⟨fun a ↦ (t₀, i₀, Fin.succ a), fun a b h ↦ Fin.succ_injective _ (Prod.ext_iff.mp
        (Prod.ext_iff.mp h).2).2⟩
  have hsub : badPairs ⊆ allPairs := by
    intro p hp
    rcases Finset.mem_map.mp hp with ⟨a, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos a.val⟩
  have heq : disjointRepairIndexSet L r = allPairs \ badPairs := by
    ext ⟨t, i, j⟩
    rw [mem_disjointRepairIndexSet, Finset.mem_sdiff]
    constructor
    · rintro ⟨hij, hnot⟩
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, ?_⟩
      intro hbad
      rcases Finset.mem_map.mp hbad with ⟨a, _, ha⟩
      have ht : t = t₀ := (Prod.ext_iff.mp ha).1.symm
      have hi : i = i₀ := (Prod.ext_iff.mp (Prod.ext_iff.mp ha).2).1.symm
      exact hnot ⟨congrArg Fin.val ht, congrArg Fin.val hi⟩
    · rintro ⟨hall, hnot⟩
      have hij : i < j := (Finset.mem_filter.mp hall).2
      refine ⟨hij, ?_⟩
      rintro ⟨ht0, hi0⟩
      have hj_pos : 0 < j.val := by
        have hij_val : i.val < j.val := hij
        omega
      apply hnot
      refine Finset.mem_map.mpr ⟨⟨j.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      · exact ht0.symm
      · exact hi0.symm
      · change (Fin.succ ⟨j.val - 1, by omega⟩).val = j.val
        simp only [Fin.val_succ]
        omega
  have hall_card : allPairs.card = L * (r * (r + 1) / 2) := by
    have hprod : allPairs = (Finset.univ : Finset (Fin L)) ×ˢ
        (Finset.univ.filter fun p : Fin (r + 1) × Fin (r + 1) ↦ p.1 < p.2) := by
      ext ⟨t, i, j⟩
      simp [allPairs]
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, card_strictPairs_fin]
    simp [Nat.mul_comm r (r + 1)]
  have hbad_card : badPairs.card = r := by
    simp [badPairs]
  rw [heq, Finset.card_sdiff_of_subset hsub, hall_card, hbad_card]

private lemma disjointRepairParityMatrix_inr_eq_blockVec {F : Type*} [Field F] {L r u : ℕ}
    (B : Fin L → Fin r → (Fin u → F)) (s : Fin u) (t : Fin L) (i : Fin (r + 1)) :
    disjointRepairParityMatrix L r u B (Sum.inr s) (t, i) = disjointRepairBlockVec B t i s := by
  refine Fin.lastCases ?_ (fun a ↦ ?_) i
  · simp
  · simp

private lemma mulVec_single_sub_single_disjointRepairParityMatrix {F : Type*} [Field F]
    {L r u : ℕ} (B : Fin L → Fin r → (Fin u → F)) (t : Fin L) (i j : Fin (r + 1)) :
    disjointRepairParityMatrix L r u B *ᵥ
        (Pi.single (t, j) (1 : F) - Pi.single (t, i) (1 : F)) =
      fun row ↦ match row with
        | Sum.inl _ => 0
        | Sum.inr s => disjointRepairDiffVec B t i j s := by
  classical
  ext row
  rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  cases row with
  | inl t' =>
    simp [Matrix.col_apply]
  | inr s =>
    rw [Matrix.col_apply, Matrix.col_apply, disjointRepairParityMatrix_inr_eq_blockVec,
      disjointRepairParityMatrix_inr_eq_blockVec]
    rfl

private lemma eq_zero_of_mem_checkedBy_of_hammingNorm_le_six {F ρ ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] {P : Matrix ρ ι F}
    (hP_ne : P.checkedBy ≠ ⊥)
    (hd7 : 7 ≤ (P.checkedBy : Set (ι → F)).hammingMinDist)
    {c : ι → F} (hc : c ∈ P.checkedBy) (hwt : hammingNorm c ≤ 6) :
    c = 0 := by
  by_contra hc_ne
  have hP_ne' : P.checkedBy.toAddSubgroup ≠ ⊥ := by
    intro h
    exact hP_ne (Submodule.toAddSubgroup_injective (h.trans Submodule.bot_toAddSubgroup.symm))
  have hle :=
    (Set.le_hammingMinDist_iff_hammingNorm (E := P.checkedBy.toAddSubgroup) hP_ne').mp
      hd7 c hc hc_ne
  omega

private lemma hammingNorm_three_pairs_le_six {F α : Type*} [AddCommGroup F] [Fintype α]
    [DecidableEq F]
    (a₁ b₁ a₂ b₂ a₃ b₃ : α)
    (v₁ v₂ v₃ : α → F)
    (hv₁ : ∀ x, x ≠ a₁ → x ≠ b₁ → v₁ x = 0)
    (hv₂ : ∀ x, x ≠ a₂ → x ≠ b₂ → v₂ x = 0)
    (hv₃ : ∀ x, x ≠ a₃ → x ≠ b₃ → v₃ x = 0) :
    hammingNorm (v₁ + v₂ + v₃) ≤ 6 := by
  classical
  let S : Finset α := {a₁, b₁, a₂, b₂, a₃, b₃}
  have hsub : wordSupport (v₁ + v₂ + v₃) ⊆ S := by
    intro x hx
    rw [mem_wordSupport] at hx
    by_contra hxS
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hxS
    rcases hxS with ⟨ha₁, hb₁, ha₂, hb₂, ha₃, hb₃⟩
    apply hx
    simp [hv₁ x ha₁ hb₁, hv₂ x ha₂ hb₂, hv₃ x ha₃ hb₃]
  rw [← card_wordSupport]
  refine (Finset.card_le_card hsub).trans ?_
  calc
    S.card ≤ ({b₁, a₂, b₂, a₃, b₃} : Finset α).card + 1 := Finset.card_insert_le _ _
    _ ≤ ({a₂, b₂, a₃, b₃} : Finset α).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
    _ ≤ ({b₂, a₃, b₃} : Finset α).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
    _ ≤ ({a₃, b₃} : Finset α).card + 1 + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
    _ ≤ ({b₃} : Finset α).card + 1 + 1 + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
    _ = 6 := by simp

/-- **Claim 1 (linear independence of difference vectors)**: when `(disjointRepairParityMatrix L r
u B).checkedBy` is nonzero with minimum Hamming distance at least `7` (`1 ≤ L`, `1 ≤ r`), for any
distinct `p₁ ≠ p₂` in `disjointRepairIndexSet L r`, the three vectors
`disjointRepairDiffVec B t₀ i₀ i₁`, `disjointRepairDiffVec B p₁.1 p₁.2.1 p₁.2.2`, and
`disjointRepairDiffVec B p₂.1 p₂.2.1 p₂.2.2` are linearly independent over `F`. -/
theorem claim1_diffVec_linearIndependent {F : Type*} [Field F] [DecidableEq F]
    {L r u : ℕ} {B : Fin L → Fin r → (Fin u → F)}
    (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hP_ne : (disjointRepairParityMatrix L r u B).checkedBy ≠ ⊥)
    (hd7 : 7 ≤ ((disjointRepairParityMatrix L r u B).checkedBy :
      Set (Fin L × Fin (r + 1) → F)).hammingMinDist)
    {p₁ p₂ : Fin L × Fin (r + 1) × Fin (r + 1)}
    (hp₁ : p₁ ∈ disjointRepairIndexSet L r)
    (hp₂ : p₂ ∈ disjointRepairIndexSet L r)
    (hne : p₁ ≠ p₂) :
    LinearIndependent F
      ![disjointRepairDiffVec B ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩,
        disjointRepairDiffVec B p₁.1 p₁.2.1 p₁.2.2,
        disjointRepairDiffVec B p₂.1 p₂.2.1 p₂.2.2] := by
  classical
  let P := disjointRepairParityMatrix L r u B
  let t₀ : Fin L := ⟨0, by omega⟩
  let i₀ : Fin (r + 1) := ⟨0, by omega⟩
  let j₀ : Fin (r + 1) := ⟨1, by omega⟩
  rcases p₁ with ⟨t₁, i₁, j₁⟩
  rcases p₂ with ⟨t₂, i₂, j₂⟩
  rcases mem_disjointRepairIndexSet.mp hp₁ with ⟨hij₁, hnot₁⟩
  rcases mem_disjointRepairIndexSet.mp hp₂ with ⟨hij₂, hnot₂⟩
  dsimp only at hij₁ hnot₁ hij₂ hnot₂
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hg
  let k₃ : F := g 0
  let k₁ : F := g 1
  let k₂ : F := g 2
  let e : Fin L × Fin (r + 1) → (Fin L × Fin (r + 1) → F) := fun q ↦ Pi.single q (1 : F)
  let c₁ : Fin L × Fin (r + 1) → F := k₁ • (e (t₁, j₁) - e (t₁, i₁))
  let c₂ : Fin L × Fin (r + 1) → F := k₂ • (e (t₂, j₂) - e (t₂, i₂))
  let c₃ : Fin L × Fin (r + 1) → F := k₃ • (e (t₀, j₀) - e (t₀, i₀))
  let c : Fin L × Fin (r + 1) → F := c₁ + c₂ + c₃
  have hc_mem : c ∈ P.checkedBy := by
    rw [Matrix.mem_checkedBy_iff]
    ext row
    have hmul : P *ᵥ c = k₁ • (P *ᵥ (e (t₁, j₁) - e (t₁, i₁))) +
        k₂ • (P *ᵥ (e (t₂, j₂) - e (t₂, i₂))) +
        k₃ • (P *ᵥ (e (t₀, j₀) - e (t₀, i₀))) := by
      simp only [c, c₁, c₂, c₃, Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hmul]
    dsimp only [P, e]
    rw [mulVec_single_sub_single_disjointRepairParityMatrix,
      mulVec_single_sub_single_disjointRepairParityMatrix,
      mulVec_single_sub_single_disjointRepairParityMatrix]
    cases row with
    | inl _ => simp
    | inr s =>
      have hgs := congrFun hg s
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgs ⊢
      dsimp only [k₁, k₂, k₃, t₀, i₀, j₀]
      linear_combination hgs
  have hwt : hammingNorm c ≤ 6 := by
    refine hammingNorm_three_pairs_le_six (t₁, j₁) (t₁, i₁) (t₂, j₂) (t₂, i₂) (t₀, j₀) (t₀, i₀)
      c₁ c₂ c₃ ?_ ?_ ?_
    · intro x hx₁ hx₂
      simp [c₁, e, Pi.single_eq_of_ne hx₁, Pi.single_eq_of_ne hx₂]
    · intro x hx₁ hx₂
      simp [c₂, e, Pi.single_eq_of_ne hx₁, Pi.single_eq_of_ne hx₂]
    · intro x hx₁ hx₂
      simp [c₃, e, Pi.single_eq_of_ne hx₁, Pi.single_eq_of_ne hx₂]
  have hc0 : c = 0 := eq_zero_of_mem_checkedBy_of_hammingNorm_le_six hP_ne hd7 hc_mem hwt
  have hne_t₁j₁ : (t₀, i₀) ≠ (t₁, j₁) := by
    intro h
    have ht : t₁.val = 0 := by simpa [t₀] using congrArg Fin.val (Prod.ext_iff.mp h).1.symm
    have hj : j₁.val = 0 := by simpa [i₀] using congrArg Fin.val (Prod.ext_iff.mp h).2.symm
    have hij₁_val : i₁.val < j₁.val := hij₁
    omega
  have hne_t₁i₁ : (t₀, i₀) ≠ (t₁, i₁) := by
    intro h
    have ht : t₁.val = 0 := by simpa [t₀] using congrArg Fin.val (Prod.ext_iff.mp h).1.symm
    have hi : i₁.val = 0 := by simpa [i₀] using congrArg Fin.val (Prod.ext_iff.mp h).2.symm
    exact hnot₁ ⟨ht, hi⟩
  have hne_t₂j₂ : (t₀, i₀) ≠ (t₂, j₂) := by
    intro h
    have ht : t₂.val = 0 := by simpa [t₀] using congrArg Fin.val (Prod.ext_iff.mp h).1.symm
    have hj : j₂.val = 0 := by simpa [i₀] using congrArg Fin.val (Prod.ext_iff.mp h).2.symm
    have hij₂_val : i₂.val < j₂.val := hij₂
    omega
  have hne_t₂i₂ : (t₀, i₀) ≠ (t₂, i₂) := by
    intro h
    have ht : t₂.val = 0 := by simpa [t₀] using congrArg Fin.val (Prod.ext_iff.mp h).1.symm
    have hi : i₂.val = 0 := by simpa [i₀] using congrArg Fin.val (Prod.ext_iff.mp h).2.symm
    exact hnot₂ ⟨ht, hi⟩
  have hne_j₀ : (t₀, i₀) ≠ (t₀, j₀) := by
    intro h
    have hj : (0 : ℕ) = 1 := by simpa [i₀, j₀, Fin.ext_iff] using (Prod.ext_iff.mp h).2
    omega
  have hk₃ : k₃ = 0 := by
    simpa [c, c₁, c₂, c₃, e, Pi.single_eq_of_ne hne_t₁j₁, Pi.single_eq_of_ne hne_t₁i₁,
      Pi.single_eq_of_ne hne_t₂j₂, Pi.single_eq_of_ne hne_t₂i₂,
      Pi.single_eq_of_ne hne_j₀] using congrFun hc0 (t₀, i₀)
  have hk₁ : k₁ = 0 := by
    by_cases hmem_i : (t₁, i₁) = (t₂, i₂) ∨ (t₁, i₁) = (t₂, j₂)
    · have hnot_j : (t₁, j₁) ≠ (t₂, i₂) ∧ (t₁, j₁) ≠ (t₂, j₂) := by
        refine ⟨?_, ?_⟩
        · intro heq
          rcases hmem_i with hi_eq | hi_eq
          · have h1 : i₁ = i₂ := (Prod.ext_iff.mp hi_eq).2
            have h2 : j₁ = i₂ := (Prod.ext_iff.mp heq).2
            subst h1; subst h2
            exact hij₁.ne rfl
          · have h1 : i₁ = j₂ := (Prod.ext_iff.mp hi_eq).2
            have h2 : j₁ = i₂ := (Prod.ext_iff.mp heq).2
            subst h1; subst h2
            exact hij₁.asymm hij₂
        · intro heq
          rcases hmem_i with hi_eq | hi_eq
          · apply hne
            ext
            · exact congrArg Fin.val (Prod.ext_iff.mp hi_eq).1
            · exact congrArg Fin.val (Prod.ext_iff.mp hi_eq).2
            · exact congrArg Fin.val (Prod.ext_iff.mp heq).2
          · have h1 : i₁ = j₂ := (Prod.ext_iff.mp hi_eq).2
            have h2 : j₁ = j₂ := (Prod.ext_iff.mp heq).2
            subst h1; subst h2
            exact hij₁.ne rfl
      have hji₁ : (t₁, j₁) ≠ (t₁, i₁) := fun h ↦ hij₁.ne' (Prod.ext_iff.mp h).2
      simpa [c, c₁, c₂, c₃, hk₃, e, Pi.single_eq_of_ne hji₁, Pi.single_eq_of_ne hnot_j.1,
        Pi.single_eq_of_ne hnot_j.2] using congrFun hc0 (t₁, j₁)
    · push Not at hmem_i
      have hij₁_ne : (t₁, i₁) ≠ (t₁, j₁) := fun h ↦ hij₁.ne (Prod.ext_iff.mp h).2
      simpa [c, c₁, c₂, c₃, hk₃, e, Pi.single_eq_of_ne hij₁_ne, Pi.single_eq_of_ne hmem_i.1,
        Pi.single_eq_of_ne hmem_i.2] using congrFun hc0 (t₁, i₁)
  have hk₂ : k₂ = 0 := by
    have hji₂ : (t₂, j₂) ≠ (t₂, i₂) := fun h ↦ hij₂.ne' (Prod.ext_iff.mp h).2
    simpa [c, c₁, c₂, c₃, hk₁, hk₃, e, Pi.single_eq_of_ne hji₂] using congrFun hc0 (t₂, j₂)
  intro a
  fin_cases a
  · exact hk₃
  · exact hk₁
  · exact hk₂

private lemma diffVec_base_pair_linearIndependent {F : Type*} [Field F] [DecidableEq F]
    {L r u : ℕ} {B : Fin L → Fin r → (Fin u → F)}
    (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hP_ne : (disjointRepairParityMatrix L r u B).checkedBy ≠ ⊥)
    (hd7 : 7 ≤ ((disjointRepairParityMatrix L r u B).checkedBy :
      Set (Fin L × Fin (r + 1) → F)).hammingMinDist)
    {p : Fin L × Fin (r + 1) × Fin (r + 1)}
    (hp : p ∈ disjointRepairIndexSet L r) :
    LinearIndependent F
      ![disjointRepairDiffVec B ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩,
        disjointRepairDiffVec B p.1 p.2.1 p.2.2] := by
  classical
  let P := disjointRepairParityMatrix L r u B
  let t₀ : Fin L := ⟨0, by omega⟩
  let i₀ : Fin (r + 1) := ⟨0, by omega⟩
  let j₀ : Fin (r + 1) := ⟨1, by omega⟩
  rcases p with ⟨t₁, i₁, j₁⟩
  rcases mem_disjointRepairIndexSet.mp hp with ⟨hij₁, hnot₁⟩
  dsimp only at hij₁ hnot₁
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hg
  let k₃ : F := g 0
  let k₁ : F := g 1
  let e : Fin L × Fin (r + 1) → (Fin L × Fin (r + 1) → F) := fun q ↦ Pi.single q (1 : F)
  let c₁ : Fin L × Fin (r + 1) → F := k₁ • (e (t₁, j₁) - e (t₁, i₁))
  let c₃ : Fin L × Fin (r + 1) → F := k₃ • (e (t₀, j₀) - e (t₀, i₀))
  let c : Fin L × Fin (r + 1) → F := c₁ + 0 + c₃
  have hc_mem : c ∈ P.checkedBy := by
    rw [Matrix.mem_checkedBy_iff]
    ext row
    have hmul : P *ᵥ c = k₁ • (P *ᵥ (e (t₁, j₁) - e (t₁, i₁))) +
        k₃ • (P *ᵥ (e (t₀, j₀) - e (t₀, i₀))) := by
      simp only [c, c₁, c₃, add_zero, Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hmul]
    dsimp only [P, e]
    rw [mulVec_single_sub_single_disjointRepairParityMatrix,
      mulVec_single_sub_single_disjointRepairParityMatrix]
    cases row with
    | inl _ => simp
    | inr s =>
      have hgs := congrFun hg s
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgs ⊢
      dsimp only [k₁, k₃, t₀, i₀, j₀]
      linear_combination hgs
  have hwt : hammingNorm c ≤ 6 := by
    refine hammingNorm_three_pairs_le_six (t₁, j₁) (t₁, i₁) (t₀, j₀) (t₀, i₀) (t₀, j₀) (t₀, i₀)
      c₁ 0 c₃ ?_ (fun _ _ _ ↦ rfl) ?_
    · intro x hx₁ hx₂
      simp [c₁, e, Pi.single_eq_of_ne hx₁, Pi.single_eq_of_ne hx₂]
    · intro x hx₁ hx₂
      simp [c₃, e, Pi.single_eq_of_ne hx₁, Pi.single_eq_of_ne hx₂]
  have hc0 : c = 0 := eq_zero_of_mem_checkedBy_of_hammingNorm_le_six hP_ne hd7 hc_mem hwt
  have hne_t₁j₁ : (t₀, i₀) ≠ (t₁, j₁) := by
    intro h
    have ht : t₁.val = 0 := by simpa [t₀] using congrArg Fin.val (Prod.ext_iff.mp h).1.symm
    have hj : j₁.val = 0 := by simpa [i₀] using congrArg Fin.val (Prod.ext_iff.mp h).2.symm
    have hij₁_val : i₁.val < j₁.val := hij₁
    omega
  have hne_t₁i₁ : (t₀, i₀) ≠ (t₁, i₁) := by
    intro h
    have ht : t₁.val = 0 := by simpa [t₀] using congrArg Fin.val (Prod.ext_iff.mp h).1.symm
    have hi : i₁.val = 0 := by simpa [i₀] using congrArg Fin.val (Prod.ext_iff.mp h).2.symm
    exact hnot₁ ⟨ht, hi⟩
  have hne_j₀ : (t₀, i₀) ≠ (t₀, j₀) := by
    intro h
    have hj : (0 : ℕ) = 1 := by simpa [i₀, j₀, Fin.ext_iff] using (Prod.ext_iff.mp h).2
    omega
  have hk₃ : k₃ = 0 := by
    simpa [c, c₁, c₃, e, Pi.single_eq_of_ne hne_t₁j₁, Pi.single_eq_of_ne hne_t₁i₁,
      Pi.single_eq_of_ne hne_j₀] using congrFun hc0 (t₀, i₀)
  have hk₁ : k₁ = 0 := by
    have hji₁ : (t₁, j₁) ≠ (t₁, i₁) := fun h ↦ hij₁.ne' (Prod.ext_iff.mp h).2
    simpa [c, c₁, c₃, hk₃, e, Pi.single_eq_of_ne hji₁] using congrFun hc0 (t₁, j₁)
  intro a
  fin_cases a
  · exact hk₃
  · exact hk₁

private lemma diffVec_base_ne_zero {F : Type*} [Field F] [DecidableEq F]
    {L r u : ℕ} {B : Fin L → Fin r → (Fin u → F)}
    (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hP_ne : (disjointRepairParityMatrix L r u B).checkedBy ≠ ⊥)
    (hd7 : 7 ≤ ((disjointRepairParityMatrix L r u B).checkedBy :
      Set (Fin L × Fin (r + 1) → F)).hammingMinDist) :
    disjointRepairDiffVec B ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 := by
  classical
  intro h0
  let P := disjointRepairParityMatrix L r u B
  let t₀ : Fin L := ⟨0, by omega⟩
  let i₀ : Fin (r + 1) := ⟨0, by omega⟩
  let j₀ : Fin (r + 1) := ⟨1, by omega⟩
  let c : Fin L × Fin (r + 1) → F := Pi.single (t₀, j₀) (1 : F) - Pi.single (t₀, i₀) (1 : F)
  have hc_mem : c ∈ P.checkedBy := by
    rw [Matrix.mem_checkedBy_iff]
    ext row
    dsimp only [P, c]
    rw [mulVec_single_sub_single_disjointRepairParityMatrix]
    cases row with
    | inl _ => rfl
    | inr s => exact congrFun h0 s
  have hwt : hammingNorm c ≤ 6 := by
    simpa only [add_zero] using
      hammingNorm_three_pairs_le_six (t₀, j₀) (t₀, i₀) (t₀, j₀) (t₀, i₀) (t₀, j₀) (t₀, i₀)
        c 0 0
        (fun x hx₁ hx₂ ↦ by simp [c, Pi.single_eq_of_ne hx₁, Pi.single_eq_of_ne hx₂])
        (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hc0 : c = 0 := eq_zero_of_mem_checkedBy_of_hammingNorm_le_six hP_ne hd7 hc_mem hwt
  have hne : (t₀, j₀) ≠ (t₀, i₀) := by
    intro h
    have hj : (1 : ℕ) = 0 := by simpa [i₀, j₀, Fin.ext_iff] using (Prod.ext_iff.mp h).2
    omega
  have h10 : (1 : F) = 0 := by
    have hval := congrFun hc0 (t₀, j₀)
    simp [c, Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
  exact one_ne_zero h10

/-- **Claim 1 (two-dimensional subspaces intersecting in a common line)**: under the hypotheses of
`claim1_diffVec_linearIndependent`, `L₀ = span {u_{0,1}^{(0)}}` has dimension `1`, and for every
`p ∈ S₁ ∪ S₂`, `W(p) = span {u_{0,1}^{(0)}, u_{i,j}^{(t)}}` is a `2`-dimensional subspace of
`Fin u → F` containing `L₀` such that `W(p₁) ⊓ W(p₂) = L₀` (and `W(p₁) ≠ W(p₂)`) whenever
`p₁ ≠ p₂` in `S₁ ∪ S₂`. -/
theorem claim1_two_dim_subspaces {F : Type*} [Field F] [DecidableEq F]
    {L r u : ℕ} {B : Fin L → Fin r → (Fin u → F)}
    (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hP_ne : (disjointRepairParityMatrix L r u B).checkedBy ≠ ⊥)
    (hd7 : 7 ≤ ((disjointRepairParityMatrix L r u B).checkedBy :
      Set (Fin L × Fin (r + 1) → F)).hammingMinDist) :
    let w₀ := disjointRepairDiffVec B ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
    let L₀ : Submodule F (Fin u → F) := Submodule.span F {w₀}
    let W : Fin L × Fin (r + 1) × Fin (r + 1) → Submodule F (Fin u → F) :=
      fun p ↦ Submodule.span F {w₀, disjointRepairDiffVec B p.1 p.2.1 p.2.2}
    Module.finrank F L₀ = 1 ∧
      (∀ p ∈ disjointRepairIndexSet L r, L₀ ≤ W p ∧ Module.finrank F (W p) = 2) ∧
      (∀ p₁ ∈ disjointRepairIndexSet L r, ∀ p₂ ∈ disjointRepairIndexSet L r,
        p₁ ≠ p₂ → W p₁ ⊓ W p₂ = L₀ ∧ W p₁ ≠ W p₂) := by
  intro w₀ L₀ W
  have hw₀ : w₀ ≠ 0 := diffVec_base_ne_zero hL hr hP_ne hd7
  have hdim_L₀ : Module.finrank F L₀ = 1 := finrank_span_singleton hw₀
  have hW_dim : ∀ p ∈ disjointRepairIndexSet L r, L₀ ≤ W p ∧ Module.finrank F (W p) = 2 := by
    intro p hp
    have hle : L₀ ≤ W p := Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    have hli := diffVec_base_pair_linearIndependent hL hr hP_ne hd7 hp
    have hspan : W p =
        Submodule.span F (Set.range ![w₀, disjointRepairDiffVec B p.1 p.2.1 p.2.2]) := by
      dsimp only [W]
      refine congrArg (Submodule.span F) ?_
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      · rintro ⟨a, rfl⟩
        fin_cases a <;> simp
    have hfin : Module.finrank F (W p) = 2 := by
      rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
    exact ⟨hle, hfin⟩
  refine ⟨hdim_L₀, hW_dim, ?_⟩
  intro p₁ hp₁ p₂ hp₂ hne
  have hli3 := claim1_diffVec_linearIndependent hL hr hP_ne hd7 hp₁ hp₂ hne
  have hinf : W p₁ ⊓ W p₂ = L₀ := by
    apply le_antisymm
    · intro v hv
      rw [Submodule.mem_inf] at hv
      rcases hv with ⟨hv₁, hv₂⟩
      dsimp only [W] at hv₁ hv₂
      rw [Submodule.mem_span_pair] at hv₁ hv₂
      obtain ⟨a₁, b₁, rfl⟩ := hv₁
      obtain ⟨a₂, b₂, heq⟩ := hv₂
      have hrel : (a₁ - a₂) • w₀ + b₁ • disjointRepairDiffVec B p₁.1 p₁.2.1 p₁.2.2 +
          (-b₂) • disjointRepairDiffVec B p₂.1 p₂.2.1 p₂.2.2 = 0 := by
        calc
          (a₁ - a₂) • w₀ + b₁ • disjointRepairDiffVec B p₁.1 p₁.2.1 p₁.2.2 +
              (-b₂) • disjointRepairDiffVec B p₂.1 p₂.2.1 p₂.2.2
            = (a₁ • w₀ + b₁ • disjointRepairDiffVec B p₁.1 p₁.2.1 p₁.2.2) -
                (a₂ • w₀ + b₂ • disjointRepairDiffVec B p₂.1 p₂.2.1 p₂.2.2) := by
              module
          _ = 0 := sub_eq_zero.mpr heq.symm
      have hzero := Fintype.linearIndependent_iff.mp hli3 ![a₁ - a₂, b₁, -b₂] (by
        rw [Fin.sum_univ_three]
        dsimp only [w₀] at hrel
        simpa using hrel)
      have hb₁ : b₁ = 0 := by simpa using hzero 1
      rw [hb₁, zero_smul, add_zero]
      exact Submodule.mem_span_singleton.mpr ⟨a₁, rfl⟩
    · exact le_inf (hW_dim p₁ hp₁).1 (hW_dim p₂ hp₂).1
  refine ⟨hinf, ?_⟩
  intro hWeq
  have hdim_eq : Module.finrank F (W p₁ ⊓ W p₂ : Submodule F (Fin u → F)) =
      Module.finrank F L₀ := by rw [hinf]
  rw [hWeq, inf_idem, (hW_dim p₂ hp₂).2, hdim_L₀] at hdim_eq
  omega

private lemma card_packing_of_claim1 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {L r u : ℕ} {B : Fin L → Fin r → (Fin u → F)}
    (hL1 : 1 ≤ L) (hr1 : 1 ≤ r)
    (hP_ne : (disjointRepairParityMatrix L r u B).checkedBy ≠ ⊥)
    (hd7_P : 7 ≤ ((disjointRepairParityMatrix L r u B).checkedBy :
      Set (Fin L × Fin (r + 1) → F)).hammingMinDist) :
    (L * (r * (r + 1) / 2) - r) * (Fintype.card F ^ 2 - Fintype.card F) ≤
      Fintype.card F ^ u - Fintype.card F := by
  classical
  obtain ⟨hdim_L₀, hW_dim, hW_disj⟩ := claim1_two_dim_subspaces hL1 hr1 hP_ne hd7_P
  let w₀ := disjointRepairDiffVec B ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
  let L₀ : Submodule F (Fin u → F) := Submodule.span F {w₀}
  let W : Fin L × Fin (r + 1) × Fin (r + 1) → Submodule F (Fin u → F) :=
    fun p ↦ Submodule.span F {w₀, disjointRepairDiffVec B p.1 p.2.1 p.2.2}
  let L₀_set : Finset (Fin u → F) := (L₀ : Set (Fin u → F)).toFinset
  let A : Fin L × Fin (r + 1) × Fin (r + 1) → Finset (Fin u → F) :=
    fun p ↦ (W p : Set (Fin u → F)).toFinset \ L₀_set
  have hcard_L₀ : L₀_set.card = Fintype.card F := by
    rw [Set.toFinset_card, Fintype.card_ofFinset, ← Fintype.card_subtype]
    change Fintype.card L₀ = Fintype.card F
    rw [Module.card_eq_pow_finrank (K := F) (V := L₀), hdim_L₀, pow_one]
  have hcard_A : ∀ p ∈ disjointRepairIndexSet L r,
      (A p).card = Fintype.card F ^ 2 - Fintype.card F := by
    intro p hp
    have hsub : L₀_set ⊆ (W p : Set (Fin u → F)).toFinset := by
      intro x hx
      rw [Set.mem_toFinset] at hx ⊢
      exact (hW_dim p hp).1 hx
    have hcard_W : (W p : Set (Fin u → F)).toFinset.card = Fintype.card F ^ 2 := by
      rw [Set.toFinset_card, Fintype.card_ofFinset, ← Fintype.card_subtype]
      change Fintype.card (W p) = Fintype.card F ^ 2
      rw [Module.card_eq_pow_finrank (K := F) (V := W p), (hW_dim p hp).2]
    rw [Finset.card_sdiff_of_subset hsub, hcard_W, hcard_L₀]
  have hdisj_A : ((disjointRepairIndexSet L r : Set _)).PairwiseDisjoint A := by
    intro p₁ hp₁ p₂ hp₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [Finset.mem_sdiff, Set.mem_toFinset, Set.mem_toFinset] at hv₁ hv₂
    have hv_inf : v ∈ W p₁ ⊓ W p₂ := ⟨hv₁.1, hv₂.1⟩
    rw [(hW_disj p₁ hp₁ p₂ hp₂ hne).1] at hv_inf
    exact hv₁.2 hv_inf
  have hbiU_sub : (disjointRepairIndexSet L r).biUnion A ⊆ Finset.univ \ L₀_set := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨p, _, hvp⟩
    rw [Finset.mem_sdiff] at hvp ⊢
    exact ⟨Finset.mem_univ v, hvp.2⟩
  have hcard_ambient : (Finset.univ \ L₀_set).card = Fintype.card F ^ u - Fintype.card F := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcard_L₀]
  calc
    (L * (r * (r + 1) / 2) - r) * (Fintype.card F ^ 2 - Fintype.card F)
      = (disjointRepairIndexSet L r).card * (Fintype.card F ^ 2 - Fintype.card F) := by
        rw [card_disjointRepairIndexSet hL1]
    _ = ∑ p ∈ disjointRepairIndexSet L r, (A p).card := by
        rw [Finset.sum_congr rfl hcard_A, Finset.sum_const, smul_eq_mul]
    _ = ((disjointRepairIndexSet L r).biUnion A).card :=
        (Finset.card_biUnion hdisj_A).symm
    _ ≤ (Finset.univ \ L₀_set).card := Finset.card_le_card hbiU_sub
    _ = Fintype.card F ^ u - Fintype.card F := hcard_ambient

/-- **Subspace-packing inequality**: for any `(n, k, d, r)_q` LRC `C` over a finite field `F`
(`q = Fintype.card F`) with disjoint local repair groups, `n = L * (r + 1)`, `k + u = L * r`, and
`7 ≤ d`, the subspace-packing inequality holds in multiplicative, integer quotient, and real
quotient forms. -/
theorem subspace_packing_inequality
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    {C : LinearCode F ι} {n k d r L u : ℕ}
    (hC : IsLRCWithDisjointRepairGroups C n k d r)
    (hn : n = L * (r + 1)) (hku : k + u = L * r) (hd : 7 ≤ d) :
    (L * (r * (r + 1) / 2) - r) * (Fintype.card F ^ 2 - Fintype.card F) ≤
        Fintype.card F ^ u - Fintype.card F ∧
      L * (r * (r + 1) / 2) - r ≤
        (Fintype.card F ^ u - Fintype.card F) / (Fintype.card F ^ 2 - Fintype.card F) ∧
      r * n / 2 - r ≤
        (Fintype.card F ^ u - Fintype.card F) / (Fintype.card F ^ 2 - Fintype.card F) ∧
      (L : ℝ) * ((r : ℝ) * ((r : ℝ) + 1) / 2) - (r : ℝ) ≤
        ((Fintype.card F : ℝ) ^ u - (Fintype.card F : ℝ)) /
          ((Fintype.card F : ℝ) ^ 2 - (Fintype.card F : ℝ)) ∧
      (r : ℝ) * (n : ℝ) / 2 - (r : ℝ) ≤
        ((Fintype.card F : ℝ) ^ u - (Fintype.card F : ℝ)) /
          ((Fintype.card F : ℝ) ^ 2 - (Fintype.card F : ℝ)) := by
  have hparam := hC.isLRCWithParameters
  have hr1 : 1 ≤ r := hparam.one_le_locality
  have hn7 : 7 ≤ n := by
    have hle := (C : Set (ι → F)).hammingMinDist_le_card
    rw [hparam.hammingMinDist_eq, hparam.card_eq] at hle
    omega
  have hL1 : 1 ≤ L := by
    by_contra hL0
    have hL_eq : L = 0 := by omega
    rw [hL_eq, zero_mul] at hn
    omega
  have hmul : (L * (r * (r + 1) / 2) - r) * (Fintype.card F ^ 2 - Fintype.card F) ≤
      Fintype.card F ^ u - Fintype.card F := by
    obtain ⟨L', u', B, hcard', hdim', _, hequiv⟩ :=
      (hasDisjointRepairGroups_iff_monomialEquiv_disjointRepairMatrix C r).mp
        hC.hasDisjointRepairGroups
    have hL_eq : L' = L := by
      rw [hparam.card_eq, hn] at hcard'
      exact Nat.mul_right_cancel (Nat.succ_pos r) hcard'.symm
    subst L'
    have hu_eq : u' = u := by
      rw [hparam.finrank_eq, ← hku] at hdim'
      exact Nat.add_left_cancel hdim'
    subst u'
    have hP_ne : (disjointRepairParityMatrix L r u B).checkedBy ≠ ⊥ := by
      have hntC : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hparam.ne_bot
      have hk_pos : 0 < Module.finrank F C := Module.finrank_pos
      rw [hequiv.finrank_eq] at hk_pos
      intro hbot
      rw [hbot, finrank_bot] at hk_pos
      omega
    have hd7_P :
        7 ≤ ((disjointRepairParityMatrix L r u B).checkedBy :
          Set (Fin L × Fin (r + 1) → F)).hammingMinDist := by
      rw [← hequiv.hammingMinDist_eq, hparam.hammingMinDist_eq]
      exact hd
    exact card_packing_of_claim1 hL1 hr1 hP_ne hd7_P
  let q : ℕ := Fintype.card F
  change (L * (r * (r + 1) / 2) - r) * (q ^ 2 - q) ≤ q ^ u - q at hmul
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_lt_sq : q < q ^ 2 := by
    calc
      q < q * 2 := by omega
      _ ≤ q * q := Nat.mul_le_mul_left q hq2
      _ = q ^ 2 := (sq q).symm
  have hq2_pos : 0 < q ^ 2 - q := by omega
  have hdiv : L * (r * (r + 1) / 2) - r ≤ (q ^ u - q) / (q ^ 2 - q) :=
    (Nat.le_div_iff_mul_le hq2_pos).mpr hmul
  have heven : 2 ∣ r * (r + 1) := by
    rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
  have hrn_eq : r * n / 2 = L * (r * (r + 1) / 2) := by
    have h2 : 2 * (L * (r * (r + 1) / 2)) = r * n := by
      have hm : 2 * (r * (r + 1) / 2) = r * (r + 1) := Nat.mul_div_cancel' heven
      calc
        2 * (L * (r * (r + 1) / 2)) = L * (2 * (r * (r + 1) / 2)) := by ring
        _ = L * (r * (r + 1)) := by rw [hm]
        _ = r * n := by rw [hn]; ring
    rw [← h2, Nat.mul_div_right _ (by decide)]
  have hdiv_rn : r * n / 2 - r ≤ (q ^ u - q) / (q ^ 2 - q) := by
    rw [hrn_eq]
    exact hdiv
  have hr_le_half : r ≤ L * (r * (r + 1) / 2) := by
    have h2r : r * 2 ≤ r * (r + 1) := Nat.mul_le_mul_left r (by omega)
    have hr_le : r ≤ r * (r + 1) / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr h2r
    exact hr_le.trans (Nat.le_mul_of_pos_left _ hL1)
  have hS_pos : 1 ≤ L * (r * (r + 1) / 2) - r := by
    rcases eq_or_lt_of_le hr1 with hr_eq1 | hr_gt1
    · subst hr_eq1
      omega
    · rcases eq_or_lt_of_le (show 2 ≤ r by omega) with hr_eq2 | hr_gt2
      · subst hr_eq2
        omega
      · have h3 : r * 4 ≤ r * (r + 1) := Nat.mul_le_mul_left r (by omega)
        have hhalf : r + 1 ≤ r * (r + 1) / 2 := by omega
        have hLhalf : r + 1 ≤ L * (r * (r + 1) / 2) :=
          hhalf.trans (Nat.le_mul_of_pos_left _ hL1)
        omega
  have hu1 : 1 ≤ u := by
    by_contra hu0
    have hu_eq0 : u = 0 := by omega
    rw [hu_eq0, pow_zero] at hmul
    have hge : 1 * 1 ≤ (L * (r * (r + 1) / 2) - r) * (q ^ 2 - q) :=
      Nat.mul_le_mul hS_pos hq2_pos
    omega
  have hq_le_pow : q ≤ q ^ u := Nat.le_self_pow (by omega) q
  have hq_le_sq : q ≤ q ^ 2 := hq_lt_sq.le
  have hmul_real :
      (((L * (r * (r + 1) / 2) - r : ℕ) : ℝ)) * (((q ^ 2 - q : ℕ) : ℝ)) ≤
        (((q ^ u - q : ℕ) : ℝ)) := by
    exact_mod_cast hmul
  have hcast_half : ((r * (r + 1) / 2 : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) + 1) / 2 := by
    obtain ⟨m, hm⟩ := heven
    rw [hm, Nat.mul_div_right m (by decide)]
    have hm_real : (r : ℝ) * ((r : ℝ) + 1) = 2 * (m : ℝ) := by exact_mod_cast hm
    linarith
  have hcast_lhs : ((L * (r * (r + 1) / 2) - r : ℕ) : ℝ) =
      (L : ℝ) * ((r : ℝ) * ((r : ℝ) + 1) / 2) - (r : ℝ) := by
    rw [Nat.cast_sub hr_le_half, Nat.cast_mul, hcast_half]
  have hcast_q2 : ((q ^ 2 - q : ℕ) : ℝ) = (q : ℝ) ^ 2 - (q : ℝ) := by
    rw [Nat.cast_sub hq_le_sq, Nat.cast_pow]
  have hcast_qu : ((q ^ u - q : ℕ) : ℝ) = (q : ℝ) ^ u - (q : ℝ) := by
    rw [Nat.cast_sub hq_le_pow, Nat.cast_pow]
  rw [hcast_lhs, hcast_q2, hcast_qu] at hmul_real
  have hq2_real_pos : (0 : ℝ) < (q : ℝ) ^ 2 - (q : ℝ) := by
    have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    nlinarith
  have hreal1 : (L : ℝ) * ((r : ℝ) * ((r : ℝ) + 1) / 2) - (r : ℝ) ≤
      ((q : ℝ) ^ u - (q : ℝ)) / ((q : ℝ) ^ 2 - (q : ℝ)) :=
    (le_div_iff₀ hq2_real_pos).mpr hmul_real
  have hreal2 : (r : ℝ) * (n : ℝ) / 2 - (r : ℝ) ≤
      ((q : ℝ) ^ u - (q : ℝ)) / ((q : ℝ) ^ 2 - (q : ℝ)) := by
    have hrn_real : (r : ℝ) * (n : ℝ) / 2 = (L : ℝ) * ((r : ℝ) * ((r : ℝ) + 1) / 2) := by
      rw [hn]
      push_cast
      ring
    rw [hrn_real]
    exact hreal1
  exact ⟨hmul, hdiv, hdiv_rn, hreal1, hreal2⟩

end SubspacePacking

/-! ### 2. Dimension Upper Bound for `d ≥ 7` and Comparison with Wang--Zhang--Lin -/

section DimensionBound

/-- **Dimension upper bound**: for any `(n, k, d, r)_q` LRC `C`
over a finite field `F` (`q = Fintype.card F`) with disjoint local repair groups,
`n = L * (r + 1)`, `k + u = L * r`, and `7 ≤ d`, we have
`k ≤ r * n / (r + 1) - ⌈log_q (q + (q - 1) * q * ((r / 2) * n - r))⌉`. -/
theorem dimension_upper_bound_min_dist_ge_seven
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    {C : LinearCode F ι} {n k d r L u : ℕ}
    (hC : IsLRCWithDisjointRepairGroups C n k d r)
    (hn : n = L * (r + 1)) (hku : k + u = L * r) (hd : 7 ≤ d) :
    (k : ℤ) ≤ ((r * n / (r + 1) : ℕ) : ℤ) -
      ⌈Real.logb (Fintype.card F : ℝ)
        ((Fintype.card F : ℝ) +
          ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) *
            (((r : ℝ) / 2) * (n : ℝ) - (r : ℝ)))⌉ := by
  have hpack := (subspace_packing_inequality hC hn hku hd).2.2.2.2
  let q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 - (q : ℝ) := by nlinarith
  have hmul_le : ((r : ℝ) * (n : ℝ) / 2 - (r : ℝ)) * ((q : ℝ) ^ 2 - (q : ℝ)) ≤
      (q : ℝ) ^ u - (q : ℝ) := (le_div_iff₀ hq2_pos).mp hpack
  let X : ℝ := (q : ℝ) + ((q : ℝ) - 1) * (q : ℝ) * (((r : ℝ) / 2) * (n : ℝ) - (r : ℝ))
  have hX_le : X ≤ (q : ℝ) ^ (u : ℝ) := by
    rw [Real.rpow_natCast]
    dsimp only [X]
    linarith
  have hr1 : 1 ≤ r := hC.isLRCWithParameters.one_le_locality
  have hn7 : 7 ≤ n := by
    have hle := (C : Set (ι → F)).hammingMinDist_le_card
    rw [hC.isLRCWithParameters.hammingMinDist_eq, hC.isLRCWithParameters.card_eq] at hle
    omega
  have hrn_nonneg : (0 : ℝ) ≤ ((r : ℝ) / 2) * (n : ℝ) - (r : ℝ) := by
    have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hn_real : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn7
    nlinarith
  have hX_pos : 0 < X := by
    dsimp only [X]
    have h1 : 0 ≤ ((q : ℝ) - 1) * (q : ℝ) * (((r : ℝ) / 2) * (n : ℝ) - (r : ℝ)) := by
      have : (0 : ℝ) ≤ (q : ℝ) - 1 := by linarith
      have : (0 : ℝ) ≤ (q : ℝ) := by linarith
      positivity
    linarith
  have hlog_le : Real.logb (q : ℝ) X ≤ ((u : ℤ) : ℝ) := by
    rw [Int.cast_natCast, Real.logb_le_iff_le_rpow hq_gt1 hX_pos]
    exact hX_le
  have hceil_le : ⌈Real.logb (q : ℝ) X⌉ ≤ (u : ℤ) := Int.ceil_le.mpr hlog_le
  have hrn_div : r * n / (r + 1) = k + u := by
    have hrn_eq : r * n = (L * r) * (r + 1) := by rw [hn]; ring
    rw [hrn_eq, Nat.mul_div_left _ (Nat.succ_pos r), hku]
  rw [hrn_div]
  dsimp only [q, X] at hceil_le
  omega

/-- **Comparison with Wang--Zhang--Lin**: when `r = 2 ∨ r = 3`, `2 ≤ q`, `2 ≤ L`, and
`n = L * (r + 1)`, the inner `Real.logb` argument in `dimension_upper_bound_min_dist_ge_seven`
strictly exceeds that of the Wang--Zhang--Lin bound, and consequently the dimension upper bound is
strictly smaller than the Wang--Zhang--Lin upper bound. -/
theorem wang_zhang_lin_comparison {r q L n : ℕ}
    (hr : r = 2 ∨ r = 3) (hq : 2 ≤ q) (hL : 2 ≤ L) (hn : n = L * (r + 1)) :
    1 + ((q : ℝ) - 1) * ((r : ℝ) * (n : ℝ) / 2) +
        ((r : ℝ) - 1) * (r : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2) * (n : ℝ) / 6 <
      (q : ℝ) + ((q : ℝ) - 1) * (q : ℝ) * ((r : ℝ) * (n : ℝ) / 2 - (r : ℝ)) ∧
    (((r * n / (r + 1) : ℕ) : ℝ) -
        (⌈Real.logb (q : ℝ)
          ((q : ℝ) + ((q : ℝ) - 1) * (q : ℝ) * (((r : ℝ) / 2) * (n : ℝ) - (r : ℝ)))⌉ : ℝ)) <
      (r : ℝ) * (n : ℝ) / ((r : ℝ) + 1) -
        Real.logb (q : ℝ)
          (1 + ((q : ℝ) - 1) * ((r : ℝ) * (n : ℝ) / 2) +
            ((r : ℝ) - 1) * (r : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2) * (n : ℝ) / 6) := by
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hL_real : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  let wzArg : ℝ := 1 + ((q : ℝ) - 1) * ((r : ℝ) * (n : ℝ) / 2) +
    ((r : ℝ) - 1) * (r : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2) * (n : ℝ) / 6
  let gyArg : ℝ := (q : ℝ) + ((q : ℝ) - 1) * (q : ℝ) * ((r : ℝ) * (n : ℝ) / 2 - (r : ℝ))
  have harg_lt : wzArg < gyArg := by
    rcases hr with rfl | rfl
    · subst hn
      dsimp only [wzArg, gyArg]
      push_cast
      have hdiff : ((q : ℝ) + ((q : ℝ) - 1) * (q : ℝ) * (2 * ((L : ℝ) * (2 + 1)) / 2 - 2)) -
          (1 + ((q : ℝ) - 1) * (2 * ((L : ℝ) * (2 + 1)) / 2) +
            (2 - 1) * 2 * ((q : ℝ) - 1) * ((q : ℝ) - 2) * ((L : ℝ) * (2 + 1)) / 6) =
          ((q : ℝ) - 1) * (2 * (q : ℝ) - 1) * ((L : ℝ) - 1) := by ring
      have hpos : 0 < ((q : ℝ) - 1) * (2 * (q : ℝ) - 1) * ((L : ℝ) - 1) := by
        have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
        have : (0 : ℝ) < 2 * (q : ℝ) - 1 := by linarith
        have : (0 : ℝ) < (L : ℝ) - 1 := by linarith
        positivity
      linarith
    · subst hn
      dsimp only [wzArg, gyArg]
      push_cast
      have hdiff : ((q : ℝ) + ((q : ℝ) - 1) * (q : ℝ) * (3 * ((L : ℝ) * (3 + 1)) / 2 - 3)) -
          (1 + ((q : ℝ) - 1) * (3 * ((L : ℝ) * (3 + 1)) / 2) +
            (3 - 1) * 3 * ((q : ℝ) - 1) * ((q : ℝ) - 2) * ((L : ℝ) * (3 + 1)) / 6) =
          ((q : ℝ) - 1) * (2 * ((L : ℝ) - 2) * (q : ℝ) + (q : ℝ) + 2 * (L : ℝ) + 1) := by ring
      have hpos :
          0 < ((q : ℝ) - 1) * (2 * ((L : ℝ) - 2) * (q : ℝ) + (q : ℝ) + 2 * (L : ℝ) + 1) := by
        have h1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
        have h2 : (0 : ℝ) ≤ 2 * ((L : ℝ) - 2) * (q : ℝ) := by
          have : (0 : ℝ) ≤ (L : ℝ) - 2 := by linarith
          positivity
        have h3 : (0 : ℝ) < 2 * ((L : ℝ) - 2) * (q : ℝ) + (q : ℝ) + 2 * (L : ℝ) + 1 := by
          linarith
        positivity
      linarith
  have hwz_pos : 0 < wzArg := by
    rcases hr with rfl | rfl <;>
    · subst hn
      dsimp only [wzArg]
      push_cast
      have h1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by linarith
      have h2 : (0 : ℝ) ≤ (q : ℝ) - 2 := by linarith
      have h3 : (0 : ℝ) ≤ (L : ℝ) := by linarith
      positivity
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by linarith
  have hgy_eq :
      (q : ℝ) + ((q : ℝ) - 1) * (q : ℝ) * (((r : ℝ) / 2) * (n : ℝ) - (r : ℝ)) = gyArg := by
    dsimp only [gyArg]
    ring
  have hlog_lt : Real.logb (q : ℝ) wzArg <
      (⌈Real.logb (q : ℝ)
        ((q : ℝ) + ((q : ℝ) - 1) * (q : ℝ) * (((r : ℝ) / 2) * (n : ℝ) - (r : ℝ)))⌉ : ℝ) := by
    rw [hgy_eq]
    exact (Real.logb_lt_logb hq_gt1 hwz_pos harg_lt).trans_le (Int.le_ceil _)
  have hlead_eq : ((r * n / (r + 1) : ℕ) : ℝ) = (r : ℝ) * (n : ℝ) / ((r : ℝ) + 1) := by
    have hrn_eq : r * n = (r * L) * (r + 1) := by rw [hn]; ring
    rw [hrn_eq, Nat.mul_div_left _ (Nat.succ_pos r), hn]
    push_cast
    have hpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    field_simp [hpos.ne']
  refine ⟨harg_lt, ?_⟩
  rw [hlead_eq]
  dsimp only [wzArg] at hlog_lt
  linarith

/-- Specialization of `wang_zhang_lin_comparison` under the setting of
`dimension_upper_bound_min_dist_ge_seven` (`7 ≤ d`, `r = 2 ∨ r = 3`), automatically discharging
`2 ≤ Fintype.card F` and `2 ≤ L`. -/
theorem wang_zhang_lin_comparison_of_lrc
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    {C : LinearCode F ι} {n k d r L : ℕ}
    (hC : IsLRCWithDisjointRepairGroups C n k d r)
    (hn : n = L * (r + 1)) (hd : 7 ≤ d) (hr : r = 2 ∨ r = 3) :
    (((r * n / (r + 1) : ℕ) : ℝ) -
        (⌈Real.logb (Fintype.card F : ℝ)
          ((Fintype.card F : ℝ) +
            ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) *
              (((r : ℝ) / 2) * (n : ℝ) - (r : ℝ)))⌉ : ℝ)) <
      (r : ℝ) * (n : ℝ) / ((r : ℝ) + 1) -
        Real.logb (Fintype.card F : ℝ)
          (1 + ((Fintype.card F : ℝ) - 1) * ((r : ℝ) * (n : ℝ) / 2) +
            ((r : ℝ) - 1) * (r : ℝ) * ((Fintype.card F : ℝ) - 1) *
              ((Fintype.card F : ℝ) - 2) * (n : ℝ) / 6) := by
  have hn7 : 7 ≤ n := by
    have hle := (C : Set (ι → F)).hammingMinDist_le_card
    rw [hC.isLRCWithParameters.hammingMinDist_eq, hC.isLRCWithParameters.card_eq] at hle
    omega
  have hL2 : 2 ≤ L := by
    rcases hr with rfl | rfl <;> omega
  exact (wang_zhang_lin_comparison hr Fintype.one_lt_card hL2 hn).2

end DimensionBound

/-! ### 3. Length Upper Bound for `(3L, 2L - 4, 7, 2)_q` LRCs and Literature Comparison -/

section LengthBound

/-- Length upper bound `n ≤ 3 + q * (q + 1)` for any `(n = 3L, k, d ≥ 7, r = 2)_q` LRC with
disjoint local repair groups and redundancy parameter `u = 2L - k = 4` (`k + 4 = 2 * L`). -/
theorem length_upper_bound_of_disjoint_d7_r2
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    {C : LinearCode F ι} {n k d r L : ℕ}
    (hC : IsLRCWithDisjointRepairGroups C n k d r)
    (hn : n = 3 * L) (hku : k + 4 = 2 * L) (hd : 7 ≤ d) (hr : r = 2) :
    n ≤ 3 + Fintype.card F * (Fintype.card F + 1) := by
  have hn' : n = L * (r + 1) := by rw [hn, hr]; ring
  have hku' : k + 4 = L * r := by rw [hku, hr]; ring
  have hmul := (subspace_packing_inequality hC hn' hku' hd).1
  rw [hr] at hmul
  change (L * (2 * (2 + 1) / 2) - 2) * (Fintype.card F ^ 2 - Fintype.card F) ≤
    Fintype.card F ^ 4 - Fintype.card F at hmul
  have h3 : 2 * (2 + 1) / 2 = 3 := by decide
  rw [h3] at hmul
  let q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_le_q4 : q ≤ q ^ 4 := Nat.le_self_pow (by decide) q
  have hq_lt_q2 : q < q ^ 2 := by nlinarith
  have hfac : q ^ 4 - q = (q ^ 2 + q + 1) * (q ^ 2 - q) := by
    zify [hq_le_q4, hq_lt_q2.le]
    ring
  change (L * 3 - 2) * (q ^ 2 - q) ≤ q ^ 4 - q at hmul
  rw [hfac] at hmul
  have hq2_pos : 0 < q ^ 2 - q := by omega
  have hle : L * 3 - 2 ≤ q ^ 2 + q + 1 := Nat.le_of_mul_le_mul_right hmul hq2_pos
  have hprod : 3 + q * (q + 1) = q ^ 2 + q + 3 := by ring
  rw [hn, hprod]
  omega

/-- **Length upper bound for almost optimal `(3L, 2L - 4, 7, 2)_q` LRCs**: if `C` is an almost
optimal LRC with disjoint local repair groups and parameters
`n = 3 * L`, `k = 2 * L - 4`, `d = 7`, and `r = 2` over a finite field `F` of size
`q = Fintype.card F`, then `n ≤ 3 + q * (q + 1)`. -/
theorem length_upper_bound_almost_optimal_d7_r2
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    {C : LinearCode F ι} {n k d r L : ℕ}
    (hdisj : IsLRCWithDisjointRepairGroups C n k d r)
    (halm : IsAlmostOptimalLRC C n k d r)
    (hn : n = 3 * L) (hk : k = 2 * L - 4) (hd : d = 7) (hr : r = 2) :
    n ≤ 3 + Fintype.card F * (Fintype.card F + 1) := by
  have heq := (isAlmostOptimalLRC_iff.mp halm).2
  have hceil_nonneg : (0 : ℤ) ≤ ⌈(k : ℚ) / (r : ℚ)⌉ :=
    Int.ceil_nonneg (by positivity)
  have hL2 : 2 ≤ L := by
    rw [hd, hn] at heq
    omega
  have hku : k + 4 = 2 * L := by omega
  have hd7 : 7 ≤ d := by omega
  exact length_upper_bound_of_disjoint_d7_r2 hdisj hn hku hd7 hr

/-- **Comparison with Guruswami--Xing--Yuan and Chen et al. length bounds**: for
every prime power (or integer) `q ≥ 2`, the length bound `3 + q * (q + 1)` at `d = 7, r = 2` is
strictly smaller than both `(q ^ 4 - 1) / (q - 1)` and `3 * q ^ 4 / (2 * (q - 1))`. -/
theorem guruswami_chen_length_comparison {q : ℕ} (hq : 2 ≤ q) :
    (3 + q * (q + 1)) * (q - 1) < q ^ 4 - 1 ∧
      (3 + q * (q + 1)) * (2 * (q - 1)) < 3 * q ^ 4 ∧
      3 + (q : ℝ) * ((q : ℝ) + 1) < ((q : ℝ) ^ 4 - 1) / ((q : ℝ) - 1) ∧
      3 + (q : ℝ) * ((q : ℝ) + 1) < 3 * (q : ℝ) ^ 4 / (2 * ((q : ℝ) - 1)) := by
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hchen_real :
      (3 + (q : ℝ) * ((q : ℝ) + 1)) * ((q : ℝ) - 1) < (q : ℝ) ^ 4 - 1 := by
    have hdiff : ((q : ℝ) ^ 4 - 1) - (3 + (q : ℝ) * ((q : ℝ) + 1)) * ((q : ℝ) - 1) =
        ((q : ℝ) - 1) * ((q : ℝ) ^ 3 - 2) := by ring
    have hpos : 0 < ((q : ℝ) - 1) * ((q : ℝ) ^ 3 - 2) := by
      have h1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      have h2 : (8 : ℝ) ≤ (q : ℝ) ^ 3 := by
        have : (2 : ℝ) ^ 3 ≤ (q : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hq_real 3
        linarith
      have h3 : (0 : ℝ) < (q : ℝ) ^ 3 - 2 := by linarith
      positivity
    linarith
  have hgxy_real :
      (3 + (q : ℝ) * ((q : ℝ) + 1)) * (2 * ((q : ℝ) - 1)) < 3 * (q : ℝ) ^ 4 := by
    have hq4_pos : (0 : ℝ) < (q : ℝ) ^ 4 := by positivity
    linarith
  have hchen_nat : (3 + q * (q + 1)) * (q - 1) < q ^ 4 - 1 := by
    have hcast : (((3 + q * (q + 1)) * (q - 1) : ℕ) : ℝ) < ((q ^ 4 - 1 : ℕ) : ℝ) := by
      have hq1 : 1 ≤ q := by omega
      have hq4 : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q (by omega)
      rw [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_sub hq4]
      simpa using hchen_real
    exact_mod_cast hcast
  have hgxy_nat : (3 + q * (q + 1)) * (2 * (q - 1)) < 3 * q ^ 4 := by
    have hcast : (((3 + q * (q + 1)) * (2 * (q - 1)) : ℕ) : ℝ) < ((3 * q ^ 4 : ℕ) : ℝ) := by
      have hq1 : 1 ≤ q := by omega
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hq1]
      simpa using hgxy_real
    exact_mod_cast hcast
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have h2q1_pos : (0 : ℝ) < 2 * ((q : ℝ) - 1) := by positivity
  exact ⟨hchen_nat, hgxy_nat, (lt_div_iff₀ hq1_pos).mpr hchen_real,
    (lt_div_iff₀ h2q1_pos).mpr hgxy_real⟩

end LengthBound

end Papers.arxiv_2207_02994
