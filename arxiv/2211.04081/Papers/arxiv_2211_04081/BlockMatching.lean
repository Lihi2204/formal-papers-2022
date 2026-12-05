module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jagannath Bhanja, Sayan Goswami, "A note on
   distinct differences in $t$-intersecting families", arXiv:2211.04081 (v1),
   https://arxiv.org/abs/2211.04081. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.SetFamily.ErdosMatching
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import PaperLib.Combinatorics.SetFamily.ErdosKoRado
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.KatonaCircle
/-!
# Uniform Block-Matching Double Counting and Distinct-Difference Thresholds

This module develops the uniform block-matching expectation bound and the ambient-size threshold
`Papers.arxiv_2211_04081.distinctDiffThreshold` together with its rational, real, and integer
floor characterizations for Bhanja and Goswami (`arXiv:2211.04081v1`), using only standard Lean
axioms:

1. **Contiguous disjoint block matchings and permutation double counting**:
   `Papers.arxiv_2211_04081.finBlockArc n r j` and
   `Papers.arxiv_2211_04081.finBlockMatching n r M` partition the initial `M * r` elements of
   `Fin n` into `M` pairwise-disjoint blocks of cardinality `r`. Averaging over all bijections
   `Numbering α` yields
   `Papers.arxiv_2211_04081.mul_card_le_mul_choose_of_sized_setMatchingNum_le`:
   for any `r`-uniform family `𝒜` with `1 ≤ r`, `M * r ≤ Fintype.card α`, and
   `setMatchingNum 𝒜 ≤ s`, one has `M * #𝒜 ≤ s * (Fintype.card α).choose r`.
2. **Distinct-difference threshold and floor equivalences**:
   `Papers.arxiv_2211_04081.distinctDiffThreshold k t` models
   `(k - t)(k + t + 3) ⌊((k + t + 3)/(k + t + 1))^(t - 1)⌋` directly in `ℕ` and is shown to
   coincide with the `ℚ`, `ℝ`, and `ℤ` floor formulations.

## Main declarations

- `Papers.arxiv_2211_04081.finBlockArc`, `Papers.arxiv_2211_04081.finBlockArc_def`,
  `Papers.arxiv_2211_04081.mem_finBlockArc`, `Papers.arxiv_2211_04081.card_finBlockArc`,
  `Papers.arxiv_2211_04081.disjoint_finBlockArc`.
- `Papers.arxiv_2211_04081.finBlockMatching`, `Papers.arxiv_2211_04081.finBlockMatching_def`,
  `Papers.arxiv_2211_04081.mem_finBlockMatching`,
  `Papers.arxiv_2211_04081.sized_finBlockMatching`,
  `Papers.arxiv_2211_04081.pairwiseDisjoint_finBlockMatching`,
  `Papers.arxiv_2211_04081.card_finBlockMatching`,
  `Papers.arxiv_2211_04081.mul_card_le_mul_choose_of_sized_setMatchingNum_le`.
- `Papers.arxiv_2211_04081.distinctDiffThreshold`,
  `Papers.arxiv_2211_04081.distinctDiffThreshold_def`,
  `Papers.arxiv_2211_04081.distinctDiffThreshold_of_le`,
  `Papers.arxiv_2211_04081.distinctDiffThreshold_one_right`,
  `Papers.arxiv_2211_04081.one_le_div_pow_threshold`,
  `Papers.arxiv_2211_04081.natFloor_div_pow_eq_div_pow`,
  `Papers.arxiv_2211_04081.natFloor_rat_div_pow_eq_div_pow`,
  `Papers.arxiv_2211_04081.distinctDiffThreshold_eq_mul_natFloor`,
  `Papers.arxiv_2211_04081.distinctDiffThreshold_le_iff_int_floor_le`.

## Source correspondence

From `main.tex` (`arXiv:2211.04081v1`):

- : `Papers.arxiv_2211_04081.distinctDiffThreshold`,
  `Papers.arxiv_2211_04081.distinctDiffThreshold_def`,
  `Papers.arxiv_2211_04081.distinctDiffThreshold_of_le`,
  `Papers.arxiv_2211_04081.distinctDiffThreshold_one_right`,
  `Papers.arxiv_2211_04081.one_le_div_pow_threshold`,
  `Papers.arxiv_2211_04081.natFloor_div_pow_eq_div_pow`,
  `Papers.arxiv_2211_04081.natFloor_rat_div_pow_eq_div_pow`,
  `Papers.arxiv_2211_04081.distinctDiffThreshold_eq_mul_natFloor`,
  `Papers.arxiv_2211_04081.distinctDiffThreshold_le_iff_int_floor_le`,
  `Papers.arxiv_2211_04081.finBlockArc`, `Papers.arxiv_2211_04081.finBlockArc_def`,
  `Papers.arxiv_2211_04081.mem_finBlockArc`, `Papers.arxiv_2211_04081.card_finBlockArc`,
  `Papers.arxiv_2211_04081.disjoint_finBlockArc`,
  `Papers.arxiv_2211_04081.finBlockMatching`, `Papers.arxiv_2211_04081.finBlockMatching_def`,
  `Papers.arxiv_2211_04081.mem_finBlockMatching`,
  `Papers.arxiv_2211_04081.sized_finBlockMatching`,
  `Papers.arxiv_2211_04081.pairwiseDisjoint_finBlockMatching`,
  `Papers.arxiv_2211_04081.card_finBlockMatching`,
  `Papers.arxiv_2211_04081.mul_card_le_mul_choose_of_sized_setMatchingNum_le`.
-/

public section

namespace Papers.arxiv_2211_04081

open Finset
open scoped Nat

section BlockMatchings

open PaperLib.Finset

/-- The `j`-th contiguous block `{x : Fin n | j * r ≤ x.val ∧ x.val < (j + 1) * r}` of length `r`
in `Fin n`. -/
def finBlockArc (n r j : ℕ) : Finset (Fin n) :=
  univ.filter fun x : Fin n ↦ j * r ≤ x.val ∧ x.val < (j + 1) * r

/-- Definitional unfolding of `finBlockArc`. -/
theorem finBlockArc_def (n r j : ℕ) :
    finBlockArc n r j = univ.filter fun x : Fin n ↦ j * r ≤ x.val ∧ x.val < (j + 1) * r := by
  rfl

/-- Membership characterization for `finBlockArc n r j`. -/
@[simp, grind =]
theorem mem_finBlockArc {n r j : ℕ} {x : Fin n} :
    x ∈ finBlockArc n r j ↔ j * r ≤ x.val ∧ x.val < (j + 1) * r := by
  simp [finBlockArc_def]

/-- Whenever `(j + 1) * r ≤ n`, the `j`-th contiguous block `finBlockArc n r j` has cardinality
`r`. -/
theorem card_finBlockArc {n r j : ℕ} (h : (j + 1) * r ≤ n) :
    #(finBlockArc n r j) = r := by
  have hjr : j * r + r ≤ n := by simpa [Nat.add_one_mul] using h
  let emb : Fin r ↪ Fin n :=
    ⟨fun i ↦ ⟨j * r + i.val, by omega⟩, fun i₁ i₂ heq ↦ by
      have hval : j * r + i₁.val = j * r + i₂.val := congrArg Fin.val heq
      ext
      omega⟩
  have heq : finBlockArc n r j = (univ : Finset (Fin r)).map emb := by
    ext x
    simp only [mem_finBlockArc, mem_map, mem_univ, true_and, Fin.ext_iff, Nat.add_one_mul]
    refine ⟨fun hx ↦ ⟨⟨x.val - j * r, by omega⟩, ?_⟩, ?_⟩
    · change j * r + (x.val - j * r) = x.val
      omega
    · rintro ⟨i, hi⟩
      change j * r + i.val = x.val at hi
      have hir : i.val < r := i.isLt
      omega
  rw [heq, card_map, card_univ, Fintype.card_fin]

/-- Distinct block indices `j₁ ≠ j₂` determine disjoint blocks in `Fin n`. -/
theorem disjoint_finBlockArc {n r j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint (finBlockArc n r j₁) (finBlockArc n r j₂) := by
  rw [disjoint_left]
  intro x hx₁ hx₂
  rw [mem_finBlockArc] at hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (j₁ + 1) * r ≤ j₂ * r := Nat.mul_le_mul_right r hlt
    omega
  · have hle : (j₂ + 1) * r ≤ j₁ * r := Nat.mul_le_mul_right r hgt
    omega

/-- The family of the first `M` contiguous blocks of length `r` in `Fin n`. -/
def finBlockMatching (n r M : ℕ) : Finset (Finset (Fin n)) :=
  (range M).image (finBlockArc n r)

/-- Definitional unfolding of `finBlockMatching`. -/
theorem finBlockMatching_def (n r M : ℕ) :
    finBlockMatching n r M = (range M).image (finBlockArc n r) := by
  rfl

/-- Membership characterization for `finBlockMatching n r M`. -/
@[simp, grind =]
theorem mem_finBlockMatching {n r M : ℕ} {B : Finset (Fin n)} :
    B ∈ finBlockMatching n r M ↔ ∃ j < M, finBlockArc n r j = B := by
  simp [finBlockMatching_def]

/-- Whenever `M * r ≤ n`, every member of `finBlockMatching n r M` has cardinality `r`. -/
theorem sized_finBlockMatching {n r M : ℕ} (hM : M * r ≤ n) :
    (finBlockMatching n r M : Set (Finset (Fin n))).Sized r := by
  intro B hB
  rw [mem_coe, mem_finBlockMatching] at hB
  obtain ⟨j, hj, rfl⟩ := hB
  exact card_finBlockArc ((Nat.mul_le_mul_right r hj).trans hM)

/-- The blocks in `finBlockMatching n r M` are pairwise disjoint. -/
theorem pairwiseDisjoint_finBlockMatching (n r M : ℕ) :
    (finBlockMatching n r M : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro B₁ hB₁ B₂ hB₂ hne
  rw [mem_coe, mem_finBlockMatching] at hB₁ hB₂
  obtain ⟨j₁, _, rfl⟩ := hB₁
  obtain ⟨j₂, _, rfl⟩ := hB₂
  exact disjoint_finBlockArc fun h ↦ hne (h ▸ rfl)

private lemma injOn_finBlockArc {n r M : ℕ} (hr : 1 ≤ r) (hM : M * r ≤ n) :
    Set.InjOn (finBlockArc n r) (range M) := by
  intro j₁ hj₁ j₂ hj₂ heq
  rw [mem_coe, mem_range] at hj₁ hj₂
  by_contra hne
  have hdisj := disjoint_finBlockArc (n := n) (r := r) hne
  rw [heq, disjoint_self, bot_eq_empty] at hdisj
  have hcard := card_finBlockArc ((Nat.mul_le_mul_right r hj₂).trans hM)
  rw [hdisj, card_empty] at hcard
  omega

/-- Whenever `1 ≤ r` and `M * r ≤ n`, `finBlockMatching n r M` consists of `M` distinct blocks. -/
theorem card_finBlockMatching {n r M : ℕ} (hr : 1 ≤ r) (hM : M * r ≤ n) :
    #(finBlockMatching n r M) = M := by
  rw [finBlockMatching_def, card_image_of_injOn (injOn_finBlockArc hr hM), card_range]

private lemma mem_map_equiv_toEmbedding {α β : Type*} {s : Finset α} (e : α ≃ β) {y : β} :
    y ∈ s.map e.toEmbedding ↔ e.symm y ∈ s := by
  rw [mem_map]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (e.symm_apply_apply x).symm ▸ hx,
    fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

private lemma finBlockArc_eq_map_finCyclicShift {n r j : ℕ} (hr : 1 ≤ r)
    (hj : (j + 1) * r ≤ n) :
    finBlockArc n r j =
      (finBlockArc n r 0).map
        (finCyclicShift (⟨j * r, by
          have hjr : j * r + r ≤ n := by simpa [Nat.add_one_mul] using hj
          omega⟩ : Fin n)).toEmbedding := by
  have hjr : j * r + r ≤ n := by simpa [Nat.add_one_mul] using hj
  have hn : 0 < n := by omega
  ext y
  rw [mem_finBlockArc, mem_map]
  simp only [mem_finBlockArc, zero_mul, zero_add, Equiv.coe_toEmbedding, Fin.ext_iff,
    val_finCyclicShift_apply]
  refine ⟨fun hy ↦ ⟨⟨y.val - j * r, by
      have : j * r + r ≤ n := hjr
      have : y.val < j * r + r := by rw [← Nat.add_one_mul]; exact hy.2
      omega⟩,
      ⟨Nat.zero_le _, by
        rw [Nat.add_one_mul] at hy
        rw [Nat.one_mul]
        exact Nat.sub_lt_left_of_lt_add hy.1 hy.2⟩, ?_⟩, ?_⟩
  · change (j * r + (y.val - j * r)) % n = y.val
    rw [show j * r + (y.val - j * r) = y.val by omega, Nat.mod_eq_of_lt y.isLt]
  · rintro ⟨x, ⟨_, hxr⟩, hxy⟩
    change (j * r + x.val) % n = y.val at hxy
    have hxr' : x.val < r := by simpa only [Nat.one_mul] using hxr
    have hx_lt : j * r + x.val < n := (Nat.add_lt_add_left hxr' (j * r)).trans_le hjr
    rw [Nat.mod_eq_of_lt hx_lt] at hxy
    rw [Nat.add_one_mul]
    have h1 : j * r ≤ y.val := by
      have : j * r ≤ j * r + x.val := Nat.le_add_right _ _
      rw [hxy] at this
      exact this
    have h2 : y.val < j * r + r := by
      rw [← hxy]
      exact Nat.add_lt_add_left hxr' (j * r)
    exact ⟨h1, h2⟩

private lemma card_filter_map_finBlockArc_eq {α : Type*} [Fintype α] [DecidableEq α]
    {r j : ℕ} (hr : 1 ≤ r) (hj : (j + 1) * r ≤ Fintype.card α) {A : Finset α} (hA : #A = r) :
    #(univ.filter (fun σ : Numbering α ↦
        (finBlockArc (Fintype.card α) r j).map σ.symm.toEmbedding = A)) =
      r ! * (Fintype.card α - r)! := by
  set n := Fintype.card α
  have hjr : j * r + r ≤ n := by simpa [Nat.add_one_mul] using hj
  have hn : 0 < n := by omega
  let c : Fin n := ⟨j * r, by omega⟩
  let shiftPerm : Numbering α ≃ Numbering α :=
    { toFun := fun π ↦ π.trans (finCyclicShift c)
      invFun := fun σ ↦ σ.trans (finCyclicShift c).symm
      left_inv := fun π ↦ by ext x; simp
      right_inv := fun σ ↦ by ext x; simp }
  have hmem_arc : ∀ (σ : Numbering α) (x : α),
      x ∈ (finBlockArc n r j).map σ.symm.toEmbedding ↔ ((shiftPerm.symm σ) x).val < r := by
    intro σ x
    rw [finBlockArc_eq_map_finCyclicShift hr hj, mem_map_equiv_toEmbedding,
      mem_map_equiv_toEmbedding, mem_finBlockArc]
    simp only [Equiv.symm_symm, zero_mul, zero_add, Nat.zero_le, true_and, shiftPerm,
      Equiv.coe_fn_symm_mk, Equiv.trans_apply, val_finCyclicShift_symm_apply, c]
    rw [Nat.one_mul]
  have hmap_eq : (Numbering.prefixed A).map shiftPerm.toEmbedding =
      univ.filter (fun σ : Numbering α ↦ (finBlockArc n r j).map σ.symm.toEmbedding = A) := by
    ext σ
    rw [mem_map_equiv_toEmbedding, Numbering.mem_prefixed, mem_filter]
    simp only [Numbering.IsPrefix, mem_univ, true_and, Finset.ext_iff, hmem_arc, hA]
    exact forall_congr' fun _ ↦ iff_comm
  rw [← hmap_eq, card_map, Numbering.card_prefixed, hA]

/-- Permutation double-counting bound for `r`-uniform families via `M` pairwise-disjoint blocks:
if `1 ≤ r`, `𝒜` is `r`-uniform, `M * r ≤ Fintype.card α`, and `setMatchingNum 𝒜 ≤ s`, then
`M * #𝒜 ≤ s * (Fintype.card α).choose r`. -/
theorem mul_card_le_mul_choose_of_sized_setMatchingNum_le {α : Type*} [Fintype α]
    {𝒜 : Finset (Finset α)} {r M s : ℕ} (hr : 1 ≤ r)
    (hsz : (𝒜 : Set (Finset α)).Sized r) (hM : M * r ≤ Fintype.card α)
    (hm : setMatchingNum 𝒜 ≤ s) :
    M * #𝒜 ≤ s * (Fintype.card α).choose r := by
  classical
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · simp
  · set n := Fintype.card α
    have hrn : r ≤ n := by
      calc r = 1 * r := (Nat.one_mul r).symm
        _ ≤ M * r := Nat.mul_le_mul_right r hMpos
        _ ≤ n := hM
    have hupper : (∑ σ : Numbering α,
        #((range M).filter (fun j ↦ (finBlockArc n r j).map σ.symm.toEmbedding ∈ 𝒜))) ≤
        n ! * s := by
      calc (∑ σ : Numbering α,
            #((range M).filter (fun j ↦ (finBlockArc n r j).map σ.symm.toEmbedding ∈ 𝒜)))
          ≤ ∑ _σ : Numbering α, s := by
            refine sum_le_sum fun σ _ ↦ ?_
            let S := (range M).filter (fun j ↦ (finBlockArc n r j).map σ.symm.toEmbedding ∈ 𝒜)
            let f : ℕ → Finset α := fun j ↦ (finBlockArc n r j).map σ.symm.toEmbedding
            have hinj : Set.InjOn f S := by
              intro j₁ hj₁ j₂ hj₂ heq
              have hj₁M : j₁ ∈ (range M : Set ℕ) := (mem_filter.mp hj₁).1
              have hj₂M : j₂ ∈ (range M : Set ℕ) := (mem_filter.mp hj₂).1
              exact injOn_finBlockArc hr hM hj₁M hj₂M
                (map_injective σ.symm.toEmbedding heq)
            have hmatch : IsSetMatching (S.image f) 𝒜 := by
              rw [isSetMatching_iff]
              refine ⟨?_, ?_⟩
              · intro B hB
                rw [mem_image] at hB
                obtain ⟨j, hjS, rfl⟩ := hB
                exact (mem_filter.mp hjS).2
              · intro B₁ hB₁ B₂ hB₂ hne
                rw [mem_image] at hB₁ hB₂
                obtain ⟨j₁, _, rfl⟩ := hB₁
                obtain ⟨j₂, _, rfl⟩ := hB₂
                have hjne : j₁ ≠ j₂ := fun h ↦ hne (h ▸ rfl)
                exact (disjoint_map σ.symm.toEmbedding).mpr (disjoint_finBlockArc hjne)
            calc #S = #(S.image f) := (card_image_of_injOn hinj).symm
              _ ≤ setMatchingNum 𝒜 := le_setMatchingNum_of_isSetMatching hmatch
              _ ≤ s := hm
        _ = n ! * s := by
            rw [sum_const, card_univ, Fintype.card_numbering, Nat.nsmul_eq_mul]
    have hexact : (∑ σ : Numbering α,
        #((range M).filter (fun j ↦ (finBlockArc n r j).map σ.symm.toEmbedding ∈ 𝒜))) =
        M * #𝒜 * (r ! * (n - r)!) := by
      have hrewrite : ∀ σ : Numbering α,
          #((range M).filter (fun j ↦ (finBlockArc n r j).map σ.symm.toEmbedding ∈ 𝒜)) =
          ∑ j ∈ range M, ∑ A ∈ 𝒜,
            if (finBlockArc n r j).map σ.symm.toEmbedding = A then 1 else 0 := by
        intro σ
        rw [card_filter]
        refine sum_congr rfl fun j _ ↦ ?_
        exact (sum_ite_eq 𝒜 ((finBlockArc n r j).map σ.symm.toEmbedding) (fun _ ↦ 1)).symm
      simp_rw [hrewrite]
      rw [sum_comm]
      calc (∑ j ∈ range M, ∑ σ : Numbering α, ∑ A ∈ 𝒜,
              if (finBlockArc n r j).map σ.symm.toEmbedding = A then 1 else 0)
          = ∑ j ∈ range M, ∑ A ∈ 𝒜,
              #(univ.filter (fun σ : Numbering α ↦
                (finBlockArc n r j).map σ.symm.toEmbedding = A)) := by
            refine sum_congr rfl fun j _ ↦ ?_
            rw [sum_comm]
            refine sum_congr rfl fun A _ ↦ ?_
            rw [card_filter]
        _ = ∑ _j ∈ range M, ∑ _A ∈ 𝒜, (r ! * (n - r)!) := by
            refine sum_congr rfl fun j hj ↦ sum_congr rfl fun A hA ↦ ?_
            have hj' : (j + 1) * r ≤ n :=
              (Nat.mul_le_mul_right r (mem_range.mp hj)).trans hM
            exact card_filter_map_finBlockArc_eq hr hj' (hsz hA)
        _ = M * #𝒜 * (r ! * (n - r)!) := by
            simp only [sum_const, card_range, Nat.nsmul_eq_mul]
            ac_rfl
    rw [hexact, ← Nat.choose_mul_factorial_mul_factorial hrn] at hupper
    have hpos : 0 < r ! * (n - r)! :=
      Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (n - r))
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc M * #𝒜 * (r ! * (n - r)!)
        ≤ n.choose r * r ! * (n - r)! * s := hupper
      _ = s * n.choose r * (r ! * (n - r)!) := by ac_rfl

end BlockMatchings

section DistinctDiffThreshold

/-- Ambient-size threshold `(k - t) * (k + t + 3) * ((k + t + 3) ^ (t - 1) / (k + t + 1) ^ (t - 1))`
for the distinct-difference upper bound on `k`-uniform `t`-intersecting families. -/
def distinctDiffThreshold (k t : ℕ) : ℕ :=
  (k - t) * (k + t + 3) * ((k + t + 3) ^ (t - 1) / (k + t + 1) ^ (t - 1))

/-- Definitional unfolding of `distinctDiffThreshold`. -/
theorem distinctDiffThreshold_def (k t : ℕ) :
    distinctDiffThreshold k t =
      (k - t) * (k + t + 3) * ((k + t + 3) ^ (t - 1) / (k + t + 1) ^ (t - 1)) := by
  rfl

/-- When `k ≤ t`, the threshold `distinctDiffThreshold k t` vanishes. -/
@[simp]
theorem distinctDiffThreshold_of_le {k t : ℕ} (h : k ≤ t) :
    distinctDiffThreshold k t = 0 := by
  rw [distinctDiffThreshold_def, Nat.sub_eq_zero_of_le h, zero_mul, zero_mul]

/-- At `t = 1`, `distinctDiffThreshold k 1` simplifies to `(k - 1) * (k + 4)`. -/
@[simp]
theorem distinctDiffThreshold_one_right (k : ℕ) :
    distinctDiffThreshold k 1 = (k - 1) * (k + 4) := by
  simp [distinctDiffThreshold_def]

/-- The exponential quotient factor in `distinctDiffThreshold k t` is always at least `1`. -/
theorem one_le_div_pow_threshold (k t : ℕ) :
    1 ≤ (k + t + 3) ^ (t - 1) / (k + t + 1) ^ (t - 1) := by
  have hpos : 0 < (k + t + 1) ^ (t - 1) := Nat.pow_pos (by omega)
  have hle : (k + t + 1) ^ (t - 1) ≤ (k + t + 3) ^ (t - 1) :=
    Nat.pow_le_pow_left (by omega) (t - 1)
  exact Nat.div_pos hle hpos

private lemma natFloor_natCast_div_eq {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorSemiring K] (a b : ℕ) (hb : 0 < b) :
    ⌊(a : K) / (b : K)⌋₊ = a / b := by
  have hbK : (0 : K) < (b : K) := Nat.cast_pos.mpr hb
  have hnonneg : (0 : K) ≤ (a : K) / (b : K) := div_nonneg (Nat.cast_nonneg a) hbK.le
  rw [Nat.floor_eq_iff hnonneg]
  have h1 : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  have h2 : a < (a / b + 1) * b := by
    have hmod := Nat.div_add_mod a b
    have hlt := Nat.mod_lt a hb
    nlinarith
  refine ⟨(le_div_iff₀ hbK).mpr ?_, (div_lt_iff₀ hbK).mpr ?_⟩
  · exact_mod_cast h1
  · exact_mod_cast h2

/-- The natural-number floor of `((k + t + 3 : ℝ) / (k + t + 1 : ℝ)) ^ (t - 1)` equals the exact
integer quotient `(k + t + 3) ^ (t - 1) / (k + t + 1) ^ (t - 1)`. -/
theorem natFloor_div_pow_eq_div_pow (k t : ℕ) :
    ⌊((k + t + 3 : ℝ) / (k + t + 1 : ℝ)) ^ (t - 1)⌋₊ =
      (k + t + 3) ^ (t - 1) / (k + t + 1) ^ (t - 1) := by
  have hcast : ((k + t + 3 : ℝ) / (k + t + 1 : ℝ)) ^ (t - 1) =
      (((k + t + 3) ^ (t - 1) : ℕ) : ℝ) / (((k + t + 1) ^ (t - 1) : ℕ) : ℝ) := by
    rw [div_pow]
    norm_cast
  rw [hcast]
  exact natFloor_natCast_div_eq _ _ (Nat.pow_pos (by omega))

/-- The natural-number floor of `((k + t + 3 : ℚ) / (k + t + 1 : ℚ)) ^ (t - 1)` equals the exact
integer quotient `(k + t + 3) ^ (t - 1) / (k + t + 1) ^ (t - 1)`. -/
theorem natFloor_rat_div_pow_eq_div_pow (k t : ℕ) :
    ⌊((k + t + 3 : ℚ) / (k + t + 1 : ℚ)) ^ (t - 1)⌋₊ =
      (k + t + 3) ^ (t - 1) / (k + t + 1) ^ (t - 1) := by
  have hcast : ((k + t + 3 : ℚ) / (k + t + 1 : ℚ)) ^ (t - 1) =
      (((k + t + 3) ^ (t - 1) : ℕ) : ℚ) / (((k + t + 1) ^ (t - 1) : ℕ) : ℚ) := by
    rw [div_pow]
    norm_cast
  rw [hcast]
  exact natFloor_natCast_div_eq _ _ (Nat.pow_pos (by omega))

/-- Real-floor representation of `distinctDiffThreshold k t`. -/
theorem distinctDiffThreshold_eq_mul_natFloor (k t : ℕ) :
    distinctDiffThreshold k t =
      (k - t) * (k + t + 3) * ⌊((k + t + 3 : ℝ) / (k + t + 1 : ℝ)) ^ (t - 1)⌋₊ := by
  rw [distinctDiffThreshold_def, natFloor_div_pow_eq_div_pow]

/-- Equivalence between `distinctDiffThreshold k t ≤ n` and the signed integer-floor formulation
with real `zpow` exponent `(t : ℤ) - 1` whenever `1 ≤ t`. -/
theorem distinctDiffThreshold_le_iff_int_floor_le {n k t : ℕ} (ht : 1 ≤ t) :
    distinctDiffThreshold k t ≤ n ↔
      ((k : ℤ) - t) * (k + t + 3) *
        ⌊((k + t + 3 : ℝ) / (k + t + 1 : ℝ)) ^ ((t : ℤ) - 1)⌋ ≤ n := by
  have hzpow : ((k + t + 3 : ℝ) / (k + t + 1 : ℝ)) ^ ((t : ℤ) - 1) =
      ((k + t + 3 : ℝ) / (k + t + 1 : ℝ)) ^ (t - 1) := by
    have hexp : (t : ℤ) - 1 = ((t - 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]
  have hnonneg : (0 : ℝ) ≤ ((k + t + 3 : ℝ) / (k + t + 1 : ℝ)) ^ (t - 1) := by positivity
  have hint_floor : ⌊((k + t + 3 : ℝ) / (k + t + 1 : ℝ)) ^ (t - 1)⌋ =
      (((k + t + 3) ^ (t - 1) / (k + t + 1) ^ (t - 1) : ℕ) : ℤ) := by
    rw [← Int.natCast_floor_eq_floor hnonneg, natFloor_div_pow_eq_div_pow]
  rw [hzpow, hint_floor]
  by_cases htk : t ≤ k
  · have hsub : (k : ℤ) - t = ((k - t : ℕ) : ℤ) := by omega
    rw [hsub, distinctDiffThreshold_def]
    exact_mod_cast Iff.rfl
  · rw [distinctDiffThreshold_of_le (by omega)]
    refine ⟨fun _ ↦ ?_, fun _ ↦ Nat.zero_le n⟩
    have hneg : (k : ℤ) - t ≤ 0 := by omega
    have hpos1 : (0 : ℤ) ≤ (k : ℤ) + t + 3 := by positivity
    have hpos2 : (0 : ℤ) ≤ (((k + t + 3) ^ (t - 1) / (k + t + 1) ^ (t - 1) : ℕ) : ℤ) :=
      Nat.cast_nonneg _
    have hle0 : ((k : ℤ) - t) * (k + t + 3) *
        (((k + t + 3) ^ (t - 1) / (k + t + 1) ^ (t - 1) : ℕ) : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg hpos1) hpos2
    exact hle0.trans (Nat.cast_nonneg n)

end DistinctDiffThreshold

end Papers.arxiv_2211_04081
