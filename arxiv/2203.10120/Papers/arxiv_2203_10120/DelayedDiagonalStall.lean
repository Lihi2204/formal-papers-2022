module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvin Y. Sukmadji, Umberto Martínez-Peñas,
   Frank R. Kschischang, "Zipper Codes", arXiv:2203.10120 (v2),
   https://arxiv.org/abs/2203.10120, DOI: https://doi.org/10.1109/JLT.2022.3193635. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10120.ErrorFloor

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Zipper Codes: Delayed Diagonal Stall Pattern Elimination and Enumeration

This module formalizes Subsection 5.6.2 of Sukmadji, Martínez-Peñas, and Kschischang
(`arXiv:2203.10120v2`):

1. **Simple-graph adjacency and Proposition 2**:
   - Exact simple-graph adjacency characterization `delayedDiagonalCode_zipperSimpleGraph_adj_iff`.
   - **Proposition 2** (`prop2_delayedDiagonal_min_stall_iff`,
     `prop2_delayedDiagonal_min_stall_iff_div`, `prop2_delayedDiagonal_min_stall_iff_real`): a
     delayed diagonal zipper code has a stall pattern of size `(t + 1)(t + 2)/2` if and only if
     `t * δ + 1 ≤ m` (equivalently `δ ≤ (m - 1) / t` for `t ≥ 1`).
2. **Row-`0` and `M`-row window minimal stall pattern enumeration**:
   - Exact enumeration of minimal stall configurations involving row `0`, proved both for
     `(t + 2)`-cliques (`card_delayedDiagonalRowZeroCliques`) and for genuine `t`-stall patterns
     involving row `0` (`delayedDiagonalRowZeroMinStallPatterns`,
     `card_delayedDiagonalRowZeroMinStallPatterns`).
   - Decoding-window upper bound `M * Nat.choose (m - t * (δ - 1)) (t + 1)` proved both for window
     cliques (`card_delayedDiagonalWindowCliques_le`) and for genuine window `t`-stall patterns
     (`card_minStallPatternsInWindow_delayedDiagonalCode_le`).
   - Concrete parameter evaluations of **Example 3** (`example3_delayedDiagonal_counts`, Fig. 14).

## Main declarations

- `Papers.arxiv_2203_10120.delayedDiagonalCode_zipperSimpleGraph_adj_iff`,
  `Papers.arxiv_2203_10120.prop2_delayedDiagonal_min_stall_iff`,
  `Papers.arxiv_2203_10120.prop2_delayedDiagonal_min_stall_iff_div`,
  `Papers.arxiv_2203_10120.prop2_delayedDiagonal_min_stall_iff_real`.
- `Papers.arxiv_2203_10120.delayedDiagonalRowZeroCliques`,
  `Papers.arxiv_2203_10120.card_delayedDiagonalRowZeroCliques`,
  `Papers.arxiv_2203_10120.delayedDiagonalRowZeroMinStallPatterns`,
  `Papers.arxiv_2203_10120.card_delayedDiagonalRowZeroMinStallPatterns`.
- `Papers.arxiv_2203_10120.delayedDiagonalWindowCliques`,
  `Papers.arxiv_2203_10120.card_delayedDiagonalWindowCliques_le`,
  `Papers.arxiv_2203_10120.card_minStallPatternsInWindow_delayedDiagonalCode_le`,
  `Papers.arxiv_2203_10120.example3_delayedDiagonal_counts`.

## Source correspondence

- `main.tex` (, lines 1126–1207):
  - Subsection 5.6.2 & Proposition 2 (lines 1132–1161):
    `delayedDiagonalCode_zipperSimpleGraph_adj_iff`, `prop2_delayedDiagonal_min_stall_iff`,
    `prop2_delayedDiagonal_min_stall_iff_div`, `prop2_delayedDiagonal_min_stall_iff_real`.
  - Row-`0` and `M`-row window minimal stall enumeration (lines 1163–1185):
    `delayedDiagonalRowZeroCliques`, `card_delayedDiagonalRowZeroCliques`,
    `delayedDiagonalRowZeroMinStallPatterns`, `card_delayedDiagonalRowZeroMinStallPatterns`,
    `delayedDiagonalWindowCliques`, `card_delayedDiagonalWindowCliques_le`,
    `card_minStallPatternsInWindow_delayedDiagonalCode_le`.
  - Example 3 & Fig. 14 (, lines 1186–1206):
    `example3_delayedDiagonal_counts`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2203_10120

open Finset Function ZipperCode

/-! ### Eliminating Small-Sized Stall Patterns: Delayed Diagonal Zipper Codes -/

/-- Exact adjacency characterization in `zipperSimpleGraph (delayedDiagonalCode m δ ...)`: two
rows `u` and `v` are adjacent if and only if `δ ≤ |u - v| ≤ δ + m - 1`. -/
theorem delayedDiagonalCode_zipperSimpleGraph_adj_iff (m δ : ℕ) (hm : 0 < m) (hδ : 0 < δ)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I)
    (u v : ℕ) :
    (zipperSimpleGraph (delayedDiagonalCode m δ hm hδ C I hI hAI)).Adj u v ↔
      (u + δ ≤ v ∧ v ≤ u + δ + m - 1) ∨ (v + δ ≤ u ∧ u ≤ v + δ + m - 1) := by
  rw [zipperSimpleGraph_adj]
  simp only [delayedDiagonalCode_virtualPos, delayedDiagonalCode_interleaver]
  constructor
  · rintro ⟨_, ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩⟩
    · have hj_lt : j.1 < m := hj; exact Or.inr ⟨by omega, by omega⟩
    · have hj_lt : j.1 < m := hj; exact Or.inl ⟨by omega, by omega⟩
  · rintro (⟨huv, hvu⟩ | ⟨hvu, huv⟩)
    · refine ⟨by omega, Or.inr ⟨⟨v - u - δ,
        by simp only [delayedDiagonalCode_rowLen]; omega⟩, ?_, ?_⟩⟩
      · change v - u - δ < m; omega
      · dsimp only; omega
    · refine ⟨by omega, Or.inl ⟨⟨u - v - δ,
        by simp only [delayedDiagonalCode_rowLen]; omega⟩, ?_, ?_⟩⟩
      · change u - v - δ < m; omega
      · dsimp only; omega

private lemma min'_add_card_sub_one_mul_le_max' {A : Finset ℕ} (hA : A.Nonempty) (δ : ℕ)
    (hgap : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x + δ ≤ y ∨ y + δ ≤ x) :
    A.min' hA + (A.card - 1) * δ ≤ A.max' hA := by
  generalize hn : A.card = n
  induction n using Nat.strongRec generalizing A with
  | ind n ih =>
    rcases n with _ | _ | k
    · exact absurd hn (Finset.card_pos.mpr hA).ne'
    · simp only [Nat.add_sub_cancel, zero_mul, add_zero]
      exact Finset.min'_le A _ (Finset.max'_mem A hA)
    · let a₀ := A.min' hA
      let A' := A.erase a₀
      have hA'_card : A'.card = k + 1 := by
        rw [Finset.card_erase_of_mem (Finset.min'_mem A hA), hn]; rfl
      have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by omega)
      let a₁ := A'.min' hA'_ne
      have ha₁_mem : a₁ ∈ A' := Finset.min'_mem A' hA'_ne
      have ha₁_ne : a₁ ≠ a₀ := (Finset.mem_erase.mp ha₁_mem).1
      have ha₁_A : a₁ ∈ A := (Finset.mem_erase.mp ha₁_mem).2
      have ha₀_le_a₁ : a₀ ≤ a₁ := Finset.min'_le A a₁ ha₁_A
      have hstep : a₀ + δ ≤ a₁ := by
        rcases hgap a₀ (Finset.min'_mem A hA) a₁ ha₁_A ha₁_ne.symm with h1 | h2
        · exact h1
        · omega
      have hrec := ih (k + 1) (by omega) hA'_ne
        (fun x hx y hy hxy ↦ hgap x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
        hA'_card
      have hmax_le : A'.max' hA'_ne ≤ A.max' hA :=
        Finset.le_max' A _ (Finset.mem_of_mem_erase (Finset.max'_mem A' hA'_ne))
      have hk_step : (k + 2 - 1) * δ = δ + k * δ := by
        have : k + 2 - 1 = 1 + k := by omega
        rw [this, Nat.add_mul, one_mul]
      calc a₀ + (k + 2 - 1) * δ
          = (a₀ + δ) + k * δ := by rw [hk_step]; ring
        _ ≤ a₁ + k * δ := Nat.add_le_add_right hstep _
        _ ≤ A'.max' hA'_ne := by simpa [a₁] using hrec
        _ ≤ A.max' hA := hmax_le

/-- For a delayed diagonal zipper code with `t`-error-correcting constituent code (`0 < m`,
`0 < δ`), there exists a `t`-stall pattern of minimum size `(t + 1)(t + 2) / 2` if and only if
`t * δ + 1 ≤ m`. -/
theorem prop2_delayedDiagonal_min_stall_iff (m δ t : ℕ) (hm : 0 < m) (hδ : 0 < δ)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) :
    (∃ S : Finset (delayedDiagonalCode m δ hm hδ C I hI hAI).RealPos,
      IsStallPattern (delayedDiagonalCode m δ hm hδ C I hI hAI)
        (isBijectiveInterleaver_delayedDiagonalCode m δ hm hδ C I hI hAI) t S ∧
      2 * S.card = (t + 1) * (t + 2)) ↔ t * δ + 1 ≤ m := by
  rw [prop1_min_stall_iff_clique _ (isBijectiveInterleaver_delayedDiagonalCode m δ hm hδ C I hI hAI)
    (isScattering_delayedDiagonalCode m δ hm hδ C I hI hAI) t]
  constructor
  · rintro ⟨K, hclique, hcard⟩
    have hK_ne : K.Nonempty := Finset.card_pos.mp (by omega)
    have hgap : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → x + δ ≤ y ∨ y + δ ≤ x := by
      intro x hx y hy hxy
      rcases (delayedDiagonalCode_zipperSimpleGraph_adj_iff m δ hm hδ C I hI hAI x y).mp
        (hclique hx hy hxy) with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
    have hspan := min'_add_card_sub_one_mul_le_max' hK_ne δ hgap
    rw [hcard] at hspan
    have hne_mm : K.min' hK_ne ≠ K.max' hK_ne := by
      rintro heq
      have hsub : K ⊆ {K.min' hK_ne} := fun x hx ↦ Finset.mem_singleton.mpr
        (le_antisymm ((Finset.le_max' K x hx).trans heq.symm.le) (Finset.min'_le K x hx))
      have hle := Finset.card_le_card hsub
      rw [hcard, Finset.card_singleton] at hle
      omega
    have hadj_mm := (delayedDiagonalCode_zipperSimpleGraph_adj_iff m δ hm hδ C I hI hAI
      (K.min' hK_ne) (K.max' hK_ne)).mp
      (hclique (Finset.min'_mem K hK_ne) (Finset.max'_mem K hK_ne) hne_mm)
    have hmin_le_max : K.min' hK_ne ≤ K.max' hK_ne :=
      Finset.min'_le K _ (Finset.max'_mem K hK_ne)
    rcases hadj_mm with ⟨_, hle⟩ | ⟨hgt, _⟩
    · have hexp : (t + 2 - 1) * δ = t * δ + δ := by
        have : t + 2 - 1 = t + 1 := by omega
        rw [this, Nat.add_mul, one_mul]
      omega
    · omega
  · intro hbound
    let K := (Finset.range (t + 2)).image (fun r ↦ r * δ)
    have hinj : Function.Injective (fun r ↦ r * δ) := fun r₁ r₂ h ↦ Nat.eq_of_mul_eq_mul_right hδ h
    refine ⟨K, fun u hu v hv huv ↦ ?_,
      (Finset.card_image_of_injective _ hinj).trans (Finset.card_range _)⟩
    rw [delayedDiagonalCode_zipperSimpleGraph_adj_iff]
    obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    have hr₁_lt : r₁ < t + 2 := Finset.mem_range.mp hr₁
    have hr₂_lt : r₂ < t + 2 := Finset.mem_range.mp hr₂
    have hr_ne : r₁ ≠ r₂ := fun h ↦ huv (congrArg (· * δ) h)
    rcases lt_or_gt_of_ne hr_ne with h12 | h21
    · left
      have hle1 : r₁ * δ + δ ≤ r₂ * δ := by nlinarith
      have hle2 : r₂ * δ ≤ r₁ * δ + δ + m - 1 := by
        have hr₂_le : r₂ * δ ≤ (t + 1) * δ := Nat.mul_le_mul_right δ (by omega)
        have hstep : (t + 1) * δ = t * δ + δ := by ring
        omega
      exact ⟨hle1, hle2⟩
    · right
      have hle1 : r₂ * δ + δ ≤ r₁ * δ := by nlinarith
      have hle2 : r₁ * δ ≤ r₂ * δ + δ + m - 1 := by
        have hr₁_le : r₁ * δ ≤ (t + 1) * δ := Nat.mul_le_mul_right δ (by omega)
        have hstep : (t + 1) * δ = t * δ + δ := by ring
        omega
      exact ⟨hle1, hle2⟩

/-- Natural-number division criterion for minimal stall patterns in `delayedDiagonalCode m δ`:
for `1 ≤ t`, a `t`-stall pattern of size `(t + 1)(t + 2) / 2` exists if and only if
`δ ≤ (m - 1) / t`. -/
theorem prop2_delayedDiagonal_min_stall_iff_div (m δ t : ℕ) (hm : 0 < m) (hδ : 0 < δ)
    (ht : 1 ≤ t) (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) :
    (∃ S : Finset (delayedDiagonalCode m δ hm hδ C I hI hAI).RealPos,
      IsStallPattern (delayedDiagonalCode m δ hm hδ C I hI hAI)
        (isBijectiveInterleaver_delayedDiagonalCode m δ hm hδ C I hI hAI) t S ∧
      2 * S.card = (t + 1) * (t + 2)) ↔ δ ≤ (m - 1) / t := by
  rw [prop2_delayedDiagonal_min_stall_iff m δ t hm hδ C I hI hAI,
    Nat.le_div_iff_mul_le ht, mul_comm]
  omega

/-- Real-valued criterion for minimal stall patterns in `delayedDiagonalCode m δ`: for `1 ≤ t`, a
`t`-stall pattern of size `(t + 1)(t + 2) / 2` exists if and only if
`(δ : ℝ) ≤ ((m : ℝ) - 1) / t`. -/
theorem prop2_delayedDiagonal_min_stall_iff_real (m δ t : ℕ) (hm : 0 < m) (hδ : 0 < δ)
    (ht : 1 ≤ t) (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) :
    (∃ S : Finset (delayedDiagonalCode m δ hm hδ C I hI hAI).RealPos,
      IsStallPattern (delayedDiagonalCode m δ hm hδ C I hI hAI)
        (isBijectiveInterleaver_delayedDiagonalCode m δ hm hδ C I hI hAI) t S ∧
      2 * S.card = (t + 1) * (t + 2)) ↔ (δ : ℝ) ≤ ((m : ℝ) - 1) / t := by
  rw [prop2_delayedDiagonal_min_stall_iff m δ t hm hδ C I hI hAI]
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  rw [le_div_iff₀ ht_pos]
  constructor
  · intro h
    have h' : ((t * δ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith
  · intro h
    have h' : ((t * δ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by push_cast; linarith
    exact_mod_cast h'

/-- The finite set of `(t + 2)`-cliques of a delayed diagonal zipper code (`m`, `δ`) whose
minimum row index is `0`. -/
def delayedDiagonalRowZeroCliques (m δ t : ℕ) : Finset (Finset ℕ) :=
  (((Finset.Icc δ (δ + m - 1)).powersetCard (t + 1)).filter fun J ↦
    ∀ x ∈ J, ∀ y ∈ J, x ≠ y → x + δ ≤ y ∨ y + δ ≤ x).image (insert 0)

theorem mem_delayedDiagonalRowZeroCliques_iff (m δ t : ℕ) (hm : 0 < m) (hδ : 0 < δ)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I)
    (K : Finset ℕ) :
    K ∈ delayedDiagonalRowZeroCliques m δ t ↔
      0 ∈ K ∧
        (zipperSimpleGraph (delayedDiagonalCode m δ hm hδ C I hI hAI)).IsNClique (t + 2) K := by
  simp only [delayedDiagonalRowZeroCliques, Finset.mem_image, Finset.mem_filter,
    Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_Icc, SimpleGraph.isNClique_iff,
    SimpleGraph.isClique_iff, Set.Pairwise, Finset.mem_coe,
    delayedDiagonalCode_zipperSimpleGraph_adj_iff m δ hm hδ C I hI hAI]
  constructor
  · rintro ⟨J, ⟨⟨hJ_icc, hJ_card⟩, hJ_gap⟩, rfl⟩
    have h0_notMem : 0 ∉ J := fun h0 ↦ by have := (hJ_icc h0).1; omega
    refine ⟨Finset.mem_insert_self 0 J, fun u hu v hv huv ↦ ?_, ?_⟩
    · simp only [Finset.mem_insert] at hu hv
      rcases hu with rfl | huJ <;> rcases hv with rfl | hvJ
      · exact absurd rfl huv
      · have hb := hJ_icc hvJ; exact Or.inl ⟨by omega, by omega⟩
      · have hb := hJ_icc huJ; exact Or.inr ⟨by omega, by omega⟩
      · rcases hJ_gap u huJ v hvJ huv with h1 | h2
        · have hb := hJ_icc hvJ; exact Or.inl ⟨h1, by omega⟩
        · have hb := hJ_icc huJ; exact Or.inr ⟨h2, by omega⟩
    · rw [Finset.card_insert_of_notMem h0_notMem, hJ_card]
  · rintro ⟨h0K, hadj, hK_card⟩
    refine ⟨K.erase 0, ⟨⟨fun x hx ↦ ?_, ?_⟩, fun x hx y hy hxy ↦ ?_⟩,
      Finset.insert_erase h0K⟩
    · obtain ⟨hx0, hxK⟩ := Finset.mem_erase.mp hx
      rcases hadj h0K hxK hx0.symm with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact ⟨by omega, by omega⟩
      · omega
    · rw [Finset.card_erase_of_mem h0K, hK_card]; rfl
    · obtain ⟨_, hxK⟩ := Finset.mem_erase.mp hx
      obtain ⟨_, hyK⟩ := Finset.mem_erase.mp hy
      rcases hadj hxK hyK hxy with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1

private def setRank (S : Finset ℕ) (x : ℕ) : ℕ :=
  #(S.filter fun y ↦ y < x)

private lemma setRank_lt_card {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) : setRank S x < S.card := by
  refine Finset.card_lt_card ⟨Finset.filter_subset _ S, fun hsub ↦ ?_⟩
  have hmem : x ∈ S.filter (fun y ↦ y < x) := hsub hx
  exact (Finset.mem_filter.mp hmem).2.false

private lemma setRank_strictMonoOn (S : Finset ℕ) : StrictMonoOn (setRank S) (S : Set ℕ) := by
  intro x hx y _ hxy
  refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans hxy⟩
  · have hmem : x ∈ S.filter (fun z ↦ z < x) :=
      hsub (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hx, hxy⟩)
    exact (Finset.mem_filter.mp hmem).2.false

private lemma setRank_image_of_strictMono {S : Finset ℕ} {f : ℕ → ℕ}
    (hf : StrictMonoOn f (S : Set ℕ)) {x : ℕ} (hx : x ∈ S) :
    setRank (S.image f) (f x) = setRank S x := by
  dsimp only [setRank]
  symm
  refine Finset.card_bij (s := S.filter fun y ↦ y < x) (t := (S.image f).filter fun z ↦ z < f x)
    (fun y _ ↦ f y)
    (fun y hy ↦ by
      obtain ⟨hyS, hyx⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hyS, hf hyS hx hyx⟩)
    (fun y₁ hy₁ y₂ hy₂ heq ↦
      hf.injOn (Finset.mem_filter.mp hy₁).1 (Finset.mem_filter.mp hy₂).1 heq)
    (fun z hz ↦ by
      obtain ⟨hzImg, hzl⟩ := Finset.mem_filter.mp hz
      obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hzImg
      have hyx : y < x := by
        rcases lt_trichotomy y x with hlt | rfl | hgt
        · exact hlt
        · exact absurd hzl (lt_irrefl _)
        · exact absurd (hf hx hyS hgt) (not_lt.mpr hzl.le)
      exact ⟨y, Finset.mem_filter.mpr ⟨hyS, hyx⟩, rfl⟩)

private lemma gap_add_mul_delta_le {J : Finset ℕ} {δ : ℕ}
    (hgap : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → x + δ ≤ y ∨ y + δ ≤ x)
    {a b : ℕ} (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b) :
    a + (setRank J b - setRank J a) * δ ≤ b := by
  let I := J.filter fun w ↦ a ≤ w ∧ w ≤ b
  have hI_ne : I.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, le_rfl, hab⟩⟩
  have hmin : I.min' hI_ne = a := le_antisymm
    (Finset.min'_le I a (Finset.mem_filter.mpr ⟨ha, le_rfl, hab⟩))
    (Finset.mem_filter.mp (Finset.min'_mem I hI_ne)).2.1
  have hmax : I.max' hI_ne = b := le_antisymm
    (Finset.mem_filter.mp (Finset.max'_mem I hI_ne)).2.2
    (Finset.le_max' I b (Finset.mem_filter.mpr ⟨hb, hab, le_rfl⟩))
  have hsplit : J.filter (fun w ↦ w < b) = (J.filter fun w ↦ w < a) ∪ (I.erase b) := by
    ext w
    dsimp only [I]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    by_cases hwJ : w ∈ J <;> simp [hwJ]; omega
  have hdisj : Disjoint (J.filter fun w ↦ w < a) (I.erase b) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    dsimp only [I] at h2
    simp only [Finset.mem_filter, Finset.mem_erase] at h1 h2; omega
  have hb_mem_I : b ∈ I := Finset.mem_filter.mpr ⟨hb, hab, le_rfl⟩
  have hrank_diff : setRank J b - setRank J a = I.card - 1 := by
    have hcard := congrArg Finset.card hsplit
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hb_mem_I] at hcard
    dsimp only [setRank]; omega
  have hspan := min'_add_card_sub_one_mul_le_max' hI_ne δ
    (fun x hx y hy hxy ↦ hgap x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)
  rwa [hmin, hmax, ← hrank_diff] at hspan

private lemma gap_add_mul_le {J : Finset ℕ} {δ : ℕ}
    (hgap : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → x + δ ≤ y ∨ y + δ ≤ x)
    {a b : ℕ} (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b) :
    a + (setRank J b - setRank J a) * (δ - 1) ≤ b := by
  have hspan := gap_add_mul_delta_le hgap ha hb hab
  have hmul_le : (setRank J b - setRank J a) * (δ - 1) ≤ (setRank J b - setRank J a) * δ :=
    Nat.mul_le_mul_left _ (by omega)
  linarith

/-- Exact count of minimal `(t + 2)`-cliques involving row `0` in a delayed diagonal zipper code
(`0 < m`, `0 < δ`):
`#(delayedDiagonalRowZeroCliques m δ t) = Nat.choose (m - t * (δ - 1)) (t + 1)`. -/
theorem card_delayedDiagonalRowZeroCliques (m δ t : ℕ) (hm : 0 < m) (hδ : 0 < δ) :
    (delayedDiagonalRowZeroCliques m δ t).card = Nat.choose (m - t * (δ - 1)) (t + 1) := by
  let ValidJ := ((Finset.Icc δ (δ + m - 1)).powersetCard (t + 1)).filter fun J ↦
    ∀ x ∈ J, ∀ y ∈ J, x ≠ y → x + δ ≤ y ∨ y + δ ≤ x
  have hinj_ins : Set.InjOn (insert 0) (ValidJ : Set (Finset ℕ)) := by
    intro J₁ hJ₁ J₂ hJ₂ heq
    have h0₁ : 0 ∉ J₁ := fun h0 ↦ by
      have := (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ₁).1).1 h0)).1
      omega
    have h0₂ : 0 ∉ J₂ := fun h0 ↦ by
      have := (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ₂).1).1 h0)).1
      omega
    ext x
    have hx := Finset.ext_iff.mp heq x
    simp only [Finset.mem_insert] at hx
    by_cases hx0 : x = 0
    · subst hx0; exact iff_of_false h0₁ h0₂
    · tauto
  have hcompact_card :
      ((Finset.range (m - t * (δ - 1))).powersetCard (t + 1)).card =
        Nat.choose (m - t * (δ - 1)) (t + 1) := by
    rw [Finset.card_powersetCard, Finset.card_range]
  suffices h : ((Finset.range (m - t * (δ - 1))).powersetCard (t + 1)).card = ValidJ.card by
    rw [delayedDiagonalRowZeroCliques, Finset.card_image_of_injOn hinj_ins, ← h, hcompact_card]
  refine Finset.card_bij
    (fun C _ ↦ C.image fun c ↦ δ + c + setRank C c * (δ - 1))
    (fun C hC ↦ ?_) (fun C₁ hC₁ C₂ hC₂ heq ↦ ?_) (fun J hJ ↦ ?_)
  · obtain ⟨hC_sub, hC_card⟩ := Finset.mem_powersetCard.mp hC
    let g : ℕ → ℕ := fun c ↦ δ + c + setRank C c * (δ - 1)
    have hg_mono : StrictMonoOn g (C : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only [g]
      have hr : setRank C x + 1 ≤ setRank C y := setRank_strictMonoOn C hx hy hxy
      have hmul : setRank C x * (δ - 1) + (δ - 1) ≤ setRank C y * (δ - 1) := by
        calc setRank C x * (δ - 1) + (δ - 1)
            = (setRank C x + 1) * (δ - 1) := by ring
          _ ≤ setRank C y * (δ - 1) := Nat.mul_le_mul_right (δ - 1) hr
      omega
    simp only [ValidJ, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
      Finset.mem_image, Finset.mem_Icc]
    refine ⟨⟨?_, (Finset.card_image_of_injOn hg_mono.injOn).trans hC_card⟩, ?_⟩
    · rintro _ ⟨c, hcC, rfl⟩
      have hc_lt : c < m - t * (δ - 1) := Finset.mem_range.mp (hC_sub hcC)
      have hr_le : setRank C c ≤ t := by have := setRank_lt_card hcC; omega
      have hmul : setRank C c * (δ - 1) ≤ t * (δ - 1) := Nat.mul_le_mul_right _ hr_le
      omega
    · rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ hne
      have hc_ne : c₁ ≠ c₂ := fun h ↦ hne (congrArg g h)
      rcases lt_or_gt_of_ne hc_ne with h12 | h21
      · left
        have hr : setRank C c₁ + 1 ≤ setRank C c₂ := setRank_strictMonoOn C hc₁ hc₂ h12
        have hmul : setRank C c₁ * (δ - 1) + (δ - 1) ≤ setRank C c₂ * (δ - 1) := by
          calc setRank C c₁ * (δ - 1) + (δ - 1)
              = (setRank C c₁ + 1) * (δ - 1) := by ring
            _ ≤ setRank C c₂ * (δ - 1) := Nat.mul_le_mul_right (δ - 1) hr
        omega
      · right
        have hr : setRank C c₂ + 1 ≤ setRank C c₁ := setRank_strictMonoOn C hc₂ hc₁ h21
        have hmul : setRank C c₂ * (δ - 1) + (δ - 1) ≤ setRank C c₁ * (δ - 1) := by
          calc setRank C c₂ * (δ - 1) + (δ - 1)
              = (setRank C c₂ + 1) * (δ - 1) := by ring
            _ ≤ setRank C c₁ * (δ - 1) := Nat.mul_le_mul_right (δ - 1) hr
        omega
  · have hmono₁ : StrictMonoOn (fun c ↦ δ + c + setRank C₁ c * (δ - 1)) (C₁ : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only
      have hr := setRank_strictMonoOn C₁ hx hy hxy
      have hmul : setRank C₁ x * (δ - 1) + (δ - 1) ≤ setRank C₁ y * (δ - 1) := by
        calc setRank C₁ x * (δ - 1) + (δ - 1)
            = (setRank C₁ x + 1) * (δ - 1) := by ring
          _ ≤ setRank C₁ y * (δ - 1) := Nat.mul_le_mul_right (δ - 1) hr
      omega
    have hmono₂ : StrictMonoOn (fun c ↦ δ + c + setRank C₂ c * (δ - 1)) (C₂ : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only
      have hr := setRank_strictMonoOn C₂ hx hy hxy
      have hmul : setRank C₂ x * (δ - 1) + (δ - 1) ≤ setRank C₂ y * (δ - 1) := by
        calc setRank C₂ x * (δ - 1) + (δ - 1)
            = (setRank C₂ x + 1) * (δ - 1) := by ring
          _ ≤ setRank C₂ y * (δ - 1) := Nat.mul_le_mul_right (δ - 1) hr
      omega
    ext c
    have hc_iff := Finset.ext_iff.mp heq (δ + c + setRank C₁ c * (δ - 1))
    constructor
    · intro hc₁
      obtain ⟨c', hc'₂, hval⟩ := Finset.mem_image.mp
        (hc_iff.mp (Finset.mem_image_of_mem _ hc₁))
      have hr_eq : setRank C₂ c' = setRank C₁ c := by
        calc setRank C₂ c'
            = setRank (C₂.image fun c ↦ δ + c + setRank C₂ c * (δ - 1))
                (δ + c' + setRank C₂ c' * (δ - 1)) :=
              (setRank_image_of_strictMono hmono₂ hc'₂).symm
          _ = setRank (C₁.image fun c ↦ δ + c + setRank C₁ c * (δ - 1))
                (δ + c + setRank C₁ c * (δ - 1)) := by
              rw [heq, hval]
          _ = setRank C₁ c := setRank_image_of_strictMono hmono₁ hc₁
      have hceq : c' = c := by rw [hr_eq] at hval; omega
      rwa [← hceq]
    · intro hc₂
      have hc₂_iff := Finset.ext_iff.mp heq (δ + c + setRank C₂ c * (δ - 1))
      obtain ⟨c', hc'₁, hval⟩ := Finset.mem_image.mp
        (hc₂_iff.mpr (Finset.mem_image_of_mem _ hc₂))
      have hr_eq : setRank C₁ c' = setRank C₂ c := by
        calc setRank C₁ c'
            = setRank (C₁.image fun c ↦ δ + c + setRank C₁ c * (δ - 1))
                (δ + c' + setRank C₁ c' * (δ - 1)) :=
              (setRank_image_of_strictMono hmono₁ hc'₁).symm
          _ = setRank (C₂.image fun c ↦ δ + c + setRank C₂ c * (δ - 1))
                (δ + c + setRank C₂ c * (δ - 1)) := by
              rw [← heq, hval]
          _ = setRank C₂ c := setRank_image_of_strictMono hmono₂ hc₂
      have hceq : c' = c := by rw [hr_eq] at hval; omega
      rwa [← hceq]
  · obtain ⟨hJ_pow, hJ_gap⟩ := Finset.mem_filter.mp hJ
    obtain ⟨hJ_icc, hJ_card⟩ := Finset.mem_powersetCard.mp hJ_pow
    let f : ℕ → ℕ := fun j ↦ j - δ - setRank J j * (δ - 1)
    have hbase : ∀ z ∈ J, δ + setRank J z * (δ - 1) ≤ z := by
      intro z hz
      have hJ_ne : J.Nonempty := ⟨z, hz⟩
      have hmin_mem := Finset.min'_mem J hJ_ne
      have hmin_ge : δ ≤ J.min' hJ_ne := (Finset.mem_Icc.mp (hJ_icc hmin_mem)).1
      have hrank_min : setRank J (J.min' hJ_ne) = 0 := by
        rw [setRank, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw; exact not_lt.mpr (Finset.min'_le J w hw)
      have hg := gap_add_mul_le hJ_gap hmin_mem hz (Finset.min'_le J z hz)
      rw [hrank_min, Nat.sub_zero] at hg; omega
    have hf_mono : StrictMonoOn f (J : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only [f]
      rw [Nat.sub_sub, Nat.sub_sub]
      have hle_x := hbase x hx
      have hle_y := hbase y hy
      have hr : setRank J x + 1 ≤ setRank J y := setRank_strictMonoOn J hx hy hxy
      have hspan := gap_add_mul_delta_le hJ_gap hx hy hxy.le
      have hmul_sub : (setRank J y - setRank J x) * (δ - 1) =
          setRank J y * (δ - 1) - setRank J x * (δ - 1) :=
        Nat.sub_mul (setRank J y) (setRank J x) (δ - 1)
      have hmul_mono : setRank J x * (δ - 1) ≤ setRank J y * (δ - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hdelta_eq : (setRank J y - setRank J x) * δ =
          (setRank J y - setRank J x) * (δ - 1) + (setRank J y - setRank J x) := by
        have h1 : δ = (δ - 1) + 1 := by omega
        conv_lhs => rw [h1]
        ring
      rw [hdelta_eq, hmul_sub] at hspan
      omega
    let C := J.image f
    have hC_mem : C ∈ (Finset.range (m - t * (δ - 1))).powersetCard (t + 1) := by
      simp only [C, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_image, Finset.mem_range]
      refine ⟨?_, (Finset.card_image_of_injOn hf_mono.injOn).trans hJ_card⟩
      rintro _ ⟨j, hjJ, rfl⟩
      dsimp only [f]
      rw [Nat.sub_sub]
      have hJ_ne : J.Nonempty := ⟨j, hjJ⟩
      let jMax := J.max' hJ_ne
      have hjMax_mem : jMax ∈ J := Finset.max'_mem J hJ_ne
      have hj_le_max : j ≤ jMax := Finset.le_max' J j hjJ
      have hle_j := hbase j hjJ
      have hjMax_le : jMax ≤ δ + m - 1 := (Finset.mem_Icc.mp (hJ_icc hjMax_mem)).2
      have hrank_max : setRank J jMax = t := by
        have hsp : J.filter (fun w ↦ w < jMax) = J.erase jMax := by
          ext w; simp only [Finset.mem_filter, Finset.mem_erase]
          refine ⟨fun ⟨hwJ, hlt⟩ ↦ ⟨hlt.ne, hwJ⟩, fun ⟨hne, hwJ⟩ ↦
            ⟨hwJ, lt_of_le_of_ne (Finset.le_max' J w hwJ) hne⟩⟩
        rw [setRank, hsp, Finset.card_erase_of_mem hjMax_mem, hJ_card]; rfl
      have hg := gap_add_mul_le hJ_gap hjJ hjMax_mem hj_le_max
      have hsub_mul : (t - setRank J j) * (δ - 1) = t * (δ - 1) - setRank J j * (δ - 1) :=
        Nat.sub_mul t (setRank J j) (δ - 1)
      have hr_le : setRank J j ≤ t := by have := setRank_lt_card hjJ; omega
      have hmul_le : setRank J j * (δ - 1) ≤ t * (δ - 1) := Nat.mul_le_mul_right _ hr_le
      rw [hrank_max, hsub_mul] at hg
      omega
    refine ⟨C, hC_mem, ?_⟩
    ext j
    constructor
    · intro hjImg
      obtain ⟨c, hcC, rfl⟩ := Finset.mem_image.mp hjImg
      obtain ⟨j', hj'J, rfl⟩ := Finset.mem_image.mp hcC
      have hrank_eq : setRank C (f j') = setRank J j' :=
        setRank_image_of_strictMono hf_mono hj'J
      rw [hrank_eq]
      dsimp only [f]
      rw [Nat.sub_sub]
      have hle_j' := hbase j' hj'J
      have heq_j' : δ + (j' - (δ + setRank J j' * (δ - 1))) + setRank J j' * (δ - 1) = j' := by
        omega
      rwa [heq_j']
    · intro hjJ
      refine Finset.mem_image.mpr ⟨f j, Finset.mem_image_of_mem f hjJ, ?_⟩
      have hrank_eq : setRank C (f j) = setRank J j :=
        setRank_image_of_strictMono hf_mono hjJ
      rw [hrank_eq]
      dsimp only [f]
      rw [Nat.sub_sub]
      have hle_j := hbase j hjJ
      omega

/-- The finite set of genuine `t`-stall patterns `S` of minimum size `(t + 1)(t + 2) / 2` in
`delayedDiagonalCode m δ` whose affected rows include row `0` (`0 ∈ π(S^*)`). -/
noncomputable def delayedDiagonalRowZeroMinStallPatterns (m δ t : ℕ) (hm : 0 < m) (hδ : 0 < δ)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) :
    Finset (Finset (delayedDiagonalCode m δ hm hδ C I hI hAI).RealPos) := by
  classical
  let Z := delayedDiagonalCode m δ hm hδ C I hI hAI
  let hbij := isBijectiveInterleaver_delayedDiagonalCode m δ hm hδ C I hI hAI
  exact (minStallPatternsInWindow Z hbij (δ + m) t).filter fun S ↦
    0 ∈ affectedRows Z hbij S

@[simp]
theorem mem_delayedDiagonalRowZeroMinStallPatterns_iff (m δ t : ℕ) (hm : 0 < m) (hδ : 0 < δ)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I)
    (S : Finset (delayedDiagonalCode m δ hm hδ C I hI hAI).RealPos) :
    S ∈ delayedDiagonalRowZeroMinStallPatterns m δ t hm hδ C I hI hAI ↔
      0 ∈ affectedRows (delayedDiagonalCode m δ hm hδ C I hI hAI)
            (isBijectiveInterleaver_delayedDiagonalCode m δ hm hδ C I hI hAI) S ∧
        IsStallPattern (delayedDiagonalCode m δ hm hδ C I hI hAI)
          (isBijectiveInterleaver_delayedDiagonalCode m δ hm hδ C I hI hAI) t S ∧
        2 * S.card = (t + 1) * (t + 2) := by
  classical
  let Z := delayedDiagonalCode m δ hm hδ C I hI hAI
  let hbij := isBijectiveInterleaver_delayedDiagonalCode m δ hm hδ C I hI hAI
  let hsc := isScattering_delayedDiagonalCode m δ hm hδ C I hI hAI
  simp only [delayedDiagonalRowZeroMinStallPatterns, Finset.mem_filter,
    mem_minStallPatternsInWindow]
  constructor
  · rintro ⟨⟨_, hst, hcard⟩, h0⟩
    exact ⟨h0, hst, hcard⟩
  · rintro ⟨h0, hst, hcard⟩
    refine ⟨⟨fun u hu ↦ ?_, hst, hcard⟩, h0⟩
    by_cases hu0 : u = 0
    · subst hu0; omega
    · have hcl := min_stall_affectedRows_isClique Z hbij hsc hst hcard
      have hadj0 := (delayedDiagonalCode_zipperSimpleGraph_adj_iff m δ hm hδ C I hI hAI 0 u).mp
        (hcl.1 h0 hu (Ne.symm hu0))
      omega

/-- Exact count of genuine minimal `t`-stall patterns of size `(t + 1)(t + 2) / 2` involving row
`0` in `delayedDiagonalCode m δ` (`0 < m`, `0 < δ`):
`#(delayedDiagonalRowZeroMinStallPatterns m δ t ...) = Nat.choose (m - t * (δ - 1)) (t + 1)`. -/
theorem card_delayedDiagonalRowZeroMinStallPatterns (m δ t : ℕ) (hm : 0 < m) (hδ : 0 < δ)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) :
    (delayedDiagonalRowZeroMinStallPatterns m δ t hm hδ C I hI hAI).card =
      Nat.choose (m - t * (δ - 1)) (t + 1) := by
  classical
  let Z := delayedDiagonalCode m δ hm hδ C I hI hAI
  let hbij := isBijectiveInterleaver_delayedDiagonalCode m δ hm hδ C I hI hAI
  let hsc := isScattering_delayedDiagonalCode m δ hm hδ C I hI hAI
  rw [← card_delayedDiagonalRowZeroCliques m δ t hm hδ]
  have hcl_eq : delayedDiagonalRowZeroCliques m δ t =
      (windowCliques Z (δ + m) t).filter (fun K ↦ 0 ∈ K) := by
    ext K
    rw [mem_delayedDiagonalRowZeroCliques_iff m δ t hm hδ C I hI hAI K, Finset.mem_filter,
      mem_windowCliques]
    constructor
    · rintro ⟨h0, hcl⟩
      refine ⟨⟨fun u hu ↦ ?_, hcl⟩, h0⟩
      by_cases hu0 : u = 0
      · subst hu0; omega
      · have hadj := (delayedDiagonalCode_zipperSimpleGraph_adj_iff m δ hm hδ C I hI hAI 0 u).mp
          (hcl.1 h0 hu (Ne.symm hu0))
        omega
    · rintro ⟨⟨_, hcl⟩, h0⟩
      exact ⟨h0, hcl⟩
  rw [hcl_eq]
  have hbij_win := card_minStallPatternsInWindow_eq_cliques Z hbij hsc (δ + m) t
  have hmap : ∀ S ∈ minStallPatternsInWindow Z hbij (δ + m) t,
      affectedRows Z hbij S ∈ windowCliques Z (δ + m) t := by
    intro S hSw
    obtain ⟨haff, hst, hcard⟩ := (mem_minStallPatternsInWindow Z hbij (δ + m) t S).mp hSw
    exact (mem_windowCliques Z (δ + m) t _).mpr
      ⟨haff, min_stall_affectedRows_isClique Z hbij hsc hst hcard⟩
  have hinj_win : Set.InjOn (affectedRows Z hbij)
      (minStallPatternsInWindow Z hbij (δ + m) t : Set (Finset Z.RealPos)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    obtain ⟨_, hst₁, hc₁⟩ := (mem_minStallPatternsInWindow Z hbij (δ + m) t S₁).mp hS₁
    obtain ⟨_, hst₂, hc₂⟩ := (mem_minStallPatternsInWindow Z hbij (δ + m) t S₂).mp hS₂
    exact min_stall_eq_of_affectedRows_eq Z hbij hsc hst₁ hc₁ hst₂ hc₂ heq
  have himg_eq : (minStallPatternsInWindow Z hbij (δ + m) t).image (affectedRows Z hbij) =
      windowCliques Z (δ + m) t := by
    refine Finset.eq_of_subset_of_card_le (fun K' hK' ↦ ?_) ?_
    · obtain ⟨S, hSw, rfl⟩ := Finset.mem_image.mp hK'
      exact hmap S hSw
    · rw [Finset.card_image_of_injOn hinj_win, hbij_win]
  refine Finset.card_bij (fun S _ ↦ affectedRows Z hbij S)
    (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_) (fun K hK ↦ ?_)
  · obtain ⟨hS_win, h0⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨hmap S hS_win, h0⟩
  · exact hinj_win (Finset.mem_filter.mp hS₁).1 (Finset.mem_filter.mp hS₂).1 heq
  · obtain ⟨hK_win, h0K⟩ := Finset.mem_filter.mp hK
    obtain ⟨S, hSw, hSK⟩ := Finset.mem_image.mp (himg_eq ▸ hK_win)
    exact ⟨S, Finset.mem_filter.mpr ⟨hSw, hSK.symm ▸ h0K⟩, hSK⟩

/-- The finite set of `(t + 2)`-cliques of a delayed diagonal zipper code (`m`, `δ`) contained in
an `M`-row decoding window `{0, ..., M - 1}`. -/
def delayedDiagonalWindowCliques (m δ M t : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range M).powersetCard (t + 2)).filter fun K ↦
    ∀ u ∈ K, ∀ v ∈ K, u ≠ v →
      (u + δ ≤ v ∧ v ≤ u + δ + m - 1) ∨ (v + δ ≤ u ∧ u ≤ v + δ + m - 1)

theorem mem_delayedDiagonalWindowCliques_iff (m δ M t : ℕ) (hm : 0 < m) (hδ : 0 < δ)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I)
    (K : Finset ℕ) :
    K ∈ delayedDiagonalWindowCliques m δ M t ↔
      (∀ u ∈ K, u < M) ∧
        (zipperSimpleGraph (delayedDiagonalCode m δ hm hδ C I hI hAI)).IsNClique (t + 2) K := by
  simp only [delayedDiagonalWindowCliques, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_iff, Finset.mem_range, SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff,
    Set.Pairwise, Finset.mem_coe,
    delayedDiagonalCode_zipperSimpleGraph_adj_iff m δ hm hδ C I hI hAI]
  tauto

theorem windowCliques_delayedDiagonalCode_eq (m δ M t : ℕ) (hm : 0 < m) (hδ : 0 < δ)
    (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) :
    windowCliques (delayedDiagonalCode m δ hm hδ C I hI hAI) M t =
      delayedDiagonalWindowCliques m δ M t := by
  ext K
  rw [mem_windowCliques, mem_delayedDiagonalWindowCliques_iff m δ M t hm hδ C I hI hAI]

/-- Upper bound on `(t + 2)`-cliques in an `M`-row decoding window of a delayed diagonal zipper
code (`0 < m`, `0 < δ`):
`#(delayedDiagonalWindowCliques m δ M t) ≤ M * Nat.choose (m - t * (δ - 1)) (t + 1)`. -/
theorem card_delayedDiagonalWindowCliques_le (m δ M t : ℕ) (hm : 0 < m) (hδ : 0 < δ) :
    (delayedDiagonalWindowCliques m δ M t).card ≤ M * Nat.choose (m - t * (δ - 1)) (t + 1) := by
  classical
  conv_rhs =>
    rw [← card_delayedDiagonalRowZeroCliques m δ t hm hδ, ← Finset.card_range M,
      ← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun K ↦ if hK : K.Nonempty then (K.min' hK, K.image (fun x ↦ x - K.min' hK)) else (0, ∅))
    (fun K hK ↦ ?_) (fun K₁ hK₁ K₂ hK₂ heq ↦ ?_)
  · obtain ⟨hK_pow, hclique⟩ := Finset.mem_filter.mp hK
    obtain ⟨hK_sub, hK_card⟩ := Finset.mem_powersetCard.mp hK_pow
    have hK_ne : K.Nonempty := Finset.card_pos.mp (by omega)
    simp only [hK_ne, ↓reduceDIte, Finset.mem_coe, Finset.mem_product]
    refine ⟨hK_sub (Finset.min'_mem K hK_ne), ?_⟩
    simp only [delayedDiagonalRowZeroCliques, Finset.mem_image, Finset.mem_filter,
      Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_Icc]
    have hinj_sub : Set.InjOn (fun x ↦ x - K.min' hK_ne) (K : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hx_ge := Finset.min'_le K x hx
      have hy_ge := Finset.min'_le K y hy
      omega
    let K0 := K.image (fun x ↦ x - K.min' hK_ne)
    have h0_mem : 0 ∈ K0 :=
      Finset.mem_image.mpr ⟨K.min' hK_ne, Finset.min'_mem K hK_ne, Nat.sub_self _⟩
    refine ⟨K0.erase 0, ⟨⟨fun u hu ↦ ?_, ?_⟩, fun u hu v hv huv ↦ ?_⟩,
      Finset.insert_erase h0_mem⟩
    · obtain ⟨hu0, huK0⟩ := Finset.mem_erase.mp hu
      obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp huK0
      have hx_ge := Finset.min'_le K x hxK
      have hx_ne : K.min' hK_ne ≠ x := fun h ↦ hu0 (by rw [← h, Nat.sub_self])
      rcases hclique (K.min' hK_ne) (Finset.min'_mem K hK_ne) x hxK hx_ne with
        ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact ⟨by omega, by omega⟩
      · omega
    · rw [Finset.card_erase_of_mem h0_mem,
        (Finset.card_image_of_injOn hinj_sub).trans hK_card]; rfl
    · obtain ⟨_, huK0⟩ := Finset.mem_erase.mp hu
      obtain ⟨_, hvK0⟩ := Finset.mem_erase.mp hv
      obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp huK0
      obtain ⟨y, hyK, rfl⟩ := Finset.mem_image.mp hvK0
      have hxy : x ≠ y := fun h ↦ huv (congrArg (· - K.min' hK_ne) h)
      have hx_ge := Finset.min'_le K x hxK
      have hy_ge := Finset.min'_le K y hyK
      rcases hclique x hxK y hyK hxy with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  · obtain ⟨hK₁_pow, _⟩ := Finset.mem_filter.mp hK₁
    obtain ⟨hK₂_pow, _⟩ := Finset.mem_filter.mp hK₂
    have hK₁_ne : K₁.Nonempty :=
      Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hK₁_pow).2]; omega)
    have hK₂_ne : K₂.Nonempty :=
      Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hK₂_pow).2]; omega)
    simp only [hK₁_ne, hK₂_ne, ↓reduceDIte, Prod.mk.injEq] at heq
    obtain ⟨hmin_eq, himg_eq⟩ := heq
    ext x
    constructor
    · intro hx₁
      have hx_ge := Finset.min'_le K₁ x hx₁
      have hmem : x - K₁.min' hK₁_ne ∈ K₂.image (fun y ↦ y - K₂.min' hK₂_ne) := by
        rw [← himg_eq]; exact Finset.mem_image_of_mem _ hx₁
      obtain ⟨y, hy₂, hy_eq⟩ := Finset.mem_image.mp hmem
      have hy_ge := Finset.min'_le K₂ y hy₂
      have hxy : y = x := by omega
      rwa [← hxy]
    · intro hx₂
      have hx_ge := Finset.min'_le K₂ x hx₂
      have hmem : x - K₂.min' hK₂_ne ∈ K₁.image (fun y ↦ y - K₁.min' hK₁_ne) := by
        rw [himg_eq]; exact Finset.mem_image_of_mem _ hx₂
      obtain ⟨y, hy₁, hy_eq⟩ := Finset.mem_image.mp hmem
      have hy_ge := Finset.min'_le K₁ y hy₁
      have hxy : y = x := by omega
      rwa [← hxy]

/-- Upper bound for genuine minimal `t`-stall patterns in an `M`-row decoding window of
`delayedDiagonalCode m δ` (`0 < m`, `0 < δ`): the count in an `M`-row window is at most
`M * Nat.choose (m - t * (δ - 1)) (t + 1)`. -/
theorem card_minStallPatternsInWindow_delayedDiagonalCode_le (m δ M t : ℕ) (hm : 0 < m)
    (hδ : 0 < δ) (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * m))) (I : Set (Fin (2 * m)))
    (hI : TauCeti.IsInformationSet C I) (hAI : {j : Fin (2 * m) | j.1 < m} ⊆ I) :
    (minStallPatternsInWindow (delayedDiagonalCode m δ hm hδ C I hI hAI)
        (isBijectiveInterleaver_delayedDiagonalCode m δ hm hδ C I hI hAI) M t).card ≤
      M * Nat.choose (m - t * (δ - 1)) (t + 1) := by
  rw [card_minStallPatternsInWindow_eq_cliques _
    (isBijectiveInterleaver_delayedDiagonalCode m δ hm hδ C I hI hAI)
    (isScattering_delayedDiagonalCode m δ hm hδ C I hI hAI) M t,
    windowCliques_delayedDiagonalCode_eq m δ M t hm hδ C I hI hAI]
  exact card_delayedDiagonalWindowCliques_le m δ M t hm hδ

/-- For `m = 1000` and `t = 3`, there are `Nat.choose 1000 4 = 41417124750` minimal stall patterns
involving row `0` at `δ = 1`, exactly `1` minimal stall pattern involving row `0` at `δ = 333`,
and no minimal stall patterns of size `(t + 1)(t + 2) / 2` for `δ ≥ 334`. -/
theorem example3_delayedDiagonal_counts (C : TauCeti.LinearCode (ZMod 2) (Fin (2 * 1000)))
    (I : Set (Fin (2 * 1000))) (hI : TauCeti.IsInformationSet C I)
    (hAI : {j : Fin (2 * 1000) | j.1 < 1000} ⊆ I) :
    (delayedDiagonalRowZeroMinStallPatterns 1000 1 3 (by decide) (by decide) C I hI hAI).card =
        41417124750 ∧
      (delayedDiagonalRowZeroMinStallPatterns 1000 333 3 (by decide) (by decide) C I hI hAI).card =
        1 ∧
      ∀ δ : ℕ, ∀ hδ : 334 ≤ δ,
        ¬ ∃ S : Finset (delayedDiagonalCode 1000 δ (by decide) (by omega) C I hI hAI).RealPos,
          IsStallPattern (delayedDiagonalCode 1000 δ (by decide) (by omega) C I hI hAI)
            (isBijectiveInterleaver_delayedDiagonalCode 1000 δ (by decide) (by omega) C I hI hAI)
            3 S ∧
          2 * S.card = (3 + 1) * (3 + 2) := by
  refine ⟨?_, ?_, fun δ hδ ↦ ?_⟩
  · rw [card_delayedDiagonalRowZeroMinStallPatterns 1000 1 3 (by decide) (by decide) C I hI hAI]
    norm_num [Nat.choose_eq_factorial_div_factorial]
  · rw [card_delayedDiagonalRowZeroMinStallPatterns 1000 333 3 (by decide) (by decide) C I hI hAI]
    decide
  · have hδ_pos : 0 < δ := by omega
    rw [prop2_delayedDiagonal_min_stall_iff 1000 δ 3 (by decide) hδ_pos C I hI hAI]
    omega

end Papers.arxiv_2203_10120
