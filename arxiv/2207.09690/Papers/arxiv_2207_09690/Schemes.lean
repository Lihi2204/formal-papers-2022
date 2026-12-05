module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianzhang Wu, Minquan Cheng, Li Chen,
   Congduan Li, Zifan Shi, "Design of Coded Caching Schemes with Linear Subpacketizations Based
   on Injective Arc Coloring of Regular Digraphs", arXiv:2207.09690 (v1),
   https://arxiv.org/abs/2207.09690. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09690.ArcColoring
public import Papers.arxiv_2207_09690.CodedCaching
public import Papers.arxiv_2207_09690.UnitaryCayley

import Mathlib.Tactic

/-!
# Placement Delivery Arrays and Coded Caching Schemes from Injective Arc Colorings

This module formalizes the bridge from injective arc colorings of loopless symmetric regular
digraphs to placement delivery arrays (PDAs) and centralized coded caching schemes from
Sections III and V-A of Wu, Cheng, Chen, Li, and Shi, *Design of Coded Caching Schemes with Linear
Subpacketizations Based on Injective Arc Coloring of Regular Digraphs* (`arXiv:2207.09690v1`),
under standard Lean axioms.

## Main declarations

* **Equation (2) and Theorem 1**: `pdaOfArcColoring`, `isPDA_pdaOfArcColoring`,
  `theorem1_isParamPDA_pdaOfArcColoring`, `theorem1_codedCaching_of_injectiveArcColoring`.
* **Examples 2 & 3 (Figure 2)**: `example3PDA`, `isFinPDA_example3PDA`, `example3VertexEquiv`,
  `example3_pdaOfArcColoring_eq`, linking the `(12, 12, 8, 10)` PDA matrix to the 10-color arc
  partition of `mixedHammingDigraph 2 ![2, 1] ![2, 3] 1`.
* **Figure 4, Lemma 3, and Theorem 4 (Unitary Cayley schemes)**: `fig4Graph`, `fig4EdgeColoring`,
  `isStrongEdgeColoring_fig4EdgeColoring`, `fig4_isParamPDA`,
  `lemma3_strongChromaticIndex_unitaryCayleyGraph_eq`, `pdaTheorem4`, `theorem4_isParamPDA`,
  `theorem4_codedCaching`.
* **Theorem 5, Corollary 2, and Corollary 3 (Hamming digraph schemes)**: `mixedArcColorEquivFin`,
  `mixedArcColoringFin`, `pdaTheorem5`, `theorem5_isParamPDA`, `theorem5_codedCaching`,
  `corollary2_isParamPDA`, `corollary2_codedCaching`, `corollary3_codedCaching`,
  `corollary3_codedCaching_unrestricted`.

## Source correspondence

* `PDA_1_.tex`, Section III, Eq. (2), Examples 2–3, and
  Theorem 1 (lines 426–489).
* `PDA_1_.tex`, Section V-A, Fig. 4, Lemma 3, Theorem 4,
  Theorem 5, Corollary 2, and Corollary 3 (lines 712–869).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_09690

open scoped Papers.arxiv_2207_09690
open Finset Function

universe u v

/-! ### Section III: Equation (2) and Theorem 1 -/

/-- Placement delivery array `P : V → V → Option (Fin S)` constructed from a digraph `D` and an
arc coloring `c : D.arcSet → Fin S` by placing `none` (`*`) on non-arcs and `some (c ⟨(j, k), h⟩)`
on arcs `(j, k)` of `D` (Equation 2). -/
@[expose] def pdaOfArcColoring {V : Type*} (D : Digraph V) [DecidableRel D.Adj] {S : ℕ}
    (c : D.arcSet → Fin S) (j k : V) : Option (Fin S) :=
  if h : D.Adj j k then some (c ⟨(j, k), h⟩) else none

/-- Definitional unfolding of `pdaOfArcColoring`. -/
theorem pdaOfArcColoring_def {V : Type*} (D : Digraph V) [DecidableRel D.Adj] {S : ℕ}
    (c : D.arcSet → Fin S) (j k : V) :
    pdaOfArcColoring D c j k = if h : D.Adj j k then some (c ⟨(j, k), h⟩) else none :=
  rfl

/-- Evaluation of `pdaOfArcColoring` at an arc `(j, k)` of `D`. -/
@[simp, grind =]
theorem pdaOfArcColoring_of_adj {V : Type*} (D : Digraph V) [DecidableRel D.Adj] {S : ℕ}
    (c : D.arcSet → Fin S) {j k : V} (h : D.Adj j k) :
    pdaOfArcColoring D c j k = some (c ⟨(j, k), h⟩) :=
  dite_eq_left h

/-- Evaluation of `pdaOfArcColoring` at a non-arc `(j, k)` of `D`. -/
@[simp, grind =]
theorem pdaOfArcColoring_of_not_adj {V : Type*} (D : Digraph V) [DecidableRel D.Adj] {S : ℕ}
    (c : D.arcSet → Fin S) {j k : V} (h : ¬ D.Adj j k) :
    pdaOfArcColoring D c j k = none :=
  dite_eq_right h

/-- Characterization of `pdaOfArcColoring D c j k = none`. -/
theorem pdaOfArcColoring_eq_none_iff {V : Type*} (D : Digraph V) [DecidableRel D.Adj] {S : ℕ}
    (c : D.arcSet → Fin S) (j k : V) :
    pdaOfArcColoring D c j k = none ↔ ¬ D.Adj j k := by
  by_cases h : D.Adj j k <;> simp [h]

/-- Characterization of `pdaOfArcColoring D c j k = some s`. -/
theorem pdaOfArcColoring_eq_some_iff {V : Type*} (D : Digraph V) [DecidableRel D.Adj] {S : ℕ}
    (c : D.arcSet → Fin S) (j k : V) (s : Fin S) :
    pdaOfArcColoring D c j k = some s ↔ ∃ h : D.Adj j k, c ⟨(j, k), h⟩ = s := by
  by_cases h : D.Adj j k
  · simp [h]
  · simp [h]

/-- A surjective injective arc coloring of a finite symmetric `(K - Z)`-regular digraph yields a
PDA with `Z` stars per column (`IsPDA`). -/
theorem isPDA_pdaOfArcColoring {V : Type*} [Fintype V]
    (D : Digraph V) [DecidableRel D.Adj] {K Z S : ℕ}
    (hK : Fintype.card V = K) (hsym : D.IsSymmetric)
    (hreg : D.IsRegularOfDegree (K - Z)) (hZ_le : Z ≤ K)
    {c : D.arcSet → Fin S} (hc_inj : IsInjectiveArcColoring D c)
    (hc_surj : Function.Surjective c) :
    IsPDA (pdaOfArcColoring D c) Z := by
  classical
  refine ⟨fun k ↦ ?_, fun s ↦ ?_, fun j₁ j₂ k₁ k₂ s hne h₁ h₂ ↦ ?_⟩
  · have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (fun j : V ↦ D.Adj j k)
    have hnone : (Finset.univ.filter fun j : V ↦ pdaOfArcColoring D c j k = none) =
        Finset.univ.filter fun j : V ↦ ¬ D.Adj j k := by
      ext j
      simp [pdaOfArcColoring_eq_none_iff]
    have hin : #(Finset.univ.filter fun j : V ↦ D.Adj j k) = K - Z := by
      rw [← D.inDegree_eq_card_filter, hreg.inDegree_eq k]
    rw [hnone]
    rw [hin, Finset.card_univ, hK] at hsum
    omega
  · obtain ⟨⟨⟨j, k⟩, hjk⟩, rfl⟩ := hc_surj s
    exact ⟨j, k, pdaOfArcColoring_of_adj D c hjk⟩
  · obtain ⟨hadj₁, hc₁⟩ := (pdaOfArcColoring_eq_some_iff D c j₁ k₁ s).mp h₁
    obtain ⟨hadj₂, hc₂⟩ := (pdaOfArcColoring_eq_some_iff D c j₂ k₂ s).mp h₂
    let e₁ : D.arcSet := ⟨(j₁, k₁), hadj₁⟩
    let e₂ : D.arcSet := ⟨(j₂, k₂), hadj₂⟩
    have he_ne : e₁ ≠ e₂ := fun h ↦ hne (congrArg Subtype.val h)
    have he_col : c e₁ = c e₂ := hc₁.trans hc₂.symm
    refine ⟨⟨hc_inj.ne_fst_of_eq hsym he_ne he_col, hc_inj.ne_snd_of_eq hsym he_ne he_col⟩, ?_⟩
    obtain ⟨hcross₁, hcross₂⟩ := hc_inj.not_adj_cross hsym he_ne he_col
    exact ⟨pdaOfArcColoring_of_not_adj D c hcross₁, pdaOfArcColoring_of_not_adj D c hcross₂⟩

/-- **Theorem 1 (lines 479–489)**: any injective arc-colored loopless symmetric regular digraph
`D` with `K` vertices, indegree `K - Z` (`Z ≤ K`), and a surjective arc coloring onto `Fin S`
(`0 < S`) yields a `(K, K, Z, S)` PDA `pdaOfArcColoring D c`. -/
theorem theorem1_isParamPDA_pdaOfArcColoring {V : Type*} [Fintype V]
    (D : Digraph V) [DecidableRel D.Adj] {K Z S : ℕ}
    (hK : Fintype.card V = K) (hloop : D.IsLoopless) (hsym : D.IsSymmetric)
    (hreg : D.IsRegularOfDegree (K - Z)) (hZ_le : Z ≤ K) (hS_pos : 0 < S)
    {c : D.arcSet → Fin S} (hc_inj : IsInjectiveArcColoring D c)
    (hc_surj : Function.Surjective c) :
    IsParamPDA K K Z S (pdaOfArcColoring D c) := by
  classical
  obtain ⟨⟨⟨u, _⟩, _⟩, _⟩ := hc_surj ⟨0, hS_pos⟩
  have hK_pos : 0 < K := hK ▸ Fintype.card_pos_iff.mpr ⟨u⟩
  have hssub : (Finset.univ.filter fun w : V ↦ D.Adj w u) ⊂ Finset.univ :=
    Finset.ssubset_univ_iff.mpr fun heq ↦ hloop u <| by
      have hmem : u ∈ Finset.univ.filter fun w : V ↦ D.Adj w u := by
        rw [heq]; exact Finset.mem_univ u
      exact (Finset.mem_filter.mp hmem).2
  have hin_lt : D.inDegree u < K := by
    rw [D.inDegree_eq_card_filter, ← hK, ← Finset.card_univ]
    exact Finset.card_lt_card hssub
  rw [hreg.inDegree_eq u] at hin_lt
  have hZ_pos : 0 < Z := by omega
  exact ⟨hK_pos, hK_pos, hZ_pos, hS_pos, hK, hK,
    isPDA_pdaOfArcColoring D hK hsym hreg hZ_le hc_inj hc_surj⟩

/-- **Theorem 1 + Lemma 1**: a surjective injective arc coloring of a loopless symmetric regular
digraph `D` with `K` vertices and indegree `K - Z` realizes a `K`-division `(K, M, N)` coded
caching scheme with memory ratio `Z / K` and transmission rate `S / K`. -/
theorem theorem1_codedCaching_of_injectiveArcColoring
    {V : Type u} [Fintype V]
    (D : Digraph V) [DecidableRel D.Adj] {K Z S : ℕ}
    (hK : Fintype.card V = K) (hloop : D.IsLoopless) (hsym : D.IsSymmetric)
    (hreg : D.IsRegularOfDegree (K - Z)) (hZ_le : Z ≤ K) (hS_pos : 0 < S)
    {c : D.arcSet → Fin S} (hc_inj : IsInjectiveArcColoring D c)
    (hc_surj : Function.Surjective c) (N : ℕ) (α : Type v) [AddCommGroup α] :
    ∃ scheme : CodedCachingScheme V V N K Z S α,
      scheme.memoryRatio = (Z : ℚ) / (K : ℚ) ∧
      scheme.transmissionRate = (S : ℚ) / (K : ℚ) ∧
      ∀ s : Fin S, scheme.codingGain s = pdaCodingGain (pdaOfArcColoring D c) s :=
  lemma1_codedCaching_of_pda
    (theorem1_isParamPDA_pdaOfArcColoring D hK hloop hsym hreg hZ_le hS_pos hc_inj hc_surj) N α

/-! ### Section III & IV: Examples 2 & 3 (Figure 2) and Bridge to Example 4 -/

/-- The `(12, 12, 8, 10)` placement delivery array from Example 3 (lines 452–473), obtained from
the 10-color injective arc coloring of the 12-vertex 4-regular digraph in Figure 2. -/
@[expose] def example3PDA (j k : Fin 12) : Option (Fin 10) :=
  let row : Fin 12 → Option (Fin 10) := match j with
    | 0 => ![none, some 1, some 9, none, some 6, none, none, none, some 4, none, none, none]
    | 1 => ![some 0, none, none, some 9, none, some 6, none, none, none, some 4, none, none]
    | 2 => ![some 8, none, none, some 1, none, none, some 6, none, none, none, some 4, none]
    | 3 => ![none, some 8, some 0, none, none, none, none, some 6, none, none, none, some 4]
    | 4 => ![some 2, none, none, none, none, some 1, some 9, none, some 7, none, none, none]
    | 5 => ![none, some 2, none, none, some 0, none, none, some 9, none, some 7, none, none]
    | 6 => ![none, none, some 2, none, some 8, none, none, some 1, none, none, some 7, none]
    | 7 => ![none, none, none, some 2, none, some 8, some 0, none, none, none, none, some 7]
    | 8 => ![some 5, none, none, none, some 3, none, none, none, none, some 1, some 9, none]
    | 9 => ![none, some 5, none, none, none, some 3, none, none, some 0, none, none, some 9]
    | 10 => ![none, none, some 5, none, none, none, some 3, none, some 8, none, none, some 1]
    | 11 => ![none, none, none, some 5, none, none, none, some 3, none, some 8, some 0, none]
  row k

section Example3And4

local instance instNeZeroExample34 (i : Fin 2) : NeZero (![2, 3] i) := ⟨by fin_cases i <;> decide⟩

private abbrev bc00 : BlockCoord 2 ![2, 1] := ⟨0, ⟨0, by decide⟩⟩
private abbrev bc01 : BlockCoord 2 ![2, 1] := ⟨0, ⟨1, by decide⟩⟩
private abbrev bc10 : BlockCoord 2 ![2, 1] := ⟨1, ⟨0, by decide⟩⟩

/-- Bijection between `Fin 12` (vertices $v_0, \ldots, v_{11}$ of Fig. 2 / Example 3) and
`MixedVertex 2 ![2, 1] ![2, 3]` ($\mathbb{Z}_2^2 \times \mathbb{Z}_3$ of Fig. 3 / Example 4)
given by $v_{4c + 2a + b} \leftrightarrow (a, b, c)$. -/
@[expose] def example3VertexEquiv : Fin 12 ≃ MixedVertex 2 ![2, 1] ![2, 3] where
  toFun i c :=
    if c.1 = 0 then
      if c.2.1 = 0 then ((i.1 % 4) / 2 : ℕ) else (i.1 % 2 : ℕ)
    else (i.1 / 4 : ℕ)
  invFun x :=
    let a := (x ⟨0, ⟨0, by decide⟩⟩).val
    let b := (x ⟨0, ⟨1, by decide⟩⟩).val
    let c := (x ⟨1, ⟨0, by decide⟩⟩).val
    ⟨4 * c + 2 * a + b, by
      have ha : a < 2 := (x ⟨0, ⟨0, by decide⟩⟩).isLt
      have hb : b < 2 := (x ⟨0, ⟨1, by decide⟩⟩).isLt
      have hc : c < 3 := (x ⟨1, ⟨0, by decide⟩⟩).isLt
      omega⟩
  left_inv i := by fin_cases i <;> decide
  right_inv x := by
    have ha : (x bc00).val < 2 := ZMod.val_lt _
    have hb : (x bc01).val < 2 := ZMod.val_lt _
    have hc : (x bc10).val < 3 := ZMod.val_lt _
    ext ⟨r, j⟩
    fin_cases r <;> fin_cases j
    · change (((4 * (x bc10).val + 2 * (x bc00).val + (x bc01).val) % 4 / 2 : ℕ) : ZMod 2) =
        x bc00
      rw [show (4 * (x bc10).val + 2 * (x bc00).val + (x bc01).val) % 4 / 2 =
        (x bc00).val by omega]
      exact ZMod.natCast_zmod_val (x bc00)
    · change (((4 * (x bc10).val + 2 * (x bc00).val + (x bc01).val) % 2 : ℕ) : ZMod 2) =
        x bc01
      rw [show (4 * (x bc10).val + 2 * (x bc00).val + (x bc01).val) % 2 =
        (x bc01).val by omega]
      exact ZMod.natCast_zmod_val (x bc01)
    · change (((4 * (x bc10).val + 2 * (x bc00).val + (x bc01).val) / 4 : ℕ) : ZMod 3) =
        x bc10
      rw [show (4 * (x bc10).val + 2 * (x bc00).val + (x bc01).val) / 4 =
        (x bc10).val by omega]
      exact ZMod.natCast_zmod_val (x bc10)

private theorem univ_blockCoord_ex4 :
    (Finset.univ : Finset (BlockCoord 2 ![2, 1])) = {bc00, bc01, bc10} := by
  ext ⟨⟨r, hr⟩, ⟨j, hj⟩⟩
  rcases r with _ | _ | r
  · dsimp at hj
    rcases j with _ | _ | j
    · simp [bc00]
    · simp [bc01]
    · omega
  · dsimp at hj
    rcases j with _ | j
    · simp [bc10]
    · omega
  · omega

private theorem hammingDist_ex4 (x y : MixedVertex 2 ![2, 1] ![2, 3]) :
    hammingDist x y =
      (if x bc00 ≠ y bc00 then 1 else 0) +
      (if x bc01 ≠ y bc01 then 1 else 0) +
      (if x bc10 ≠ y bc10 then 1 else 0) := by
  have hhd : hammingDist x y =
      ∑ c ∈ (Finset.univ : Finset (BlockCoord 2 ![2, 1])), if x c ≠ y c then 1 else 0 := by
    rw [hammingDist, Finset.card_filter]
  rw [hhd, univ_blockCoord_ex4]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  omega

private theorem ex4_hammingNorm_eq (e : MixedVertex 2 ![2, 1] ![2, 3]) :
    hammingNorm e =
      (if e bc00 ≠ 0 then 1 else 0) +
      (if e bc01 ≠ 0 then 1 else 0) +
      (if e bc10 ≠ 0 then 1 else 0) := by
  rw [← sub_zero e, hammingNorm_sub_eq_hammingDist, hammingDist_ex4]
  simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]

private theorem mixedVertex_ex4_ext {x y : MixedVertex 2 ![2, 1] ![2, 3]}
    (h00 : x bc00 = y bc00) (h01 : x bc01 = y bc01) (h10 : x bc10 = y bc10) : x = y := by
  ext ⟨⟨r, hr⟩, ⟨j, hj⟩⟩
  rcases r with _ | _ | r
  · dsimp at hj
    rcases j with _ | _ | j <;> first | exact h00 | exact h01 | omega
  · dsimp at hj
    rcases j with _ | j <;> first | exact h10 | omega
  · omega

private noncomputable def ex4ToFin10 : MixedArcColor 2 ![2, 1] ![2, 3] 1 → Fin 10
  | ⟨⟨e, he⟩, t⟩ =>
    if _h0 : e bc01 ≠ 0 then
      if t ⟨bc01, mem_diffCoords.mpr _h0⟩ = 0 then 0 else 1
    else if _h1 : e bc10 ≠ 0 then
      if e bc10 = 1 then
        if t ⟨bc10, mem_diffCoords.mpr _h1⟩ = 0 then 2
        else if t ⟨bc10, mem_diffCoords.mpr _h1⟩ = 1 then 3 else 4
      else
        if t ⟨bc10, mem_diffCoords.mpr _h1⟩ = 0 then 5
        else if t ⟨bc10, mem_diffCoords.mpr _h1⟩ = 1 then 6 else 7
    else
      have hc : e bc00 ≠ 0 := by
        have hsum : hammingNorm e = 1 := he
        rw [ex4_hammingNorm_eq] at hsum
        by_contra h00
        simp only [h00, not_ne_iff.mp _h0, not_ne_iff.mp _h1, ne_eq, not_true_eq_false,
          ↓reduceIte, add_zero] at hsum
        omega
      if t ⟨bc00, mem_diffCoords.mpr hc⟩ = 0 then 8 else 9

private theorem ex4ToFin10_injective : Function.Injective ex4ToFin10 := by
  rintro ⟨⟨e₁, he₁⟩, t₁⟩ ⟨⟨e₂, he₂⟩, t₂⟩ hcol
  have hnorm₁ := he₁; rw [ex4_hammingNorm_eq] at hnorm₁
  have hnorm₂ := he₂; rw [ex4_hammingNorm_eq] at hnorm₂
  have hz2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have hz3 : ∀ x : ZMod 3, x ≠ 0 → x ≠ 1 → x = 2 := by decide
  dsimp only [ex4ToFin10] at hcol
  by_cases h1 : e₁ bc01 ≠ 0 <;> by_cases h2 : e₂ bc01 ≠ 0
  · simp only [eq_true h1, eq_true h2, ↓reduceDIte] at hcol
    have he01 : e₁ bc01 = e₂ bc01 := (hz2 _ h1).trans (hz2 _ h2).symm
    have hrest₁ : e₁ bc00 = 0 ∧ e₁ bc10 = 0 := by
      split_ifs at hnorm₁ with ha hb hc <;>
        first | exact ⟨not_ne_iff.mp ha, not_ne_iff.mp hc⟩ | contradiction
    have hrest₂ : e₂ bc00 = 0 ∧ e₂ bc10 = 0 := by
      split_ifs at hnorm₂ with ha hb hc <;>
        first | exact ⟨not_ne_iff.mp ha, not_ne_iff.mp hc⟩ | contradiction
    have he : e₁ = e₂ := mixedVertex_ex4_ext (hrest₁.1.trans hrest₂.1.symm) he01
      (hrest₁.2.trans hrest₂.2.symm)
    subst he
    have ht : t₁ ⟨bc01, mem_diffCoords.mpr h1⟩ = t₂ ⟨bc01, mem_diffCoords.mpr h1⟩ := by
      by_cases ha : t₁ ⟨bc01, mem_diffCoords.mpr h1⟩ = 0 <;>
        by_cases hb : t₂ ⟨bc01, mem_diffCoords.mpr h1⟩ = 0
      · exact ha.trans hb.symm
      · exfalso; split_ifs at hcol <;> contradiction
      · exfalso; split_ifs at hcol <;> contradiction
      · exact (hz2 _ ha).trans (hz2 _ hb).symm
    congr 1; funext ⟨c, hc⟩
    rw [mem_diffCoords] at hc
    have hceq : c = bc01 := by
      rcases c with ⟨⟨r, hr⟩, ⟨j, hj⟩⟩
      rcases r with _ | _ | r
      · dsimp at hj; rcases j with _ | _ | j
        · exact absurd hrest₁.1 hc
        · rfl
        · omega
      · dsimp at hj; rcases j with _ | j
        · exact absurd hrest₁.2 hc
        · omega
      · omega
    subst hceq; exact ht
  · exfalso; simp only [eq_true h1, eq_false h2, ↓reduceDIte] at hcol
    split_ifs at hcol <;> revert hcol <;> decide
  · exfalso; simp only [eq_false h1, eq_true h2, ↓reduceDIte] at hcol
    split_ifs at hcol <;> revert hcol <;> decide
  · simp only [eq_false h1, eq_false h2, ↓reduceDIte] at hcol
    have h1' : e₁ bc01 = 0 := not_ne_iff.mp h1
    have h2' : e₂ bc01 = 0 := not_ne_iff.mp h2
    by_cases k1 : e₁ bc10 ≠ 0 <;> by_cases k2 : e₂ bc10 ≠ 0
    · simp only [eq_true k1, eq_true k2, ↓reduceDIte] at hcol
      have hrest₁ : e₁ bc00 = 0 := by
        split_ifs at hnorm₁ with ha <;> first | exact not_ne_iff.mp ha | omega
      have hrest₂ : e₂ bc00 = 0 := by
        split_ifs at hnorm₂ with ha <;> first | exact not_ne_iff.mp ha | omega
      have he10 : e₁ bc10 = e₂ bc10 := by
        by_cases a1 : e₁ bc10 = 1 <;> by_cases a2 : e₂ bc10 = 1
        · exact a1.trans a2.symm
        · exfalso; simp only [a1, ↓reduceIte, a2] at hcol
          split_ifs at hcol <;> revert hcol <;> decide
        · exfalso; simp only [a1, ↓reduceIte, a2] at hcol
          split_ifs at hcol <;> revert hcol <;> decide
        · exact (hz3 _ k1 a1).trans (hz3 _ k2 a2).symm
      have he : e₁ = e₂ :=
        mixedVertex_ex4_ext (hrest₁.trans hrest₂.symm) (h1'.trans h2'.symm) he10
      subst he
      have ht : t₁ ⟨bc10, mem_diffCoords.mpr k1⟩ = t₂ ⟨bc10, mem_diffCoords.mpr k1⟩ := by
        by_cases ha0 : t₁ ⟨bc10, mem_diffCoords.mpr k1⟩ = 0 <;>
          by_cases ha1 : t₁ ⟨bc10, mem_diffCoords.mpr k1⟩ = 1 <;>
          by_cases hb0 : t₂ ⟨bc10, mem_diffCoords.mpr k1⟩ = 0 <;>
          by_cases hb1 : t₂ ⟨bc10, mem_diffCoords.mpr k1⟩ = 1 <;>
          first
          | exact ha0.trans hb0.symm
          | exact ha1.trans hb1.symm
          | exact (hz3 _ ha0 ha1).trans (hz3 _ hb0 hb1).symm
          | (exfalso; split_ifs at hcol <;> contradiction)
      congr 1; funext ⟨c, hc⟩
      rw [mem_diffCoords] at hc
      have hceq : c = bc10 := by
        rcases c with ⟨⟨r, hr⟩, ⟨j, hj⟩⟩
        rcases r with _ | _ | r
        · dsimp at hj; rcases j with _ | _ | j
          · exact absurd hrest₁ hc
          · exact absurd h1' hc
          · omega
        · dsimp at hj; rcases j with _ | j
          · rfl
          · omega
        · omega
      subst hceq; exact ht
    · exfalso; simp only [eq_true k1, eq_false k2, ↓reduceDIte] at hcol
      split_ifs at hcol <;> revert hcol <;> decide
    · exfalso; simp only [eq_false k1, eq_true k2, ↓reduceDIte] at hcol
      split_ifs at hcol <;> revert hcol <;> decide
    · simp only [eq_false k1, eq_false k2, ↓reduceDIte] at hcol
      have k1' : e₁ bc10 = 0 := not_ne_iff.mp k1
      have k2' : e₂ bc10 = 0 := not_ne_iff.mp k2
      have m1 : e₁ bc00 ≠ 0 := by
        split_ifs at hnorm₁ with ha <;> first | exact ha | omega
      have m2 : e₂ bc00 ≠ 0 := by
        split_ifs at hnorm₂ with ha <;> first | exact ha | omega
      have he : e₁ = e₂ := mixedVertex_ex4_ext
        ((hz2 _ m1).trans (hz2 _ m2).symm) (h1'.trans h2'.symm) (k1'.trans k2'.symm)
      subst he
      have ht : t₁ ⟨bc00, mem_diffCoords.mpr m1⟩ = t₂ ⟨bc00, mem_diffCoords.mpr m1⟩ := by
        by_cases ha : t₁ ⟨bc00, mem_diffCoords.mpr m1⟩ = 0 <;>
          by_cases hb : t₂ ⟨bc00, mem_diffCoords.mpr m1⟩ = 0
        · exact ha.trans hb.symm
        · exfalso; split_ifs at hcol <;> contradiction
        · exfalso; split_ifs at hcol <;> contradiction
        · exact (hz2 _ ha).trans (hz2 _ hb).symm
      congr 1; funext ⟨c, hc⟩
      rw [mem_diffCoords] at hc
      have hceq : c = bc00 := by
        rcases c with ⟨⟨r, hr⟩, ⟨j, hj⟩⟩
        rcases r with _ | _ | r
        · dsimp at hj; rcases j with _ | _ | j
          · rfl
          · exact absurd h1' hc
          · omega
        · dsimp at hj; rcases j with _ | j
          · exact absurd k1' hc
          · omega
        · omega
      subst hceq; exact ht

private theorem ex4ToFin10_surjective : Function.Surjective ex4ToFin10 :=
  ((Fintype.bijective_iff_injective_and_card ex4ToFin10).mpr
    ⟨ex4ToFin10_injective, by simp [example4_card_mixedArcColor.1]⟩).2

/-- Explicit injective 10-color arc coloring of `mixedHammingDigraph 2 ![2, 1] ![2, 3] 1`
matching the partition blocks $\mathcal{E}_{\mathbf{e}, \mathbf{t}}$ of Example 4
(lines 576–595). -/
noncomputable def example4ArcColoring :
    (mixedHammingDigraph 2 ![2, 1] ![2, 3] 1).arcSet → Fin 10 :=
  ex4ToFin10 ∘ mixedArcColoring

private theorem example3_adj_iff (j k : Fin 12) :
    (mixedHammingDigraph 2 ![2, 1] ![2, 3] 1).Adj
      (example3VertexEquiv j) (example3VertexEquiv k) ↔ (example3PDA j k).isSome := by
  rw [mixedHammingDigraph_adj, hammingDist_ex4]
  fin_cases j <;> fin_cases k <;> decide

private theorem ex4Arc_eq_explicit {x y : MixedVertex 2 ![2, 1] ![2, 3]}
    (h : (mixedHammingDigraph 2 ![2, 1] ![2, 3] 1).Adj x y) :
    example4ArcColoring ⟨(x, y), h⟩ =
      (if x bc01 - y bc01 ≠ 0 then
        if y bc01 = 0 then 0 else 1
      else if x bc10 - y bc10 ≠ 0 then
        if x bc10 - y bc10 = 1 then
          if y bc10 = 0 then 2 else if y bc10 = 1 then 3 else 4
        else
          if y bc10 = 0 then 5 else if y bc10 = 1 then 6 else 7
      else if y bc00 = 0 then 8 else 9) :=
  rfl

/-- Under `example3VertexEquiv`, the PDA generated from `mixedHammingDigraph 2 ![2, 1] ![2, 3] 1`
and `example4ArcColoring` equals `example3PDA` entry by entry (Examples 2, 3, and 4,
lines 452–473 and 570–613). -/
theorem example3_pdaOfArcColoring_eq (j k : Fin 12) :
    pdaOfArcColoring (mixedHammingDigraph 2 ![2, 1] ![2, 3] 1) example4ArcColoring
      (example3VertexEquiv j) (example3VertexEquiv k) = example3PDA j k := by
  by_cases h : (mixedHammingDigraph 2 ![2, 1] ![2, 3] 1).Adj
      (example3VertexEquiv j) (example3VertexEquiv k)
  · rw [pdaOfArcColoring_of_adj _ _ h, ex4Arc_eq_explicit h]
    have hs := (example3_adj_iff j k).mp h
    fin_cases j <;> fin_cases k <;>
      first | (exfalso; revert hs; decide) | decide
  · rw [pdaOfArcColoring_of_not_adj _ _ h]
    have hns : ¬ (example3PDA j k).isSome := fun hs ↦ h ((example3_adj_iff j k).mpr hs)
    fin_cases j <;> fin_cases k <;>
      first | (exfalso; revert hns; decide) | decide

private theorem isPDA_of_equiv {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ]
    [Fintype ι'] [Fintype κ'] {S Z : ℕ}
    {P : ι' → κ' → Option (Fin S)} (hP : IsPDA P Z)
    (e₁ : ι ≃ ι') (e₂ : κ ≃ κ') {Q : ι → κ → Option (Fin S)}
    (hQ : ∀ i j, P (e₁ i) (e₂ j) = Q i j) : IsPDA Q Z := by
  refine ⟨fun k ↦ ?_, fun s ↦ ?_, fun i₁ i₂ j₁ j₂ s hne h₁ h₂ ↦ ?_⟩
  · have hbij : #(Finset.univ.filter fun j : ι ↦ Q j k = none) =
        #(Finset.univ.filter fun j' : ι' ↦ P j' (e₂ k) = none) :=
      Finset.card_bij (fun j _ ↦ e₁ j)
        (fun j hj ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa [hQ] using (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ e₁.injective h)
        (fun j' hj' ↦ ⟨e₁.symm j', Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa [← hQ] using (Finset.mem_filter.mp hj').2⟩,
          e₁.apply_symm_apply j'⟩)
    rw [hbij, hP.c1_star_count]
  · obtain ⟨j', k', hjk'⟩ := hP.c2_surjective s
    exact ⟨e₁.symm j', e₂.symm k', by rw [← hQ, e₁.apply_symm_apply, e₂.apply_symm_apply, hjk']⟩
  · have hne' : (e₁ i₁, e₂ j₁) ≠ (e₁ i₂, e₂ j₂) := fun h ↦
      hne (Prod.ext (e₁.injective (Prod.ext_iff.mp h).1) (e₂.injective (Prod.ext_iff.mp h).2))
    have h₁' : P (e₁ i₁) (e₂ j₁) = some s := (hQ i₁ j₁).trans h₁
    have h₂' : P (e₁ i₂) (e₂ j₂) = some s := (hQ i₂ j₂).trans h₂
    obtain ⟨⟨hi', hj'⟩, hc₁, hc₂⟩ :=
      hP.c3_subarray (e₁ i₁) (e₁ i₂) (e₂ j₁) (e₂ j₂) s hne' h₁' h₂'
    exact ⟨⟨fun h ↦ hi' (congrArg e₁ h), fun h ↦ hj' (congrArg e₂ h)⟩,
      (hQ i₁ j₂).symm.trans hc₁, (hQ i₂ j₁).symm.trans hc₂⟩

/-- `example3PDA` is a `(12, 12, 8, 10)` PDA (`IsFinPDA 12 12 8 10 example3PDA`). -/
theorem isFinPDA_example3PDA : IsFinPDA 12 12 8 10 example3PDA := by
  have hc_inj : IsInjectiveArcColoring (mixedHammingDigraph 2 ![2, 1] ![2, 3] 1)
      example4ArcColoring :=
    prop1_isInjectiveArcColoring_mixedArcColoring.comp ex4ToFin10_injective
  have hc_surj : Function.Surjective example4ArcColoring :=
    ex4ToFin10_surjective.comp surjective_mixedArcColoring
  have hreg : (mixedHammingDigraph 2 ![2, 1] ![2, 3] 1).IsRegularOfDegree (12 - 8) :=
    example4_isRegularOfDegree
  have hPDA := theorem1_isParamPDA_pdaOfArcColoring (mixedHammingDigraph 2 ![2, 1] ![2, 3] 1)
    example4_card_mixedVertex (isLoopless_mixedHammingDigraph (by omega))
    isSymmetric_mixedHammingDigraph hreg (by omega) (by omega) hc_inj hc_surj
  exact ⟨by omega, by omega, by omega, by omega,
    isPDA_of_equiv hPDA.2.2.2.2.2.2 example3VertexEquiv example3VertexEquiv
      example3_pdaOfArcColoring_eq⟩

end Example3And4

/-! ### Section V-A: Figure 4, Lemma 3, and Theorem 4 (Unitary Cayley Schemes) -/

/-- Boolean adjacency table for the 8-vertex 3-regular graph `fig4Graph` in Figure 4(a). -/
@[expose] def fig4AdjBool (u v : Fin 8) : Bool :=
  match u, v with
  | 0, 3 | 3, 0 | 0, 5 | 5, 0 | 0, 6 | 6, 0 => true
  | 1, 2 | 2, 1 | 1, 4 | 4, 1 | 1, 7 | 7, 1 => true
  | 2, 4 | 4, 2 | 2, 7 | 7, 2 => true
  | 3, 5 | 5, 3 | 3, 6 | 6, 3 => true
  | 4, 7 | 7, 4 => true
  | 5, 6 | 6, 5 => true
  | _, _ => false

/-- The 8-vertex 3-regular graph shown in Figure 4(a) (lines 713–728). -/
@[expose] def fig4Graph : SimpleGraph (Fin 8) where
  Adj u v := fig4AdjBool u v = true
  symm := ⟨fun u v h ↦ by revert h; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u h ↦ by revert h; fin_cases u <;> decide⟩

instance instDecidableRelFig4Graph : DecidableRel fig4Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (fig4AdjBool u v = true))

instance instDecidableRelFig4ToDigraph : DecidableRel fig4Graph.toDigraph.Adj :=
  fun u v ↦ decidable_of_iff (fig4Graph.Adj u v) (SimpleGraph.toDigraph_adj fig4Graph u v).symm

/-- Explicit symmetric 6-color pairing function on vertices of `fig4Graph` for Figure 4(a). -/
@[expose] def fig4ColorPair (u v : Fin 8) : Fin 6 :=
  match u, v with
  | 1, 2 | 2, 1 | 0, 3 | 3, 0 => 0
  | 5, 6 | 6, 5 | 4, 7 | 7, 4 => 1
  | 1, 4 | 4, 1 | 0, 5 | 5, 0 => 2
  | 3, 5 | 5, 3 | 1, 7 | 7, 1 => 3
  | 2, 4 | 4, 2 | 0, 6 | 6, 0 => 4
  | _, _ => 5

/-- The 6-color strong edge coloring of `fig4Graph` shown in Figure 4(a). -/
@[expose] def fig4EdgeColoring : fig4Graph.EdgeLabeling (Fin 6) :=
  fun e ↦ Sym2.lift ⟨fig4ColorPair, fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl⟩ e.1

private def fig4EdgeA (k : Fin 6) : Sym2 (Fin 8) :=
  match k with
  | 0 => s(1, 2)
  | 1 => s(5, 6)
  | 2 => s(1, 4)
  | 3 => s(3, 5)
  | 4 => s(2, 4)
  | 5 => s(2, 7)

private def fig4EdgeB (k : Fin 6) : Sym2 (Fin 8) :=
  match k with
  | 0 => s(0, 3)
  | 1 => s(4, 7)
  | 2 => s(0, 5)
  | 3 => s(1, 7)
  | 4 => s(0, 6)
  | 5 => s(3, 6)

private theorem fig4_edge_class (u v : Fin 8) (h : fig4Graph.Adj u v) :
    s(u, v) = fig4EdgeA (fig4ColorPair u v) ∨ s(u, v) = fig4EdgeB (fig4ColorPair u v) := by
  revert h
  fin_cases u <;> fin_cases v <;> decide

private theorem fig4_class_disjoint (k : Fin 6) :
    ∀ u ∈ fig4EdgeA k, ∀ v ∈ fig4EdgeB k, u ≠ v ∧ ¬ fig4Graph.Adj u v := by
  fin_cases k <;> decide

/-- `fig4Graph` is 3-regular (`fig4Graph.IsRegularOfDegree 3`). -/
theorem isRegularOfDegree_fig4Graph : fig4Graph.IsRegularOfDegree 3 := by
  intro v; fin_cases v <;> decide

/-- `fig4EdgeColoring` is a surjective strong edge coloring of `fig4Graph` with 6 colors
(Figure 4(a)). -/
theorem isStrongEdgeColoring_fig4EdgeColoring :
    IsStrongEdgeColoring fig4Graph fig4EdgeColoring ∧ Function.Surjective fig4EdgeColoring := by
  have hcol_class : ∀ (e₁ e₂ : fig4Graph.edgeSet),
      e₁ ≠ e₂ → fig4EdgeColoring e₁ = fig4EdgeColoring e₂ →
      ∀ u ∈ e₁.1, ∀ v ∈ e₂.1, u ≠ v ∧ ¬ fig4Graph.Adj u v := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hne hcol u hu v hv
    induction e₁ using Sym2.ind with | _ a b =>
      induction e₂ using Sym2.ind with | _ c d =>
        change fig4ColorPair a b = fig4ColorPair c d at hcol
        have h1 := fig4_edge_class a b he₁
        have h2 := fig4_edge_class c d he₂
        rw [← hcol] at h2
        have hne' : s(a, b) ≠ s(c, d) := fun h ↦ hne (Subtype.ext h)
        dsimp only at hu hv
        rcases h1 with h1A | h1B <;> rcases h2 with h2A | h2B
        · exact absurd (h1A.trans h2A.symm) hne'
        · rw [h1A] at hu; rw [h2B] at hv
          exact fig4_class_disjoint (fig4ColorPair a b) u hu v hv
        · rw [h1B] at hu; rw [h2A] at hv
          have ⟨huv, hadj⟩ := fig4_class_disjoint (fig4ColorPair a b) v hv u hu
          exact ⟨huv.symm, fun h ↦ hadj h.symm⟩
        · exact absurd (h1B.trans h2B.symm) hne'
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e₁ e₂ hadj hcol
    obtain ⟨hne, x, hx₁, hx₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
    exact (hcol_class e₁ e₂ hne hcol x hx₁ x hx₂).1 rfl
  · intro e₁ e₂ hne hcol u hu v hv
    exact (hcol_class e₁ e₂ hne hcol u hu v hv).2
  · intro k
    fin_cases k
    · exact ⟨⟨s(0, 3), by decide⟩, rfl⟩
    · exact ⟨⟨s(4, 7), by decide⟩, rfl⟩
    · exact ⟨⟨s(0, 5), by decide⟩, rfl⟩
    · exact ⟨⟨s(3, 5), by decide⟩, rfl⟩
    · exact ⟨⟨s(0, 6), by decide⟩, rfl⟩
    · exact ⟨⟨s(2, 7), by decide⟩, rfl⟩

/-- Replacing each edge of `fig4Graph` by two reverse arcs of the same color yields an
`(8, 8, 5, 6)` PDA via Theorem 1 (Figure 4(b)). -/
theorem fig4_isParamPDA :
    IsParamPDA 8 8 5 6
      (pdaOfArcColoring fig4Graph.toDigraph
        (arcColoringOfEdgeLabeling fig4Graph fig4EdgeColoring)) := by
  have hstrong := isStrongEdgeColoring_fig4EdgeColoring
  have hinj : IsInjectiveArcColoring fig4Graph.toDigraph
      (arcColoringOfEdgeLabeling fig4Graph fig4EdgeColoring) :=
    isInjectiveArcColoring_of_isStrongEdgeColoring hstrong.1
  have hsurj : Function.Surjective (arcColoringOfEdgeLabeling fig4Graph fig4EdgeColoring) :=
    surjective_arcColoringOfEdgeLabeling hstrong.2
  have hreg : fig4Graph.toDigraph.IsRegularOfDegree (8 - 5) :=
    (isRegularOfDegree_toDigraph_iff fig4Graph 3).mpr isRegularOfDegree_fig4Graph
  exact theorem1_isParamPDA_pdaOfArcColoring fig4Graph.toDigraph (Fintype.card_fin 8)
    (SimpleGraph.isLoopless_toDigraph fig4Graph) (SimpleGraph.isSymmetric_toDigraph fig4Graph)
    hreg (by omega) (by decide) hinj hsurj

/-- **Lemma 3 (Strong chromatic index of unitary Cayley graphs, lines 770–772)**: for
$n = \prod_{i=0}^{m-1} p_i^{n_i}$ (`0 < m`, distinct primes `p i`, `0 < exp i`),
`strongChromaticIndex (SimpleGraph.unitaryCayleyGraph n) = n * Nat.totient n / 2 ^ m`. -/
theorem lemma3_strongChromaticIndex_unitaryCayleyGraph_eq
    {n m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hinj : Function.Injective p)
    (hexp : ∀ i : Fin m, 0 < exp i) (hn : n = ∏ i : Fin m, p i ^ exp i) :
    strongChromaticIndex (SimpleGraph.unitaryCayleyGraph n) = n * Nat.totient n / 2 ^ m := by
  obtain ⟨_, ⟨c, _, hc⟩, hlb⟩ := strongChromaticIndex_unitaryCayleyGraph hm hp hinj hexp hn
  have hc_strong : IsStrongEdgeColoring (SimpleGraph.unitaryCayleyGraph n) c :=
    isStrongEdgeColoring_iff_forall_isInducedMatching.mpr fun j ↦ (hc j).1
  refine le_antisymm (strongChromaticIndex_le_of_exists c hc_strong) ?_
  exact le_strongChromaticIndex_of_forall ⟨_, c, hc_strong⟩ fun k ⟨c', hc'⟩ ↦
    hlb k c' (isStrongEdgeColoring_iff_forall_isInducedMatching.mp hc')

/-- **Lemma 3 on the canonical `PaperLib` carrier `SimpleGraph.strongChromaticIndex`
(lines 770–772)**: for $n = \prod_{i=0}^{m-1} p_i^{n_i}$ (`0 < m`, distinct primes `p i`,
`0 < exp i`), `(SimpleGraph.unitaryCayleyGraph n).strongChromaticIndex =`
`(n * Nat.totient n / 2 ^ m : ℕ)`. -/
theorem lemma3_simpleGraph_strongChromaticIndex_unitaryCayleyGraph_eq
    {n m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hinj : Function.Injective p)
    (hexp : ∀ i : Fin m, 0 < exp i) (hn : n = ∏ i : Fin m, p i ^ exp i) :
    (SimpleGraph.unitaryCayleyGraph n).strongChromaticIndex = (n * Nat.totient n / 2 ^ m : ℕ) := by
  have : NeZero n :=
    ⟨hn ▸ Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (exp i) (hp i).ne_zero⟩
  rw [← natCast_strongChromaticIndex_eq_simpleGraph_strongChromaticIndex,
    lemma3_strongChromaticIndex_unitaryCayleyGraph_eq hm hp hinj hexp hn]

/-- Explicit `(n, n, n - φ(n), n φ(n) / 2^m)` PDA constructed from the strong edge coloring of the
unitary Cayley graph on `ZMod n` for $n = \prod_{i=0}^{m-1} p_i^{n_i}$ (`Theorem 4`). -/
@[expose] noncomputable def pdaTheorem4 {m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hinj : Function.Injective p)
    (hexp : ∀ i : Fin m, 0 < exp i) :
    let n := ∏ i : Fin m, p i ^ exp i
    ZMod n → ZMod n → Option (Fin (n * Nat.totient n / 2 ^ m)) :=
  let : DecidableRel
      (SimpleGraph.unitaryCayleyGraph (∏ i : Fin m, p i ^ exp i)).toDigraph.Adj :=
    Classical.decRel _
  pdaOfArcColoring (SimpleGraph.unitaryCayleyGraph (∏ i : Fin m, p i ^ exp i)).toDigraph
    (arcColoringOfEdgeLabeling _ (unitaryCayleyStrongEdgeLabeling hm hp hinj hexp))

/-- **Theorem 4 (PDA part, lines 777–779)**: for any positive integer
$n = \prod_{i=0}^{m-1} p_i^{n_i}$ with distinct primes $p_i$ and $n_i > 0$ (`0 < m`),
`pdaTheorem4` is an $(n, n, n - \varphi(n), n\varphi(n)/2^m)$ PDA. -/
theorem theorem4_isParamPDA {n m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hinj : Function.Injective p)
    (hexp : ∀ i : Fin m, 0 < exp i) (hn : n = ∏ i : Fin m, p i ^ exp i) :
    have : NeZero n :=
      ⟨hn ▸ Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (exp i) (hp i).ne_zero⟩
    ∃ P : ZMod n → ZMod n → Option (Fin (n * Nat.totient n / 2 ^ m)),
      IsParamPDA n n (n - Nat.totient n) (n * Nat.totient n / 2 ^ m) P := by
  subst hn
  classical
  set N := ∏ i : Fin m, p i ^ exp i
  have : NeZero N := ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (exp i) (hp i).ne_zero⟩
  have hN2 : 2 ≤ N := two_le_prod_prime_pow hm hp hexp
  have hφ_pos : 0 < Nat.totient N := Nat.totient_pos.mpr (by omega)
  have hφ_lt : Nat.totient N < N := Nat.totient_lt N (by omega)
  have hZ_le : N - Nat.totient N ≤ N := Nat.sub_le N (Nat.totient N)
  have hdvd : 2 ^ m ∣ N * Nat.totient N := pow_two_dvd_prod_mul_totient hm hp hinj hexp
  have hprod_pos : 0 < N * Nat.totient N := Nat.mul_pos (by omega) hφ_pos
  have hS_pos : 0 < N * Nat.totient N / 2 ^ m :=
    Nat.div_pos (Nat.le_of_dvd hprod_pos hdvd) (by positivity)
  have hstrong : IsStrongEdgeColoring (SimpleGraph.unitaryCayleyGraph N)
      (unitaryCayleyStrongEdgeLabeling hm hp hinj hexp) :=
    isStrongEdgeColoring_iff_forall_isInducedMatching.mpr
      (isInducedMatching_unitaryCayleyStrongColorClass hm hp hinj hexp)
  have hreg : (SimpleGraph.unitaryCayleyGraph N).toDigraph.IsRegularOfDegree
      (N - (N - Nat.totient N)) := by
    rw [Nat.sub_sub_self hφ_lt.le]
    exact (isRegularOfDegree_toDigraph_iff
      (SimpleGraph.unitaryCayleyGraph N) (Nat.totient N)).mpr
      (isRegularOfDegree_unitaryCayleyGraph hN2)
  have hloop : (SimpleGraph.unitaryCayleyGraph N).toDigraph.IsLoopless :=
    fun v hv ↦ (SimpleGraph.unitaryCayleyGraph N).loopless.irrefl v hv
  have hsym : (SimpleGraph.unitaryCayleyGraph N).toDigraph.IsSymmetric :=
    fun _ _ (h : (SimpleGraph.unitaryCayleyGraph N).Adj _ _) ↦ h.symm
  let c := arcColoringOfEdgeLabeling (SimpleGraph.unitaryCayleyGraph N)
    (unitaryCayleyStrongEdgeLabeling hm hp hinj hexp)
  refine ⟨pdaOfArcColoring (SimpleGraph.unitaryCayleyGraph N).toDigraph c, ?_⟩
  exact theorem1_isParamPDA_pdaOfArcColoring (SimpleGraph.unitaryCayleyGraph N).toDigraph
    (ZMod.card N) hloop hsym hreg hZ_le hS_pos
    (isInjectiveArcColoring_of_isStrongEdgeColoring hstrong)
    (surjective_arcColoringOfEdgeLabeling
      (surjective_unitaryCayleyStrongEdgeLabeling hm hp hinj hexp))

/-- **Theorem 4 (Coded caching scheme, lines 777–779)**: for $n = \prod_{i=0}^{m-1} p_i^{n_i}$
(`0 < m`, distinct primes `p i`, `0 < exp i`), there exists an `n`-division `(n, M, N_files)`
coded caching scheme with memory ratio $M / N_{\mathrm{files}} = 1 - \varphi(n)/n$ and
transmission rate $R = \varphi(n) / 2^m$. -/
theorem theorem4_codedCaching {n m : ℕ} {p exp : Fin m → ℕ} (hm : 0 < m)
    (hp : ∀ i : Fin m, (p i).Prime) (hinj : Function.Injective p)
    (hexp : ∀ i : Fin m, 0 < exp i) (hn : n = ∏ i : Fin m, p i ^ exp i)
    (N_files : ℕ) (α : Type v) [AddCommGroup α] :
    have : NeZero n :=
      ⟨hn ▸ Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (exp i) (hp i).ne_zero⟩
    ∃ scheme : CodedCachingScheme (ZMod n) (ZMod n) N_files n (n - Nat.totient n)
        (n * Nat.totient n / 2 ^ m) α,
      scheme.memoryRatio = 1 - (Nat.totient n : ℚ) / (n : ℚ) ∧
      scheme.transmissionRate = (Nat.totient n : ℚ) / (2 ^ m : ℚ) := by
  subst hn
  set N := ∏ i : Fin m, p i ^ exp i
  have : NeZero N := ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (exp i) (hp i).ne_zero⟩
  have hN2 : 2 ≤ N := two_le_prod_prime_pow hm hp hexp
  have hφ_lt : Nat.totient N < N := Nat.totient_lt N (by omega)
  have hdvd : 2 ^ m ∣ N * Nat.totient N := pow_two_dvd_prod_mul_totient hm hp hinj hexp
  obtain ⟨P, hPDA⟩ := theorem4_isParamPDA hm hp hinj hexp rfl
  obtain ⟨scheme, hmem, hrate, _⟩ := lemma1_codedCaching_of_pda hPDA N_files α
  refine ⟨scheme, ?_, ?_⟩
  · rw [hmem, Nat.cast_sub hφ_lt.le]
    dsimp only [N] at *
    have hN_ne : ((∏ i : Fin m, p i ^ exp i : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
  · rw [hrate]
    obtain ⟨k, hk⟩ := hdvd
    have hdiv : N * Nat.totient N / 2 ^ m = k := by
      rw [hk, mul_comm, Nat.mul_div_cancel _ (by positivity)]
    have hk_q : (N : ℚ) * (Nat.totient N : ℚ) = (2 ^ m : ℚ) * (k : ℚ) := by exact_mod_cast hk
    dsimp only [N] at *
    have hN_ne : ((∏ i : Fin m, p i ^ exp i : ℕ) : ℚ) ≠ 0 := by positivity
    have h2_ne : (2 ^ m : ℚ) ≠ 0 := by positivity
    rw [hdiv]
    field_simp [hN_ne, h2_ne]
    linarith [hk_q]

/-! ### Section V-A: Theorem 5, Corollary 2, and Corollary 3 -/

/-- Canonical enumeration `MixedArcColor m n p w ≃ Fin (Fintype.card (MixedArcColor m n p w))`. -/
@[expose] noncomputable def mixedArcColorEquivFin (m : ℕ) (n p : Fin m → ℕ) (w : ℕ)
    [∀ i, NeZero (p i)] :
    MixedArcColor m n p w ≃ Fin (Fintype.card (MixedArcColor m n p w)) :=
  Fintype.equivFin (MixedArcColor m n p w)

/-- Surjective injective arc coloring of `mixedHammingDigraph m n p w` taking values in
`Fin (Fintype.card (MixedArcColor m n p w))`. -/
@[expose] noncomputable def mixedArcColoringFin (m : ℕ) (n p : Fin m → ℕ) (w : ℕ)
    [∀ i, NeZero (p i)] :
    (mixedHammingDigraph m n p w).arcSet → Fin (Fintype.card (MixedArcColor m n p w)) :=
  mixedArcColorEquivFin m n p w ∘ mixedArcColoring

/-- `mixedArcColoringFin` is injective-arc-valid and surjective. -/
theorem isInjectiveArcColoring_mixedArcColoringFin (m : ℕ) (n p : Fin m → ℕ) (w : ℕ)
    [∀ i, NeZero (p i)] :
    IsInjectiveArcColoring (mixedHammingDigraph m n p w) (mixedArcColoringFin m n p w) ∧
    Function.Surjective (mixedArcColoringFin m n p w) :=
  ⟨prop1_isInjectiveArcColoring_mixedArcColoring.comp (mixedArcColorEquivFin m n p w).injective,
    (mixedArcColorEquivFin m n p w).surjective.comp surjective_mixedArcColoring⟩

/-- The PDA `pdaTheorem5 m n p w` induced by `mixedHammingDigraph m n p w` and
`mixedArcColoringFin m n p w` (`Theorem 5`). -/
@[expose] noncomputable def pdaTheorem5 (m : ℕ) (n p : Fin m → ℕ) (w : ℕ)
    [∀ i, NeZero (p i)] :
    MixedVertex m n p → MixedVertex m n p →
      Option (Fin (Fintype.card (MixedArcColor m n p w))) :=
  pdaOfArcColoring (mixedHammingDigraph m n p w) (mixedArcColoringFin m n p w)

/-- Definitional unfolding of `pdaTheorem5`. -/
theorem pdaTheorem5_def (m : ℕ) (n p : Fin m → ℕ) (w : ℕ) [∀ i, NeZero (p i)] :
    pdaTheorem5 m n p w =
      pdaOfArcColoring (mixedHammingDigraph m n p w) (mixedArcColoringFin m n p w) :=
  rfl

/-- Evaluation of `pdaTheorem5` at an arc `(j, k)` of `mixedHammingDigraph m n p w`. -/
@[simp, grind =]
theorem pdaTheorem5_of_adj {m : ℕ} {n p : Fin m → ℕ} {w : ℕ} [∀ i, NeZero (p i)]
    {j k : MixedVertex m n p} (h : hammingDist j k = w) :
    pdaTheorem5 m n p w j k = some (mixedArcColoringFin m n p w ⟨(j, k), h⟩) :=
  pdaOfArcColoring_of_adj (mixedHammingDigraph m n p w) (mixedArcColoringFin m n p w) h

/-- Evaluation of `pdaTheorem5` at a non-arc `(j, k)` of `mixedHammingDigraph m n p w`. -/
@[simp, grind =]
theorem pdaTheorem5_of_not_adj {m : ℕ} {n p : Fin m → ℕ} {w : ℕ} [∀ i, NeZero (p i)]
    {j k : MixedVertex m n p} (h : hammingDist j k ≠ w) :
    pdaTheorem5 m n p w j k = none :=
  pdaOfArcColoring_of_not_adj (mixedHammingDigraph m n p w) (mixedArcColoringFin m n p w) h

/-- Characterization of `pdaTheorem5 m n p w j k = none`. -/
@[simp, grind =]
theorem pdaTheorem5_eq_none_iff {m : ℕ} {n p : Fin m → ℕ} {w : ℕ} [∀ i, NeZero (p i)]
    (j k : MixedVertex m n p) :
    pdaTheorem5 m n p w j k = none ↔ ¬ (mixedHammingDigraph m n p w).Adj j k :=
  pdaOfArcColoring_eq_none_iff (mixedHammingDigraph m n p w) (mixedArcColoringFin m n p w) j k

/-- Characterization of `pdaTheorem5 m n p w j k = some s`. -/
@[simp, grind =]
theorem pdaTheorem5_eq_some_iff {m : ℕ} {n p : Fin m → ℕ} {w : ℕ} [∀ i, NeZero (p i)]
    (j k : MixedVertex m n p) (s : Fin (Fintype.card (MixedArcColor m n p w))) :
    pdaTheorem5 m n p w j k = some s ↔
      ∃ h : (mixedHammingDigraph m n p w).Adj j k,
        mixedArcColoringFin m n p w ⟨(j, k), h⟩ = s :=
  pdaOfArcColoring_eq_some_iff (mixedHammingDigraph m n p w) (mixedArcColoringFin m n p w) j k s

private lemma neZero_of_two_le {m : ℕ} (p : Fin m → ℕ) (hp : ∀ i, 2 ≤ p i) (i : Fin m) :
    NeZero (p i) :=
  ⟨by have := hp i; omega⟩

/-- Positivity of `mixedSphereCard m n p w` when `∀ i, 2 ≤ p i` and `w ≤ ∑ i, n i`. -/
theorem mixedSphereCard_pos {m w : ℕ} {n p : Fin m → ℕ}
    (hp : ∀ i : Fin m, 2 ≤ p i) (hw_le : w ≤ ∑ i : Fin m, n i) :
    0 < mixedSphereCard m n p w := by
  rw [mixedSphereCard_def]
  have hw_univ : w ≤ #(Finset.univ : Finset (BlockCoord m n)) := by
    rw [Finset.card_univ, card_blockCoord]; exact hw_le
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq hw_univ
  have hmem : A ∈ (Finset.univ : Finset (BlockCoord m n)).powersetCard w :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hA⟩
  have hterm : 0 < ∏ c ∈ A, (p c.1 - 1) :=
    Finset.prod_pos fun c _ ↦ by have := hp c.1; omega
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun B : Finset (BlockCoord m n) ↦ ∏ c ∈ B, (p c.1 - 1))
      (fun _ _ ↦ Nat.zero_le _) hmem)

/-- `mixedSphereCard m n p w < Fintype.card (MixedVertex m n p)` when `0 < w` and
`∀ i, 2 ≤ p i`. -/
theorem mixedSphereCard_lt_card_mixedVertex {m w : ℕ} {n p : Fin m → ℕ}
    (hw : 0 < w) (hp : ∀ i : Fin m, 2 ≤ p i) :
    mixedSphereCard m n p w < ∏ i : Fin m, p i ^ n i := by
  have : ∀ i, NeZero (p i) := neZero_of_two_le p hp
  have hin : (mixedHammingDigraph m n p w).inDegree (0 : MixedVertex m n p) =
      mixedSphereCard m n p w :=
    (isRegularOfDegree_mixedHammingDigraph w).inDegree_eq 0
  have hssub : (Finset.univ.filter fun x : MixedVertex m n p ↦
      (mixedHammingDigraph m n p w).Adj x 0) ⊂ Finset.univ :=
    Finset.ssubset_univ_iff.mpr fun heq ↦ isLoopless_mixedHammingDigraph hw 0 <| by
      have hmem : (0 : MixedVertex m n p) ∈ Finset.univ.filter fun x : MixedVertex m n p ↦
          (mixedHammingDigraph m n p w).Adj x 0 := by
        rw [heq]; exact Finset.mem_univ 0
      exact (Finset.mem_filter.mp hmem).2
  rw [← hin, (mixedHammingDigraph m n p w).inDegree_eq_card_filter,
    ← card_mixedVertex m n p, ← Finset.card_univ]
  exact Finset.card_lt_card hssub

/-- **Theorem 5 (PDA part, lines 807–826)**: for `0 < w`, radices `2 ≤ p i`, and
`w < ∑ i, n i`, `pdaTheorem5 m n p w` is an `(F, F, F - mixedSphereCard m n p w, S)` PDA with
`F = ∏ i, p i ^ n i` and `S = Fintype.card (MixedArcColor m n p w)`. -/
theorem theorem5_isParamPDA {m w : ℕ} {n p : Fin m → ℕ}
    (hw : 0 < w) (hp : ∀ i : Fin m, 2 ≤ p i) (hw_lt : w < ∑ i : Fin m, n i) :
    have : ∀ i, NeZero (p i) := fun i ↦ ⟨by have := hp i; omega⟩
    let F := ∏ i : Fin m, p i ^ n i
    let S := Fintype.card (MixedArcColor m n p w)
    IsParamPDA F F (F - mixedSphereCard m n p w) S (pdaTheorem5 m n p w) := by
  have : ∀ i, NeZero (p i) := neZero_of_two_le p hp
  have hF : Fintype.card (MixedVertex m n p) = ∏ i : Fin m, p i ^ n i := card_mixedVertex m n p
  have hlt : mixedSphereCard m n p w < ∏ i : Fin m, p i ^ n i :=
    mixedSphereCard_lt_card_mixedVertex hw hp
  have hpos : 0 < mixedSphereCard m n p w := mixedSphereCard_pos hp hw_lt.le
  have hreg : (mixedHammingDigraph m n p w).IsRegularOfDegree
      ((∏ i : Fin m, p i ^ n i) - ((∏ i : Fin m, p i ^ n i) - mixedSphereCard m n p w)) := by
    rw [Nat.sub_sub_self hlt.le]
    exact isRegularOfDegree_mixedHammingDigraph w
  have hZ_le : (∏ i : Fin m, p i ^ n i) - mixedSphereCard m n p w ≤ ∏ i : Fin m, p i ^ n i :=
    Nat.sub_le _ _
  have hS_pos : 0 < Fintype.card (MixedArcColor m n p w) := by
    rw [card_mixedArcColor_eq_sum_powersetCard]
    have hw_univ : w ≤ #(Finset.univ : Finset (BlockCoord m n)) := by
      rw [Finset.card_univ, card_blockCoord]; exact hw_lt.le
    obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq hw_univ
    have hmem : A ∈ (Finset.univ : Finset (BlockCoord m n)).powersetCard w :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hA⟩
    have hterm : 0 < ∏ c ∈ A, p c.1 * (p c.1 - 1) :=
      Finset.prod_pos fun c _ ↦ by have := hp c.1; exact Nat.mul_pos (by omega) (by omega)
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun B : Finset (BlockCoord m n) ↦ ∏ c ∈ B, p c.1 * (p c.1 - 1))
        (fun _ _ ↦ Nat.zero_le _) hmem)
  obtain ⟨hc_inj, hc_surj⟩ := isInjectiveArcColoring_mixedArcColoringFin m n p w
  exact theorem1_isParamPDA_pdaOfArcColoring (mixedHammingDigraph m n p w) hF
    (isLoopless_mixedHammingDigraph hw) isSymmetric_mixedHammingDigraph hreg hZ_le hS_pos
    hc_inj hc_surj

/-- **Theorem 5 (Coded caching scheme, lines 807–815)**: for `0 < w`, radices `2 ≤ p i`, and
`w < ∑ i, n i`, `pdaTheorem5` realizes an `F`-division `(F, M, N)` coded caching scheme with
`F = ∏ i, p i ^ n i`, memory ratio $1 - \mathrm{mixedSphereCard}(m, n, p, w)/F$, and
transmission rate $|{\mathrm{MixedArcColor}}(m, n, p, w)|/F$. -/
theorem theorem5_codedCaching {m w : ℕ} {n p : Fin m → ℕ}
    (hw : 0 < w) (hp : ∀ i : Fin m, 2 ≤ p i) (hw_lt : w < ∑ i : Fin m, n i)
    (N : ℕ) (α : Type v) [AddCommGroup α] :
    have : ∀ i, NeZero (p i) := fun i ↦ ⟨by have := hp i; omega⟩
    let F := ∏ i : Fin m, p i ^ n i
    let S := Fintype.card (MixedArcColor m n p w)
    ∃ scheme : CodedCachingScheme (MixedVertex m n p) (MixedVertex m n p)
        N F (F - mixedSphereCard m n p w) S α,
      scheme.memoryRatio = 1 - (mixedSphereCard m n p w : ℚ) / (F : ℚ) ∧
      scheme.transmissionRate = (S : ℚ) / (F : ℚ) ∧
      ∀ s : Fin S, scheme.codingGain s = pdaCodingGain (pdaTheorem5 m n p w) s := by
  have : ∀ i, NeZero (p i) := neZero_of_two_le p hp
  have hlt := mixedSphereCard_lt_card_mixedVertex (n := n) hw hp
  have hF_pos : 0 < ∏ i : Fin m, p i ^ n i := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  obtain ⟨scheme, hmem, hrate, hgain⟩ :=
    lemma1_codedCaching_of_pda (theorem5_isParamPDA hw hp hw_lt) N α
  refine ⟨scheme, ?_, hrate, hgain⟩
  rw [hmem, Nat.cast_sub hlt.le]
  have hF_ne : ((∏ i : Fin m, p i ^ n i : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp

/-- **Corollary 2 (Uniform PDA part, lines 849–856)**: for `0 < w`, `2 ≤ p₀`, and `w < n₀`,
`uniformHammingDigraph n₀ p₀ w` yields a
$(p_0^{n_0}, p_0^{n_0}, p_0^{n_0} - \binom{n_0}{w}(p_0-1)^w, \binom{n_0}{w} p_0^w (p_0-1)^w)$ PDA.
-/
theorem corollary2_isParamPDA {n₀ w p₀ : ℕ} (hw : 0 < w) (hp₀ : 2 ≤ p₀) (hw_lt : w < n₀) :
    have : NeZero p₀ := ⟨by omega⟩
    ∃ P : (Fin n₀ → ZMod p₀) → (Fin n₀ → ZMod p₀) →
        Option (Fin (Nat.choose n₀ w * p₀ ^ w * (p₀ - 1) ^ w)),
      IsParamPDA (p₀ ^ n₀) (p₀ ^ n₀) (p₀ ^ n₀ - Nat.choose n₀ w * (p₀ - 1) ^ w)
        (Nat.choose n₀ w * p₀ ^ w * (p₀ - 1) ^ w) P := by
  have : NeZero p₀ := ⟨by omega⟩
  have hcard : Fintype.card (Fin n₀ → ZMod p₀) = p₀ ^ n₀ := by simp
  obtain ⟨_, c, hc_surj, hc_inj⟩ :=
    corollary1_injectiveChromaticIndex_uniformHammingDigraph_le n₀ p₀ w
  have hdeg_pos : 0 < Nat.choose n₀ w * (p₀ - 1) ^ w :=
    Nat.mul_pos (Nat.choose_pos hw_lt.le) (pow_pos (by omega) w)
  have hS_pos : 0 < Nat.choose n₀ w * p₀ ^ w * (p₀ - 1) ^ w :=
    Nat.mul_pos (Nat.mul_pos (Nat.choose_pos hw_lt.le) (pow_pos (by omega) w))
      (pow_pos (by omega) w)
  have hlt : Nat.choose n₀ w * (p₀ - 1) ^ w < p₀ ^ n₀ := by
    have hlt' := mixedSphereCard_lt_card_mixedVertex (n := fun _ : Fin 1 ↦ n₀)
      (p := fun _ : Fin 1 ↦ p₀) hw (fun _ ↦ hp₀)
    simpa [mixedSphereCard_one] using hlt'
  have hreg : (uniformHammingDigraph n₀ p₀ w).IsRegularOfDegree
      (p₀ ^ n₀ - (p₀ ^ n₀ - Nat.choose n₀ w * (p₀ - 1) ^ w)) := by
    rw [Nat.sub_sub_self hlt.le]
    exact isRegularOfDegree_uniformHammingDigraph n₀ p₀ w
  exact ⟨pdaOfArcColoring (uniformHammingDigraph n₀ p₀ w) c,
    theorem1_isParamPDA_pdaOfArcColoring (uniformHammingDigraph n₀ p₀ w) hcard
      (isLoopless_uniformHammingDigraph hw) isSymmetric_uniformHammingDigraph
      hreg (Nat.sub_le _ _) hS_pos hc_inj hc_surj⟩

/-- **Corollary 2 (Coded caching scheme, lines 849–856)**: for `0 < w`, `2 ≤ p₀`, and `w < n₀`,
there exists a $p_0^{n_0}$-division $(p_0^{n_0}, M, N)$ coded caching scheme with memory ratio
$1 - \binom{n_0}{w}(p_0-1)^w / p_0^{n_0}$ and transmission rate
$\binom{n_0}{w}(p_0-1)^w / p_0^{n_0 - w}$. -/
theorem corollary2_codedCaching {n₀ w p₀ : ℕ} (hw : 0 < w) (hp₀ : 2 ≤ p₀) (hw_lt : w < n₀)
    (N : ℕ) (α : Type v) [AddCommGroup α] :
    have : NeZero p₀ := ⟨by omega⟩
    ∃ scheme : CodedCachingScheme (Fin n₀ → ZMod p₀) (Fin n₀ → ZMod p₀)
        N (p₀ ^ n₀) (p₀ ^ n₀ - Nat.choose n₀ w * (p₀ - 1) ^ w)
        (Nat.choose n₀ w * p₀ ^ w * (p₀ - 1) ^ w) α,
      scheme.memoryRatio =
        1 - (Nat.choose n₀ w * (p₀ - 1) ^ w : ℚ) / (p₀ ^ n₀ : ℚ) ∧
      scheme.transmissionRate =
        (Nat.choose n₀ w * (p₀ - 1) ^ w : ℚ) / (p₀ ^ (n₀ - w) : ℚ) := by
  have : NeZero p₀ := ⟨by omega⟩
  have hlt : Nat.choose n₀ w * (p₀ - 1) ^ w < p₀ ^ n₀ := by
    have hlt' := mixedSphereCard_lt_card_mixedVertex (n := fun _ : Fin 1 ↦ n₀)
      (p := fun _ : Fin 1 ↦ p₀) hw (fun _ ↦ hp₀)
    simpa [mixedSphereCard_one] using hlt'
  obtain ⟨P, hPDA⟩ := corollary2_isParamPDA hw hp₀ hw_lt
  obtain ⟨scheme, hmem, hrate, _⟩ := lemma1_codedCaching_of_pda hPDA N α
  refine ⟨scheme, ?_, ?_⟩
  · rw [hmem, Nat.cast_sub hlt.le]
    have hp_ne : (p₀ ^ n₀ : ℚ) ≠ 0 := by positivity
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ p₀)]
    push_cast
    field_simp
  · rw [hrate]
    have hsplit : p₀ ^ n₀ = p₀ ^ w * p₀ ^ (n₀ - w) := by
      rw [← pow_add, Nat.add_sub_cancel' hw_lt.le]
    rw [hsplit]
    have hpw_ne : (p₀ : ℚ) ^ w ≠ 0 := by positivity
    have hpnw_ne : (p₀ : ℚ) ^ (n₀ - w) ≠ 0 := by positivity
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ p₀)]
    push_cast
    field_simp

/-- **Corollary 3 (lines 861–868)**: for `0 < w`, `w < n₀`, and `n₀ ≤ 2 * w - 1`, the improved
binary (`p₀ = 2`) injective arc coloring from Theorem 3 yields a $2^{n_0}$-division
$(2^{n_0}, M, N)$ coded caching scheme with memory ratio $1 - \binom{n_0}{w}/2^{n_0}$ and
piecewise transmission rate from Theorem 3. -/
theorem corollary3_codedCaching {n₀ w : ℕ} (hw : 0 < w) (hw_lt : w < n₀) (hn : n₀ ≤ 2 * w - 1)
    (N : ℕ) (α : Type v) [AddCommGroup α] :
    let S := if n₀ = 2 * w - 1 then Nat.choose n₀ w * 2 ^ (w - 1)
      else Nat.choose n₀ w * (1 + ∑ i ∈ Finset.Icc 1 (n₀ - w), Nat.choose w i)
    ∃ scheme : CodedCachingScheme (Fin n₀ → ZMod 2) (Fin n₀ → ZMod 2)
        N (2 ^ n₀) (2 ^ n₀ - Nat.choose n₀ w) S α,
      scheme.memoryRatio = 1 - (Nat.choose n₀ w : ℚ) / (2 ^ n₀ : ℚ) ∧
      scheme.transmissionRate =
        if n₀ = 2 * w - 1 then (Nat.choose n₀ w : ℚ) / (2 ^ (n₀ - w + 1) : ℚ)
        else (Nat.choose n₀ w * (1 + ∑ i ∈ Finset.Icc 1 (n₀ - w), Nat.choose w i) : ℚ) /
          (2 ^ n₀ : ℚ) := by
  have hcard : Fintype.card (Fin n₀ → ZMod 2) = 2 ^ n₀ := by simp
  have hlt : Nat.choose n₀ w < 2 ^ n₀ := by
    have hlt' := mixedSphereCard_lt_card_mixedVertex (n := fun _ : Fin 1 ↦ n₀)
      (p := fun _ : Fin 1 ↦ 2) hw (fun _ ↦ le_rfl)
    simpa [mixedSphereCard_one] using hlt'
  have hreg : (uniformHammingDigraph n₀ 2 w).IsRegularOfDegree
      (2 ^ n₀ - (2 ^ n₀ - Nat.choose n₀ w)) := by
    rw [Nat.sub_sub_self hlt.le]
    simpa using isRegularOfDegree_uniformHammingDigraph n₀ 2 w
  by_cases heq : n₀ = 2 * w - 1
  · obtain ⟨_, c, hc_surj, hc_inj⟩ := theorem3_injectiveChromaticIndex_binary_eq hw heq
    have hS_pos : 0 < Nat.choose n₀ w * 2 ^ (w - 1) :=
      Nat.mul_pos (Nat.choose_pos hw_lt.le) (by positivity)
    have hPDA : IsParamPDA (2 ^ n₀) (2 ^ n₀) (2 ^ n₀ - Nat.choose n₀ w)
        (Nat.choose n₀ w * 2 ^ (w - 1))
        (pdaOfArcColoring (uniformHammingDigraph n₀ 2 w) c) :=
      theorem1_isParamPDA_pdaOfArcColoring (uniformHammingDigraph n₀ 2 w) hcard
        (isLoopless_uniformHammingDigraph hw) isSymmetric_uniformHammingDigraph
        hreg (Nat.sub_le _ _) hS_pos hc_inj hc_surj
    obtain ⟨scheme, hmem, hrate, _⟩ := lemma1_codedCaching_of_pda hPDA N α
    intro S; dsimp only [S]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
    refine ⟨scheme, ?_, ?_⟩
    · rw [hmem, Nat.cast_sub hlt.le]
      have h2_ne : ((2 ^ n₀ : ℕ) : ℚ) ≠ 0 := by positivity
      push_cast; field_simp
    · rw [hrate, ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
      have hsplit : 2 ^ n₀ = 2 ^ (w - 1) * 2 ^ (n₀ - w + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit]
      have h1 : (2 : ℚ) ^ (w - 1) ≠ 0 := by positivity
      have h2 : (2 : ℚ) ^ (n₀ - w + 1) ≠ 0 := by positivity
      push_cast; field_simp
  · have hn_lt : n₀ < 2 * w - 1 := lt_of_le_of_ne hn heq
    obtain ⟨_, c, hc_surj, hc_inj⟩ := theorem3_injectiveChromaticIndex_binary_lt hn_lt
    have hS_pos : 0 < Nat.choose n₀ w * (1 + ∑ i ∈ Finset.Icc 1 (n₀ - w), Nat.choose w i) :=
      Nat.mul_pos (Nat.choose_pos hw_lt.le) (by omega)
    have hPDA : IsParamPDA (2 ^ n₀) (2 ^ n₀) (2 ^ n₀ - Nat.choose n₀ w)
        (Nat.choose n₀ w * (1 + ∑ i ∈ Finset.Icc 1 (n₀ - w), Nat.choose w i))
        (pdaOfArcColoring (uniformHammingDigraph n₀ 2 w) c) :=
      theorem1_isParamPDA_pdaOfArcColoring (uniformHammingDigraph n₀ 2 w) hcard
        (isLoopless_uniformHammingDigraph hw) isSymmetric_uniformHammingDigraph
        hreg (Nat.sub_le _ _) hS_pos hc_inj hc_surj
    obtain ⟨scheme, hmem, hrate, _⟩ := lemma1_codedCaching_of_pda hPDA N α
    intro S; dsimp only [S]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
    refine ⟨scheme, ?_, ?_⟩
    · rw [hmem, Nat.cast_sub hlt.le]
      have h2_ne : ((2 ^ n₀ : ℕ) : ℚ) ≠ 0 := by positivity
      push_cast; field_simp
    · rw [hrate, ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
      push_cast; rfl

/-- Unrestricted Corollary 3 rate formula for all `0 < w < n₀`: when `2 * w - 1 < n₀`, we have
$1 + \sum_{i=1}^{n_0 - w} \binom{w}{i} = 2^w$, so Corollary 2 realizes the same parameters as the
second branch of Corollary 3 without the restriction $n_0 \le 2w - 1$. -/
theorem corollary3_codedCaching_unrestricted {n₀ w : ℕ} (hw : 0 < w) (hw_lt : w < n₀)
    (N : ℕ) (α : Type v) [AddCommGroup α] :
    ∃ (S : ℕ) (scheme : CodedCachingScheme (Fin n₀ → ZMod 2) (Fin n₀ → ZMod 2)
        N (2 ^ n₀) (2 ^ n₀ - Nat.choose n₀ w) S α),
      0 < S ∧
      scheme.memoryRatio = 1 - (Nat.choose n₀ w : ℚ) / (2 ^ n₀ : ℚ) ∧
      scheme.transmissionRate =
        if n₀ = 2 * w - 1 then (Nat.choose n₀ w : ℚ) / (2 ^ (n₀ - w + 1) : ℚ)
        else (Nat.choose n₀ w * (1 + ∑ i ∈ Finset.Icc 1 (n₀ - w), Nat.choose w i) : ℚ) /
          (2 ^ n₀ : ℚ) := by
  by_cases hn : n₀ ≤ 2 * w - 1
  · let S := if n₀ = 2 * w - 1 then Nat.choose n₀ w * 2 ^ (w - 1)
      else Nat.choose n₀ w * (1 + ∑ i ∈ Finset.Icc 1 (n₀ - w), Nat.choose w i)
    obtain ⟨scheme, hmem, hrate⟩ := corollary3_codedCaching hw hw_lt hn N α
    have hS_pos : 0 < S := by
      dsimp only [S]; split_ifs
      · exact Nat.mul_pos (Nat.choose_pos hw_lt.le) (by positivity)
      · exact Nat.mul_pos (Nat.choose_pos hw_lt.le) (by omega)
    exact ⟨S, scheme, hS_pos, hmem, hrate⟩
  · have hne : n₀ ≠ 2 * w - 1 := by omega
    have hw_le_sub : w ≤ n₀ - w := by omega
    have hsum : 1 + ∑ i ∈ Finset.Icc 1 (n₀ - w), Nat.choose w i = 2 ^ w := by
      have hsub : Finset.range (w + 1) ⊆ insert 0 (Finset.Icc 1 (n₀ - w)) := by
        intro i hi; rw [Finset.mem_range] at hi
        rcases Nat.eq_zero_or_pos i with rfl | hi_pos
        · exact Finset.mem_insert_self 0 _
        · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨hi_pos, by omega⟩)
      have hzero : ∀ i ∈ insert 0 (Finset.Icc 1 (n₀ - w)),
          i ∉ Finset.range (w + 1) → Nat.choose w i = 0 := by
        intro i _ hi
        rw [Finset.mem_range, not_lt] at hi
        exact Nat.choose_eq_zero_of_lt (by omega)
      have h0 : (0 : ℕ) ∉ Finset.Icc 1 (n₀ - w) := by simp
      calc 1 + ∑ i ∈ Finset.Icc 1 (n₀ - w), Nat.choose w i
          = Nat.choose w 0 + ∑ i ∈ Finset.Icc 1 (n₀ - w), Nat.choose w i := by simp
        _ = ∑ i ∈ insert 0 (Finset.Icc 1 (n₀ - w)), Nat.choose w i :=
            (Finset.sum_insert h0).symm
        _ = ∑ i ∈ Finset.range (w + 1), Nat.choose w i :=
            (Finset.sum_subset hsub hzero).symm
        _ = 2 ^ w := Nat.sum_range_choose w
    have hlt : Nat.choose n₀ w < 2 ^ n₀ := by
      have hlt' := mixedSphereCard_lt_card_mixedVertex (n := fun _ : Fin 1 ↦ n₀)
        (p := fun _ : Fin 1 ↦ 2) hw (fun _ ↦ le_rfl)
      simpa [mixedSphereCard_one] using hlt'
    obtain ⟨scheme, -, -⟩ := corollary2_codedCaching (p₀ := 2) hw le_rfl hw_lt N α
    have hZ_eq : 2 ^ n₀ - Nat.choose n₀ w * (2 - 1) ^ w = 2 ^ n₀ - Nat.choose n₀ w := by simp
    have hS_eq : Nat.choose n₀ w * 2 ^ w * (2 - 1) ^ w =
        Nat.choose n₀ w * (1 + ∑ i ∈ Finset.Icc 1 (n₀ - w), Nat.choose w i) := by
      rw [hsum]; simp
    let scheme' : CodedCachingScheme (Fin n₀ → ZMod 2) (Fin n₀ → ZMod 2)
        N (2 ^ n₀) (2 ^ n₀ - Nat.choose n₀ w)
        (Nat.choose n₀ w * (1 + ∑ i ∈ Finset.Icc 1 (n₀ - w), Nat.choose w i)) α :=
      hZ_eq ▸ hS_eq ▸ scheme
    refine ⟨Nat.choose n₀ w * (1 + ∑ i ∈ Finset.Icc 1 (n₀ - w), Nat.choose w i),
      scheme', Nat.mul_pos (Nat.choose_pos hw_lt.le) (by omega), ?_, ?_⟩
    · rw [CodedCachingScheme.memoryRatio_def, Nat.cast_sub hlt.le]
      have h2_ne : (2 ^ n₀ : ℚ) ≠ 0 := by positivity
      push_cast; field_simp
    · simp only [hne, ↓reduceIte, CodedCachingScheme.transmissionRate_def]
      push_cast; rfl

end Papers.arxiv_2207_09690
