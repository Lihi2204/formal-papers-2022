module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Armon, "A proof of the $\frac{n!}{2}$
   conjecture for hook shapes", arXiv:2203.15146 (v1), https://arxiv.org/abs/2203.15146.
   Original paper copyright (c) 2022 Sam Armon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2203_15146.HalfNFactorialTransport

import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Foata Bijection `thetaMap` and Lower Bound for Hook Intersections

This module constructs the Foata-like bijection $\theta = \mathsf{leg}_v \circ \mathsf{arm}_u
\circ \mathsf{bump} : \mathrm{SF}_<(\mu) \to \mathrm{SF}_<(\rho)$ from Section 4 of
`arXiv:2203.15146v1`, proves preservation of per-label row and column inversion multiplicities
and Artin monomials $\varphi_S(X, Y) = \varphi_{\theta(S)}(X, Y)$, verifies the worked example
$(5, 1^4) \to (4, 1^5)$, proves bijectivity of $\theta$, and deduces the lower bound
$(a + \ell - 1)! / 2 \le \dim_{\mathbb{Q}}(\mathcal{H}_\mu \cap \mathcal{H}_\rho)$.

## Main declarations

* `Papers.arxiv_2203_15146.armOnHookFilling`, `Papers.arxiv_2203_15146.armPivotV`,
  `Papers.arxiv_2203_15146.legOnHookFilling`, `Papers.arxiv_2203_15146.thetaMap`,
  `Papers.arxiv_2203_15146.thetaEquiv`
* `Papers.arxiv_2203_15146.example43Filling`,
  `Papers.arxiv_2203_15146.muPhiPoly_example43Filling_eq_rhoPhiPoly_thetaMap`
* `Papers.arxiv_2203_15146.rowInvCount_thetaMap_eq`,
  `Papers.arxiv_2203_15146.colInvCount_thetaMap_eq`,
  `Papers.arxiv_2203_15146.muPhiPoly_eq_rhoPhiPoly_thetaMap`,
  `Papers.arxiv_2203_15146.rowInv_rightSupport_thetaMap_eq`,
  `Papers.arxiv_2203_15146.colInv_leftSupport_thetaMap_eq`
* `Papers.arxiv_2203_15146.thetaMap_bijective`,
  `Papers.arxiv_2203_15146.image_muPhiPoly_sfLtMu_eq`,
  `Papers.arxiv_2203_15146.half_factorial_le_finrank_artinSubspace_inf`

## Source correspondence

* Section 4 (, lines 478–593 of `half-n-fact-hooks-short.tex`,
  `arXiv:2203.15146v1`): Definition 4.4 (`armOnHookFilling`, `legOnHookFilling`, `thetaMap`),
  Example 4.3 (`example43Filling`), Theorem 4.2 (:
  `muPhiPoly_eq_rhoPhiPoly_thetaMap`, `rowInv_rightSupport_thetaMap_eq`,
  `colInv_leftSupport_thetaMap_eq`), Corollary 4.1 (`thetaMap_bijective`, `thetaEquiv`), and
  Corollary 4.2 (`half_factorial_le_finrank_artinSubspace_inf`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_15146

section ThetaBijection

/-- For `S ∈ sfLtMu ha`, the row word of `bumpFilling ha hℓ S` belongs to $\mathcal{A}_u$. -/
theorem isArmWord_rowWord_bumpFilling {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    {S : HookFilling a (ℓ - 1)} (hS : S ∈ sfLtMu ha) :
    IsArmWord (bumpPivotU ha hℓ S) (rowWord (by omega) (bumpFilling ha hℓ S)) := by
  let w := rowWord (by omega : 1 ≤ a - 1) (bumpFilling ha hℓ S)
  have hnodup : (bumpPivotU ha hℓ S :: w).Nodup := by
    rw [← map_rowWord_eq_cons_bumpFilling]
    exact (nodup_rowWord (by omega) S).map (finCongr _).injective
  have hlen_pos : 0 < w.length := by simp [w]; omega
  have hne : w ≠ [] := List.length_pos_iff_ne_nil.mp hlen_pos
  refine ⟨(List.nodup_cons.mp hnodup).1, hne, ?_⟩
  rw [List.getLast_eq_getElem hne]
  have hlen_w : w.length = a - 1 := length_rowWord (by omega : 1 ≤ a - 1) (bumpFilling ha hℓ S)
  have hidx : w.length - 1 < (rowWord (by omega : 1 ≤ a - 1) (bumpFilling ha hℓ S)).length := by
    rw [hlen_w]; omega
  have hlast : w[w.length - 1]'hidx =
      finCongr (by omega : a + (ℓ - 1) = (a - 1) + ℓ)
        (S (rowCell (by omega) ⟨a - 1, by omega⟩)) := by
    dsimp only [w]
    rw [getElem_rowWord, bumpFilling_rowCell]
    have hcell : rowCell (ℓ := ℓ - 1) (by omega : 1 ≤ a)
        ⟨(⟨w.length - 1, by simpa using hidx⟩ : Fin (a - 1)).1 + 1, by
          have hlt := (⟨w.length - 1, by simpa using hidx⟩ : Fin (a - 1)).isLt
          omega⟩ =
        rowCell (by omega : 1 ≤ a) ⟨a - 1, by omega⟩ :=
      congrArg (rowCell (ℓ := ℓ - 1) (by omega : 1 ≤ a))
        (Fin.ext (by change (w.length - 1) + 1 = a - 1; rw [hlen_w]; omega))
    rw [hcell]; rfl
  rw [hlast, bumpPivotU_def]
  exact Fin.lt_def.mpr (Fin.lt_def.mp (mem_sfLtMu_iff.mp hS))

/-- Step 1 of $\theta$: applies $\mathsf{arm}_u$ to row $0$ of `bumpFilling ha hℓ S` while leaving
the positive-row entries of column $0$ unchanged. -/
def armOnHookFilling {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    (S : HookFilling a (ℓ - 1)) : HookFilling (a - 1) ℓ :=
  let B := bumpFilling ha hℓ S
  let u := bumpPivotU ha hℓ S
  hookFillingOfWords (by omega) (armMap u (rowWord (by omega) B)) (colTailWord (by omega) B)
    (by simp) (by simp)
    (((armMap_perm u _).append (List.Perm.refl _)).nodup_iff.mpr
      (nodup_rowWord_append_colTailWord (by omega) B))

@[simp, grind =] theorem rowWord_armOnHookFilling {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    (S : HookFilling a (ℓ - 1)) :
    rowWord (by omega) (armOnHookFilling ha hℓ S) =
      armMap (bumpPivotU ha hℓ S) (rowWord (by omega) (bumpFilling ha hℓ S)) := by
  simp [armOnHookFilling]

@[simp, grind =] theorem colTailWord_armOnHookFilling {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    (S : HookFilling a (ℓ - 1)) :
    colTailWord (by omega) (armOnHookFilling ha hℓ S) =
      colTailWord (by omega) (bumpFilling ha hℓ S) := by
  simp [armOnHookFilling]

/-- Pivot label $v = (\mathsf{arm}_u(\mathsf{bump}(S)))_{0, 0}$ at the corner after Step 1. -/
def armPivotV {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) (S : HookFilling a (ℓ - 1)) :
    Fin ((a - 1) + ℓ) :=
  armOnHookFilling ha hℓ S (rowCell (by omega) ⟨0, by omega⟩)

/-- For `S ∈ sfLtMu ha`, `armPivotV ha hℓ S` equals `firstGt` on the bumped row word. -/
theorem armPivotV_eq_firstGt {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    {S : HookFilling a (ℓ - 1)} (hS : S ∈ sfLtMu ha) :
    armPivotV ha hℓ S =
      firstGt (bumpPivotU ha hℓ S) (rowWord (by omega) (bumpFilling ha hℓ S))
        (isArmWord_rowWord_bumpFilling ha hℓ hS) := by
  have hw := isArmWord_rowWord_bumpFilling ha hℓ hS
  have hne := armMap_ne_nil_of_isArmWord hw
  rw [armPivotV, armOnHookFilling, hookFillingOfWords_rowCell,
    ← List.head_eq_getElem_zero hne, head_armMap hw hne]

theorem bumpPivotU_lt_armPivotV {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    {S : HookFilling a (ℓ - 1)} (hS : S ∈ sfLtMu ha) :
    bumpPivotU ha hℓ S < armPivotV ha hℓ S := by
  rw [armPivotV_eq_firstGt ha hℓ hS]
  exact u_lt_firstGt (isArmWord_rowWord_bumpFilling ha hℓ hS)

/-- For `S ∈ sfLtMu ha`, the positive-row column word of `armOnHookFilling ha hℓ S` belongs to
$\mathcal{L}_v$ with $v = \mathrm{armPivotV}(S)$. -/
theorem isLegWord_colTailWord_armOnHookFilling {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    {S : HookFilling a (ℓ - 1)} (hS : S ∈ sfLtMu ha) :
    IsLegWord (armPivotV ha hℓ S) (colTailWord (by omega) (armOnHookFilling ha hℓ S)) := by
  let A := armOnHookFilling ha hℓ S
  have hcol_nodup : (armPivotV ha hℓ S :: colTailWord (by omega) A).Nodup := by
    have hc : colWord (by omega) A = armPivotV ha hℓ S :: colTailWord (by omega) A := by
      rw [colWord_eq_cons_colTailWord, colCell_zero_eq_rowCell_zero]; rfl
    exact hc ▸ nodup_colWord (by omega) A
  have hlen_pos : 0 < (colTailWord (by omega) A).length := by simp [A]; omega
  have hne : colTailWord (by omega) A ≠ [] := List.length_pos_iff_ne_nil.mp hlen_pos
  refine ⟨(List.nodup_cons.mp hcol_nodup).1, hne, ?_⟩
  have hhead : (colTailWord (by omega) A).head hne = bumpPivotU ha hℓ S := by
    rw [List.head_eq_getElem_zero hne]
    dsimp only [A]
    simp only [colTailWord_armOnHookFilling, getElem_colTailWord, bumpFilling_colCell_succ,
      bumpPivotU_def]
    rw [← colCell_zero_eq_rowCell_zero (by omega : 1 ≤ a)]
    exact Fin.ext rfl
  rw [hhead]; exact bumpPivotU_lt_armPivotV ha hℓ hS

/-- Step 2 of $\theta$: applies $\mathsf{leg}_{T_{0, 0}}$ to the $\ell$ column entries strictly
above row $0$ of `T : HookFilling (a - 1) ℓ` while leaving row $0$ unchanged. -/
def legOnHookFilling {a ℓ : ℕ} (ha : 2 ≤ a) (T : HookFilling (a - 1) ℓ) :
    HookFilling (a - 1) ℓ :=
  let v := T (rowCell (by omega) ⟨0, by omega⟩)
  hookFillingOfWords (by omega) (rowWord (by omega) T) (legMap v (colTailWord (by omega) T))
    (by simp) (by simp)
    (((List.Perm.refl _).append (legMap_perm v _)).nodup_iff.mpr
      (nodup_rowWord_append_colTailWord (by omega) T))

@[simp, grind =] theorem rowWord_legOnHookFilling {a ℓ : ℕ} (ha : 2 ≤ a)
    (T : HookFilling (a - 1) ℓ) :
    rowWord (by omega) (legOnHookFilling ha T) = rowWord (by omega) T := by
  simp [legOnHookFilling]

@[simp, grind =] theorem colTailWord_legOnHookFilling {a ℓ : ℕ} (ha : 2 ≤ a)
    (T : HookFilling (a - 1) ℓ) :
    colTailWord (by omega) (legOnHookFilling ha T) =
      legMap (T (rowCell (by omega) ⟨0, by omega⟩)) (colTailWord (by omega) T) := by
  simp [legOnHookFilling]

theorem colWord_legOnHookFilling {a ℓ : ℕ} (ha : 2 ≤ a) (T : HookFilling (a - 1) ℓ) :
    colWord (by omega) (legOnHookFilling ha T) =
      T (rowCell (by omega) ⟨0, by omega⟩) ::
        legMap (T (rowCell (by omega) ⟨0, by omega⟩)) (colTailWord (by omega) T) := by
  rw [legOnHookFilling, colWord_hookFillingOfWords, getElem_rowWord]

/-- For `S ∈ sfLtMu ha`, `legOnHookFilling ha (armOnHookFilling ha hℓ S)` lands in `sfLtRho ha`. -/
theorem legOnHookFilling_armOnHookFilling_mem_sfLtRho {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    {S : HookFilling a (ℓ - 1)} (hS : S ∈ sfLtMu ha) :
    legOnHookFilling ha (armOnHookFilling ha hℓ S) ∈ sfLtRho ha := by
  rw [mem_sfLtRho_iff]
  have hw := isLegWord_colTailWord_armOnHookFilling ha hℓ hS
  have hne := legMap_ne_nil_of_isLegWord hw
  have h0 : legOnHookFilling ha (armOnHookFilling ha hℓ S) (colCell (by omega) 0) =
      armPivotV ha hℓ S := by
    rw [colCell_zero_eq_rowCell_zero, legOnHookFilling, hookFillingOfWords_rowCell,
      getElem_rowWord]; rfl
  have htop : legOnHookFilling ha (armOnHookFilling ha hℓ S)
      (colCell (by omega) ⟨ℓ, Nat.lt_succ_self ℓ⟩) =
      (legMap (armPivotV ha hℓ S)
        (colTailWord (by omega) (armOnHookFilling ha hℓ S))).getLast hne := by
    have hℓ_eq : (⟨ℓ, Nat.lt_succ_self ℓ⟩ : Fin (ℓ + 1)) =
        ⟨(ℓ - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hℓ_eq, legOnHookFilling, hookFillingOfWords_colCell_succ, List.getLast_eq_getElem hne]
    congr 1; simp [armPivotV]
  rw [h0, htop]; exact getLast_legMap_lt hw hne

/-- The Foata-like map $\theta = \mathsf{leg}_v \circ \mathsf{arm}_u \circ \mathsf{bump} :
\mathrm{SF}_<(\mu) \to \mathrm{SF}_<(\rho)$. -/
def thetaMap {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) (S : ↥(sfLtMu (ℓ := ℓ) ha)) :
    ↥(sfLtRho (ℓ := ℓ) ha) :=
  ⟨legOnHookFilling ha (armOnHookFilling ha hℓ S.1),
    legOnHookFilling_armOnHookFilling_mem_sfLtRho ha hℓ S.2⟩

@[simp, grind =] theorem coe_thetaMap {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    (S : ↥(sfLtMu (ℓ := ℓ) ha)) :
    (thetaMap ha hℓ S).1 = legOnHookFilling ha (armOnHookFilling ha hℓ S.1) := by rfl

/-! #### Worked Filling of $(5, 1^4) \to (4, 1^5)$ -/

/-- Concrete standard filling of $\mu = (5, 1^4)$ (0-based shift of row `[5, 6, 3, 2, 8]` and
bottom-to-top column `[5, 4, 7, 1, 9]`, i.e. row `[4, 5, 2, 1, 7]` and column `[4, 3, 6, 0, 8]`). -/
def example43Filling : HookFilling 5 4 :=
  hookFillingOfWords (by decide : 1 ≤ 5) [4, 5, 2, 1, 7] [3, 6, 0, 8]
    (by decide) (by decide) (by decide)

theorem example43Filling_def :
    example43Filling =
      hookFillingOfWords (by decide : 1 ≤ 5) [4, 5, 2, 1, 7] [3, 6, 0, 8]
        (by decide) (by decide) (by decide) := by rfl

/-- `example43Filling` belongs to `sfLtMu` (`4 < 7` at cells `(0, 0)` and `(0, 4)`). -/
theorem example43Filling_mem_sfLtMu :
    example43Filling ∈ sfLtMu (a := 5) (ℓ := 5) (by decide) := by
  rw [mem_sfLtMu_iff, example43Filling_def, hookFillingOfWords_rowCell,
    hookFillingOfWords_rowCell]
  decide

/-- Row word of `(thetaMap _ _ ⟨example43Filling, ...⟩).1` equals `[5, 7, 2, 1]` (0-based shift of
`[6, 8, 3, 2]`). -/
theorem rowWord_thetaMap_example43Filling :
    rowWord (by decide : 1 ≤ 4)
      (thetaMap (a := 5) (ℓ := 5) (by decide) (by decide)
        ⟨example43Filling, example43Filling_mem_sfLtMu⟩).1 = [5, 7, 2, 1] := by
  have hbump : rowWord (by decide : 1 ≤ 4)
      (bumpFilling (a := 5) (ℓ := 5) (by decide) (by decide) example43Filling) = [5, 2, 1, 7] := by
    rw [rowWord_bumpFilling]
    have h := rowWord_eq_cons_rowTailWord (by decide : 1 ≤ 5) example43Filling
    have hrw : rowWord (by decide : 1 ≤ 5) example43Filling = [4, 5, 2, 1, 7] := by
      rw [example43Filling_def, rowWord_hookFillingOfWords]
    rw [hrw] at h
    have htail : rowTailWord (by decide : 1 ≤ 5) example43Filling = [5, 2, 1, 7] :=
      (List.cons.inj h).2.symm
    rw [htail]; rfl
  have hu : bumpPivotU (a := 5) (ℓ := 5) (by decide) (by decide) example43Filling = 4 := by
    rw [bumpPivotU_def, example43Filling_def, hookFillingOfWords_rowCell]; rfl
  rw [coe_thetaMap, rowWord_legOnHookFilling, rowWord_armOnHookFilling, hbump, hu]
  decide

/-- Column word (bottom-to-top) of `(thetaMap _ _ ⟨example43Filling, ...⟩).1` equals
`[5, 4, 6, 3, 8, 0]` (0-based shift of `[6, 5, 7, 4, 9, 1]`). -/
theorem colWord_thetaMap_example43Filling :
    colWord (by decide : 1 ≤ 4)
      (thetaMap (a := 5) (ℓ := 5) (by decide) (by decide)
        ⟨example43Filling, example43Filling_mem_sfLtMu⟩).1 = [5, 4, 6, 3, 8, 0] := by
  have hv : armOnHookFilling (a := 5) (ℓ := 5) (by decide) (by decide) example43Filling
      (rowCell (by decide) ⟨0, by decide⟩) = 5 := by
    have hrw := rowWord_thetaMap_example43Filling
    rw [coe_thetaMap, rowWord_legOnHookFilling] at hrw
    have h0 := congrArg (fun l : List (Fin 9) ↦ l[0]?) hrw
    have hget := getElem_rowWord (by decide : 1 ≤ 4)
      (armOnHookFilling (a := 5) (ℓ := 5) (by decide) (by decide) example43Filling) 0
      (by rw [length_rowWord]; decide)
    have hopt : (rowWord (by decide : 1 ≤ 4)
        (armOnHookFilling (a := 5) (ℓ := 5) (by decide) (by decide) example43Filling))[0]? =
        some ((armOnHookFilling (a := 5) (ℓ := 5) (by decide) (by decide) example43Filling)
          (rowCell (by decide) ⟨0, by decide⟩)) := by
      rw [List.getElem?_eq_getElem (by rw [length_rowWord]; decide), hget]
    rw [h0] at hopt
    exact (Option.some.inj hopt).symm
  have hcol : colTailWord (by decide : 1 ≤ 4)
      (armOnHookFilling (a := 5) (ℓ := 5) (by decide) (by decide) example43Filling) =
      [4, 3, 6, 0, 8] := by
    rw [colTailWord_armOnHookFilling, colTailWord_bumpFilling, example43Filling_def,
      colWord_hookFillingOfWords]; rfl
  rw [coe_thetaMap, colWord_legOnHookFilling, hv, hcol]
  decide

/-! #### Preservation of Row/Column Inversion Multiplicities and Artin Monomials -/

private lemma wordRowInvCount_map_orderIso {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (w : List α) (r : β) :
    wordRowInvCount (w.map e) r = wordRowInvCount w (e.symm r) := by
  rw [wordRowInvCount_def, wordRowInvCount_def]
  refine Finset.card_bij (fun p _ ↦ (e.symm p.1, e.symm p.2)) ?_ ?_ ?_
  · rintro ⟨t', r'⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, rfl⟩
    rcases mem_wordRowInv_iff.mp hmem with ⟨i, j, hij, hlt, hi, hj⟩
    have hi' : i.1 < w.length := by simpa using i.2
    have hj' : j.1 < w.length := by simpa using j.2
    refine Finset.mem_filter.mpr ⟨mem_wordRowInv_iff.mpr ⟨⟨i.1, hi'⟩, ⟨j.1, hj'⟩, hij,
      e.symm.lt_iff_lt.mpr hlt, ?_, ?_⟩, rfl⟩
    · simp only [List.getElem_map] at hi; rw [← hi, e.symm_apply_apply]
    · simp only [List.getElem_map] at hj; rw [← hj, e.symm_apply_apply]
  · rintro ⟨t₁, r₁⟩ _ ⟨t₂, r₂⟩ _ h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h; exact Prod.ext h.1 h.2
  · rintro ⟨t₀, r₀⟩ hq
    rcases Finset.mem_filter.mp hq with ⟨hmem, rfl⟩
    rcases mem_wordRowInv_iff.mp hmem with ⟨i, j, hij, hlt, hi, hj⟩
    refine ⟨(e t₀, e (e.symm r)), Finset.mem_filter.mpr ⟨mem_wordRowInv_iff.mpr
      ⟨⟨i.1, by simp [i.2]⟩, ⟨j.1, by simp [j.2]⟩, hij, e.lt_iff_lt.mpr hlt,
        by simp [hi], by simp [hj]⟩, e.apply_symm_apply r⟩, by simp⟩

private lemma wordColInvCount_map_orderIso {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (w : List α) (d : β) :
    wordColInvCount (w.map e) d = wordColInvCount w (e.symm d) := by
  let eDual : αᵒᵈ ≃o βᵒᵈ := e.dual
  have hmap : (w.map e).map OrderDual.toDual = (w.map OrderDual.toDual).map eDual := by
    rw [List.map_map, List.map_map]; rfl
  rw [wordColInvCount_eq_wordRowInvCount_orderDual, hmap]
  change wordRowInvCount ((w.map OrderDual.toDual).map eDual) (OrderDual.toDual d) = _
  rw [wordRowInvCount_map_orderIso eDual]
  change wordRowInvCount (w.map OrderDual.toDual) (OrderDual.toDual (e.symm d)) = _
  rw [← wordColInvCount_eq_wordRowInvCount_orderDual]

private def finOrderIso {m n : ℕ} (h : m = n) : Fin m ≃o Fin n := Fin.castOrderIso h

/-- Per-label row-inversion multiplicity preservation under `thetaMap`. -/
theorem rowInvCount_thetaMap_eq {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    (S : ↥(sfLtMu (ℓ := ℓ) ha)) (r : Fin ((a - 1) + ℓ)) :
    rowInvCount (by omega) (thetaMap ha hℓ S).1 r =
      rowInvCount (by omega) S.1
        ((finCongr (by omega : a + (ℓ - 1) = (a - 1) + ℓ)).symm r) := by
  have hw := isArmWord_rowWord_bumpFilling ha hℓ S.2
  have hnodup : (bumpPivotU ha hℓ S.1 :: rowWord (by omega) (bumpFilling ha hℓ S.1)).Nodup := by
    rw [← map_rowWord_eq_cons_bumpFilling]
    exact (nodup_rowWord (by omega) S.1).map (finCongr _).injective
  rw [rowInvCount_eq_wordRowInvCount_rowWord, coe_thetaMap, rowWord_legOnHookFilling,
    rowWord_armOnHookFilling, wordRowInvCount_armMap_eq_cons hnodup hw r,
    ← map_rowWord_eq_cons_bumpFilling]
  change wordRowInvCount ((rowWord (by omega) S.1).map (finOrderIso (by omega))) r = _
  rw [wordRowInvCount_map_orderIso, ← rowInvCount_eq_wordRowInvCount_rowWord]; rfl

/-- Per-label column-inversion multiplicity preservation under `thetaMap`. -/
theorem colInvCount_thetaMap_eq {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    (S : ↥(sfLtMu (ℓ := ℓ) ha)) (d : Fin ((a - 1) + ℓ)) :
    colInvCount (by omega) (thetaMap ha hℓ S).1 d =
      colInvCount (by omega) S.1
        ((finCongr (by omega : a + (ℓ - 1) = (a - 1) + ℓ)).symm d) := by
  let A := armOnHookFilling ha hℓ S.1
  have hw := isLegWord_colTailWord_armOnHookFilling ha hℓ S.2
  have hnodup : (armPivotV ha hℓ S.1 :: colTailWord (by omega) A).Nodup := by
    have hc : colWord (by omega) A = armPivotV ha hℓ S.1 :: colTailWord (by omega) A := by
      rw [colWord_eq_cons_colTailWord, colCell_zero_eq_rowCell_zero]; rfl
    exact hc ▸ nodup_colWord (by omega) A
  rw [colInvCount_eq_wordColInvCount_colWord, coe_thetaMap, colWord_legOnHookFilling]
  change wordColInvCount (armPivotV ha hℓ S.1 ::
      legMap (armPivotV ha hℓ S.1) (colTailWord (by omega) A)) d = _
  rw [wordColInvCount_cons_legMap_eq hnodup hw d]
  change wordColInvCount (colTailWord (by omega) (armOnHookFilling ha hℓ S.1)) d = _
  rw [colTailWord_armOnHookFilling, colTailWord_bumpFilling]
  change wordColInvCount ((colWord (by omega) S.1).map (finOrderIso (by omega))) d = _
  rw [wordColInvCount_map_orderIso, ← colInvCount_eq_wordColInvCount_colWord]; rfl

/-- Support-set equality for smaller entries of row inversions under `thetaMap`. -/
theorem rowInv_rightSupport_thetaMap_eq {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    (S : ↥(sfLtMu (ℓ := ℓ) ha)) :
    ((rowInv (by omega) (thetaMap ha hℓ S).1).image Prod.snd).map
        (finCongr (by omega : (a - 1) + ℓ = a + ℓ - 1)).toEmbedding =
      ((rowInv (by omega) S.1).image Prod.snd).map
        (finCongr (by omega : a + (ℓ - 1) = a + ℓ - 1)).toEmbedding := by
  ext r
  have hmem : ∀ {a' ℓ' : ℕ} (ha' : 1 ≤ a') (F : HookFilling a' ℓ') (hn : a' + ℓ' = a + ℓ - 1),
      r ∈ ((rowInv ha' F).image Prod.snd).map (finCongr hn).toEmbedding ↔
        0 < rowInvCount ha' F ((finCongr hn).symm r) := by
    intro a' ℓ' ha' F hn
    rw [Finset.mem_map_equiv, Finset.mem_image, rowInvCount_def, Finset.card_pos, Finset.Nonempty]
    constructor
    · rintro ⟨⟨t, r'⟩, ht, heq⟩
      exact ⟨(t, r'), Finset.mem_filter.mpr ⟨ht, heq⟩⟩
    · rintro ⟨⟨t, r'⟩, ht⟩
      rcases Finset.mem_filter.mp ht with ⟨ht', heq⟩
      exact ⟨(t, r'), ht', heq⟩
  rw [hmem, hmem, rowInvCount_thetaMap_eq]
  exact Eq.to_iff (congrArg (0 < rowInvCount (by omega) S.1 ·) (Fin.ext (by simp)))

/-- Support-set equality for larger entries of column inversions under `thetaMap`. -/
theorem colInv_leftSupport_thetaMap_eq {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    (S : ↥(sfLtMu (ℓ := ℓ) ha)) :
    ((colInv (by omega) (thetaMap ha hℓ S).1).image Prod.fst).map
        (finCongr (by omega : (a - 1) + ℓ = a + ℓ - 1)).toEmbedding =
      ((colInv (by omega) S.1).image Prod.fst).map
        (finCongr (by omega : a + (ℓ - 1) = a + ℓ - 1)).toEmbedding := by
  ext d
  have hmem : ∀ {a' ℓ' : ℕ} (ha' : 1 ≤ a') (F : HookFilling a' ℓ') (hn : a' + ℓ' = a + ℓ - 1),
      d ∈ ((colInv ha' F).image Prod.fst).map (finCongr hn).toEmbedding ↔
        0 < colInvCount ha' F ((finCongr hn).symm d) := by
    intro a' ℓ' ha' F hn
    rw [Finset.mem_map_equiv, Finset.mem_image, colInvCount_def, Finset.card_pos, Finset.Nonempty]
    constructor
    · rintro ⟨⟨d', c⟩, hc, heq⟩
      exact ⟨(d', c), Finset.mem_filter.mpr ⟨hc, heq⟩⟩
    · rintro ⟨⟨d', c⟩, hc⟩
      rcases Finset.mem_filter.mp hc with ⟨hc', heq⟩
      exact ⟨(d', c), hc', heq⟩
  rw [hmem, hmem, colInvCount_thetaMap_eq]
  exact Eq.to_iff (congrArg (0 < colInvCount (by omega) S.1 ·) (Fin.ext (by simp)))

/-- Ambient exponent equality `muPhiExp ha hℓ S.1 = rhoPhiExp ha (thetaMap ha hℓ S).1`. -/
theorem muPhiExp_eq_rhoPhiExp_thetaMap {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    (S : ↥(sfLtMu (ℓ := ℓ) ha)) :
    muPhiExp ha hℓ S.1 = rhoPhiExp ha (thetaMap ha hℓ S).1 := by
  ext (d | r)
  · rw [muPhiExp_def, rhoPhiExp_def, phiExpOfCard_inl, phiExpOfCard_inl, colInvCount_thetaMap_eq]
    exact congrArg (colInvCount (by omega) S.1) (Fin.ext (by simp))
  · rw [muPhiExp_def, rhoPhiExp_def, phiExpOfCard_inr, phiExpOfCard_inr, rowInvCount_thetaMap_eq]
    exact congrArg (rowInvCount (by omega) S.1) (Fin.ext (by simp))

/-- Every standard filling `S : ↥(sfLtMu ha)` has identical Artin monomial before and after
`thetaMap`: $\varphi_S(X, Y) = \varphi_{\theta(S)}(X, Y)$. -/
theorem muPhiPoly_eq_rhoPhiPoly_thetaMap {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    (S : ↥(sfLtMu (ℓ := ℓ) ha)) :
    muPhiPoly ha hℓ S.1 = rhoPhiPoly ha (thetaMap ha hℓ S).1 := by
  rw [muPhiPoly_eq_monomial, rhoPhiPoly_eq_monomial, muPhiExp_eq_rhoPhiExp_thetaMap]

/-- Evaluation of $\varphi_S = x_6^2 x_8^4 y_1^3 y_2^2$ (0-based shift of $x_7^2 x_9^4 y_2^3 y_3^2$)
on `example43Filling`. -/
theorem muPhiPoly_example43Filling :
    muPhiPoly (a := 5) (ℓ := 5) (by decide) (by decide) example43Filling =
      MvPolynomial.X (.inl 6) ^ 2 * MvPolynomial.X (.inl 8) ^ 4 *
        MvPolynomial.X (.inr 1) ^ 3 * MvPolynomial.X (.inr 2) ^ 2 := by
  have hrow : rowInv (by decide : 1 ≤ 5) example43Filling =
      {(4, 2), (4, 1), (5, 2), (5, 1), (2, 1)} := by
    rw [rowInv_eq_wordRowInv_rowWord, example43Filling_def, rowWord_hookFillingOfWords]; decide
  have hcol : colInv (by decide : 1 ≤ 5) example43Filling =
      {(6, 4), (6, 3), (8, 4), (8, 3), (8, 6), (8, 0)} := by
    rw [colInv_eq_wordColInv_colWord, example43Filling_def, colWord_hookFillingOfWords]; decide
  have heq_e : Equiv.sumCongr (finCongr (rfl : 5 + (5 - 1) = 5 + 5 - 1))
      (finCongr (rfl : 5 + (5 - 1) = 5 + 5 - 1)) = Equiv.refl _ := by
    ext (i | j) <;> rfl
  rw [muPhiPoly_def, phiPolyOfCard_def, heq_e, Equiv.coe_refl, MvPolynomial.rename_id_apply,
    phiPoly_def, hcol, hrow]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton, Finset.prod_singleton]
  ring

/-- Verification that `rhoPhiPoly` on `(thetaMap _ _ ⟨example43Filling, ...⟩).1` also equals
$x_6^2 x_8^4 y_1^3 y_2^2$. -/
theorem muPhiPoly_example43Filling_eq_rhoPhiPoly_thetaMap :
    rhoPhiPoly (a := 5) (ℓ := 5) (by decide)
      (thetaMap (a := 5) (ℓ := 5) (by decide) (by decide)
        ⟨example43Filling, example43Filling_mem_sfLtMu⟩).1 =
      MvPolynomial.X (.inl 6) ^ 2 * MvPolynomial.X (.inl 8) ^ 4 *
        MvPolynomial.X (.inr 1) ^ 3 * MvPolynomial.X (.inr 2) ^ 2 := by
  rw [← muPhiPoly_eq_rhoPhiPoly_thetaMap (by decide) (by decide), muPhiPoly_example43Filling]

/-! #### Bijectivity of `thetaMap` and Dimension Lower Bound -/

/-- `thetaMap ha hℓ` is injective on `↥(sfLtMu ha)`. -/
theorem thetaMap_injective {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    Function.Injective (thetaMap ha hℓ) := fun S₁ S₂ h ↦ by
  have hpoly : muPhiPoly ha hℓ S₁.1 = muPhiPoly ha hℓ S₂.1 := by
    rw [muPhiPoly_eq_rhoPhiPoly_thetaMap ha hℓ S₁, muPhiPoly_eq_rhoPhiPoly_thetaMap ha hℓ S₂, h]
  exact Subtype.ext (muPhiPoly_injective ha hℓ hpoly)

/-- `thetaMap ha hℓ` is a bijection from `↥(sfLtMu ha)` onto `↥(sfLtRho ha)`. -/
theorem thetaMap_bijective {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    Function.Bijective (thetaMap ha hℓ) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨thetaMap_injective ha hℓ, ?_⟩
  rw [Fintype.card_coe, Fintype.card_coe, card_sfLtMu ha hℓ, card_sfLtRho ha hℓ]

/-- Bijective equivalence $\theta : \mathrm{SF}_<(\mu) \simeq \mathrm{SF}_<(\rho)$. -/
noncomputable def thetaEquiv {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    ↥(sfLtMu (ℓ := ℓ) ha) ≃ ↥(sfLtRho (ℓ := ℓ) ha) :=
  Equiv.ofBijective (thetaMap ha hℓ) (thetaMap_bijective ha hℓ)

@[simp, grind =] theorem thetaEquiv_apply {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    (S : ↥(sfLtMu (ℓ := ℓ) ha)) :
    thetaEquiv ha hℓ S = thetaMap ha hℓ S := by rfl

/-- Equality of Artin monomial sets $\{\varphi_S : S \in \mathrm{SF}_<(\mu)\} =
\{\varphi_T : T \in \mathrm{SF}_<(\rho)\}$. -/
theorem image_muPhiPoly_sfLtMu_eq {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    (sfLtMu (ℓ := ℓ) ha).image (muPhiPoly ha hℓ) =
      (sfLtRho (ℓ := ℓ) ha).image (rhoPhiPoly ha) := by
  classical
  ext p; simp only [Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨(thetaMap ha hℓ ⟨S, hS⟩).1, (thetaMap ha hℓ ⟨S, hS⟩).2,
      (muPhiPoly_eq_rhoPhiPoly_thetaMap ha hℓ ⟨S, hS⟩).symm⟩
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨S, hST⟩ := (thetaMap_bijective ha hℓ).2 ⟨T, hT⟩
    exact ⟨S.1, S.2, (muPhiPoly_eq_rhoPhiPoly_thetaMap ha hℓ S).trans
      (congrArg Subtype.val hST ▸ rfl)⟩

/-- Every Artin monomial on `sfLtMu ha` belongs to `muArtinSubspace ⊓ rhoArtinSubspace`. -/
theorem muPhiPoly_mem_artinSubspace_inf {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ)
    {S : HookFilling a (ℓ - 1)} (hS : S ∈ sfLtMu ha) :
    muPhiPoly ha hℓ S ∈ muArtinSubspace a ℓ ha hℓ ⊓ rhoArtinSubspace a ℓ ha := by
  refine ⟨?_, ?_⟩
  · rw [muArtinSubspace_eq_span]; exact Submodule.subset_span ⟨S, rfl⟩
  · rw [rhoArtinSubspace_eq_span, muPhiPoly_eq_rhoPhiPoly_thetaMap ha hℓ ⟨S, hS⟩]
    exact Submodule.subset_span ⟨(thetaMap ha hℓ ⟨S, hS⟩).1, rfl⟩

/-- Span inclusion `span(φ(SF_<(μ))) ≤ muArtinSubspace ⊓ rhoArtinSubspace`. -/
theorem span_sfLtMu_le_artinSubspace_inf {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    Submodule.span ℚ (((sfLtMu (ℓ := ℓ) ha).image (muPhiPoly ha hℓ) : Set _)) ≤
      muArtinSubspace a ℓ ha hℓ ⊓ rhoArtinSubspace a ℓ ha := by
  classical
  rw [Submodule.span_le]
  intro p hp
  have hp' : p ∈ Finset.image (muPhiPoly ha hℓ) (sfLtMu ha) := hp
  rcases Finset.mem_image.mp hp' with ⟨S, hS, rfl⟩
  exact muPhiPoly_mem_artinSubspace_inf ha hℓ hS

/-- Lower bound $\frac{(a + \ell - 1)!}{2} \le \dim_{\mathbb{Q}}(\mathcal{H}_\mu \cap
\mathcal{H}_\rho)$ on the intersection of the two hook Artin subspaces. -/
theorem half_factorial_le_finrank_artinSubspace_inf {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    (a + ℓ - 1).factorial / 2 ≤
      Module.finrank ℚ ↥(muArtinSubspace a ℓ ha hℓ ⊓ rhoArtinSubspace a ℓ ha) := by
  have : FiniteDimensional ℚ ↥(muArtinSubspace a ℓ ha hℓ ⊓ rhoArtinSubspace a ℓ ha) :=
    Submodule.finiteDimensional_inf_left _ _
  let W := muArtinSubspace a ℓ ha hℓ ⊓ rhoArtinSubspace a ℓ ha
  let v : ↥(sfLtMu (ℓ := ℓ) ha) → ↥W :=
    fun S ↦ ⟨muPhiPoly ha hℓ S.1, muPhiPoly_mem_artinSubspace_inf ha hℓ S.2⟩
  have hcomp : W.subtype ∘ v = fun S : ↥(sfLtMu (ℓ := ℓ) ha) ↦
      phiPolyOfCard (by omega : 1 ≤ a) (by omega : a + (ℓ - 1) = a + ℓ - 1) S.1 :=
    funext fun S ↦ muPhiPoly_def ha hℓ S.1
  have hli_base : LinearIndependent ℚ
      (fun S : ↥(sfLtMu (ℓ := ℓ) ha) ↦
        phiPolyOfCard (by omega : 1 ≤ a) (by omega : a + (ℓ - 1) = a + ℓ - 1) S.1) :=
    (linearIndependent_phiPolyOfCard (by omega : 1 ≤ a)
      (by omega : a + (ℓ - 1) = a + ℓ - 1)).comp Subtype.val Subtype.val_injective
  have hli : LinearIndependent ℚ v := LinearIndependent.of_comp W.subtype (hcomp ▸ hli_base)
  calc (a + ℓ - 1).factorial / 2
      = Fintype.card ↥(sfLtMu (ℓ := ℓ) ha) := by rw [Fintype.card_coe, card_sfLtMu ha hℓ]
    _ ≤ Module.finrank ℚ ↥W := hli.fintype_card_le_finrank

end ThetaBijection

end Papers.arxiv_2203_15146
