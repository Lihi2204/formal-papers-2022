module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.VisibilitySweep

/-!
# Linear-Time Horizontal-vs-Horizontal Visibility Sweep

This module proves the superlevel-component uniqueness lemmas for horizontal cell sides and
implements and verifies `horizHorizVisOrderedStmt`, a pure Real-RAM (`Stmt false`) `O(m)` two-pass
sweep emitting all mutually visible pairs of maximal terrain intervals between two horizontal cell
sides at heights `0 ≤ y₁ ≤ y₂`, for the pairwise finer-cell visibility lemma (`main.tex:544-546`)
of Vahideh Keikha, *"Large $k$-gons in a 1.5D Terrain"* (`arXiv:2206.02396`).

## Main definitions

* `Papers.arxiv_2206_02396.Terrain.globalHorizSide`: horizontal side `[T.leftX, T.rightX]`.
* `Papers.arxiv_2206_02396.horizHorizVisOrderedStmt`: `O(m)` two-pass sweep emitting all
  mutually visible pairs `(i, j)` between horizontal interval lists at heights `0 ≤ y₁ ≤ y₂`.

## Main results

* `Papers.arxiv_2206_02396.mem_superlevel_of_horiz_interval`,
  `Papers.arxiv_2206_02396.unique_horiz_in_superlevel`,
  `Papers.arxiv_2206_02396.same_superlevel_of_horiz_horiz_visible`: every horizontal interval lies
  in a unique `y₁`-superlevel component `C[t]`, each `C[t]` contains at most one `L₁` interval, and
  every mutually visible `L₁`–`L₂` pair shares a component.
* `Papers.arxiv_2206_02396.exec_hhOverlapLoop`, `Papers.arxiv_2206_02396.exec_hhRightScanLoop`,
  `Papers.arxiv_2206_02396.exec_hhLeftScanLoop`: exact Hoare rules for the inner sweep loops.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Superlevel Component Uniqueness Lemmas -/

/-- Global horizontal `CellSide` spanning the entire base `[T.leftX, T.rightX]` at height `y`. -/
@[expose] def Terrain.globalHorizSide (T : Terrain) (y : ℝ) : CellSide :=
  ⟨true, y, T.leftX, T.rightX, T.leftX_lt_rightX.le⟩

/-- Every horizontal terrain interval `[c, d]` at height `y₂ ≥ y₁ ≥ 0` lies inside a unique maximal
`y₁`-superlevel component `C[t]` of `horizMaxIntervals T y₁ T.leftX T.rightX`. -/
theorem mem_superlevel_of_horiz_interval (T : Terrain) {y₁ y₂ c d : ℝ} (hy0 : 0 ≤ y₁)
    (hy : y₁ ≤ y₂) (hcd : c ≤ d) (hreg : ∀ x ∈ Set.Icc c d, mkPt x y₂ ∈ T.region) :
    let C := horizMaxIntervals T y₁ T.leftX T.rightX
    ∃! t : Fin C.length, (C[t.val]'t.isLt).1 ≤ c ∧ d ≤ (C[t.val]'t.isLt).2 := by
  intro C
  have hspec := horizMaxIntervals_spec T (T.globalHorizSide y₁) rfl
  obtain ⟨_, hbnd, hsep, hiff⟩ := hspec
  dsimp only [Terrain.globalHorizSide] at hbnd hsep
  have hnot_emp : ¬ (y₁ < 0 ∨ T.rightX < T.leftX ∨ T.rightX < T.leftX) := by
    push Not; exact ⟨hy0, T.leftX_lt_rightX.le, T.leftX_lt_rightX.le⟩
  have hC_eq : C = accToList (horizSweepLoop T y₁ T.leftX T.rightX T.m (le_refl _)) := by
    simp only [C, horizMaxIntervals_of_in T hnot_emp, max_self, min_self]
  obtain ⟨_, _, _, hcov, _, _⟩ :=
    horizSweepLoop_invariant T y₁ T.leftX T.rightX (le_refl _) (le_refl _) T.m (le_refl _)
  have hreg1 : ∀ x ∈ Set.Icc c d, mkPt x y₁ ∈ T.region := fun x hx ↦
    let h := hreg x hx
    ⟨h.1, h.2.1, hy0, hy.trans h.2.2.2⟩
  have hc1 := hreg1 c ⟨le_refl c, hcd⟩
  obtain ⟨jc, hjc1, hjc2⟩ := T.exists_edge_containing hc1.1 hc1.2.1
  have hc_cov : ∃ p ∈ C, p.1 ≤ c ∧ c ≤ p.2 := by
    rw [hC_eq]
    exact (hcov c ⟨jc, jc.isLt, max_le hc1.1 hjc1, le_min hc1.2.1 hjc2⟩).mp hc1.2.2.2
  obtain ⟨p, hpC, hp1, hp2⟩ := hc_cov
  obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hpC
  have hmax := (hiff p.1 p.2).mp hpC
  have hd_le : d ≤ p.2 := by
    have hd1 := hreg1 d ⟨hcd, le_refl d⟩
    have hall : ∀ x ∈ Set.Icc p.1 (max p.2 d), (T.globalHorizSide y₁).point x ∈ T.region := by
      intro x hx
      simp only [Terrain.globalHorizSide, CellSide.point_eq_ite, ↓reduceIte]
      by_cases hxp : x ≤ p.2
      · simpa [Terrain.globalHorizSide] using hmax.2.2.2.1 x ⟨hx.1, hxp⟩
      · exact hreg1 x ⟨hp2.trans (not_le.mp hxp).le, by
          rcases le_total p.2 d with hle | hle
          · rw [max_eq_right hle] at hx; exact hx.2
          · rw [max_eq_left hle] at hx; exact (hxp hx.2).elim⟩
    have hEq := (hmax.2.2.2.2 p.1 (max p.2 d) hmax.1 (le_refl _) (le_max_left _ _)
      (max_le hmax.2.2.1 hd1.2.1) hall).2
    exact (le_max_right p.2 d).trans hEq.le
  have hmono_sep : ∀ u v : Fin C.length, u < v → (C[u.val]'u.isLt).2 < (C[v.val]'v.isLt).1 := by
    intro u v huv
    rcases v with ⟨v, hv⟩; rcases u with ⟨u, hu⟩
    change u < v at huv
    induction v with
    | zero => omega
    | succ v ih =>
      by_cases heq : u = v
      · subst heq; exact hsep u hv
      · exact (ih (by omega) (by omega)).trans
          ((hbnd v (by dsimp only [C] at hv; omega)).2.1.trans_lt (hsep v hv))
  refine ⟨⟨t, ht⟩, by dsimp only; rw [hget]; exact ⟨hp1, hd_le⟩, fun t' ⟨ht'1, ht'2⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono_sep t' ⟨t, ht⟩ hlt; rw [hget] at this; linarith
  · have := hmono_sep ⟨t, ht⟩ t' hgt; rw [hget] at this; linarith

/-- Any two distinct maximal terrain intervals on a horizontal side `s` lie in strictly distinct
global `s.coord`-superlevel components (`t₁ < t₂` for `i₁ < i₂`). -/
theorem unique_horiz_in_superlevel (T : Terrain) (s : CellSide) (hs : s.isHoriz = true) :
    let L := horizMaxIntervals T s.coord s.lo s.hi
    let C := horizMaxIntervals T s.coord T.leftX T.rightX
    ∀ (i₁ i₂ : Fin L.length) (t : Fin C.length),
      (C[t.val]'t.isLt).1 ≤ (L[i₁.val]'i₁.isLt).1 → (L[i₁.val]'i₁.isLt).2 ≤ (C[t.val]'t.isLt).2 →
      (C[t.val]'t.isLt).1 ≤ (L[i₂.val]'i₂.isLt).1 → (L[i₂.val]'i₂.isLt).2 ≤ (C[t.val]'t.isLt).2 →
      i₁ = i₂ := by
  intro L C i₁ i₂ t h1L h1R h2L h2R
  have hspecL := horizMaxIntervals_spec T s hs
  have hspecC := horizMaxIntervals_spec T (T.globalHorizSide s.coord) rfl
  have hCt := (hspecC.2.2.2 (C[t.val]'t.isLt).1 (C[t.val]'t.isLt).2).mp (List.getElem_mem t.isLt)
  have hmono_sep : ∀ u v : Fin L.length, u < v → (L[u.val]'u.isLt).2 < (L[v.val]'v.isLt).1 := by
    intro u v huv
    rcases v with ⟨v, hv⟩; rcases u with ⟨u, hu⟩
    change u < v at huv
    induction v with
    | zero => omega
    | succ v ih =>
      by_cases heq : u = v
      · subst heq; exact hspecL.2.2.1 u hv
      · exact (ih (by omega) (by omega)).trans
          ((hspecL.2.1 v (by dsimp only [L] at hv; omega)).2.1.trans_lt (hspecL.2.2.1 v hv))
  have hcontra : ∀ u v : Fin L.length, u < v →
      (C[t.val]'t.isLt).1 ≤ (L[u.val]'u.isLt).1 → (L[u.val]'u.isLt).2 ≤ (C[t.val]'t.isLt).2 →
      (C[t.val]'t.isLt).1 ≤ (L[v.val]'v.isLt).1 → (L[v.val]'v.isLt).2 ≤ (C[t.val]'t.isLt).2 →
      False := by
    intro u v huv huL huR hvL hvR
    have hlt := hmono_sep u v huv
    have hMu := (hspecL.2.2.2 (L[u.val]'u.isLt).1 (L[u.val]'u.isLt).2).mp (List.getElem_mem u.isLt)
    have hMv := (hspecL.2.2.2 (L[v.val]'v.isLt).1 (L[v.val]'v.isLt).2).mp (List.getElem_mem v.isLt)
    have hall : ∀ x ∈ Set.Icc (L[u.val]'u.isLt).1 (L[v.val]'v.isLt).2, s.point x ∈ T.region := by
      intro x hx
      have hxC := hCt.2.2.2.1 x ⟨huL.trans hx.1, hx.2.trans hvR⟩
      simpa [hs, Terrain.globalHorizSide] using hxC
    have hEq := (hMu.2.2.2.2 (L[u.val]'u.isLt).1 (L[v.val]'v.isLt).2 hMu.1 (le_refl _)
      (hlt.le.trans hMv.2.1) hMv.2.2.1 hall).2
    linarith [hMv.2.1]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hcontra i₁ i₂ hlt h1L h1R h2L h2R
  · exact hcontra i₂ i₁ hgt h2L h2R h1L h1R

/-- If two horizontal terrain intervals `[a, b]` (at height `y₁ ≥ 0`) and `[c, d]` (at height
`y₂ ≥ y₁`) are mutually visible, they belong to the exact same `y₁`-superlevel component `C[t]`. -/
theorem same_superlevel_of_horiz_horiz_visible (T : Terrain) {y₁ a b y₂ c d : ℝ}
    (hy0 : 0 ≤ y₁) (hy : y₁ ≤ y₂) (hab : a ≤ b)
    (h1 : ∀ x ∈ Set.Icc a b, mkPt x y₁ ∈ T.region)
    (h2 : ∀ x ∈ Set.Icc c d, mkPt x y₂ ∈ T.region)
    (hvis : ∃ t₁ ∈ Set.Icc a b, ∃ t₂ ∈ Set.Icc c d, T.Visible (mkPt t₁ y₁) (mkPt t₂ y₂)) :
    let C := horizMaxIntervals T y₁ T.leftX T.rightX
    ∃ t : Fin C.length,
      (C[t.val]'t.isLt).1 ≤ a ∧ b ≤ (C[t.val]'t.isLt).2 ∧
      (C[t.val]'t.isLt).1 ≤ c ∧ d ≤ (C[t.val]'t.isLt).2 := by
  intro C
  have hsup := horiz_horiz_visible_same_superlevel hy h1 h2 hvis
  have hle : min a c ≤ max b d := (min_le_left a c).trans (hab.trans (le_max_left b d))
  obtain ⟨t, ⟨ht1, ht2⟩, _⟩ := mem_superlevel_of_horiz_interval T hy0 (le_refl y₁) hle hsup
  exact ⟨t, ht1.trans (min_le_left _ _), (le_max_left _ _).trans ht2,
    ht1.trans (min_le_right _ _), (le_max_right _ _).trans ht2⟩

/-! ## Monotone Array-Pointer Subroutines -/

/-- Advance `idxReg` while `idxReg < limReg ∧ arrR arrId[idxReg] < regR valReg`. -/
@[expose] def advanceArrRLtStmt (idxReg limReg : Fin 32) (arrId : Fin 16)
    (valReg : Fin 32) : Stmt false :=
  .whileLoop (.band (.nlt (.reg idxReg) (.reg limReg))
                    (.rlt (.load arrId (.reg idxReg)) (.reg valReg)))
    (.setN idxReg (.add (.reg idxReg) (.const 1)))

/-- Retreat `idx1Reg` while `0 < idx1Reg ∧ regR valReg < arrR arrId[idx1Reg - 1]`. -/
@[expose] def retreatArrRLtStmt (idx1Reg : Fin 32) (arrId : Fin 16)
    (valReg : Fin 32) : Stmt false :=
  .whileLoop (.band (.nlt (.const 0) (.reg idx1Reg))
                    (.rlt (.reg valReg) (.load arrId (.sub (.reg idx1Reg) (.const 1)))))
    (.setN idx1Reg (.sub (.reg idx1Reg) (.const 1)))

/-- Retreat `idx1Reg` while `0 < idx1Reg ∧ regR valReg ≤ arrR arrId[idx1Reg - 1]`. -/
@[expose] def retreatArrRLeStmt (idx1Reg : Fin 32) (arrId : Fin 16)
    (valReg : Fin 32) : Stmt false :=
  .whileLoop (.band (.nlt (.const 0) (.reg idx1Reg))
                    (.rle (.reg valReg) (.load arrId (.sub (.reg idx1Reg) (.const 1)))))
    (.setN idx1Reg (.sub (.reg idx1Reg) (.const 1)))

/-- Exact Hoare rule for `advanceArrRLtStmt`. -/
theorem exec_advanceArrRLtStmt (idxReg limReg : Fin 32) (arrId : Fin 16) (valReg : Fin 32)
    (hne : idxReg ≠ limReg) (σ₀ : RealRAMState) (hle0 : σ₀.regN idxReg ≤ σ₀.regN limReg) :
    let lim := σ₀.regN limReg
    let val := σ₀.regR valReg
    ∃ σ' t, Exec (advanceArrRLtStmt idxReg limReg arrId valReg) σ₀ σ' t ∧
      σ₀.regN idxReg ≤ σ'.regN idxReg ∧ σ'.regN idxReg ≤ lim ∧
      (∀ r, σ₀.regN idxReg ≤ r → r < σ'.regN idxReg → σ₀.arrR arrId r < val) ∧
      (σ'.regN idxReg < lim → val ≤ σ₀.arrR arrId (σ'.regN idxReg)) ∧
      (∀ r : Fin 32, r ≠ idxReg → σ'.regN r = σ₀.regN r) ∧
      σ'.regR = σ₀.regR ∧ σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧
      σ'.arrN = σ₀.arrN ∧ σ'.highN = σ₀.highN ∧
      t + 15 * (lim - σ'.regN idxReg) ≤ 15 * (lim - σ₀.regN idxReg) + 9 := by
  intro lim val
  let Inv : RealRAMState → Prop := fun σ ↦
    σ₀.regN idxReg ≤ σ.regN idxReg ∧ σ.regN idxReg ≤ lim ∧
    (∀ r, σ₀.regN idxReg ≤ r → r < σ.regN idxReg → σ₀.arrR arrId r < val) ∧
    (∀ r : Fin 32, r ≠ idxReg → σ.regN r = σ₀.regN r) ∧
    σ.regR = σ₀.regR ∧ σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧
    σ.arrN = σ₀.arrN ∧ σ.highN = σ₀.highN
  obtain ⟨σ', t, he, hI, hcf, ht⟩ :=
    exec_while_potential (b := false)
      (c := .band (.nlt (.reg idxReg) (.reg limReg))
                  (.rlt (.load arrId (.reg idxReg)) (.reg valReg)))
      (body := .setN idxReg (.add (.reg idxReg) (.const 1)))
      Inv (fun σ ↦ lim - σ.regN idxReg) (fun σ ↦ 15 * (lim - σ.regN idxReg))
      (fun σ hI hct ↦ by
        obtain ⟨hlo, hhi, hall, hN, hR, hAR, hHR, hAN, hHN⟩ := hI
        have hlim : σ.regN limReg = lim := hN limReg hne.symm
        have hcond : σ.regN idxReg < lim ∧ σ₀.arrR arrId (σ.regN idxReg) < val := by
          simp only [evalB_band, evalB_nlt, evalB_rlt, evalN, evalR, hlim, hR, hAR,
            Bool.and_eq_true] at hct
          exact ⟨of_decide_eq_true hct.1, of_decide_eq_true hct.2⟩
        let σ₁ := σ.writeRegN idxReg (σ.regN idxReg + 1)
        refine ⟨σ₁, 4, by dsimp only [σ₁]; exact .setN _ _ _,
          ⟨by simp [σ₁]; omega, by simp [σ₁]; omega, fun r hr1 hr2 ↦ by
            simp only [σ₁, RealRAMState.writeRegN_regN_self] at hr2
            rcases Nat.lt_succ_iff_lt_or_eq.mp hr2 with hlt | rfl
            · exact hall r hr1 hlt
            · exact hcond.2,
            fun r hr ↦ by simp [σ₁, hr, hN r hr], hR, hAR, hHR, hAN, hHN⟩,
          by simp [σ₁]; omega, ?_⟩
        simp only [costB_band, costB_nlt, costB_rlt, costN, costR, σ₁,
          RealRAMState.writeRegN_regN_self]; omega)
      σ₀ ⟨le_refl _, hle0, fun _ h1 h2 ↦ by omega, fun _ _ ↦ rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hlo, hhi, hall, hN, hR, hAR, hHR, hAN, hHN⟩ := hI
  have hge : σ'.regN idxReg < lim → val ≤ σ₀.arrR arrId (σ'.regN idxReg) := fun hlt ↦ by
    by_contra hltv; push Not at hltv
    have hlim : σ'.regN limReg = lim := hN limReg hne.symm
    simp [evalN, evalR, hlim, hR, hAR, hlt, hltv, val] at hcf
  simp only [costB_band, costB_nlt, costB_rlt, costN, costR] at ht
  exact ⟨σ', t, he, hlo, hhi, hall, hge, hN, hR, hAR, hHR, hAN, hHN, by omega⟩

/-- Exact Hoare rule for `retreatArrRLtStmt`. -/
theorem exec_retreatArrRLtStmt (idx1Reg : Fin 32) (arrId : Fin 16) (valReg : Fin 32)
    (σ₀ : RealRAMState) :
    let val := σ₀.regR valReg
    ∃ σ' t, Exec (retreatArrRLtStmt idx1Reg arrId valReg) σ₀ σ' t ∧
      σ'.regN idx1Reg ≤ σ₀.regN idx1Reg ∧
      (∀ r, σ'.regN idx1Reg ≤ r → r < σ₀.regN idx1Reg → val < σ₀.arrR arrId r) ∧
      (0 < σ'.regN idx1Reg → σ₀.arrR arrId (σ'.regN idx1Reg - 1) ≤ val) ∧
      (∀ r : Fin 32, r ≠ idx1Reg → σ'.regN r = σ₀.regN r) ∧
      σ'.regR = σ₀.regR ∧ σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧
      σ'.arrN = σ₀.arrN ∧ σ'.highN = σ₀.highN ∧
      t + 16 * σ'.regN idx1Reg ≤ 16 * σ₀.regN idx1Reg + 11 := by
  intro val
  let Inv : RealRAMState → Prop := fun σ ↦
    σ.regN idx1Reg ≤ σ₀.regN idx1Reg ∧
    (∀ r, σ.regN idx1Reg ≤ r → r < σ₀.regN idx1Reg → val < σ₀.arrR arrId r) ∧
    (∀ r : Fin 32, r ≠ idx1Reg → σ.regN r = σ₀.regN r) ∧
    σ.regR = σ₀.regR ∧ σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧
    σ.arrN = σ₀.arrN ∧ σ.highN = σ₀.highN
  obtain ⟨σ', t, he, hI, hcf, ht⟩ :=
    exec_while_potential (b := false)
      (c := .band (.nlt (.const 0) (.reg idx1Reg))
                  (.rlt (.reg valReg) (.load arrId (.sub (.reg idx1Reg) (.const 1)))))
      (body := .setN idx1Reg (.sub (.reg idx1Reg) (.const 1)))
      Inv (fun σ ↦ σ.regN idx1Reg) (fun σ ↦ 16 * σ.regN idx1Reg)
      (fun σ hI hct ↦ by
        obtain ⟨hle, hall, hN, hR, hAR, hHR, hAN, hHN⟩ := hI
        have hcond : 0 < σ.regN idx1Reg ∧ val < σ₀.arrR arrId (σ.regN idx1Reg - 1) := by
          simp only [evalB_band, evalB_nlt, evalB_rlt, evalN, evalR, hR, hAR,
            Bool.and_eq_true] at hct
          exact ⟨of_decide_eq_true hct.1, of_decide_eq_true hct.2⟩
        let σ₁ := σ.writeRegN idx1Reg (σ.regN idx1Reg - 1)
        refine ⟨σ₁, 4, by dsimp only [σ₁]; exact .setN _ _ _,
          ⟨by simp [σ₁]; omega, fun r hr1 hr2 ↦ by
            simp only [σ₁, RealRAMState.writeRegN_regN_self] at hr1
            by_cases heq : r = σ.regN idx1Reg - 1
            · subst heq; exact hcond.2
            · exact hall r (by omega) hr2,
            fun r hr ↦ by simp [σ₁, hr, hN r hr], hR, hAR, hHR, hAN, hHN⟩,
          by simp [σ₁]; omega, ?_⟩
        simp only [costB_band, costB_nlt, costB_rlt, costN, costR, σ₁,
          RealRAMState.writeRegN_regN_self]; omega)
      σ₀ ⟨le_refl _, fun _ h1 h2 ↦ by omega, fun _ _ ↦ rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hle, hall, hN, hR, hAR, hHR, hAN, hHN⟩ := hI
  have hle_end : 0 < σ'.regN idx1Reg → σ₀.arrR arrId (σ'.regN idx1Reg - 1) ≤ val := fun hpos ↦ by
    by_contra hltv; push Not at hltv
    simp [evalN, evalR, hR, hAR, hpos, hltv, val] at hcf
  simp only [costB_band, costB_nlt, costB_rlt, costN, costR] at ht
  exact ⟨σ', t, he, hle, hall, hle_end, hN, hR, hAR, hHR, hAN, hHN, by omega⟩

/-- Exact Hoare rule for `retreatArrRLeStmt`. -/
theorem exec_retreatArrRLeStmt (idx1Reg : Fin 32) (arrId : Fin 16) (valReg : Fin 32)
    (σ₀ : RealRAMState) :
    let val := σ₀.regR valReg
    ∃ σ' t, Exec (retreatArrRLeStmt idx1Reg arrId valReg) σ₀ σ' t ∧
      σ'.regN idx1Reg ≤ σ₀.regN idx1Reg ∧
      (∀ r, σ'.regN idx1Reg ≤ r → r < σ₀.regN idx1Reg → val ≤ σ₀.arrR arrId r) ∧
      (0 < σ'.regN idx1Reg → σ₀.arrR arrId (σ'.regN idx1Reg - 1) < val) ∧
      (∀ r : Fin 32, r ≠ idx1Reg → σ'.regN r = σ₀.regN r) ∧
      σ'.regR = σ₀.regR ∧ σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧
      σ'.arrN = σ₀.arrN ∧ σ'.highN = σ₀.highN ∧
      t + 16 * σ'.regN idx1Reg ≤ 16 * σ₀.regN idx1Reg + 11 := by
  intro val
  let Inv : RealRAMState → Prop := fun σ ↦
    σ.regN idx1Reg ≤ σ₀.regN idx1Reg ∧
    (∀ r, σ.regN idx1Reg ≤ r → r < σ₀.regN idx1Reg → val ≤ σ₀.arrR arrId r) ∧
    (∀ r : Fin 32, r ≠ idx1Reg → σ.regN r = σ₀.regN r) ∧
    σ.regR = σ₀.regR ∧ σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧
    σ.arrN = σ₀.arrN ∧ σ.highN = σ₀.highN
  obtain ⟨σ', t, he, hI, hcf, ht⟩ :=
    exec_while_potential (b := false)
      (c := .band (.nlt (.const 0) (.reg idx1Reg))
                  (.rle (.reg valReg) (.load arrId (.sub (.reg idx1Reg) (.const 1)))))
      (body := .setN idx1Reg (.sub (.reg idx1Reg) (.const 1)))
      Inv (fun σ ↦ σ.regN idx1Reg) (fun σ ↦ 16 * σ.regN idx1Reg)
      (fun σ hI hct ↦ by
        obtain ⟨hle, hall, hN, hR, hAR, hHR, hAN, hHN⟩ := hI
        have hcond : 0 < σ.regN idx1Reg ∧ val ≤ σ₀.arrR arrId (σ.regN idx1Reg - 1) := by
          simp only [evalB_band, evalB_nlt, evalB_rle, evalN, evalR, hR, hAR,
            Bool.and_eq_true] at hct
          exact ⟨of_decide_eq_true hct.1, of_decide_eq_true hct.2⟩
        let σ₁ := σ.writeRegN idx1Reg (σ.regN idx1Reg - 1)
        refine ⟨σ₁, 4, by dsimp only [σ₁]; exact .setN _ _ _,
          ⟨by simp [σ₁]; omega, fun r hr1 hr2 ↦ by
            simp only [σ₁, RealRAMState.writeRegN_regN_self] at hr1
            by_cases heq : r = σ.regN idx1Reg - 1
            · subst heq; exact hcond.2
            · exact hall r (by omega) hr2,
            fun r hr ↦ by simp [σ₁, hr, hN r hr], hR, hAR, hHR, hAN, hHN⟩,
          by simp [σ₁]; omega, ?_⟩
        simp only [costB_band, costB_nlt, costB_rle, costN, costR, σ₁,
          RealRAMState.writeRegN_regN_self]; omega)
      σ₀ ⟨le_refl _, fun _ h1 h2 ↦ by omega, fun _ _ ↦ rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hle, hall, hN, hR, hAR, hHR, hAN, hHN⟩ := hI
  have hlt_end : 0 < σ'.regN idx1Reg → σ₀.arrR arrId (σ'.regN idx1Reg - 1) < val := fun hpos ↦ by
    by_contra hgev; push Not at hgev
    simp [evalN, evalR, hR, hAR, hpos, hgev, val] at hcf
  simp only [costB_band, costB_nlt, costB_rle, costN, costR] at ht
  exact ⟨σ', t, he, hle, hall, hlt_end, hN, hR, hAR, hHR, hAN, hHN, by omega⟩

/-! ## Inner Loops and Two-Pass Horizontal–Horizontal Sweep (`horizHorizVisOrderedStmt`) -/

/-- Pass A overlap loop: emits `(i, j)` while `j < cnt2 ∧ c2[j] ≤ bi` (`regN 18 = i`,
`regN 19 = j`, `regR 19 = bi`). -/
@[expose] def hhOverlapLoop (in2L : Fin 16) (cnt2Reg base1Reg base2Reg : Fin 32)
    (swapEmit : Bool) (out1 out2 : Fin 16) (outCntReg : Fin 32) : Stmt false :=
  .whileLoop (.band (.nlt (.reg 19) (.reg cnt2Reg)) (.rle (.load in2L (.reg 19)) (.reg 19)))
    (seqList [
      emitPairStmt 18 (some 19) base1Reg base2Reg swapEmit out1 out2 outCntReg,
      .setN 19 (.add (.reg 19) (.const 1))
    ])

/-- Pass A right-visible loop: tests and emits `(i, j)` while `j < cnt2 ∧ d2[j] ≤ sr`
(`regN 16 = kR`, `regN 17 = hasMin`, `regN 18 = i`, `regN 19 = j`, `regR 16 = minSlope`,
`regR 17 = tgt`, `regR 18 = tmp`, `regR 19 = bi`, `regR 21 = sr`). -/
@[expose] def hhRightScanLoop (y1Reg y2Reg : Fin 32) (in2R : Fin 16)
    (cnt2Reg base1Reg base2Reg : Fin 32) (swapEmit : Bool)
    (out1 out2 : Fin 16) (outCntReg : Fin 32) : Stmt false :=
  .whileLoop (.band (.nlt (.reg 19) (.reg cnt2Reg)) (.rle (.load in2R (.reg 19)) (.reg 21)))
    (seqList [
      .setR 17 (.load in2R (.reg 19)),
      slopeScanRightLoop 16 17 19 y1Reg 17 16 18,
      Stmt.ifThen (.bor (.neq (.reg 17) (.const 0))
                        (.rle (.div (.sub (.reg y2Reg) (.reg y1Reg))
                                    (.sub (.reg 17) (.reg 19)))
                              (.reg 16)))
        (emitPairStmt 18 (some 19) base1Reg base2Reg swapEmit out1 out2 outCntReg),
      .setN 19 (.add (.reg 19) (.const 1))
    ])

/-- Pass B left-visible loop: tests and emits `(i, j)` while `0 < j1 ∧ sl ≤ c2[j1 - 1]`
(`regN 16 = kL`, `regN 17 = hasMin`, `regN 18 = i`, `regN 19 = j`, `regN 22 = j1`,
`regR 16 = minSlope`, `regR 17 = tgt`, `regR 18 = tmp`, `regR 19 = ai`, `regR 20 = sl`). -/
@[expose] def hhLeftScanLoop (y1Reg y2Reg : Fin 32) (in2L : Fin 16)
    (base1Reg base2Reg : Fin 32) (swapEmit : Bool)
    (out1 out2 : Fin 16) (outCntReg : Fin 32) : Stmt false :=
  .whileLoop (.band (.nlt (.const 0) (.reg 22))
                    (.rle (.reg 20) (.load in2L (.sub (.reg 22) (.const 1)))))
    (seqList [
      .setN 19 (.sub (.reg 22) (.const 1)),
      .setR 17 (.load in2L (.reg 19)),
      slopeScanLeftLoop 16 17 19 y1Reg 17 16 18,
      Stmt.ifThen (.bor (.neq (.reg 17) (.const 0))
                        (.rle (.div (.sub (.reg y2Reg) (.reg y1Reg))
                                    (.sub (.reg 19) (.reg 17)))
                              (.reg 16)))
        (emitPairStmt 18 (some 19) base1Reg base2Reg swapEmit out1 out2 outCntReg),
      .setN 22 (.sub (.reg 22) (.const 1))
    ])

/-- Pass A (left-to-right) of `horizHorizVisOrderedStmt`: emits all visible `(i, j)` with
`a1[i] ≤ d2[j]` (overlaps and strictly right pairs). -/
@[expose] def horizHorizPassAStmt (y1Reg y2Reg : Fin 32)
    (in1L in1R in2L in2R supR : Fin 16)
    (cnt1Reg cnt2Reg supCntReg base1Reg base2Reg : Fin 32) (swapEmit : Bool)
    (out1 out2 : Fin 16) (outCntReg : Fin 32) : Stmt false :=
  seqList [
    .setN 16 (.const 0),
    .setN 18 (.const 0),
    .setN 19 (.const 0),
    .setN 20 (.const 0),
    .whileLoop (.nlt (.reg 18) (.reg cnt1Reg)) (seqList [
      .setR 20 (.load in1L (.reg 18)),
      .setR 19 (.load in1R (.reg 18)),
      advanceArrRLtStmt 20 supCntReg supR 20,
      .setR 21 (.load supR (.reg 20)),
      advanceArrRLtStmt 19 cnt2Reg in2R 20,
      hhOverlapLoop in2L cnt2Reg base1Reg base2Reg swapEmit out1 out2 outCntReg,
      advanceKnotsLeLoop 16 19,
      .setN 17 (.const 0),
      .setR 16 (.const 0),
      hhRightScanLoop y1Reg y2Reg in2R cnt2Reg base1Reg base2Reg swapEmit out1 out2 outCntReg,
      .setN 18 (.add (.reg 18) (.const 1))
    ])
  ]

/-- Pass B (right-to-left) of `horizHorizVisOrderedStmt`: emits all visible `(i, j)` with
`d2[j] < a1[i]` (strictly left pairs). -/
@[expose] def horizHorizPassBStmt (y1Reg y2Reg : Fin 32)
    (in1L in2L in2R supL : Fin 16)
    (cnt1Reg cnt2Reg supCntReg base1Reg base2Reg : Fin 32) (swapEmit : Bool)
    (out1 out2 : Fin 16) (outCntReg : Fin 32) : Stmt false :=
  seqList [
    .setN 16 (.add (.reg 0) (.const 1)),
    .setN 20 (.reg supCntReg),
    .setN 21 (.reg cnt1Reg),
    .setN 22 (.reg cnt2Reg),
    .whileLoop (.nlt (.const 0) (.reg 21)) (seqList [
      .setN 18 (.sub (.reg 21) (.const 1)),
      .setR 19 (.load in1L (.reg 18)),
      retreatArrRLtStmt 20 supL 19,
      .setN 20 (.sub (.reg 20) (.const 1)),
      .setR 20 (.load supL (.reg 20)),
      retreatArrRLeStmt 22 in2R 19,
      retreatKnotsGeLoop 16 19,
      .setN 17 (.const 0),
      .setR 16 (.const 0),
      hhLeftScanLoop y1Reg y2Reg in2L base1Reg base2Reg swapEmit out1 out2 outCntReg,
      .setN 21 (.sub (.reg 21) (.const 1))
    ])
  ]

/-- Pure Real-RAM linear-time sweep emitting all mutually visible pairs `(i, j)` between horizontal
interval lists `L₁` (`in1L, in1R, cnt1Reg` at `y₁`) and `L₂` (`in2L, in2R, cnt2Reg` at `y₂`) with
`0 ≤ y₁ ≤ y₂`, given the global `y₁`-superlevel components `C` in `(supL, supR, supCntReg)`. -/
@[expose] def horizHorizVisOrderedStmt (y1Reg y2Reg : Fin 32)
    (in1L in1R in2L in2R supL supR : Fin 16)
    (cnt1Reg cnt2Reg supCntReg base1Reg base2Reg : Fin 32) (swapEmit : Bool)
    (out1 out2 : Fin 16) (outCntReg : Fin 32) : Stmt false :=
  .seq (horizHorizPassAStmt y1Reg y2Reg in1L in1R in2L in2R supR
          cnt1Reg cnt2Reg supCntReg base1Reg base2Reg swapEmit out1 out2 outCntReg)
       (horizHorizPassBStmt y1Reg y2Reg in1L in2L in2R supL
          cnt1Reg cnt2Reg supCntReg base1Reg base2Reg swapEmit out1 out2 outCntReg)

/-! ## Hoare Rules for the Three Inner Loops -/

private theorem emitStep_arrN_read {σ : RealRAMState} {out1 out2 : Fin 16} (hout12 : out1 ≠ out2)
    {outCntReg stepReg : Fin 32} {m stepVal : ℕ} {p : ℕ × ℕ} :
    let σw := ((σ.writeArrN out1 m p.1).writeArrN out2 m p.2).writeRegN outCntReg (m + 1)
    let σn := σw.writeRegN stepReg stepVal
    (∀ r < m, (σn.arrN out1 r, σn.arrN out2 r) = (σ.arrN out1 r, σ.arrN out2 r)) ∧
      (σn.arrN out1 m, σn.arrN out2 m) = p := by
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · have hne : r ≠ m := hr.ne
    simp only [RealRAMState.writeRegN_arrN,
      RealRAMState.writeArrN_arrN_ne_id _ hout12,
      RealRAMState.writeArrN_arrN_ne_id _ hout12.symm,
      RealRAMState.writeArrN_arrN_ne_idx _ _ hne]
  · simp only [RealRAMState.writeRegN_arrN,
      RealRAMState.writeArrN_arrN_ne_id _ hout12, RealRAMState.writeArrN_arrN_self]

/-- Exact Hoare rule for `hhOverlapLoop`. -/
theorem exec_hhOverlapLoop (in2L : Fin 16) (cnt2Reg base1Reg base2Reg : Fin 32)
    (swapEmit : Bool) (out1 out2 : Fin 16) (outCntReg : Fin 32)
    (hcnt2R : cnt2Reg.val < 16) (hb1R : base1Reg.val < 16) (hb2R : base2Reg.val < 16)
    (houtCR : outCntReg.val < 16) (houtC_c2 : outCntReg ≠ cnt2Reg)
    (houtC_b1 : outCntReg ≠ base1Reg) (houtC_b2 : outCntReg ≠ base2Reg) (hout12 : out1 ≠ out2)
    (σ₀ : RealRAMState) (hj_le : σ₀.regN 19 ≤ σ₀.regN cnt2Reg) :
    let cnt2 := σ₀.regN cnt2Reg
    let i := σ₀.regN 18
    let j0 := σ₀.regN 19
    let b1 := σ₀.regN base1Reg
    let b2 := σ₀.regN base2Reg
    let m0 := σ₀.regN outCntReg
    let bi := σ₀.regR 19
    ∃ σ' t, Exec (hhOverlapLoop in2L cnt2Reg base1Reg base2Reg swapEmit out1 out2 outCntReg)
        σ₀ σ' t ∧
      j0 ≤ σ'.regN 19 ∧ σ'.regN 19 ≤ cnt2 ∧
      σ'.regN outCntReg = m0 + (σ'.regN 19 - j0) ∧
      (∀ j, j0 ≤ j → j < σ'.regN 19 → σ₀.arrR in2L j ≤ bi) ∧
      (σ'.regN 19 < cnt2 → bi < σ₀.arrR in2L (σ'.regN 19)) ∧
      (∀ r < m0, σ'.arrN out1 r = σ₀.arrN out1 r ∧ σ'.arrN out2 r = σ₀.arrN out2 r) ∧
      (∀ k < σ'.regN 19 - j0,
        (σ'.arrN out1 (m0 + k), σ'.arrN out2 (m0 + k)) = emitPairVal swapEmit b1 b2 i (j0 + k)) ∧
      (∀ r : Fin 32, r ≠ 19 → r ≠ outCntReg → σ'.regN r = σ₀.regN r) ∧
      σ'.regR = σ₀.regR ∧ σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧
      (∀ id : Fin 16, id ≠ out1 → id ≠ out2 →
        σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highN out1 ≤ max (σ₀.highN out1) (σ'.regN outCntReg) ∧
      σ'.highN out2 ≤ max (σ₀.highN out2) (σ'.regN outCntReg) ∧
      t + 30 * (cnt2 - σ'.regN 19) ≤ 30 * (cnt2 - j0) + 10 := by
  intro cnt2 i j0 b1 b2 m0 bi
  let Inv : RealRAMState → Prop := fun σ ↦
    j0 ≤ σ.regN 19 ∧ σ.regN 19 ≤ cnt2 ∧
    σ.regN outCntReg = m0 + (σ.regN 19 - j0) ∧
    (∀ j, j0 ≤ j → j < σ.regN 19 → σ₀.arrR in2L j ≤ bi) ∧
    (∀ r < m0, σ.arrN out1 r = σ₀.arrN out1 r ∧ σ.arrN out2 r = σ₀.arrN out2 r) ∧
    (∀ k < σ.regN 19 - j0,
      (σ.arrN out1 (m0 + k), σ.arrN out2 (m0 + k)) = emitPairVal swapEmit b1 b2 i (j0 + k)) ∧
    (∀ r : Fin 32, r ≠ 19 → r ≠ outCntReg → σ.regN r = σ₀.regN r) ∧
    σ.regR = σ₀.regR ∧ σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧
    (∀ id : Fin 16, id ≠ out1 → id ≠ out2 →
      σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
    σ.highN out1 ≤ max (σ₀.highN out1) (σ.regN outCntReg) ∧
    σ.highN out2 ≤ max (σ₀.highN out2) (σ.regN outCntReg)
  obtain ⟨σ', t, he, hI, hcf, ht⟩ :=
    exec_while_potential (b := false)
      (c := .band (.nlt (.reg 19) (.reg cnt2Reg)) (.rle (.load in2L (.reg 19)) (.reg 19)))
      (body := seqList [
        emitPairStmt 18 (some 19) base1Reg base2Reg swapEmit out1 out2 outCntReg,
        .setN 19 (.add (.reg 19) (.const 1))
      ])
      Inv (fun σ ↦ cnt2 - σ.regN 19) (fun σ ↦ 30 * (cnt2 - σ.regN 19))
      (fun σ hI hct ↦ by
        obtain ⟨hjlo, hjhi, hm_eq, hle_all, hkeep, hemit, hN, hR, hAR, hHR, hAN, hH1, hH2⟩ := hI
        have hc2 : σ.regN cnt2Reg = cnt2 := hN cnt2Reg (by omega) houtC_c2.symm
        have hcond : σ.regN 19 < cnt2 ∧ σ₀.arrR in2L (σ.regN 19) ≤ bi := by
          simp only [evalB_band, evalB_nlt, evalB_rle, evalN, evalR, hc2, hR, hAR,
            Bool.and_eq_true] at hct
          exact ⟨of_decide_eq_true hct.1, of_decide_eq_true hct.2⟩
        let j := σ.regN 19
        let m := σ.regN outCntReg
        obtain ⟨te, he_e, hte⟩ :=
          exec_emitPairStmt 18 (some 19) base1Reg base2Reg swapEmit out1 out2 outCntReg σ
        rw [hN 18 (by decide) (by omega), hN base1Reg (by omega) houtC_b1.symm,
          hN base2Reg (by omega) houtC_b2.symm] at he_e
        let p := emitPairVal swapEmit b1 b2 i j
        let σw := ((σ.writeArrN out1 m p.1).writeArrN out2 m p.2).writeRegN outCntReg (m + 1)
        let σn := σw.writeRegN 19 (j + 1)
        have hne19_o : (19 : Fin 32) ≠ outCntReg := by omega
        have he_inc : Exec (b := false) (.setN 19 (.add (.reg 19) (.const 1))) σw σn 4 := by
          have hv : evalN (.add (.reg 19) (.const 1)) σw = j + 1 := by
            simp [evalN, σw, hne19_o, j]
          dsimp only [σn]; rw [← hv]; exact .setN _ _ _
        obtain ⟨hget_lt, hget_m⟩ := emitStep_arrN_read (σ := σ) (outCntReg := outCntReg)
          (stepReg := 19) (m := m) (stepVal := j + 1) (p := p) hout12
        refine ⟨σn, te + 4, .seq he_e he_inc,
          ⟨by simp [σn]; omega, by simp [σn]; omega,
            by simp [σn, σw, hne19_o.symm]; omega,
            fun jj h1 h2 ↦ by
              simp only [σn, RealRAMState.writeRegN_regN_self] at h2
              rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | rfl
              · exact hle_all jj h1 hlt
              · exact hcond.2,
            fun r hr ↦ by
              have h1 := hget_lt r (by omega)
              exact ⟨(congrArg Prod.fst h1).trans (hkeep r hr).1,
                (congrArg Prod.snd h1).trans (hkeep r hr).2⟩,
            fun k hk ↦ by
              simp only [σn, RealRAMState.writeRegN_regN_self] at hk
              by_cases hlt : k < j - j0
              · rw [hget_lt (m0 + k) (by omega)]; exact hemit k hlt
              · have hk_eq : k = j - j0 := by omega
                subst hk_eq
                have hm_k : m0 + (j - j0) = m := by omega
                have hj_k : j0 + (j - j0) = j := by omega
                rw [hm_k, hj_k, hget_m],
            fun r hr1 hr2 ↦ by simp [σn, σw, hr1, hr2, hN r hr1 hr2],
            hR, hAR, hHR,
            fun id h1 h2 ↦ ⟨funext fun z ↦ by
              simp only [σn, σw, RealRAMState.writeRegN_arrN,
                RealRAMState.writeArrN_arrN_ne_id _ h2, RealRAMState.writeArrN_arrN_ne_id _ h1]
              exact congrFun (hAN id h1 h2).1 z,
              by simp only [σn, σw, RealRAMState.writeRegN_highN,
                  RealRAMState.writeArrN_highN_ne _ h2, RealRAMState.writeArrN_highN_ne _ h1]
                 exact (hAN id h1 h2).2⟩,
            by simp only [σn, σw, RealRAMState.writeRegN_highN,
                RealRAMState.writeRegN_regN_ne _ hne19_o.symm, RealRAMState.writeRegN_regN_self,
                RealRAMState.writeArrN_highN_ne _ hout12, RealRAMState.writeArrN_highN_self]; omega,
            by simp only [σn, σw, RealRAMState.writeRegN_highN,
                RealRAMState.writeRegN_regN_ne _ hne19_o.symm, RealRAMState.writeRegN_regN_self,
                RealRAMState.writeArrN_highN_self,
                RealRAMState.writeArrN_highN_ne _ hout12.symm]; omega⟩,
          by simp [σn]; omega, ?_⟩
        simp only [costB_band, costB_nlt, costB_rle, costN, costR, σn,
          RealRAMState.writeRegN_regN_self]; omega)
      σ₀ ⟨le_refl _, hj_le, by omega, fun _ h1 h2 ↦ by omega, fun _ _ ↦ ⟨rfl, rfl⟩,
        fun _ hk ↦ by omega, fun _ _ _ ↦ rfl, rfl, rfl, rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩,
        le_max_left _ _, le_max_left _ _⟩
  obtain ⟨hjlo, hjhi, hm_eq, hle_all, hkeep, hemit, hN, hR, hAR, hHR, hAN, hH1, hH2⟩ := hI
  have hgt : σ'.regN 19 < cnt2 → bi < σ₀.arrR in2L (σ'.regN 19) := fun hlt ↦ by
    by_contra hle; push Not at hle
    have hc2 : σ'.regN cnt2Reg = cnt2 := hN cnt2Reg (by omega) houtC_c2.symm
    simp [evalN, evalR, hc2, hR, hAR, hlt, hle, bi] at hcf
  simp only [costB_band, costB_nlt, costB_rle, costN, costR] at ht
  exact ⟨σ', t, he, hjlo, hjhi, hm_eq, hle_all, hgt, hkeep, hemit, hN, hR, hAR, hHR, hAN,
    hH1, hH2, by omega⟩

/-- Exact Hoare rule for `hhRightScanLoop`. -/
theorem exec_hhRightScanLoop (T : Terrain) (y1Reg y2Reg : Fin 32) (in2R : Fin 16)
    (cnt2Reg base1Reg base2Reg : Fin 32) (swapEmit : Bool)
    (out1 out2 : Fin 16) (outCntReg : Fin 32)
    (hy1R : y1Reg.val < 16) (hy2R : y2Reg.val < 16)
    (hcnt2R : cnt2Reg.val < 16) (hb1R : base1Reg.val < 16) (hb2R : base2Reg.val < 16)
    (houtCR : outCntReg.val < 16) (houtC0 : outCntReg ≠ 0) (houtC_c2 : outCntReg ≠ cnt2Reg)
    (houtC_b1 : outCntReg ≠ base1Reg) (houtC_b2 : outCntReg ≠ base2Reg) (hout12 : out1 ≠ out2)
    (σ₀ : RealRAMState) (hT : TerrainLoaded T σ₀)
    (hj_le : σ₀.regN 19 ≤ σ₀.regN cnt2Reg) (hk_le : σ₀.regN 16 ≤ T.m + 1)
    (hk_z0 : σ₀.regN 17 = 0)
    (hk_all : ∀ r : Fin (T.m + 1), r.val < σ₀.regN 16 → T.xs r ≤ σ₀.regR 19)
    (hk_gt : ∀ r : Fin (T.m + 1), σ₀.regN 16 ≤ r.val → σ₀.regR 19 < T.xs r)
    (hbi_reg : mkPt (σ₀.regR 19) (σ₀.regR y1Reg) ∈ T.region)
    (hd_gt : ∀ j, σ₀.regN 19 ≤ j → j < σ₀.regN cnt2Reg → σ₀.regR 19 < σ₀.arrR in2R j)
    (hd_reg : ∀ j < σ₀.regN cnt2Reg, mkPt (σ₀.arrR in2R j) (σ₀.regR y2Reg) ∈ T.region)
    (hd_mono : ∀ j₁ j₂, j₁ < j₂ → j₂ < σ₀.regN cnt2Reg →
      σ₀.arrR in2R j₁ < σ₀.arrR in2R j₂) :
    let cnt2 := σ₀.regN cnt2Reg
    let i := σ₀.regN 18
    let j0 := σ₀.regN 19
    let k0 := σ₀.regN 16
    let b1 := σ₀.regN base1Reg
    let b2 := σ₀.regN base2Reg
    let m0 := σ₀.regN outCntReg
    let y1 := σ₀.regR y1Reg
    let y2 := σ₀.regR y2Reg
    let bi := σ₀.regR 19
    let sr := σ₀.regR 21
    ∃ σ' t, Exec (hhRightScanLoop y1Reg y2Reg in2R cnt2Reg base1Reg base2Reg swapEmit
        out1 out2 outCntReg) σ₀ σ' t ∧
      j0 ≤ σ'.regN 19 ∧ σ'.regN 19 ≤ cnt2 ∧
      k0 ≤ σ'.regN 16 ∧ σ'.regN 16 ≤ T.m + 1 ∧
      m0 ≤ σ'.regN outCntReg ∧
      (∀ j, j0 ≤ j → j < σ'.regN 19 → σ₀.arrR in2R j ≤ sr) ∧
      (σ'.regN 19 < cnt2 → sr < σ₀.arrR in2R (σ'.regN 19)) ∧
      (∀ r : Fin (T.m + 1), r.val < σ'.regN 16 → T.xs r ≤ max bi sr) ∧
      (∀ r < m0, σ'.arrN out1 r = σ₀.arrN out1 r ∧ σ'.arrN out2 r = σ₀.arrN out2 r) ∧
      (∀ r, m0 ≤ r → r < σ'.regN outCntReg →
        ∃ j, j0 ≤ j ∧ j < σ'.regN 19 ∧
          (σ'.arrN out1 r, σ'.arrN out2 r) = emitPairVal swapEmit b1 b2 i j ∧
          T.Visible (mkPt bi y1) (mkPt (σ₀.arrR in2R j) y2)) ∧
      (∀ r₁ r₂, m0 ≤ r₁ → r₁ < r₂ → r₂ < σ'.regN outCntReg →
        ∃ j₁ j₂, j0 ≤ j₁ ∧ j₁ < j₂ ∧ j₂ < σ'.regN 19 ∧
          (σ'.arrN out1 r₁, σ'.arrN out2 r₁) = emitPairVal swapEmit b1 b2 i j₁ ∧
          (σ'.arrN out1 r₂, σ'.arrN out2 r₂) = emitPairVal swapEmit b1 b2 i j₂) ∧
      (∀ j, j0 ≤ j → j < σ'.regN 19 → T.Visible (mkPt bi y1) (mkPt (σ₀.arrR in2R j) y2) →
        ∃ r, m0 ≤ r ∧ r < σ'.regN outCntReg ∧
          (σ'.arrN out1 r, σ'.arrN out2 r) = emitPairVal swapEmit b1 b2 i j) ∧
      (∀ r : Fin 32, r ≠ 16 → r ≠ 17 → r ≠ 19 → r ≠ outCntReg → σ'.regN r = σ₀.regN r) ∧
      (∀ r : Fin 32, r ≠ 16 → r ≠ 17 → r ≠ 18 → σ'.regR r = σ₀.regR r) ∧
      σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧
      (∀ id : Fin 16, id ≠ out1 → id ≠ out2 →
        σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highN out1 ≤ max (σ₀.highN out1) (σ'.regN outCntReg) ∧
      σ'.highN out2 ≤ max (σ₀.highN out2) (σ'.regN outCntReg) ∧
      t + 75 * (cnt2 - σ'.regN 19) + 35 * (T.m + 1 - σ'.regN 16) ≤
        75 * (cnt2 - j0) + 35 * (T.m + 1 - k0) + 10 := by
  intro cnt2 i j0 k0 b1 b2 m0 y1 y2 bi sr
  let dArr := σ₀.arrR in2R
  let Inv : RealRAMState → Prop := fun σ ↦
    let j := σ.regN 19
    let k := σ.regN 16
    let m := σ.regN outCntReg
    j0 ≤ j ∧ j ≤ cnt2 ∧ k0 ≤ k ∧ k ≤ T.m + 1 ∧ m0 ≤ m ∧
    (∀ jj, j0 ≤ jj → jj < j → dArr jj ≤ sr) ∧
    (k = k0 → σ.regN 17 = 0) ∧
    (k0 < k → σ.regN 17 = 1 ∧
      (∀ r : Fin (T.m + 1), k0 ≤ r.val → r.val < k →
        σ.regR 16 ≤ (T.ys r - y1) / (T.xs r - bi)) ∧
      (∃ r : Fin (T.m + 1), k0 ≤ r.val ∧ r.val < k ∧
        σ.regR 16 = (T.ys r - y1) / (T.xs r - bi))) ∧
    (∀ r : Fin (T.m + 1), k0 ≤ r.val → r.val < k → ∃ jj, j0 ≤ jj ∧ jj < j ∧ T.xs r < dArr jj) ∧
    (∀ r < m0, σ.arrN out1 r = σ₀.arrN out1 r ∧ σ.arrN out2 r = σ₀.arrN out2 r) ∧
    (∀ r, m0 ≤ r → r < m →
      ∃ jj, j0 ≤ jj ∧ jj < j ∧
        (σ.arrN out1 r, σ.arrN out2 r) = emitPairVal swapEmit b1 b2 i jj ∧
        T.Visible (mkPt bi y1) (mkPt (dArr jj) y2)) ∧
    (∀ r₁ r₂, m0 ≤ r₁ → r₁ < r₂ → r₂ < m →
      ∃ j₁ j₂, j0 ≤ j₁ ∧ j₁ < j₂ ∧ j₂ < j ∧
        (σ.arrN out1 r₁, σ.arrN out2 r₁) = emitPairVal swapEmit b1 b2 i j₁ ∧
        (σ.arrN out1 r₂, σ.arrN out2 r₂) = emitPairVal swapEmit b1 b2 i j₂) ∧
    (∀ jj, j0 ≤ jj → jj < j → T.Visible (mkPt bi y1) (mkPt (dArr jj) y2) →
      ∃ r, m0 ≤ r ∧ r < m ∧ (σ.arrN out1 r, σ.arrN out2 r) = emitPairVal swapEmit b1 b2 i jj) ∧
    (∀ r : Fin 32, r ≠ 16 → r ≠ 17 → r ≠ 19 → r ≠ outCntReg → σ.regN r = σ₀.regN r) ∧
    (∀ r : Fin 32, r ≠ 16 → r ≠ 17 → r ≠ 18 → σ.regR r = σ₀.regR r) ∧
    σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧
    (∀ id : Fin 16, id ≠ out1 → id ≠ out2 →
      σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
    σ.highN out1 ≤ max (σ₀.highN out1) m ∧
    σ.highN out2 ≤ max (σ₀.highN out2) m
  obtain ⟨σ', t, he, hI, hcf, ht⟩ :=
    exec_while_potential (b := false)
      (c := .band (.nlt (.reg 19) (.reg cnt2Reg)) (.rle (.load in2R (.reg 19)) (.reg 21)))
      (body := seqList [
        .setR 17 (.load in2R (.reg 19)),
        slopeScanRightLoop 16 17 19 y1Reg 17 16 18,
        Stmt.ifThen (.bor (.neq (.reg 17) (.const 0))
                          (.rle (.div (.sub (.reg y2Reg) (.reg y1Reg))
                                      (.sub (.reg 17) (.reg 19)))
                                (.reg 16)))
          (emitPairStmt 18 (some 19) base1Reg base2Reg swapEmit out1 out2 outCntReg),
        .setN 19 (.add (.reg 19) (.const 1))
      ])
      Inv (fun σ ↦ cnt2 - σ.regN 19)
      (fun σ ↦ 75 * (cnt2 - σ.regN 19) + 35 * (T.m + 1 - σ.regN 16))
      (fun σ hI hct ↦ by
        obtain ⟨hjlo, hjhi, hklo, hkhi, hmlo, hdle, hk_z, hk_pos, hk_prev,
          hkeep, hs_em, hord_em, hcomp_em, hN, hR, hAR, hHR, hAN, hH1, hH2⟩ := hI
        have hc2 : σ.regN cnt2Reg = cnt2 :=
          hN cnt2Reg (by omega) (by omega) (by omega) houtC_c2.symm
        have hsr : σ.regR 21 = sr := hR 21 (by decide) (by decide) (by decide)
        have hcond : σ.regN 19 < cnt2 ∧ dArr (σ.regN 19) ≤ sr := by
          simp only [evalB_band, evalB_nlt, evalB_rle, evalN, evalR, hc2, hsr, hAR,
            Bool.and_eq_true] at hct
          exact ⟨of_decide_eq_true hct.1, of_decide_eq_true hct.2⟩
        let j := σ.regN 19
        let m := σ.regN outCntReg
        let dj := dArr j
        let sa := σ.writeRegR 17 dj
        have he_dj : Exec (b := false) (.setR 17 (.load in2R (.reg 19))) σ sa 3 := by
          have hv : evalR (.load in2R (.reg 19)) σ = dj := by simp [evalR, evalN, hAR, dj, dArr, j]
          dsimp only [sa]; rw [← hv]; exact .setR _ _ _
        have hTa : TerrainLoaded T sa :=
          ⟨by rw [show sa.regN 0 = σ.regN 0 from rfl,
                hN 0 (by decide) (by decide) (by decide) houtC0.symm]; exact hT.1,
            fun r ↦ by rw [show sa.arrR = σ.arrR from rfl, hAR]; exact hT.2.1 r,
            fun r ↦ by rw [show sa.arrR = σ.arrR from rfl, hAR]; exact hT.2.2 r⟩
        have hbi_a : sa.regR 19 = bi := by
          simp [sa, hR 19 (by decide) (by decide) (by decide), bi]
        have hy1_a : sa.regR y1Reg = y1 := by
          simp [sa, show y1Reg ≠ 17 by omega, hR y1Reg (by omega) (by omega) (by omega), y1]
        obtain ⟨sb, t_in, he_in, hb_ge, hb_kle, hb_z, hb_pos, hb_lt, hb_ge_tgt,
          hb_N, hb_R, hb_AR, hb_HR, hb_AN, hb_HN, ht_in⟩ :=
          exec_slopeScanRightLoop T 16 17 19 y1Reg 17 16 18
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by decide) (by decide) (by decide)
            k0 sa hTa hklo hkhi hk_z (by rw [hbi_a, hy1_a]; simpa [sa] using hk_pos)
            (fun r hr1 hr2 ↦ by
              obtain ⟨jj, _, hjj, hxr⟩ := hk_prev r hr1 hr2
              simp only [sa, RealRAMState.writeRegR_regR_self]
              exact hxr.trans (hd_mono jj j hjj hcond.1))
        simp only [sa, hbi_a, hy1_a, RealRAMState.writeRegR_regR_self,
          RealRAMState.writeRegR_regN] at hb_ge hb_pos hb_lt hb_ge_tgt ht_in
        have hb_19 : sb.regN 19 = j := hb_N 19 (by decide) (by decide)
        have hb_m : sb.regN outCntReg = m := hb_N outCntReg (by omega) (by omega)
        have hb_18 : sb.regN 18 = i := by
          rw [hb_N 18 (by decide) (by decide)]
          exact hN 18 (by decide) (by decide) (by decide) (by omega)
        have hb_b1 : sb.regN base1Reg = b1 := by
          rw [hb_N base1Reg (by omega) (by omega)]
          exact hN base1Reg (by omega) (by omega) (by omega) houtC_b1.symm
        have hb_b2 : sb.regN base2Reg = b2 := by
          rw [hb_N base2Reg (by omega) (by omega)]
          exact hN base2Reg (by omega) (by omega) (by omega) houtC_b2.symm
        have hb_bi : sb.regR 19 = bi := by rw [hb_R 19 (by decide) (by decide)]; exact hbi_a
        have hb_dj : sb.regR 17 = dj := by rw [hb_R 17 (by decide) (by decide)]; simp [sa]
        have hb_y1 : sb.regR y1Reg = y1 := by rw [hb_R y1Reg (by omega) (by omega)]; exact hy1_a
        have hb_y2 : sb.regR y2Reg = y2 := by
          rw [hb_R y2Reg (by omega) (by omega)]
          simp [sa, show y2Reg ≠ 17 by omega, hR y2Reg (by omega) (by omega) (by omega), y2]
        have hknot_iff : ∀ r : Fin (T.m + 1),
            (bi < T.xs r ∧ T.xs r < dj) ↔ (k0 ≤ r.val ∧ r.val < sb.regN 16) := fun r ↦ by
          constructor
          · rintro ⟨h1, h2⟩; refine ⟨?_, ?_⟩
            · by_contra hlt; push Not at hlt; linarith [hk_all r hlt]
            · by_contra hge; push Not at hge; linarith [hb_ge_tgt r hge]
          · rintro ⟨h1, h2⟩; exact ⟨hk_gt r h1, hb_lt r h1 h2⟩
        have hvis_iff : (sb.regN 17 = 0 ∨ (y2 - y1) / (dj - bi) ≤ sb.regR 16) ↔
            T.Visible (mkPt bi y1) (mkPt dj y2) := by
          rw [visible_slope_right_iff hbi_reg (hd_reg j hcond.1) (hd_gt j hjlo hcond.1)]
          constructor
          · intro hor r hr1 hr2
            obtain ⟨h1, h2⟩ := (hknot_iff r).mp ⟨hr1, hr2⟩
            obtain ⟨h17_1, hmin_le, _⟩ := hb_pos (by omega)
            exact (hor.resolve_left (by omega)).trans (hmin_le r h1 h2)
          · intro hall
            by_cases h0 : sb.regN 16 = k0
            · exact Or.inl (hb_z h0)
            · obtain ⟨_, _, ⟨r0, hr01, hr02, hr0_eq⟩⟩ := hb_pos (by omega)
              obtain ⟨h1, h2⟩ := (hknot_iff r0).mpr ⟨hr01, hr02⟩
              exact Or.inr (by rw [hr0_eq]; exact hall r0 h1 h2)
        let testCond : BExpr :=
          .bor (.neq (.reg 17) (.const 0))
               (.rle (.div (.sub (.reg y2Reg) (.reg y1Reg)) (.sub (.reg 17) (.reg 19))) (.reg 16))
        have hne16_o : (16 : Fin 32) ≠ outCntReg := by omega
        have hne17_o : (17 : Fin 32) ≠ outCntReg := by omega
        have hne19_o : (19 : Fin 32) ≠ outCntReg := by omega
        by_cases hpass : sb.regN 17 = 0 ∨ (y2 - y1) / (dj - bi) ≤ sb.regR 16
        · have hct_t : evalB testCond sb = true := by
            rcases hpass with h | h <;>
              simp [testCond, evalN, evalR, hb_y1, hb_y2, hb_dj, hb_bi, h]
          have hvis_j := hvis_iff.mp hpass
          obtain ⟨te, he_e, hte⟩ :=
            exec_emitPairStmt 18 (some 19) base1Reg base2Reg swapEmit out1 out2 outCntReg sb
          dsimp only at he_e
          rw [hb_m, hb_b1, hb_b2, hb_18, hb_19] at he_e
          let p := emitPairVal swapEmit b1 b2 i j
          let σw := ((sb.writeArrN out1 m p.1).writeArrN out2 m p.2).writeRegN outCntReg (m + 1)
          let σn := σw.writeRegN 19 (j + 1)
          have he_inc : Exec (b := false) (.setN 19 (.add (.reg 19) (.const 1))) σw σn 4 := by
            have hv : evalN (.add (.reg 19) (.const 1)) σw = j + 1 := by
              simp [evalN, σw, hne19_o, hb_19]
            dsimp only [σn]; rw [← hv]; exact .setN _ _ _
          obtain ⟨hget_lt_b, hget_m⟩ := emitStep_arrN_read (σ := sb) (outCntReg := outCntReg)
            (stepReg := 19) (m := m) (stepVal := j + 1) (p := p) hout12
          have hget_lt : ∀ r < m, (σn.arrN out1 r, σn.arrN out2 r) =
              (σ.arrN out1 r, σ.arrN out2 r) := fun r hr ↦ by
            simpa [σn, σw, hb_AN, sa, RealRAMState.writeRegR_arrN] using hget_lt_b r hr
          refine ⟨σn, _, .seq he_dj (.seq he_in (.seq (.iteTrue hct_t he_e) he_inc)),
            ⟨by simp [σn]; omega, by simp [σn]; omega,
              by simp [σn, σw, hne16_o]; omega, by simp [σn, σw, hne16_o, hb_kle],
              by simp [σn, σw, hne19_o.symm]; omega,
              fun jj h1 h2 ↦ by
                simp only [σn, RealRAMState.writeRegN_regN_self] at h2
                rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | rfl
                · exact hdle jj h1 hlt
                · exact hcond.2,
              fun h ↦ by
                have h16 : σn.regN 16 = sb.regN 16 := by simp [σn, σw, hne16_o]
                have h17 : σn.regN 17 = sb.regN 17 := by simp [σn, σw, hne17_o]
                rw [h16] at h; rw [h17]; exact hb_z h,
              fun h ↦ by
                have h16 : σn.regN 16 = sb.regN 16 := by simp [σn, σw, hne16_o]
                have h17 : σn.regN 17 = sb.regN 17 := by simp [σn, σw, hne17_o]
                rw [h16] at h ⊢; rw [h17, show σn.regR 16 = sb.regR 16 from rfl]
                exact hb_pos h,
              fun r hr1 hr2 ↦ ⟨j, hjlo, by simp [σn],
                hb_lt r hr1 (by simpa [σn, σw, hne16_o] using hr2)⟩,
              fun r hr ↦ by
                have h1 := hget_lt r (hr.trans_le hmlo)
                exact ⟨(congrArg Prod.fst h1).trans (hkeep r hr).1,
                  (congrArg Prod.snd h1).trans (hkeep r hr).2⟩,
              fun r hr1 hr2 ↦ by
                simp only [σn, σw, RealRAMState.writeRegN_regN_ne _ hne19_o.symm,
                  RealRAMState.writeRegN_regN_self] at hr2 ⊢
                rcases Nat.lt_succ_iff_lt_or_eq.mp hr2 with hlt | rfl
                · rw [hget_lt r hlt]
                  obtain ⟨jj, h1, h2, heq, hv⟩ := hs_em r hr1 hlt
                  exact ⟨jj, h1, Nat.lt_succ_of_lt h2, heq, hv⟩
                · rw [hget_m]; exact ⟨j, hjlo, Nat.lt_succ_self j, rfl, hvis_j⟩,
              fun r₁ r₂ hr1 h12 hr2 ↦ by
                simp only [σn, σw, RealRAMState.writeRegN_regN_ne _ hne19_o.symm,
                  RealRAMState.writeRegN_regN_self] at hr2 ⊢
                rcases Nat.lt_succ_iff_lt_or_eq.mp hr2 with hlt | rfl
                · rw [hget_lt r₁ (h12.trans hlt), hget_lt r₂ hlt]
                  obtain ⟨j₁, j₂, h1, h2, h3, e1, e2⟩ := hord_em r₁ r₂ hr1 h12 hlt
                  exact ⟨j₁, j₂, h1, h2, Nat.lt_succ_of_lt h3, e1, e2⟩
                · rw [hget_lt r₁ h12, hget_m]
                  obtain ⟨j₁, h1, h2, e1, _⟩ := hs_em r₁ hr1 h12
                  exact ⟨j₁, j, h1, h2, Nat.lt_succ_self j, e1, rfl⟩,
              fun jj hj1 hj2 hv ↦ by
                simp only [σn, σw, RealRAMState.writeRegN_regN_ne _ hne19_o.symm,
                  RealRAMState.writeRegN_regN_self] at hj2 ⊢
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hlt | rfl
                · obtain ⟨r, hr1, hr2, heq⟩ := hcomp_em jj hj1 hlt hv
                  exact ⟨r, hr1, Nat.lt_succ_of_lt hr2, by rw [hget_lt r hr2]; exact heq⟩
                · exact ⟨m, hmlo, Nat.lt_succ_self m, hget_m⟩,
              fun r h16 h17 h19 ho ↦ by
                simp only [σn, σw, RealRAMState.writeRegN_regN_ne _ h19,
                  RealRAMState.writeRegN_regN_ne _ ho, RealRAMState.writeArrN_regN]
                rw [hb_N r h16 h17]; exact hN r h16 h17 h19 ho,
              fun r h16 h17 h18 ↦ by
                simp only [σn, σw, RealRAMState.writeRegN_regR, RealRAMState.writeArrN_regR]
                rw [hb_R r h16 h18]; simp [sa, h17, hR r h16 h17 h18],
              hb_AR.trans hAR, hb_HR.trans hHR,
              fun id h1 h2 ↦ ⟨funext fun z ↦ by
                simp only [σn, σw, RealRAMState.writeRegN_arrN,
                  RealRAMState.writeArrN_arrN_ne_id _ h2, RealRAMState.writeArrN_arrN_ne_id _ h1,
                  hb_AN, sa, RealRAMState.writeRegR_arrN]
                exact congrFun (hAN id h1 h2).1 z,
                by simp only [σn, σw, RealRAMState.writeRegN_highN,
                    RealRAMState.writeArrN_highN_ne _ h2, RealRAMState.writeArrN_highN_ne _ h1,
                    hb_HN, sa, RealRAMState.writeRegR_highN]
                   exact (hAN id h1 h2).2⟩,
              by simp only [σn, σw, RealRAMState.writeRegN_highN,
                  RealRAMState.writeRegN_regN_ne _ hne19_o.symm, RealRAMState.writeRegN_regN_self,
                  RealRAMState.writeArrN_highN_ne _ hout12, RealRAMState.writeArrN_highN_self,
                  hb_HN, sa, RealRAMState.writeRegR_highN]
                 exact max_le (hH1.trans (max_le_max_left _ (Nat.le_succ m))) (le_max_right _ _),
              by simp only [σn, σw, RealRAMState.writeRegN_highN,
                  RealRAMState.writeRegN_regN_ne _ hne19_o.symm, RealRAMState.writeRegN_regN_self,
                  RealRAMState.writeArrN_highN_self,
                  RealRAMState.writeArrN_highN_ne _ hout12.symm,
                  hb_HN, sa, RealRAMState.writeRegR_highN]
                 exact max_le (hH2.trans (max_le_max_left _ (Nat.le_succ m))) (le_max_right _ _)⟩,
            by simp [σn]; omega, ?_⟩
          simp only [costB_band, costB_nlt, costB_rle, costB_bor, costB_neq, costR, costN, σn, σw,
            RealRAMState.writeRegN_regN_self,
            RealRAMState.writeRegN_regN_ne _ (by decide : (16 : Fin 32) ≠ 19),
            RealRAMState.writeRegN_regN_ne _ hne16_o, RealRAMState.writeArrN_regN]
          omega
        · push Not at hpass
          have hcf_t : evalB testCond sb = false := by
            have h1 : ¬ sb.regN 17 = 0 := hpass.1
            have h2 : ¬ (y2 - y1) / (dj - bi) ≤ sb.regR 16 := not_le.mpr hpass.2
            simp [testCond, evalN, evalR, hb_y1, hb_y2, hb_dj, hb_bi, h1, h2]
          have hnvis_j : ¬ T.Visible (mkPt bi y1) (mkPt dj y2) := fun hv ↦ by
            rcases hvis_iff.mpr hv with h1 | h2
            · exact hpass.1 h1
            · linarith [hpass.2]
          let σn := sb.writeRegN 19 (j + 1)
          have he_inc : Exec (b := false) (.setN 19 (.add (.reg 19) (.const 1))) sb σn 4 := by
            have hv : evalN (.add (.reg 19) (.const 1)) sb = j + 1 := by simp [evalN, hb_19]
            dsimp only [σn]; rw [← hv]; exact .setN _ _ _
          refine ⟨σn, _, .seq he_dj (.seq he_in (.seq (.iteFalse hcf_t (.skip sb)) he_inc)),
            ⟨by simp [σn]; omega, by simp [σn]; omega,
              by simp [σn]; omega, by simp [σn, hb_kle],
              by simp only [σn, RealRAMState.writeRegN_regN_ne _ hne19_o.symm, hb_m]; exact hmlo,
              fun jj h1 h2 ↦ by
                simp only [σn, RealRAMState.writeRegN_regN_self] at h2
                rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | rfl
                · exact hdle jj h1 hlt
                · exact hcond.2,
              by simpa [σn] using hb_z, by simpa [σn] using hb_pos,
              fun r hr1 hr2 ↦ ⟨j, hjlo, by simp [σn], hb_lt r hr1 (by simpa [σn] using hr2)⟩,
              fun r hr ↦ by
                simp only [σn, RealRAMState.writeRegN_arrN, hb_AN, sa, RealRAMState.writeRegR_arrN]
                exact hkeep r hr,
              fun r hr1 hr2 ↦ by
                simp only [σn, RealRAMState.writeRegN_regN_ne _ hne19_o.symm, hb_m,
                  RealRAMState.writeRegN_regN_self, RealRAMState.writeRegN_arrN, hb_AN, sa,
                  RealRAMState.writeRegR_arrN] at hr2 ⊢
                obtain ⟨jj, h1, h2, heq, hv⟩ := hs_em r hr1 hr2
                exact ⟨jj, h1, Nat.lt_succ_of_lt h2, heq, hv⟩,
              fun r₁ r₂ hr1 h12 hr2 ↦ by
                simp only [σn, RealRAMState.writeRegN_regN_ne _ hne19_o.symm, hb_m,
                  RealRAMState.writeRegN_regN_self, RealRAMState.writeRegN_arrN, hb_AN, sa,
                  RealRAMState.writeRegR_arrN] at hr2 ⊢
                obtain ⟨j₁, j₂, h1, h2, h3, e1, e2⟩ := hord_em r₁ r₂ hr1 h12 hr2
                exact ⟨j₁, j₂, h1, h2, Nat.lt_succ_of_lt h3, e1, e2⟩,
              fun jj hj1 hj2 hv ↦ by
                simp only [σn, RealRAMState.writeRegN_regN_ne _ hne19_o.symm, hb_m,
                  RealRAMState.writeRegN_regN_self, RealRAMState.writeRegN_arrN, hb_AN, sa,
                  RealRAMState.writeRegR_arrN] at hj2 ⊢
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hlt | rfl
                · exact hcomp_em jj hj1 hlt hv
                · exact (hnvis_j hv).elim,
              fun r h16 h17 h19 ho ↦ by
                simp only [σn, RealRAMState.writeRegN_regN_ne _ h19]
                rw [hb_N r h16 h17]; exact hN r h16 h17 h19 ho,
              fun r h16 h17 h18 ↦ by
                simp only [σn, RealRAMState.writeRegN_regR]
                rw [hb_R r h16 h18]; simp [sa, h17, hR r h16 h17 h18],
              hb_AR.trans hAR, hb_HR.trans hHR,
              fun id h1 h2 ↦ by
                simp only [σn, RealRAMState.writeRegN_arrN, RealRAMState.writeRegN_highN,
                  hb_AN, hb_HN, sa, RealRAMState.writeRegR_arrN, RealRAMState.writeRegR_highN]
                exact hAN id h1 h2,
              by simp only [σn, RealRAMState.writeRegN_highN,
                  RealRAMState.writeRegN_regN_ne _ hne19_o.symm, hb_m, hb_HN, sa,
                  RealRAMState.writeRegR_highN]; exact hH1,
              by simp only [σn, RealRAMState.writeRegN_highN,
                  RealRAMState.writeRegN_regN_ne _ hne19_o.symm, hb_m, hb_HN, sa,
                  RealRAMState.writeRegR_highN]; exact hH2⟩,
            by simp [σn]; omega, ?_⟩
          simp only [costB_band, costB_nlt, costB_rle, costB_bor, costB_neq, costR, costN, σn,
            RealRAMState.writeRegN_regN_self,
            RealRAMState.writeRegN_regN_ne _ (by decide : (16 : Fin 32) ≠ 19)]
          omega)
      σ₀ ⟨le_refl _, hj_le, le_refl _, hk_le, le_refl _, fun _ h1 h2 ↦ by omega,
        fun _ ↦ hk_z0, fun h ↦ by omega, fun _ h1 h2 ↦ by omega,
        fun _ _ ↦ ⟨rfl, rfl⟩, fun _ h1 h2 ↦ by omega, fun _ _ _ h12 h2 ↦ by omega,
        fun _ h1 h2 ↦ by omega, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, rfl, rfl,
        fun _ _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _, le_max_left _ _⟩
  obtain ⟨hjlo, hjhi, hklo, hkhi, hmlo, hdle, _, _, hk_prev,
    hkeep, hs_em, hord_em, hcomp_em, hN, hR, hAR, hHR, hAN, hH1, hH2⟩ := hI
  have hgt : σ'.regN 19 < cnt2 → sr < dArr (σ'.regN 19) := fun hlt ↦ by
    by_contra hle; push Not at hle
    have hc2 : σ'.regN cnt2Reg = cnt2 := hN cnt2Reg (by omega) (by omega) (by omega) houtC_c2.symm
    have hsr : σ'.regR 21 = sr := hR 21 (by decide) (by decide) (by decide)
    simp [evalN, evalR, hc2, hsr, hAR, hlt, hle, dArr] at hcf
  have hxs_le : ∀ r : Fin (T.m + 1), r.val < σ'.regN 16 → T.xs r ≤ max bi sr := fun r hr ↦ by
    by_cases hlt0 : r.val < k0
    · exact (hk_all r hlt0).trans (le_max_left _ _)
    · obtain ⟨jj, hj1, hj2, hxr⟩ := hk_prev r (not_lt.mp hlt0) hr
      exact (hxr.le.trans (hdle jj hj1 hj2)).trans (le_max_right _ _)
  simp only [costB_band, costB_nlt, costB_rle, costN, costR] at ht
  exact ⟨σ', t, he, hjlo, hjhi, hklo, hkhi, hmlo, hdle, hgt, hxs_le,
    hkeep, hs_em, hord_em, hcomp_em, hN, hR, hAR, hHR, hAN, hH1, hH2,
    by dsimp only [cnt2, j0, k0] at ht ⊢; omega⟩

/-- Exact Hoare rule for `hhLeftScanLoop`. -/
theorem exec_hhLeftScanLoop (T : Terrain) (y1Reg y2Reg : Fin 32) (in2L : Fin 16)
    (base1Reg base2Reg : Fin 32) (swapEmit : Bool)
    (out1 out2 : Fin 16) (outCntReg : Fin 32)
    (hy1R : y1Reg.val < 16) (hy2R : y2Reg.val < 16)
    (hb1R : base1Reg.val < 16) (hb2R : base2Reg.val < 16)
    (houtCR : outCntReg.val < 16) (houtC0 : outCntReg ≠ 0)
    (houtC_b1 : outCntReg ≠ base1Reg) (houtC_b2 : outCntReg ≠ base2Reg) (hout12 : out1 ≠ out2)
    (σ₀ : RealRAMState) (hT : TerrainLoaded T σ₀)
    (hk_le : σ₀.regN 16 ≤ T.m + 1) (hk_z0 : σ₀.regN 17 = 0)
    (hk_all : ∀ r : Fin (T.m + 1), σ₀.regN 16 ≤ r.val → σ₀.regR 19 ≤ T.xs r)
    (hk_lt : ∀ r : Fin (T.m + 1), r.val < σ₀.regN 16 → T.xs r < σ₀.regR 19)
    (hai_reg : mkPt (σ₀.regR 19) (σ₀.regR y1Reg) ∈ T.region)
    (hc_lt : ∀ j < σ₀.regN 22, σ₀.arrR in2L j < σ₀.regR 19)
    (hc_reg : ∀ j < σ₀.regN 22, mkPt (σ₀.arrR in2L j) (σ₀.regR y2Reg) ∈ T.region)
    (hc_mono : ∀ j₁ j₂, j₁ < j₂ → j₂ < σ₀.regN 22 →
      σ₀.arrR in2L j₁ < σ₀.arrR in2L j₂) :
    let i := σ₀.regN 18
    let j1_0 := σ₀.regN 22
    let k0 := σ₀.regN 16
    let b1 := σ₀.regN base1Reg
    let b2 := σ₀.regN base2Reg
    let m0 := σ₀.regN outCntReg
    let y1 := σ₀.regR y1Reg
    let y2 := σ₀.regR y2Reg
    let ai := σ₀.regR 19
    let sl := σ₀.regR 20
    ∃ σ' t, Exec (hhLeftScanLoop y1Reg y2Reg in2L base1Reg base2Reg swapEmit
        out1 out2 outCntReg) σ₀ σ' t ∧
      σ'.regN 22 ≤ j1_0 ∧ σ'.regN 16 ≤ k0 ∧ m0 ≤ σ'.regN outCntReg ∧
      (∀ j, σ'.regN 22 ≤ j → j < j1_0 → sl ≤ σ₀.arrR in2L j) ∧
      (0 < σ'.regN 22 → σ₀.arrR in2L (σ'.regN 22 - 1) < sl) ∧
      (∀ r : Fin (T.m + 1), σ'.regN 16 ≤ r.val → min ai sl ≤ T.xs r) ∧
      (∀ r < m0, σ'.arrN out1 r = σ₀.arrN out1 r ∧ σ'.arrN out2 r = σ₀.arrN out2 r) ∧
      (∀ r, m0 ≤ r → r < σ'.regN outCntReg →
        ∃ j, σ'.regN 22 ≤ j ∧ j < j1_0 ∧
          (σ'.arrN out1 r, σ'.arrN out2 r) = emitPairVal swapEmit b1 b2 i j ∧
          T.Visible (mkPt ai y1) (mkPt (σ₀.arrR in2L j) y2)) ∧
      (∀ r₁ r₂, m0 ≤ r₁ → r₁ < r₂ → r₂ < σ'.regN outCntReg →
        ∃ j₁ j₂, σ'.regN 22 ≤ j₂ ∧ j₂ < j₁ ∧ j₁ < j1_0 ∧
          (σ'.arrN out1 r₁, σ'.arrN out2 r₁) = emitPairVal swapEmit b1 b2 i j₁ ∧
          (σ'.arrN out1 r₂, σ'.arrN out2 r₂) = emitPairVal swapEmit b1 b2 i j₂) ∧
      (∀ j, σ'.regN 22 ≤ j → j < j1_0 → T.Visible (mkPt ai y1) (mkPt (σ₀.arrR in2L j) y2) →
        ∃ r, m0 ≤ r ∧ r < σ'.regN outCntReg ∧
          (σ'.arrN out1 r, σ'.arrN out2 r) = emitPairVal swapEmit b1 b2 i j) ∧
      (∀ r : Fin 32, r ≠ 16 → r ≠ 17 → r ≠ 19 → r ≠ 22 → r ≠ outCntReg → σ'.regN r = σ₀.regN r) ∧
      (∀ r : Fin 32, r ≠ 16 → r ≠ 17 → r ≠ 18 → σ'.regR r = σ₀.regR r) ∧
      σ'.arrR = σ₀.arrR ∧ σ'.highR = σ₀.highR ∧
      (∀ id : Fin 16, id ≠ out1 → id ≠ out2 →
        σ'.arrN id = σ₀.arrN id ∧ σ'.highN id = σ₀.highN id) ∧
      σ'.highN out1 ≤ max (σ₀.highN out1) (σ'.regN outCntReg) ∧
      σ'.highN out2 ≤ max (σ₀.highN out2) (σ'.regN outCntReg) ∧
      t + 85 * σ'.regN 22 + 40 * σ'.regN 16 ≤ 85 * j1_0 + 40 * k0 + 12 := by
  intro i j1_0 k0 b1 b2 m0 y1 y2 ai sl
  let cArr := σ₀.arrR in2L
  let Inv : RealRAMState → Prop := fun σ ↦
    let j1 := σ.regN 22
    let k1 := σ.regN 16
    let m := σ.regN outCntReg
    j1 ≤ j1_0 ∧ k1 ≤ k0 ∧ m0 ≤ m ∧
    (∀ jj, j1 ≤ jj → jj < j1_0 → sl ≤ cArr jj) ∧
    (k1 = k0 → σ.regN 17 = 0) ∧
    (k1 < k0 → σ.regN 17 = 1 ∧
      (∀ r : Fin (T.m + 1), k1 ≤ r.val → r.val < k0 →
        σ.regR 16 ≤ (T.ys r - y1) / (ai - T.xs r)) ∧
      (∃ r : Fin (T.m + 1), k1 ≤ r.val ∧ r.val < k0 ∧
        σ.regR 16 = (T.ys r - y1) / (ai - T.xs r))) ∧
    (∀ r : Fin (T.m + 1), k1 ≤ r.val → r.val < k0 →
      ∃ jj, j1 ≤ jj ∧ jj < j1_0 ∧ cArr jj < T.xs r) ∧
    (∀ r < m0, σ.arrN out1 r = σ₀.arrN out1 r ∧ σ.arrN out2 r = σ₀.arrN out2 r) ∧
    (∀ r, m0 ≤ r → r < m →
      ∃ jj, j1 ≤ jj ∧ jj < j1_0 ∧
        (σ.arrN out1 r, σ.arrN out2 r) = emitPairVal swapEmit b1 b2 i jj ∧
        T.Visible (mkPt ai y1) (mkPt (cArr jj) y2)) ∧
    (∀ r₁ r₂, m0 ≤ r₁ → r₁ < r₂ → r₂ < m →
      ∃ j₁ j₂, j1 ≤ j₂ ∧ j₂ < j₁ ∧ j₁ < j1_0 ∧
        (σ.arrN out1 r₁, σ.arrN out2 r₁) = emitPairVal swapEmit b1 b2 i j₁ ∧
        (σ.arrN out1 r₂, σ.arrN out2 r₂) = emitPairVal swapEmit b1 b2 i j₂) ∧
    (∀ jj, j1 ≤ jj → jj < j1_0 → T.Visible (mkPt ai y1) (mkPt (cArr jj) y2) →
      ∃ r, m0 ≤ r ∧ r < m ∧ (σ.arrN out1 r, σ.arrN out2 r) = emitPairVal swapEmit b1 b2 i jj) ∧
    (∀ r : Fin 32, r ≠ 16 → r ≠ 17 → r ≠ 19 → r ≠ 22 → r ≠ outCntReg → σ.regN r = σ₀.regN r) ∧
    (∀ r : Fin 32, r ≠ 16 → r ≠ 17 → r ≠ 18 → σ.regR r = σ₀.regR r) ∧
    σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧
    (∀ id : Fin 16, id ≠ out1 → id ≠ out2 →
      σ.arrN id = σ₀.arrN id ∧ σ.highN id = σ₀.highN id) ∧
    σ.highN out1 ≤ max (σ₀.highN out1) m ∧
    σ.highN out2 ≤ max (σ₀.highN out2) m
  obtain ⟨σ', t, he, hI, hcf, ht⟩ :=
    exec_while_potential (b := false)
      (c := .band (.nlt (.const 0) (.reg 22))
                  (.rle (.reg 20) (.load in2L (.sub (.reg 22) (.const 1)))))
      (body := seqList [
        .setN 19 (.sub (.reg 22) (.const 1)),
        .setR 17 (.load in2L (.reg 19)),
        slopeScanLeftLoop 16 17 19 y1Reg 17 16 18,
        Stmt.ifThen (.bor (.neq (.reg 17) (.const 0))
                          (.rle (.div (.sub (.reg y2Reg) (.reg y1Reg))
                                      (.sub (.reg 19) (.reg 17)))
                                (.reg 16)))
          (emitPairStmt 18 (some 19) base1Reg base2Reg swapEmit out1 out2 outCntReg),
        .setN 22 (.sub (.reg 22) (.const 1))
      ])
      Inv (fun σ ↦ σ.regN 22) (fun σ ↦ 85 * σ.regN 22 + 40 * σ.regN 16)
      (fun σ hI hct ↦ by
        obtain ⟨hj1le, hk1le, hmlo, hcle, hk_z, hk_pos, hk_prev,
          hkeep, hs_em, hord_em, hcomp_em, hN, hR, hAR, hHR, hAN, hH1, hH2⟩ := hI
        have hsl : σ.regR 20 = sl := hR 20 (by decide) (by decide) (by decide)
        have hcond : 0 < σ.regN 22 ∧ sl ≤ cArr (σ.regN 22 - 1) := by
          simp only [evalB_band, evalB_nlt, evalB_rle, evalN, evalR, hsl, hAR,
            Bool.and_eq_true] at hct
          exact ⟨of_decide_eq_true hct.1, of_decide_eq_true hct.2⟩
        let j1 := σ.regN 22
        let j := j1 - 1
        let m := σ.regN outCntReg
        let cj := cArr j
        let s_j := σ.writeRegN 19 j
        have he_j : Exec (b := false) (.setN 19 (.sub (.reg 22) (.const 1))) σ s_j 4 := .setN _ _ _
        let sa := s_j.writeRegR 17 cj
        have he_cj : Exec (b := false) (.setR 17 (.load in2L (.reg 19))) s_j sa 3 := by
          have hv : evalR (.load in2L (.reg 19)) s_j = cj := by
            simp [evalR, evalN, s_j, hAR, cj, cArr, j]
          dsimp only [sa]; rw [← hv]; exact .setR _ _ _
        have hTa : TerrainLoaded T sa :=
          ⟨by rw [show sa.regN 0 = σ.regN 0 from rfl,
                hN 0 (by decide) (by decide) (by decide) (by decide) houtC0.symm]; exact hT.1,
            fun r ↦ by rw [show sa.arrR = σ.arrR from rfl, hAR]; exact hT.2.1 r,
            fun r ↦ by rw [show sa.arrR = σ.arrR from rfl, hAR]; exact hT.2.2 r⟩
        have hai_a : sa.regR 19 = ai := by
          simp [sa, s_j, hR 19 (by decide) (by decide) (by decide), ai]
        have hy1_a : sa.regR y1Reg = y1 := by
          simp [sa, s_j, show y1Reg ≠ 17 by omega, hR y1Reg (by omega) (by omega) (by omega), y1]
        obtain ⟨sb, t_in, he_in, hb_le, hb_z, hb_pos, hb_gt, hb_le_tgt,
          hb_N, hb_R, hb_AR, hb_HR, hb_AN, hb_HN, ht_in⟩ :=
          exec_slopeScanLeftLoop T 16 17 19 y1Reg 17 16 18
            (by decide) (by decide) (by decide) (by omega) (by omega)
            (by decide) (by decide) (by decide)
            k0 sa hTa (by simp [sa, s_j, hk1le]) hk_le
            (by simpa [sa, s_j] using hk_z)
            (by rw [hai_a, hy1_a]; simpa [sa, s_j] using hk_pos)
            (fun r hr1 hr2 ↦ by
              obtain ⟨jj, hjj1, hjj2, hxr⟩ := hk_prev r (by simpa [sa, s_j] using hr1) hr2
              simp only [sa, RealRAMState.writeRegR_regR_self]
              exact (hc_mono j jj (by omega) hjj2).trans hxr)
        simp only [sa, s_j, hai_a, hy1_a, RealRAMState.writeRegR_regR_self,
          RealRAMState.writeRegR_regN,
          RealRAMState.writeRegN_regN_ne _ (by decide : (16 : Fin 32) ≠ 19)]
          at hb_le hb_pos hb_gt hb_le_tgt ht_in
        have hb_19 : sb.regN 19 = j := by rw [hb_N 19 (by decide) (by decide)]; simp [sa, s_j]
        have hb_22 : sb.regN 22 = j1 := by rw [hb_N 22 (by decide) (by decide)]; simp [sa, s_j, j1]
        have hb_m : sb.regN outCntReg = m := by
          rw [hb_N outCntReg (by omega) (by omega)]
          simp [sa, s_j, show outCntReg ≠ 19 by omega, m]
        have hb_18 : sb.regN 18 = i := by
          rw [hb_N 18 (by decide) (by decide)]
          simp [sa, s_j, hN 18 (by decide) (by decide) (by decide) (by decide) (by omega), i]
        have hb_b1 : sb.regN base1Reg = b1 := by
          rw [hb_N base1Reg (by omega) (by omega)]
          simp [sa, s_j, show base1Reg ≠ 19 by omega,
            hN base1Reg (by omega) (by omega) (by omega) (by omega) houtC_b1.symm, b1]
        have hb_b2 : sb.regN base2Reg = b2 := by
          rw [hb_N base2Reg (by omega) (by omega)]
          simp [sa, s_j, show base2Reg ≠ 19 by omega,
            hN base2Reg (by omega) (by omega) (by omega) (by omega) houtC_b2.symm, b2]
        have hb_ai : sb.regR 19 = ai := by rw [hb_R 19 (by decide) (by decide)]; exact hai_a
        have hb_cj : sb.regR 17 = cj := by rw [hb_R 17 (by decide) (by decide)]; simp [sa]
        have hb_y1 : sb.regR y1Reg = y1 := by rw [hb_R y1Reg (by omega) (by omega)]; exact hy1_a
        have hb_y2 : sb.regR y2Reg = y2 := by
          rw [hb_R y2Reg (by omega) (by omega)]
          simp [sa, s_j, show y2Reg ≠ 17 by omega, hR y2Reg (by omega) (by omega) (by omega), y2]
        have hknot_iff : ∀ r : Fin (T.m + 1),
            (cj < T.xs r ∧ T.xs r < ai) ↔ (sb.regN 16 ≤ r.val ∧ r.val < k0) := fun r ↦ by
          constructor
          · rintro ⟨h1, h2⟩; refine ⟨?_, ?_⟩
            · by_contra hlt; push Not at hlt; linarith [hb_le_tgt r hlt]
            · by_contra hge; push Not at hge; linarith [hk_all r hge]
          · rintro ⟨h1, h2⟩; exact ⟨hb_gt r h1 h2, hk_lt r h2⟩
        have hvis_iff : (sb.regN 17 = 0 ∨ (y2 - y1) / (ai - cj) ≤ sb.regR 16) ↔
            T.Visible (mkPt ai y1) (mkPt cj y2) := by
          rw [visible_slope_left_iff hai_reg (hc_reg j (by omega)) (hc_lt j (by omega))]
          constructor
          · intro hor r hr1 hr2
            obtain ⟨h1, h2⟩ := (hknot_iff r).mp ⟨hr1, hr2⟩
            obtain ⟨h17_1, hmin_le, _⟩ := hb_pos (by omega)
            exact (hor.resolve_left (by omega)).trans (hmin_le r h1 h2)
          · intro hall
            by_cases h0 : sb.regN 16 = k0
            · exact Or.inl (hb_z h0)
            · obtain ⟨_, _, ⟨r0, hr01, hr02, hr0_eq⟩⟩ := hb_pos (by omega)
              obtain ⟨h1, h2⟩ := (hknot_iff r0).mpr ⟨hr01, hr02⟩
              exact Or.inr (by rw [hr0_eq]; exact hall r0 h1 h2)
        let testCond : BExpr :=
          .bor (.neq (.reg 17) (.const 0))
               (.rle (.div (.sub (.reg y2Reg) (.reg y1Reg)) (.sub (.reg 19) (.reg 17))) (.reg 16))
        have hne16_o : (16 : Fin 32) ≠ outCntReg := by omega
        have hne17_o : (17 : Fin 32) ≠ outCntReg := by omega
        have hne22_o : (22 : Fin 32) ≠ outCntReg := by omega
        by_cases hpass : sb.regN 17 = 0 ∨ (y2 - y1) / (ai - cj) ≤ sb.regR 16
        · have hct_t : evalB testCond sb = true := by
            rcases hpass with h | h <;>
              simp [testCond, evalN, evalR, hb_y1, hb_y2, hb_cj, hb_ai, h]
          have hvis_j := hvis_iff.mp hpass
          obtain ⟨te, he_e, hte⟩ :=
            exec_emitPairStmt 18 (some 19) base1Reg base2Reg swapEmit out1 out2 outCntReg sb
          dsimp only at he_e
          rw [hb_m, hb_b1, hb_b2, hb_18, hb_19] at he_e
          let p := emitPairVal swapEmit b1 b2 i j
          let σw := ((sb.writeArrN out1 m p.1).writeArrN out2 m p.2).writeRegN outCntReg (m + 1)
          let σn := σw.writeRegN 22 j
          have he_dec : Exec (b := false) (.setN 22 (.sub (.reg 22) (.const 1))) σw σn 4 := by
            have hv : evalN (.sub (.reg 22) (.const 1)) σw = j := by
              simp [evalN, σw, hne22_o, hb_22, j]
            dsimp only [σn]; rw [← hv]; exact .setN _ _ _
          obtain ⟨hget_lt_b, hget_m⟩ := emitStep_arrN_read (σ := sb) (outCntReg := outCntReg)
            (stepReg := 22) (m := m) (stepVal := j) (p := p) hout12
          have hget_lt : ∀ r < m, (σn.arrN out1 r, σn.arrN out2 r) =
              (σ.arrN out1 r, σ.arrN out2 r) := fun r hr ↦ by
            simpa [σn, σw, hb_AN, sa, s_j, RealRAMState.writeRegR_arrN] using hget_lt_b r hr
          refine ⟨σn, _, .seq he_j (.seq he_cj (.seq he_in (.seq (.iteTrue hct_t he_e) he_dec))),
            ⟨by simp [σn, j]; omega, by simp [σn, σw, hne16_o]; omega,
              by simp [σn, σw, hne22_o.symm]; omega,
              fun jj h1 h2 ↦ by
                simp only [σn, RealRAMState.writeRegN_regN_self] at h1
                by_cases heq : jj = j
                · subst heq; exact hcond.2
                · exact hcle jj (by omega) h2,
              fun h ↦ by
                have h16 : σn.regN 16 = sb.regN 16 := by simp [σn, σw, hne16_o]
                have h17 : σn.regN 17 = sb.regN 17 := by simp [σn, σw, hne17_o]
                rw [h16] at h; rw [h17]; exact hb_z h,
              fun h ↦ by
                have h16 : σn.regN 16 = sb.regN 16 := by simp [σn, σw, hne16_o]
                have h17 : σn.regN 17 = sb.regN 17 := by simp [σn, σw, hne17_o]
                rw [h16] at h ⊢; rw [h17, show σn.regR 16 = sb.regR 16 from rfl]
                exact hb_pos h,
              fun r hr1 hr2 ↦ ⟨j, by simp [σn], by omega,
                hb_gt r (by simpa [σn, σw, hne16_o] using hr1) hr2⟩,
              fun r hr ↦ by
                have h1 := hget_lt r (hr.trans_le hmlo)
                exact ⟨(congrArg Prod.fst h1).trans (hkeep r hr).1,
                  (congrArg Prod.snd h1).trans (hkeep r hr).2⟩,
              fun r hr1 hr2 ↦ by
                simp only [σn, σw, RealRAMState.writeRegN_regN_ne _ hne22_o.symm,
                  RealRAMState.writeRegN_regN_self] at hr2 ⊢
                rcases Nat.lt_succ_iff_lt_or_eq.mp hr2 with hlt | rfl
                · rw [hget_lt r hlt]
                  obtain ⟨jj, h1, h2, heq, hv⟩ := hs_em r hr1 hlt
                  exact ⟨jj, by omega, h2, heq, hv⟩
                · rw [hget_m]; exact ⟨j, le_refl _, by omega, rfl, hvis_j⟩,
              fun r₁ r₂ hr1 h12 hr2 ↦ by
                simp only [σn, σw, RealRAMState.writeRegN_regN_ne _ hne22_o.symm,
                  RealRAMState.writeRegN_regN_self] at hr2 ⊢
                rcases Nat.lt_succ_iff_lt_or_eq.mp hr2 with hlt | rfl
                · rw [hget_lt r₁ (h12.trans hlt), hget_lt r₂ hlt]
                  obtain ⟨j₁, j₂, h1, h2, h3, e1, e2⟩ := hord_em r₁ r₂ hr1 h12 hlt
                  exact ⟨j₁, j₂, by omega, h2, h3, e1, e2⟩
                · rw [hget_lt r₁ h12, hget_m]
                  obtain ⟨j₁, h1, h2, e1, _⟩ := hs_em r₁ hr1 h12
                  exact ⟨j₁, j, le_refl _, by omega, h2, e1, rfl⟩,
              fun jj hj1 hj2 hv ↦ by
                simp only [σn, σw, RealRAMState.writeRegN_regN_ne _ hne22_o.symm,
                  RealRAMState.writeRegN_regN_self] at hj1 ⊢
                by_cases heq : jj = j
                · subst heq; exact ⟨m, hmlo, Nat.lt_succ_self m, hget_m⟩
                · obtain ⟨r, hr1, hr2, heq⟩ := hcomp_em jj (by omega) hj2 hv
                  exact ⟨r, hr1, Nat.lt_succ_of_lt hr2, by rw [hget_lt r hr2]; exact heq⟩,
              fun r h16 h17 h19 h22 ho ↦ by
                simp only [σn, σw, RealRAMState.writeRegN_regN_ne _ h22,
                  RealRAMState.writeRegN_regN_ne _ ho, RealRAMState.writeArrN_regN]
                rw [hb_N r h16 h17]; simp [sa, s_j, h19, hN r h16 h17 h19 h22 ho],
              fun r h16 h17 h18 ↦ by
                simp only [σn, σw, RealRAMState.writeRegN_regR, RealRAMState.writeArrN_regR]
                rw [hb_R r h16 h18]; simp [sa, s_j, h17, hR r h16 h17 h18],
              hb_AR.trans hAR, hb_HR.trans hHR,
              fun id h1 h2 ↦ ⟨funext fun z ↦ by
                simp only [σn, σw, RealRAMState.writeRegN_arrN,
                  RealRAMState.writeArrN_arrN_ne_id _ h2, RealRAMState.writeArrN_arrN_ne_id _ h1,
                  hb_AN, sa, s_j, RealRAMState.writeRegR_arrN]
                exact congrFun (hAN id h1 h2).1 z,
                by simp only [σn, σw, RealRAMState.writeRegN_highN,
                    RealRAMState.writeArrN_highN_ne _ h2, RealRAMState.writeArrN_highN_ne _ h1,
                    hb_HN, sa, s_j, RealRAMState.writeRegR_highN]
                   exact (hAN id h1 h2).2⟩,
              by simp only [σn, σw, RealRAMState.writeRegN_highN,
                  RealRAMState.writeRegN_regN_ne _ hne22_o.symm, RealRAMState.writeRegN_regN_self,
                  RealRAMState.writeArrN_highN_ne _ hout12, RealRAMState.writeArrN_highN_self,
                  hb_HN, sa, s_j, RealRAMState.writeRegR_highN]
                 exact max_le (hH1.trans (max_le_max_left _ (Nat.le_succ m))) (le_max_right _ _),
              by simp only [σn, σw, RealRAMState.writeRegN_highN,
                  RealRAMState.writeRegN_regN_ne _ hne22_o.symm, RealRAMState.writeRegN_regN_self,
                  RealRAMState.writeArrN_highN_self,
                  RealRAMState.writeArrN_highN_ne _ hout12.symm,
                  hb_HN, sa, s_j, RealRAMState.writeRegR_highN]
                 exact max_le (hH2.trans (max_le_max_left _ (Nat.le_succ m))) (le_max_right _ _)⟩,
            by simp [σn, j]; omega, ?_⟩
          simp only [costB_band, costB_nlt, costB_rle, costB_bor, costB_neq, costR, costN, σn, σw,
            RealRAMState.writeRegN_regN_self,
            RealRAMState.writeRegN_regN_ne _ (by decide : (16 : Fin 32) ≠ 22),
            RealRAMState.writeRegN_regN_ne _ hne16_o, RealRAMState.writeArrN_regN]
          omega
        · push Not at hpass
          have hcf_t : evalB testCond sb = false := by
            have h1 : ¬ sb.regN 17 = 0 := hpass.1
            have h2 : ¬ (y2 - y1) / (ai - cj) ≤ sb.regR 16 := not_le.mpr hpass.2
            simp [testCond, evalN, evalR, hb_y1, hb_y2, hb_cj, hb_ai, h1, h2]
          have hnvis_j : ¬ T.Visible (mkPt ai y1) (mkPt cj y2) := fun hv ↦ by
            rcases hvis_iff.mpr hv with h1 | h2
            · exact hpass.1 h1
            · linarith [hpass.2]
          let σn := sb.writeRegN 22 j
          have he_dec : Exec (b := false) (.setN 22 (.sub (.reg 22) (.const 1))) sb σn 4 := by
            have hv : evalN (.sub (.reg 22) (.const 1)) sb = j := by simp [evalN, hb_22, j]
            dsimp only [σn]; rw [← hv]; exact .setN _ _ _
          refine ⟨σn, _,
            .seq he_j (.seq he_cj (.seq he_in (.seq (.iteFalse hcf_t (.skip sb)) he_dec))),
            ⟨by simp [σn, j]; omega, by simp [σn]; omega,
              by simp only [σn, RealRAMState.writeRegN_regN_ne _ hne22_o.symm, hb_m]; exact hmlo,
              fun jj h1 h2 ↦ by
                simp only [σn, RealRAMState.writeRegN_regN_self] at h1
                by_cases heq : jj = j
                · subst heq; exact hcond.2
                · exact hcle jj (by omega) h2,
              by simpa [σn] using hb_z, by simpa [σn] using hb_pos,
              fun r hr1 hr2 ↦ ⟨j, by simp [σn], by omega, hb_gt r (by simpa [σn] using hr1) hr2⟩,
              fun r hr ↦ by
                simp only [σn, RealRAMState.writeRegN_arrN, hb_AN, sa, s_j,
                  RealRAMState.writeRegR_arrN]
                exact hkeep r hr,
              fun r hr1 hr2 ↦ by
                simp only [σn, RealRAMState.writeRegN_regN_ne _ hne22_o.symm, hb_m,
                  RealRAMState.writeRegN_regN_self, RealRAMState.writeRegN_arrN, hb_AN, sa, s_j,
                  RealRAMState.writeRegR_arrN] at hr2 ⊢
                obtain ⟨jj, h1, h2, heq, hv⟩ := hs_em r hr1 hr2
                exact ⟨jj, by omega, h2, heq, hv⟩,
              fun r₁ r₂ hr1 h12 hr2 ↦ by
                simp only [σn, RealRAMState.writeRegN_regN_ne _ hne22_o.symm, hb_m,
                  RealRAMState.writeRegN_regN_self, RealRAMState.writeRegN_arrN, hb_AN, sa, s_j,
                  RealRAMState.writeRegR_arrN] at hr2 ⊢
                obtain ⟨j₁, j₂, h1, h2, h3, e1, e2⟩ := hord_em r₁ r₂ hr1 h12 hr2
                exact ⟨j₁, j₂, by omega, h2, h3, e1, e2⟩,
              fun jj hj1 hj2 hv ↦ by
                simp only [σn, RealRAMState.writeRegN_regN_ne _ hne22_o.symm, hb_m,
                  RealRAMState.writeRegN_regN_self, RealRAMState.writeRegN_arrN, hb_AN, sa, s_j,
                  RealRAMState.writeRegR_arrN] at hj1 ⊢
                by_cases heq : jj = j
                · subst heq; exact (hnvis_j hv).elim
                · exact hcomp_em jj (by omega) hj2 hv,
              fun r h16 h17 h19 h22 ho ↦ by
                simp only [σn, RealRAMState.writeRegN_regN_ne _ h22]
                rw [hb_N r h16 h17]; simp [sa, s_j, h19, hN r h16 h17 h19 h22 ho],
              fun r h16 h17 h18 ↦ by
                simp only [σn, RealRAMState.writeRegN_regR]
                rw [hb_R r h16 h18]; simp [sa, s_j, h17, hR r h16 h17 h18],
              hb_AR.trans hAR, hb_HR.trans hHR,
              fun id h1 h2 ↦ by
                simp only [σn, RealRAMState.writeRegN_arrN, RealRAMState.writeRegN_highN,
                  hb_AN, hb_HN, sa, s_j, RealRAMState.writeRegR_arrN, RealRAMState.writeRegR_highN]
                exact hAN id h1 h2,
              by simp only [σn, RealRAMState.writeRegN_highN,
                  RealRAMState.writeRegN_regN_ne _ hne22_o.symm, hb_m, hb_HN, sa, s_j,
                  RealRAMState.writeRegR_highN]; exact hH1,
              by simp only [σn, RealRAMState.writeRegN_highN,
                  RealRAMState.writeRegN_regN_ne _ hne22_o.symm, hb_m, hb_HN, sa, s_j,
                  RealRAMState.writeRegR_highN]; exact hH2⟩,
            by simp [σn, j]; omega, ?_⟩
          simp only [costB_band, costB_nlt, costB_rle, costB_bor, costB_neq, costR, costN, σn,
            RealRAMState.writeRegN_regN_self,
            RealRAMState.writeRegN_regN_ne _ (by decide : (16 : Fin 32) ≠ 22)]
          omega)
      σ₀ ⟨le_refl _, le_refl _, le_refl _, fun _ h1 h2 ↦ by omega,
        fun _ ↦ hk_z0, fun h ↦ by omega, fun _ h1 h2 ↦ by omega,
        fun _ _ ↦ ⟨rfl, rfl⟩, fun _ h1 h2 ↦ by omega, fun _ _ _ h12 h2 ↦ by omega,
        fun _ h1 h2 ↦ by omega, fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, rfl, rfl,
        fun _ _ _ ↦ ⟨rfl, rfl⟩, le_max_left _ _, le_max_left _ _⟩
  obtain ⟨hj1le, hk1le, hmlo, hcle, _, _, hk_prev,
    hkeep, hs_em, hord_em, hcomp_em, hN, hR, hAR, hHR, hAN, hH1, hH2⟩ := hI
  have hlt_end : 0 < σ'.regN 22 → cArr (σ'.regN 22 - 1) < sl := fun hpos ↦ by
    by_contra hge; push Not at hge
    have hsl : σ'.regR 20 = sl := hR 20 (by decide) (by decide) (by decide)
    simp [evalN, evalR, hsl, hAR, hpos, hge, cArr] at hcf
  have hxs_ge : ∀ r : Fin (T.m + 1), σ'.regN 16 ≤ r.val → min ai sl ≤ T.xs r := fun r hr ↦ by
    by_cases hge0 : k0 ≤ r.val
    · exact (min_le_left _ _).trans (hk_all r hge0)
    · obtain ⟨jj, hj1, hj2, hxr⟩ := hk_prev r hr (not_le.mp hge0)
      exact (min_le_right _ _).trans ((hcle jj hj1 hj2).trans hxr.le)
  simp only [costB_band, costB_nlt, costB_rle, costN, costR] at ht
  exact ⟨σ', t, he, hj1le, hk1le, hmlo, hcle, hlt_end, hxs_ge,
    hkeep, hs_em, hord_em, hcomp_em, hN, hR, hAR, hHR, hAN, hH1, hH2,
    by dsimp only [j1_0, k0] at ht ⊢; omega⟩

end Papers.arxiv_2206_02396
