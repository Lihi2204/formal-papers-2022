module

/-
Source paper attribution (adapted work):
- Title: "The H(n)-move is an unknotting operation for virtual and welded links"
- Creators: Danish Ali, Zhiqing Yang, Abid Hussain, Mohd Ibrahim Sheikh
- Source: arXiv:2211.00459 (v2), https://arxiv.org/abs/2211.00459,
  DOI: 10.1142/S021821652350061X
- Copyright © 2022–2025 Danish Ali, Zhiqing Yang, Abid Hussain, Mohd Ibrahim Sheikh.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- Disclaimer of warranties: Provided without warranties as stated in Section 5 of CC BY 4.0.
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement: Neither the authors nor any licensor endorses this adaptation.
-/

public import Papers.arxiv_2211_00459.StepUpRealization

/-!
# Crossing Virtualization Invariance and Self-Loop `VR1` Reductions

This module establishes the foundational invariance and degenerate-slot reduction lemmas for
crossing virtualization (`Oriented.virtualizeCrossing`), reused by both Lemma 2.2
(`LinkVirtualization`) and Lemma 2.1 (`KnotVirtualization`):

1. **Invariance of `Oriented.virtualizeCrossing`** under half-edge relabelling, crossing swap to
   `Fin.last n`, and orientation reversal of crossing-free circles under generalized Reidemeister
   moves (`adjoinCircle o` vs `adjoinCircle (!o)`).
2. **Cycle orientation invariance**: `D.orientation` is constant on each `componentPerm`-cycle.
3. **Self-loop reduction (`virtualReidemeisterEquiv_virtualizeCrossing_last_of_adjSelfEdge`)**:
   when any two incident half-edges of crossing `Fin.last n` are paired in `D.edgePair`
   (excluding the 2-component virtual Hopf link `0 ↔ 2 ∧ 1 ↔ 3`),
   `virtualizeCrossing D (Fin.last n)` is realized directly by generalized Reidemeister moves
   (`VR1`).

## Main declarations

* `Oriented.virtualizeCrossing_relabel_halfEdge`, `Oriented.virtualizeCrossing_relabel_swap_last`,
  `Oriented.virtualReidemeisterEquiv_adjoinCircle_not`,
  `Oriented.virtualReidemeisterEquiv_adjoinCircle_true`,
  `Oriented.virtualReidemeisterEquiv_of_toPDCode_eq_orientation_eq`.
* `Oriented.orientation_componentPerm`, `Oriented.orientation_eq_of_sameCycle_componentPerm`.
* `Oriented.virtualReidemeisterEquiv_virtualizeCrossing_last_of_adjSelfEdge`.
-/

public section

namespace Papers.arxiv_2211_00459

open TauCeti Equiv Equiv.Perm

namespace Oriented

open TauCeti.OrientedPDCode Unoriented

/-! ### Invariance of crossing virtualization under relabelling and circle orientation flip -/

/-- Relabelling half-edges to position order commutes with oriented crossing virtualization. -/
theorem virtualizeCrossing_relabel_halfEdge {n : ℕ} (D : OrientedPDCode (n + 1))
    (c : Fin (n + 1)) :
    virtualizeCrossing (D.relabel D.halfEdge.symm (Equiv.refl (Fin (n + 1)))) c =
      virtualizeCrossing D c := by
  set D' := D.relabel D.halfEdge.symm (Equiv.refl (Fin (n + 1)))
  have hslot : virtSlotEquiv D'.toPDCode c =
      (virtSlotEquiv D.toPDCode c).trans D.halfEdge.symm := by
    ext x; rcases x with y | k
    · obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective y
      rw [virtSlotEquiv_inl, Equiv.trans_apply, virtSlotEquiv_inl]
      simp [D', PDCode.crossing_apply]
    · rw [virtSlotEquiv_inr, Equiv.trans_apply, virtSlotEquiv_inr]
      simp [D', PDCode.crossing_apply]
  have hmatch : virtSlotMatching D'.toPDCode c = virtSlotMatching D.toPDCode c := by
    apply Subtype.ext; ext x
    rw [virtSlotMatching_val, virtSlotMatching_val, hslot]
    simp [D']
  have hpinch1 : virtPinchedOnce D'.toPDCode c = virtPinchedOnce D.toPDCode c := by
    rw [virtPinchedOnce_def, virtPinchedOnce_def, hmatch]
  have hpd : (virtualizeCrossing D' c).toPDCode = (virtualizeCrossing D c).toPDCode := by
    have hD'pd : D'.toPDCode =
        D.toPDCode.relabel D.toPDCode.halfEdge.symm (Equiv.refl (Fin (n + 1))) := by
      dsimp only [D']; rw [relabel_toPDCode]
    rw [toPDCode_virtualizeCrossing, toPDCode_virtualizeCrossing, hD'pd]
    exact Unoriented.virtualizeCrossing_relabel_halfEdge D.toPDCode c
  apply OrientedPDCode.ext hpd
  · funext x
    rw [orientation_virtualizeCrossing, orientation_virtualizeCrossing, hslot]
    simp [D']
  · rw [crossinglessComponents_virtualizeCrossing, crossinglessComponents_virtualizeCrossing,
      hmatch, hpinch1]
    have hc0 : D'.crossing c 0 = D.halfEdge.symm (D.crossing c 0) := by
      simp [D', PDCode.crossing_apply]
    have hc1 : D'.crossing c 1 = D.halfEdge.symm (D.crossing c 1) := by
      simp [D', PDCode.crossing_apply]
    rw [hc0, hc1]
    simp [D']

/-- Swapping crossing `c` with `Fin.last n` commutes with `virtualizeCrossing` up to relabelling. -/
theorem virtualizeCrossing_relabel_swap_last {n : ℕ} (D : OrientedPDCode (n + 1))
    (c : Fin (n + 1)) :
    VirtualReidemeisterEquiv
      (virtualizeCrossing (D.relabel (Equiv.refl _) (Equiv.swap c (Fin.last n))) (Fin.last n))
      (virtualizeCrossing D c) := by
  let sw : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap c (Fin.last n)
  let D₁ := D.relabel (Equiv.refl _) sw
  have hsw_last : sw c = Fin.last n := Equiv.swap_apply_left c (Fin.last n)
  have hsw_ne (i : Fin n) : sw (c.succAbove i) ≠ Fin.last n := fun hc ↦
    c.succAbove_ne i (sw.injective (hc.trans hsw_last.symm))
  have hsw_symm_ne (j : Fin n) : sw.symm (Fin.castSucc j) ≠ c := fun hc ↦
    Fin.castSucc_ne_last j
      (sw.symm.injective (hc.trans (Equiv.swap_apply_right c (Fin.last n)).symm))
  let cross : Fin n ≃ Fin n :=
    { toFun i := ⟨(sw (c.succAbove i)).val, by
        have hlt := (sw (c.succAbove i)).isLt
        have hne := Fin.val_ne_of_ne (hsw_ne i)
        simp only [Fin.val_last] at hne
        omega⟩
      invFun j := if h : (sw.symm (Fin.castSucc j)).val < c.val then
        ⟨(sw.symm (Fin.castSucc j)).val, by omega⟩
      else
        ⟨(sw.symm (Fin.castSucc j)).val - 1, by
          have hlt := (sw.symm (Fin.castSucc j)).isLt
          have hne := Fin.val_ne_of_ne (hsw_symm_ne j)
          omega⟩
      left_inv i := by
        have h1 : sw.symm (Fin.castSucc ⟨(sw (c.succAbove i)).val, by
            have hlt := (sw (c.succAbove i)).isLt
            have hne := Fin.val_ne_of_ne (hsw_ne i)
            simp only [Fin.val_last] at hne
            omega⟩) = c.succAbove i := by
          have hcast : (Fin.castSucc ⟨(sw (c.succAbove i)).val, by
              have hlt := (sw (c.succAbove i)).isLt
              have hne := Fin.val_ne_of_ne (hsw_ne i)
              simp only [Fin.val_last] at hne
              omega⟩ : Fin (n + 1)) = sw (c.succAbove i) := by
            ext; rfl
          rw [hcast, Equiv.symm_apply_apply]
        dsimp only
        simp only [h1]
        ext
        by_cases hlt : i.castSucc < c
        · simp only [Fin.succAbove_of_castSucc_lt c i hlt, Fin.val_castSucc]
          have hlt' : i.val < c.val := hlt
          simp [hlt']
        · simp only [Fin.succAbove_of_le_castSucc c i (not_lt.mp hlt), Fin.val_succ]
          have hge' : ¬ i.val + 1 < c.val := by
            have : c.val ≤ i.val := not_lt.mp hlt
            omega
          simp [hge']
      right_inv j := by
        have hsucc : c.succAbove
            (if h : (sw.symm (Fin.castSucc j)).val < c.val then
              ⟨(sw.symm (Fin.castSucc j)).val, by omega⟩
            else
              ⟨(sw.symm (Fin.castSucc j)).val - 1, by
                have hlt := (sw.symm (Fin.castSucc j)).isLt
                have hne := Fin.val_ne_of_ne (hsw_symm_ne j)
                omega⟩) = sw.symm (Fin.castSucc j) := by
          split_ifs with h
          · ext
            rw [Fin.succAbove_of_castSucc_lt c ⟨(sw.symm (Fin.castSucc j)).val, by omega⟩ h,
              Fin.val_castSucc]
          · have hge : c ≤ (⟨(sw.symm (Fin.castSucc j)).val - 1, by
                have hlt := (sw.symm (Fin.castSucc j)).isLt
                have hne := Fin.val_ne_of_ne (hsw_symm_ne j)
                omega⟩ : Fin n).castSucc := by
              change c.val ≤ (sw.symm (Fin.castSucc j)).val - 1
              have hne := Fin.val_ne_of_ne (hsw_symm_ne j)
              omega
            ext
            rw [Fin.succAbove_of_le_castSucc c _ hge, Fin.val_succ]
            have hne := Fin.val_ne_of_ne (hsw_symm_ne j)
            dsimp only
            omega
        dsimp only
        ext
        simp only [hsucc, Equiv.apply_symm_apply, Fin.val_castSucc] }
  have hcross_spec (i : Fin n) :
      (Fin.last n).succAbove (cross i) = sw (c.succAbove i) := by
    rw [Fin.succAbove_last]
    ext
    rfl
  have hcross_symm (i : Fin n) :
      c.succAbove (cross.symm i) = sw.symm ((Fin.last n).succAbove i) := by
    rw [Fin.succAbove_last]
    simp only [cross, Equiv.coe_fn_symm_mk]
    split_ifs with h
    · ext
      rw [Fin.succAbove_of_castSucc_lt c ⟨(sw.symm (Fin.castSucc i)).val, by omega⟩ h,
        Fin.val_castSucc]
    · have hge : c ≤ (⟨(sw.symm (Fin.castSucc i)).val - 1, by
          have hlt := (sw.symm (Fin.castSucc i)).isLt
          have hne := Fin.val_ne_of_ne (hsw_symm_ne i)
          omega⟩ : Fin n).castSucc := by
        change c.val ≤ (sw.symm (Fin.castSucc i)).val - 1
        have hne := Fin.val_ne_of_ne (hsw_symm_ne i)
        omega
      ext
      rw [Fin.succAbove_of_le_castSucc c _ hge, Fin.val_succ]
      have hne := Fin.val_ne_of_ne (hsw_symm_ne i)
      dsimp only
      omega
  let half : Fin (4 * n) ≃ Fin (4 * n) := PDCode.crossingBlockEquiv cross
  suffices h : virtualizeCrossing D₁ (Fin.last n) =
      (virtualizeCrossing D c).relabel half cross by
    rw [h]
    exact (virtualReidemeisterEquiv_def _ _).mpr (Relation.EqvGen.symm _ _
      (Relation.EqvGen.rel _ _ (.relabel (virtualizeCrossing D c) half cross)))
  set eSum : (Fin (4 * n) ⊕ Fin 4) ≃ (Fin (4 * n) ⊕ Fin 4) :=
    Equiv.sumCongr half (Equiv.refl (Fin 4))
  have he0 : eSum (.inr 0) = .inr 0 := by simp [eSum]
  have he1 : eSum (.inr 1) = .inr 1 := by simp [eSum]
  have he2 : eSum (.inr 2) = .inr 2 := by simp [eSum]
  have he3 : eSum (.inr 3) = .inr 3 := by simp [eSum]
  have he0_symm : eSum.symm (.inr 0) = .inr 0 := by simp [eSum]
  have he1_symm : eSum.symm (.inr 1) = .inr 1 := by simp [eSum]
  have he2_symm : eSum.symm (.inr 2) = .inr 2 := by simp [eSum]
  have he3_symm : eSum.symm (.inr 3) = .inr 3 := by simp [eSum]
  have hslot : virtSlotEquiv D₁.toPDCode (Fin.last n) =
      eSum.symm.trans (virtSlotEquiv D.toPDCode c) := by
    ext x; rcases x with y | k
    · obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective y
      rw [virtSlotEquiv_inl, Equiv.trans_apply]
      have hsub : eSum.symm (.inl (PDCode.crossingSlotEquiv n (i, s))) =
          .inl (PDCode.crossingSlotEquiv n (cross.symm i, s)) := by
        simp [eSum, half, PDCode.crossingBlockEquiv_symm]
      rw [hsub, virtSlotEquiv_inl]
      dsimp only [D₁]
      rw [relabel_toPDCode, PDCode.crossing_relabel]
      simp [hcross_symm]
    · rw [virtSlotEquiv_inr, Equiv.trans_apply]
      have hsub : eSum.symm (.inr k) = .inr k := by simp [eSum]
      rw [hsub, virtSlotEquiv_inr]
      dsimp only [D₁]
      rw [relabel_toPDCode, PDCode.crossing_relabel]
      simp [sw]
  have hmatch : ∀ u, (virtSlotMatching D₁.toPDCode (Fin.last n)).val u =
      eSum ((virtSlotMatching D.toPDCode c).val (eSum.symm u)) := fun u ↦ by
    rw [virtSlotMatching_val, virtSlotMatching_val, hslot]
    simp [D₁, eSum]
  have hrec_conj : ∀ (m₁ m₂ : PerfectMatching (Fin (4 * n) ⊕ Fin 4))
      (a b : Fin (4 * n) ⊕ Fin 4), b ≠ a →
      (∀ u, m₁.val u = eSum (m₂.val (eSum.symm u))) →
      eSum a = a → eSum b = b → eSum.symm a = a → eSum.symm b = b →
      ∀ u, (m₁.reconnect a b).val u = eSum ((m₂.reconnect a b).val (eSum.symm u)) := by
    intro m₁ m₂ a b hba hm ha hb ha' hb' u
    rcases eq_or_ne u a with rfl | hua
    · rw [PerfectMatching.reconnect_val_self hba, ha', PerfectMatching.reconnect_val_self hba, hb]
    rcases eq_or_ne u b with rfl | hub
    · rw [PerfectMatching.reconnect_val_right hba, hb', PerfectMatching.reconnect_val_right hba, ha]
    have heua : eSum.symm u ≠ a := fun hc ↦ hua (eSum.symm.injective (hc.trans ha'.symm))
    have heub : eSum.symm u ≠ b := fun hc ↦ hub (eSum.symm.injective (hc.trans hb'.symm))
    by_cases hma : m₂.val (eSum.symm u) = a
    · have hua_m : m₁.val u = a := (hm u).trans ((congrArg eSum hma).trans ha)
      have hinv1 : u = m₁.val a := (m₁.apply_apply u).symm.trans (congrArg m₁.val hua_m)
      have hinv2 : eSum.symm u = m₂.val a :=
        (m₂.apply_apply (eSum.symm u)).symm.trans (congrArg m₂.val hma)
      conv_lhs => rw [hinv1]
      conv_rhs => rw [hinv2]
      rw [PerfectMatching.reconnect_val_val_self hba,
        PerfectMatching.reconnect_val_val_self hba, hm, hb']
    by_cases hmb : m₂.val (eSum.symm u) = b
    · have hub_m : m₁.val u = b := (hm u).trans ((congrArg eSum hmb).trans hb)
      have hinv1 : u = m₁.val b := (m₁.apply_apply u).symm.trans (congrArg m₁.val hub_m)
      have hinv2 : eSum.symm u = m₂.val b :=
        (m₂.apply_apply (eSum.symm u)).symm.trans (congrArg m₂.val hmb)
      conv_lhs => rw [hinv1]
      conv_rhs => rw [hinv2]
      rw [PerfectMatching.reconnect_val_val_right hba,
        PerfectMatching.reconnect_val_val_right hba, hm, ha']
    · have hma' : u ≠ m₁.val a := fun hc ↦ by
        have hc' := congrArg m₁.val hc; rw [m₁.apply_apply] at hc'
        exact hma (eSum.injective ((hm u).symm.trans (hc'.trans ha.symm)))
      have hmb' : u ≠ m₁.val b := fun hc ↦ by
        have hc' := congrArg m₁.val hc; rw [m₁.apply_apply] at hc'
        exact hmb (eSum.injective ((hm u).symm.trans (hc'.trans hb.symm)))
      have heua' : eSum.symm u ≠ m₂.val a := fun hc ↦ by
        have hc' := congrArg m₂.val hc; rw [m₂.apply_apply] at hc'; exact hma hc'
      have heub' : eSum.symm u ≠ m₂.val b := fun hc ↦ by
        have hc' := congrArg m₂.val hc; rw [m₂.apply_apply] at hc'; exact hmb hc'
      rw [PerfectMatching.reconnect_val_of_ne hua hub hma' hmb',
        PerfectMatching.reconnect_val_of_ne heua heub heua' heub', hm]
  have hpinch1 : ∀ u, (virtPinchedOnce D₁.toPDCode (Fin.last n)).val u =
      eSum ((virtPinchedOnce D.toPDCode c).val (eSum.symm u)) := by
    rw [virtPinchedOnce_def, virtPinchedOnce_def]
    exact hrec_conj _ _ (.inr 0) (.inr 2) (Sum.inr_injective.ne (by decide))
      hmatch he0 he2 he0_symm he2_symm
  have hpinch2 : ∀ u, (virtPinchedTwice D₁.toPDCode (Fin.last n)).val u =
      eSum ((virtPinchedTwice D.toPDCode c).val (eSum.symm u)) := by
    rw [virtPinchedTwice_def, virtPinchedTwice_def]
    exact hrec_conj _ _ (.inr 1) (.inr 3) (Sum.inr_injective.ne (by decide))
      hpinch1 he1 he3 he1_symm he3_symm
  have hloop02 : (virtSlotMatching D₁.toPDCode (Fin.last n)).val (.inr 0) = .inr 2 ↔
      (virtSlotMatching D.toPDCode c).val (.inr 0) = .inr 2 := by
    have h : eSum ((virtSlotMatching D.toPDCode c).val (.inr 0)) = eSum (.inr 2) ↔
        (virtSlotMatching D.toPDCode c).val (.inr 0) = .inr 2 := eSum.injective.eq_iff
    rw [he2] at h
    rw [hmatch, he0_symm]
    exact h
  have hloop13 : (virtPinchedOnce D₁.toPDCode (Fin.last n)).val (.inr 1) = .inr 3 ↔
      (virtPinchedOnce D.toPDCode c).val (.inr 1) = .inr 3 := by
    have h : eSum ((virtPinchedOnce D.toPDCode c).val (.inr 1)) = eSum (.inr 3) ↔
        (virtPinchedOnce D.toPDCode c).val (.inr 1) = .inr 3 := eSum.injective.eq_iff
    rw [he3] at h
    rw [hpinch1, he1_symm]
    exact h
  have hpd : (virtualizeCrossing D₁ (Fin.last n)).toPDCode =
      ((virtualizeCrossing D c).relabel half cross).toPDCode := by
    refine PDCode.ext ?_ ?_ ?_ (funext fun i ↦ ?_)
    · ext z
      obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective z
      rw [← PDCode.crossing_apply, ← PDCode.crossing_apply, relabel_toPDCode,
        PDCode.crossing_relabel, toPDCode_virtualizeCrossing, toPDCode_virtualizeCrossing]
      simp [Unoriented.virtualizeCrossing_halfEdge, half]
    · refine Subtype.ext (Equiv.ext fun x ↦ ?_)
      apply Sum.inl_injective (β := Fin 4)
      rw [relabel_toPDCode, PDCode.relabel_edgePair, PerfectMatching.congr_val]
      change Sum.inl ((virtualizeCrossing D₁ (Fin.last n)).toPDCode.edgePair.val x) =
        Sum.inl (half ((virtualizeCrossing D c).toPDCode.edgePair.val (half.symm x)))
      rw [toPDCode_virtualizeCrossing, toPDCode_virtualizeCrossing]
      have hinl1 :
          Sum.inl ((Unoriented.virtualizeCrossing D₁.toPDCode (Fin.last n)).edgePair.val x) =
            (virtPinchedTwice D₁.toPDCode (Fin.last n)).val (.inl x) := by
        rw [virtPinchedTwice_val, Perm.sumCongr_apply, Sum.map_inl]
      have hinl2 :
          Sum.inl
              ((Unoriented.virtualizeCrossing D.toPDCode c).edgePair.val (half.symm x)) =
            (virtPinchedTwice D.toPDCode c).val (.inl (half.symm x)) := by
        rw [virtPinchedTwice_val, Perm.sumCongr_apply, Sum.map_inl]
      have he_inl : eSum.symm (.inl x) = .inl (half.symm x) := by simp [eSum]
      rw [hinl1, hpinch2, he_inl, ← hinl2]
      simp only [eSum, Equiv.sumCongr_apply, Sum.map_inl]
    · simp only [relabel_toPDCode, PDCode.relabel_crossinglessComponentCount,
        toPDCode_virtualizeCrossing, Unoriented.virtualizeCrossing_crossinglessComponentCount]
      have hcc : D₁.crossinglessComponentCount = D.crossinglessComponentCount := by
        dsimp only [D₁]; simp
      rw [hcc]
      congr 1
      rw [detachedVirtualCircleCount_def, detachedVirtualCircleCount_def]
      simp only [hloop02, hloop13]
    · simp only [relabel_toPDCode, PDCode.relabel_overPair, toPDCode_virtualizeCrossing,
        Unoriented.virtualizeCrossing_overPair]
      simp [D₁, hcross_symm]
  apply OrientedPDCode.ext hpd
  · funext x
    rw [relabel_orientation, orientation_virtualizeCrossing, orientation_virtualizeCrossing, hslot,
      Equiv.trans_apply]
    have he_inl : eSum.symm (.inl x) = .inl (half.symm x) := by simp [eSum]
    rw [he_inl]
    simp [D₁, relabel_orientation]
  · rw [relabel_crossinglessComponents, crossinglessComponents_virtualizeCrossing,
      crossinglessComponents_virtualizeCrossing]
    have hc0 : D₁.crossing (Fin.last n) 0 = D.crossing c 0 := by
      dsimp only [D₁]; rw [relabel_toPDCode, PDCode.crossing_relabel]; simp [sw]
    have hc1 : D₁.crossing (Fin.last n) 1 = D.crossing c 1 := by
      dsimp only [D₁]; rw [relabel_toPDCode, PDCode.crossing_relabel]; simp [sw]
    have hcc : D₁.crossinglessComponents = D.crossinglessComponents := by
      dsimp only [D₁]; simp
    have hori0 : D₁.orientation (D.crossing c 0) = D.orientation (D.crossing c 0) := by
      simp [D₁, relabel_orientation]
    have hori1 : D₁.orientation (D.crossing c 1) = D.orientation (D.crossing c 1) := by
      simp [D₁, relabel_orientation]
    simp only [hloop02, hloop13, hc0, hc1, hcc, hori0, hori1]

/-- Reversing the orientation of a crossing-free circle is a generalized Reidemeister move
sequence (inherited from classical Reidemeister equivalence). -/
theorem virtualReidemeisterEquiv_adjoinCircle_not {n : ℕ} (D : OrientedPDCode n) (o : Bool) :
    VirtualReidemeisterEquiv (D.adjoinCircle o) (D.adjoinCircle (!o)) :=
  Oriented.ReidemeisterEquiv.toVirtualReidemeisterEquiv
    (TauCeti.OrientedPDCode.reidemeisterEquiv_adjoinCircle_not D o)

/-- Any crossing-free circle can be normalized to orientation `true` under
`VirtualReidemeisterEquiv`. -/
theorem virtualReidemeisterEquiv_adjoinCircle_true {n : ℕ} (D : OrientedPDCode n) (o : Bool) :
    VirtualReidemeisterEquiv (D.adjoinCircle o) (D.adjoinCircle true) := by
  cases o with
  | false => exact virtualReidemeisterEquiv_adjoinCircle_not D false
  | true => exact VirtualReidemeisterEquiv.refl _

/-- Two oriented diagram codes with the same underlying unoriented code and half-edge orientations
(hence the same number of crossingless circles, up to circle orientation) are generalized
Reidemeister equivalent. -/
theorem virtualReidemeisterEquiv_of_toPDCode_eq_orientation_eq {n : ℕ}
    {D₁ D₂ : OrientedPDCode n} (hpd : D₁.toPDCode = D₂.toPDCode)
    (hori : D₁.orientation = D₂.orientation) : VirtualReidemeisterEquiv D₁ D₂ := by
  let strip (A : OrientedPDCode n) : OrientedPDCode n :=
    { toPDCode := A.toPDCode
      orientation := A.orientation
      orientation_edgePair := A.orientation_edgePair
      orientation_oppositeCrossingSlot := A.orientation_oppositeCrossingSlot
      crossinglessComponents := Multiset.replicate A.crossinglessComponentCount true
      card_crossinglessComponents := by simp }
  have hnorm : ∀ (m : ℕ) (A : OrientedPDCode n), A.crossinglessComponents.count false = m →
      VirtualReidemeisterEquiv A (strip A) := by
    intro m
    induction m with
    | zero =>
      intro A hm
      have hrep : A.crossinglessComponents =
          Multiset.replicate A.crossinglessComponentCount true := by
        rw [← A.card_crossinglessComponents]
        apply Multiset.eq_replicate.mpr
        refine ⟨rfl, fun b hb ↦ ?_⟩
        cases b with
        | true => rfl
        | false => exact absurd (Multiset.count_pos.mpr hb) (by omega)
      have heq : A = strip A := OrientedPDCode.ext rfl rfl hrep
      rw [heq]
    | succ m ih =>
      intro A hm
      have hmem : false ∈ A.crossinglessComponents := Multiset.count_pos.mp (by omega)
      obtain ⟨B, rfl⟩ := TauCeti.OrientedPDCode.exists_eq_adjoinCircle_of_mem hmem
      have hmB : B.crossinglessComponents.count false = m := by
        simpa using hm
      have hstrip_eq : strip (B.adjoinCircle false) = strip (B.adjoinCircle true) :=
        OrientedPDCode.ext
          (by simp [strip, TauCeti.OrientedPDCode.toPDCode_adjoinCircle])
          (by funext x; simp [strip])
          (by simp [strip])
      rw [hstrip_eq]
      exact (virtualReidemeisterEquiv_adjoinCircle_true B false).trans
        (ih (B.adjoinCircle true) (by simp [hmB]))
  have hstrip12 : strip D₁ = strip D₂ :=
    OrientedPDCode.ext hpd hori (by simp [strip, hpd])
  exact (hnorm _ D₁ rfl).trans (by rw [hstrip12]; exact (hnorm _ D₂ rfl).symm)

/-! ### Cycle orientation & self-loop `VR1` reductions at `Fin.last n` -/

/-- `D.orientation` is invariant under `D.toPDCode.componentPerm`. -/
theorem orientation_componentPerm {k : ℕ} (D : OrientedPDCode k) (x : Fin (4 * k)) :
    D.orientation (D.toPDCode.componentPerm x) = D.orientation x := by
  let P := D.toPDCode
  obtain ⟨⟨i, s⟩, hy⟩ := (PDCode.crossingSlotEquiv k).surjective
    (P.halfEdge.symm (P.edgePair.val x))
  have hy' : P.edgePair.val x = P.halfEdge (PDCode.crossingSlotEquiv k (i, s)) :=
    (Equiv.symm_apply_eq P.halfEdge).mp hy.symm
  have hturn : P.crossingTurn (P.halfEdge (PDCode.crossingSlotEquiv k (i, s))) =
      P.crossing i (PDCode.oppositeCrossingSlot s) :=
    PDCode.crossingTurn_crossing P i s
  rw [PDCode.crossing_apply] at hturn
  have hori := D.orientation_edgePair x
  rw [PDCode.componentPerm_apply]
  change D.orientation (P.crossingTurn (P.edgePair.val x)) = D.orientation x
  rw [hy', hturn, D.orientation_oppositeCrossingSlot i s, ← hy', hori, Bool.not_not]

/-- Half-edges in the same `componentPerm`-cycle have equal orientation. -/
theorem orientation_eq_of_sameCycle_componentPerm {k : ℕ} (D : OrientedPDCode k)
    {a b : Fin (4 * k)} (hcyc : D.toPDCode.componentPerm.SameCycle a b) :
    D.orientation a = D.orientation b := by
  obtain ⟨m, rfl⟩ := hcyc
  induction m using Int.induction_on with
  | zero => rfl
  | succ m ih =>
    rw [add_comm (↑m : ℤ) 1, zpow_one_add, Perm.mul_apply, orientation_componentPerm, ih]
  | pred m ih =>
    have hstep : D.toPDCode.componentPerm ((D.toPDCode.componentPerm ^ (-↑m - 1 : ℤ)) a) =
        (D.toPDCode.componentPerm ^ (-↑m : ℤ)) a := by
      rw [← Perm.mul_apply, ← zpow_one_add, show (1 : ℤ) + (-↑m - 1) = -↑m by omega]
    rw [ih, ← hstep, orientation_componentPerm]

private theorem fin4_oppositeCrossingSlot_eq (x : Fin 4) :
    PDCode.oppositeCrossingSlot x = x + 2 := by
  fin_cases x <;> simp [PDCode.oppositeCrossingSlot_apply]

private theorem fin4_adj_of_ne_opp (a b : Fin 4) (hab : a ≠ b) (h2 : b ≠ a + 2) :
    b = a + 1 ∨ b = a + 3 := by
  revert a b hab h2; decide

private theorem fin4_hst_cases (s t : Fin 4) (hs : s ≠ 0) (ht : t ≠ 0) (hst : s ≠ t)
    (hopp : t ≠ PDCode.oppositeCrossingSlot s) :
    (s = 1 ∧ t = 2) ∨ (s = 2 ∧ t = 1) ∨ (s = 2 ∧ t = 3) ∨ (s = 3 ∧ t = 2) := by
  fin_cases s <;> fin_cases t <;> simp_all [PDCode.oppositeCrossingSlot_apply]

/-- When two adjacent slots at `Fin.last n` (`t ≠ oppositeCrossingSlot s`) are paired in
`D.edgePair`, `virtualizeCrossing D (Fin.last n)` is realized directly by generalized
Reidemeister moves (`VR1`). -/
theorem virtualReidemeisterEquiv_virtualizeCrossing_last_of_adjSelfEdge {n : ℕ}
    (D : OrientedPDCode (n + 1)) (hhalf : D.halfEdge = 1)
    (hself : ∃ s t : Fin 4, t ≠ PDCode.oppositeCrossingSlot s ∧
      D.edgePair.val (PDCode.halfEdgeSuccEquiv n (.inr s)) =
        PDCode.halfEdgeSuccEquiv n (.inr t)) :
    VirtualReidemeisterEquiv D (virtualizeCrossing D (Fin.last n)) := by
  let e := PDCode.halfEdgeSuccEquiv n
  let V := virtualizeCrossing D (Fin.last n)
  let b := D.overPair (Fin.last n)
  have hslot_inl (x : Fin (4 * n)) :
      virtSlotEquiv D.toPDCode (Fin.last n) (.inl x) = e (.inl x) := by
    obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective x
    rw [virtSlotEquiv_inl, PDCode.crossing_apply, hhalf, Perm.one_apply, Fin.succAbove_last]
    exact PDCode.crossingSlotEquiv_succ_castSucc i s
  have hslot_inr (s : Fin 4) :
      virtSlotEquiv D.toPDCode (Fin.last n) (.inr s) = e (.inr s) := by
    rw [virtSlotEquiv_inr, PDCode.crossing_apply, hhalf, Perm.one_apply]
    exact PDCode.crossingSlotEquiv_succ_last s
  have hmatch_inr (s : Fin 4) {y : Fin (4 * n) ⊕ Fin 4} :
      (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr s) = y ↔
        D.edgePair.val (e (.inr s)) = e y := by
    rw [virtSlotMatching_val, Equiv.permCongr_apply, Equiv.symm_symm, hslot_inr,
      Equiv.symm_apply_eq]
    rcases y with x | t
    · rw [hslot_inl]
    · rw [hslot_inr]
  have hmatch_inl (x : Fin (4 * n)) {y : Fin (4 * n) ⊕ Fin 4} :
      (virtSlotMatching D.toPDCode (Fin.last n)).val (.inl x) = y ↔
        D.edgePair.val (e (.inl x)) = e y := by
    rw [virtSlotMatching_val, Equiv.permCongr_apply, Equiv.symm_symm, hslot_inl,
      Equiv.symm_apply_eq]
    rcases y with z | t
    · rw [hslot_inl]
    · rw [hslot_inr]
  have h02 : (Sum.inr 2 : Fin (4 * n) ⊕ Fin 4) ≠ .inr 0 := Sum.inr_injective.ne (by decide)
  have h13 : (Sum.inr 3 : Fin (4 * n) ⊕ Fin 4) ≠ .inr 1 := Sum.inr_injective.ne (by decide)
  have ho_opp : ∀ q : Fin 4,
      D.orientation (e (.inr (PDCode.oppositeCrossingSlot q))) =
        !D.orientation (e (.inr q)) := fun q ↦ by
    have h := D.orientation_oppositeCrossingSlot (Fin.last n) q
    rw [← PDCode.crossing_apply, ← PDCode.crossing_apply,
      show D.crossing (Fin.last n) q = e (.inr q) by
        rw [PDCode.crossing_apply, hhalf, Perm.one_apply]
        exact PDCode.crossingSlotEquiv_succ_last q,
      show D.crossing (Fin.last n) (PDCode.oppositeCrossingSlot q) =
          e (.inr (PDCode.oppositeCrossingSlot q)) by
        rw [PDCode.crossing_apply, hhalf, Perm.one_apply]
        exact PDCode.crossingSlotEquiv_succ_last _] at h
    cases h0 : D.orientation (e (.inr (PDCode.oppositeCrossingSlot q))) <;>
      cases h1 : D.orientation (e (.inr q)) <;> simp_all
  -- Rotating crossing `Fin.last n` followed by normalizing `halfEdge` to `1` preserves
  -- `VirtualReidemeisterEquiv` and cyclically shifts the 4 incident slots of `Fin.last n`.
  let rotLast (A : OrientedPDCode (n + 1)) : OrientedPDCode (n + 1) :=
    (A.rotateCrossing (Fin.last n)).relabel
      (A.rotateCrossing (Fin.last n)).halfEdge.symm (Equiv.refl (Fin (n + 1)))
  have hrot_equiv (A : OrientedPDCode (n + 1)) : VirtualReidemeisterEquiv A (rotLast A) :=
    ((virtualReidemeisterEquiv_def _ _).mpr
      (Relation.EqvGen.rel _ _ (IsVirtualReidemeisterMove.rotateCrossing A (Fin.last n)))).trans
      ((virtualReidemeisterEquiv_def _ _).mpr
        (Relation.EqvGen.rel _ _
          (IsVirtualReidemeisterMove.relabel _ _ (Equiv.refl (Fin (n + 1))))))
  have hrot_half (A : OrientedPDCode (n + 1)) : (rotLast A).toPDCode.halfEdge = 1 := by
    ext z
    simp [rotLast, relabel_toPDCode, PDCode.relabel_halfEdge]
  let rotPerm : Fin (4 * (n + 1)) ≃ Fin (4 * (n + 1)) :=
    e.permCongr (Equiv.sumCongr (Equiv.refl (Fin (4 * n))) (Equiv.addRight (1 : Fin 4)))
  let rotPow (k : Fin 4) : Fin (4 * (n + 1)) ≃ Fin (4 * (n + 1)) :=
    e.permCongr (Equiv.sumCongr (Equiv.refl (Fin (4 * n))) (Equiv.addRight k))
  have hrot_raw_half {A : OrientedPDCode (n + 1)} (hA : A.toPDCode.halfEdge = 1) :
      (A.rotateCrossing (Fin.last n)).toPDCode.halfEdge = rotPerm := by
    ext z
    obtain ⟨w, rfl⟩ := e.surjective z
    rcases w with x | s
    · obtain ⟨⟨i, slot⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective x
      rw [toPDCode_rotateCrossing, ← PDCode.crossingSlotEquiv_succ_castSucc,
        PDCode.rotateCrossing_crossing_of_ne A.toPDCode (Fin.last n) (Fin.castSucc_ne_last i)]
      simp [e, hA, rotPerm, Equiv.permCongr_apply]
    · rw [toPDCode_rotateCrossing, ← PDCode.crossingSlotEquiv_succ_last,
        PDCode.rotateCrossing_crossing_self]
      simp [e, hA, rotPerm, Equiv.permCongr_apply, PDCode.crossingSlotEquiv_succ_last]
  have hrot_edgePair {A : OrientedPDCode (n + 1)} (hA : A.toPDCode.halfEdge = 1) (z) :
      (rotLast A).toPDCode.edgePair.val z =
        rotPerm.symm (A.toPDCode.edgePair.val (rotPerm z)) := by
    have hraw := hrot_raw_half hA
    dsimp only [rotLast]
    rw [relabel_toPDCode, PDCode.relabel_edgePair, hraw, PerfectMatching.congr_val]
    simp
  have hrot_orientation {A : OrientedPDCode (n + 1)} (hA : A.toPDCode.halfEdge = 1) (z) :
      (rotLast A).orientation z = A.orientation (rotPerm z) := by
    have hraw := hrot_raw_half hA
    dsimp only [rotLast]
    rw [relabel_orientation, hraw, Equiv.symm_symm, rotateCrossing_orientation]
  have hrot_overPair_last (A : OrientedPDCode (n + 1)) :
      (rotLast A).toPDCode.overPair (Fin.last n) = !A.toPDCode.overPair (Fin.last n) := by
    simp [rotLast, relabel_toPDCode, PDCode.relabel_overPair, PDCode.rotateCrossing_overPair_self]
  have hrot_overPair_cast (A : OrientedPDCode (n + 1)) (j : Fin n) :
      (rotLast A).toPDCode.overPair j.castSucc = A.toPDCode.overPair j.castSucc := by
    simp [rotLast, relabel_toPDCode, PDCode.relabel_overPair,
      PDCode.rotateCrossing_overPair_of_ne (Fin.last n) j.castSucc (Fin.castSucc_ne_last j)]
  have hrot_cc (A : OrientedPDCode (n + 1)) :
      (rotLast A).crossinglessComponents = A.crossinglessComponents := by
    simp [rotLast, relabel_crossinglessComponents, rotateCrossing_crossinglessComponents]
  have hrotPow_step (k : Fin 4) (z : Fin (4 * (n + 1))) :
      rotPerm (rotPow k z) = rotPow (k + 1) z := by
    obtain ⟨w, rfl⟩ := e.surjective z
    rcases w with x | s <;>
      simp [rotPerm, rotPow, Equiv.permCongr_apply, add_assoc]
  have hrotPow_comm (k : Fin 4) (z : Fin (4 * (n + 1))) :
      rotPerm (rotPow k z) = rotPow k (rotPerm z) := by
    obtain ⟨w, rfl⟩ := e.surjective z
    rcases w with x | s <;>
      simp [rotPerm, rotPow, Equiv.permCongr_apply, add_right_comm]
  have hrotPow_symm_step (k : Fin 4) (z : Fin (4 * (n + 1))) :
      rotPerm.symm ((rotPow k).symm z) = (rotPow (k + 1)).symm z := by
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, ← hrotPow_comm, hrotPow_step,
      Equiv.apply_symm_apply]
  -- Helper for 1-kink Reidemeister I reduction in cyclic slot order `s₁ = s₀ + 1`,
  -- `s₂ = s₀ + 2`, `s₃ = s₀ + 3` with `(s₀, s₁)` paired and `(s₂, s₃)` connected to `Fin (4 * n)`.
  have hfin_ne1 : ∀ x : Fin 4, x ≠ x + 1 := by decide
  have hfin_ne2 : ∀ x : Fin 4, x ≠ x + 2 := by decide
  have hfin_ne3 : ∀ x : Fin 4, x ≠ x + 3 := by decide
  have hfin_k1 : ∀ x : Fin 4, (x + 3) + -(x + 2) = 1 := by decide
  have hfin_k0 : ∀ x : Fin 4, x + -(x + 2) = 2 := by decide
  have hfin_k3 : ∀ x : Fin 4, (x + 1) + -(x + 2) = 3 := by decide
  have hr1_case_cyc : ∀ (s₀ s₁ s₂ s₃ : Fin 4),
      s₁ = s₀ + 1 → s₂ = s₀ + 2 → s₃ = s₀ + 3 →
      D.edgePair.val (e (.inr s₀)) = e (.inr s₁) →
      (∃ u : Fin (4 * n), D.edgePair.val (e (.inr s₂)) = e (.inl u)) →
      VirtualReidemeisterEquiv D V := by
    intro s₀ s₁ s₂ s₃ hs1 hs2 hs3 hp01 ⟨u, hp2⟩
    have h01 : s₀ ≠ s₁ := hs1 ▸ hfin_ne1 s₀
    have h02' : s₀ ≠ s₂ := hs2 ▸ hfin_ne2 s₀
    have h03 : s₀ ≠ s₃ := hs3 ▸ hfin_ne3 s₀
    have h12 : s₁ ≠ s₂ := by rw [hs1, hs2]; exact (show ∀ x : Fin 4, x + 1 ≠ x + 2 by decide) s₀
    have h13' : s₁ ≠ s₃ := by rw [hs1, hs3]; exact (show ∀ x : Fin 4, x + 1 ≠ x + 3 by decide) s₀
    have h23 : s₂ ≠ s₃ := by rw [hs2, hs3]; exact (show ∀ x : Fin 4, x + 2 ≠ x + 3 by decide) s₀
    have hm01 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr s₀) = .inr s₁ :=
      (hmatch_inr s₀).mpr hp01
    have hm10 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr s₁) = .inr s₀ := by
      rw [← hm01, PerfectMatching.apply_apply]
    have hm2 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr s₂) = .inl u :=
      (hmatch_inr s₂).mpr hp2
    have hmu : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inl u) = .inr s₂ := by
      rw [← hm2, PerfectMatching.apply_apply]
    have hV_ep : ∀ x : Fin (4 * n),
        (virtPinchedTwice D.toPDCode (Fin.last n)).val (.inl x) =
          .inl (V.toPDCode.edgePair.val x) := fun x ↦ by
      rw [virtPinchedTwice_val, Perm.sumCongr_apply, Sum.map_inl]; simp [V]
    have hmem_lem : ∀ (t s₀ s₁ s₂ s₃ : Fin 4),
        s₀ ≠ s₁ → s₀ ≠ s₂ → s₀ ≠ s₃ → s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ →
        t = s₀ ∨ t = s₁ ∨ t = s₂ ∨ t = s₃ := by decide
    have hex_v : ∃ v : Fin (4 * n),
        (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr s₃) = .inl v := by
      rcases h3 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr s₃) with v | t
      · exact ⟨v, rfl⟩
      · exfalso
        rcases hmem_lem t s₀ s₁ s₂ s₃ h01 h02' h03 h12 h13' h23 with ht | ht | ht | ht
        · rw [ht] at h3
          have h03_m := (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h3
          rw [hm01] at h03_m; exact h13' (Sum.inr.inj h03_m)
        · rw [ht] at h3
          have h13_m := (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h3
          rw [hm10] at h13_m; exact h03 (Sum.inr.inj h13_m)
        · rw [ht] at h3
          have h23_m := (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h3
          rw [hm2] at h23_m; exact Sum.inl_ne_inr h23_m
        · rw [ht] at h3
          exact (virtSlotMatching D.toPDCode (Fin.last n)).apply_ne (.inr s₃) h3
    obtain ⟨v, hm3⟩ := hex_v
    have hp3 : D.edgePair.val (e (.inr s₃)) = e (.inl v) := (hmatch_inr s₃).mp hm3
    have hmv : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inl v) = .inr s₃ := by
      rw [← hm3, PerfectMatching.apply_apply]
    have hVv : V.toPDCode.edgePair.val u = v := by
      have hv := hV_ep u
      rw [virtPinchedTwice_def] at hv
      have hu_ne_inr (q : Fin 4) : (Sum.inl u : Fin (4 * n) ⊕ Fin 4) ≠ .inr q := Sum.inl_ne_inr
      have hv_ne_inr (q : Fin 4) : (Sum.inl v : Fin (4 * n) ⊕ Fin 4) ≠ .inr q := Sum.inl_ne_inr
      have h02_inr : (Sum.inr 0 : Fin (4 * n) ⊕ Fin 4) ≠ .inr 2 := h02.symm
      have h13'' : (Sum.inr 1 : Fin (4 * n) ⊕ Fin 4) ≠ .inr 3 := h13.symm
      have hq_lem : ∀ (q s₀ s₁ s₂ s₃ : Fin 4),
          s₀ ≠ s₁ → s₀ ≠ s₂ → s₀ ≠ s₃ → s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ →
          q ≠ s₂ → q ≠ s₃ → q = s₀ ∨ q = s₁ := by decide
      have hm_other : ∀ q r : Fin 4, q ≠ s₂ → q ≠ s₃ → r ≠ s₂ → r ≠ s₃ → q ≠ r →
          (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr q) = .inr r := by
        intro q r hq2 hq3 hr2 hr3 hqr
        rcases hq_lem q s₀ s₁ s₂ s₃ h01 h02' h03 h12 h13' h23 hq2 hq3 with hq | hq <;>
          rcases hq_lem r s₀ s₁ s₂ s₃ h01 h02' h03 h12 h13' h23 hr2 hr3 with hr | hr
        · exact absurd (hq.trans hr.symm) hqr
        · rw [hq, hr]; exact hm01
        · rw [hq, hr]; exact hm10
        · exact absurd (hq.trans hr.symm) hqr
      have hs3_ne_slot : ∀ q : Fin 4,
          (Sum.inr s₃ : Fin (4 * n) ⊕ Fin 4) ≠
            (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr q) := fun q h ↦ by
        have := (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h.symm
        rw [hm3] at this; exact Sum.inl_ne_inr this
      have hp1_u : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inl u) =
          if s₂ = 0 then (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 2)
          else if s₂ = 2 then (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 0)
          else .inr s₂ := by
        rw [virtPinchedOnce_def]
        fin_cases s₂
        · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte]
          rw [show (Sum.inl u : Fin (4 * n) ⊕ Fin 4) =
              (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 0) by
            simpa using
              ((virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hmu).symm]
          exact PerfectMatching.reconnect_val_val_self h02
        · simp
          have hmu1 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inl u) = .inr 1 := by
            simpa using hmu
          exact (PerfectMatching.reconnect_val_of_ne (hu_ne_inr 0) (hu_ne_inr 2)
            (fun h ↦ by
              have := (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h.symm
              rw [hmu1] at this; exact absurd (Sum.inr.inj this) (by decide))
            (fun h ↦ by
              have := (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h.symm
              rw [hmu1] at this; exact absurd (Sum.inr.inj this) (by decide))).trans hmu
        · simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
          rw [show (Sum.inl u : Fin (4 * n) ⊕ Fin 4) =
              (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 2) by
            simpa using
              ((virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hmu).symm]
          exact PerfectMatching.reconnect_val_val_right h02
        · simp
          have hmu3 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inl u) = .inr 3 := by
            simpa using hmu
          exact (PerfectMatching.reconnect_val_of_ne (hu_ne_inr 0) (hu_ne_inr 2)
            (fun h ↦ by
              have := (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h.symm
              rw [hmu3] at this; exact absurd (Sum.inr.inj this) (by decide))
            (fun h ↦ by
              have := (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h.symm
              rw [hmu3] at this; exact absurd (Sum.inr.inj this) (by decide))).trans hmu
      fin_cases s₂ <;> fin_cases s₃
      · exact absurd rfl h23
      · have h2 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 2) = .inr 3 :=
          hm_other 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        have h1v : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 1) = .inl v := by
          rw [virtPinchedOnce_def]
          exact (PerfectMatching.reconnect_val_of_ne (Sum.inr_injective.ne (by decide))
            (Sum.inr_injective.ne (by decide)) (by simpa using hs3_ne_slot 0)
            (by simpa using hs3_ne_slot 2)).trans (by simpa using hm3)
        have hp1_u3 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inl u) = .inr 3 := by
          rw [hp1_u]; simp [h2]
        have hp1_3u : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 3) = .inl u :=
          (virtPinchedOnce D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hp1_u3
        rw [← hp1_3u, PerfectMatching.reconnect_val_val_right h13''.symm, h1v] at hv
        exact Sum.inl.inj hv.symm
      · have hp1_uv : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inl u) = .inl v := by
          rw [hp1_u]; simpa using hm3
        rw [PerfectMatching.reconnect_val_of_ne (hu_ne_inr 1) (hu_ne_inr 3)
          (fun h ↦ by
            have := (virtPinchedOnce D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h.symm
            rw [hp1_uv] at this; exact hv_ne_inr 1 this)
          (fun h ↦ by
            have := (virtPinchedOnce D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h.symm
            rw [hp1_uv] at this; exact hv_ne_inr 3 this), hp1_uv] at hv
        exact Sum.inl.inj hv.symm
      · have h2 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 2) = .inr 1 :=
          hm_other 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
        have h3v : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 3) = .inl v := by
          rw [virtPinchedOnce_def]
          exact (PerfectMatching.reconnect_val_of_ne (Sum.inr_injective.ne (by decide))
            (Sum.inr_injective.ne (by decide)) (by simpa using hs3_ne_slot 0)
            (by simpa using hs3_ne_slot 2)).trans (by simpa using hm3)
        have hp1_u1 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inl u) = .inr 1 := by
          rw [hp1_u]; simp [h2]
        have hp1_1u : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 1) = .inl u :=
          (virtPinchedOnce D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hp1_u1
        rw [← hp1_1u, PerfectMatching.reconnect_val_val_self h13''.symm, h3v] at hv
        exact Sum.inl.inj hv.symm
      · have h3 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 3) = .inr 2 :=
          hm_other 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
        have h23' : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 2) = .inr 3 :=
          (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h3
        have h2v : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 3) = .inl v := by
          rw [virtPinchedOnce_def, ← h23', PerfectMatching.reconnect_val_val_right h02]
          simpa using hm3
        have hp1_u1 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inl u) = .inr 1 := by
          rw [hp1_u]; simp
        have hp1_1u : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 1) = .inl u :=
          (virtPinchedOnce D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hp1_u1
        rw [← hp1_1u, PerfectMatching.reconnect_val_val_self h13''.symm, h2v] at hv
        exact Sum.inl.inj hv.symm
      · exact absurd rfl h23
      · have h3 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 3) = .inr 0 :=
          hm_other 3 0 (by decide) (by decide) (by decide) (by decide) (by decide)
        have h03' : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 0) = .inr 3 :=
          (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h3
        have h0v : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 3) = .inl v := by
          rw [virtPinchedOnce_def, ← h03', PerfectMatching.reconnect_val_val_self h02]
          simpa using hm3
        have hp1_u1 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inl u) = .inr 1 := by
          rw [hp1_u]; simp
        have hp1_1u : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 1) = .inl u :=
          (virtPinchedOnce D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hp1_u1
        rw [← hp1_1u, PerfectMatching.reconnect_val_val_self h13''.symm, h0v] at hv
        exact Sum.inl.inj hv.symm
      · have h3v : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 3) = .inl v := by
          rw [virtPinchedOnce_def]
          exact (PerfectMatching.reconnect_val_of_ne (Sum.inr_injective.ne (by decide))
            (Sum.inr_injective.ne (by decide)) (by simpa using hs3_ne_slot 0)
            (by simpa using hs3_ne_slot 2)).trans (by simpa using hm3)
        have hp1_u1 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inl u) = .inr 1 := by
          rw [hp1_u]; simp
        have hp1_1u : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 1) = .inl u :=
          (virtPinchedOnce D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hp1_u1
        rw [← hp1_1u, PerfectMatching.reconnect_val_val_self h13''.symm, h3v] at hv
        exact Sum.inl.inj hv.symm
      · have hp1_uv : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inl u) = .inl v := by
          rw [hp1_u]; simpa using hm3
        rw [PerfectMatching.reconnect_val_of_ne (hu_ne_inr 1) (hu_ne_inr 3)
          (fun h ↦ by
            have := (virtPinchedOnce D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h.symm
            rw [hp1_uv] at this; exact hv_ne_inr 1 this)
          (fun h ↦ by
            have := (virtPinchedOnce D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h.symm
            rw [hp1_uv] at this; exact hv_ne_inr 3 this), hp1_uv] at hv
        exact Sum.inl.inj hv.symm
      · have h0 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 0) = .inr 3 :=
          hm_other 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        have h1v : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 1) = .inl v := by
          rw [virtPinchedOnce_def]
          exact (PerfectMatching.reconnect_val_of_ne (Sum.inr_injective.ne (by decide))
            (Sum.inr_injective.ne (by decide)) (by simpa using hs3_ne_slot 0)
            (by simpa using hs3_ne_slot 2)).trans (by simpa using hm3)
        have hp1_u3 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inl u) = .inr 3 := by
          rw [hp1_u]; simp [h0]
        have hp1_3u : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 3) = .inl u :=
          (virtPinchedOnce D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hp1_u3
        rw [← hp1_3u, PerfectMatching.reconnect_val_val_right h13''.symm, h1v] at hv
        exact Sum.inl.inj hv.symm
      · exact absurd rfl h23
      · have h0 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 0) = .inr 1 :=
          hm_other 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
        have h3v : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 3) = .inl v := by
          rw [virtPinchedOnce_def]
          exact (PerfectMatching.reconnect_val_of_ne (Sum.inr_injective.ne (by decide))
            (Sum.inr_injective.ne (by decide)) (by simpa using hs3_ne_slot 0)
            (by simpa using hs3_ne_slot 2)).trans (by simpa using hm3)
        have hp1_u1 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inl u) = .inr 1 := by
          rw [hp1_u]; simp [h0]
        have hp1_1u : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 1) = .inl u :=
          (virtPinchedOnce D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hp1_u1
        rw [← hp1_1u, PerfectMatching.reconnect_val_val_self h13''.symm, h3v] at hv
        exact Sum.inl.inj hv.symm
      · have h1 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 1) = .inr 2 :=
          hm_other 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
        have h21 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 2) = .inr 1 :=
          (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h1
        have h1v : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 1) = .inl v := by
          rw [virtPinchedOnce_def, ← h21, PerfectMatching.reconnect_val_val_right h02]
          simpa using hm3
        have hp1_u3 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inl u) = .inr 3 := by
          rw [hp1_u]; simp
        have hp1_3u : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 3) = .inl u :=
          (virtPinchedOnce D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hp1_u3
        rw [← hp1_3u, PerfectMatching.reconnect_val_val_right h13''.symm, h1v] at hv
        exact Sum.inl.inj hv.symm
      · have h1v : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 1) = .inl v := by
          rw [virtPinchedOnce_def]
          exact (PerfectMatching.reconnect_val_of_ne (Sum.inr_injective.ne (by decide))
            (Sum.inr_injective.ne (by decide)) (hs3_ne_slot 0) (hs3_ne_slot 2)).trans hm3
        have hp1_u3 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inl u) = .inr 3 := by
          rw [hp1_u]; simp
        have hp1_3u : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 3) = .inl u :=
          (virtPinchedOnce D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hp1_u3
        rw [← hp1_3u, PerfectMatching.reconnect_val_val_right h13''.symm, h1v] at hv
        exact Sum.inl.inj hv.symm
      · have h1 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 1) = .inr 0 :=
          hm_other 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)
        have h01' : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 0) = .inr 1 :=
          (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h1
        have h1v : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 1) = .inl v := by
          rw [virtPinchedOnce_def, ← h01', PerfectMatching.reconnect_val_val_self h02]
          simpa using hm3
        have hp1_u3 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inl u) = .inr 3 := by
          rw [hp1_u]; simp
        have hp1_3u : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 3) = .inl u :=
          (virtPinchedOnce D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hp1_u3
        rw [← hp1_3u, PerfectMatching.reconnect_val_val_right h13''.symm, h1v] at hv
        exact Sum.inl.inj hv.symm
      · exact absurd rfl h23
    have hnot02 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 0) ≠ .inr 2 := by
      intro h02_eq
      rcases hmem_lem 0 s₀ s₁ s₂ s₃ h01 h02' h03 h12 h13' h23 with h0 | h0 | h0 | h0
      · rw [← h0] at hm01; rw [hm01] at h02_eq
        have hs1_2 : s₁ = 2 := Sum.inr.inj h02_eq
        subst hs1_2 h0; revert hs1; decide
      · rw [← h0] at hm10; rw [hm10] at h02_eq
        have hs0_2 : s₀ = 2 := Sum.inr.inj h02_eq
        subst hs0_2 hs1; revert h0; decide
      · rw [← h0] at hm2; rw [hm2] at h02_eq; exact Sum.inl_ne_inr h02_eq
      · rw [← h0] at hm3; rw [hm3] at h02_eq; exact Sum.inl_ne_inr h02_eq
    have hnot13 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 1) ≠ .inr 3 := by
      intro h13_eq
      rw [virtPinchedOnce_def] at h13_eq
      have hne10 : (Sum.inr 1 : Fin (4 * n) ⊕ Fin 4) ≠ .inr 0 :=
        Sum.inr_injective.ne (by decide)
      have hne12 : (Sum.inr 1 : Fin (4 * n) ⊕ Fin 4) ≠ .inr 2 :=
        Sum.inr_injective.ne (by decide)
      rcases hm1 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 1) with w | q
      · rw [PerfectMatching.reconnect_val_of_ne hne10 hne12
          (fun h ↦ by
            have := (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h.symm
            rw [hm1] at this; exact Sum.inl_ne_inr this)
          (fun h ↦ by
            have := (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h.symm
            rw [hm1] at this; exact Sum.inl_ne_inr this),
          hm1] at h13_eq
        exact Sum.inl_ne_inr h13_eq
      · have hq_cases : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
        rcases hq_cases q with rfl | rfl | rfl | rfl
        · have h01' := (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hm1
          have h0_val := PerfectMatching.reconnect_val_val_self
            (D := virtSlotMatching D.toPDCode (Fin.last n)) h02
          rw [h01'] at h0_val; rw [h0_val] at h13_eq
          rcases hq_cases s₂ with hs2' | hs2' | hs2' | hs2'
          · rw [hs2', h01'] at hm2; exact Sum.inr_ne_inl hm2
          · rw [hs2', hm1] at hm2; exact Sum.inr_ne_inl hm2
          · rw [hs2', h13_eq] at hm2; exact Sum.inr_ne_inl hm2
          · rw [hs2', (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h13_eq] at hm2
            exact Sum.inr_ne_inl hm2
        · exact (virtSlotMatching D.toPDCode (Fin.last n)).apply_ne (.inr 1) hm1
        · have h21 := (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hm1
          have h2_val := PerfectMatching.reconnect_val_val_right
            (D := virtSlotMatching D.toPDCode (Fin.last n)) h02
          rw [h21] at h2_val; rw [h2_val] at h13_eq
          rcases hmem_lem 0 s₀ s₁ s₂ s₃ h01 h02' h03 h12 h13' h23 with h0 | h0 | h0 | h0
          · rw [← h0] at hm01; rw [hm01] at h13_eq
            have hs1_3 := Sum.inr.inj h13_eq; subst hs1_3 h0; revert hs1; decide
          · rw [← h0] at hm10; rw [hm10] at h13_eq
            have hs0_3 := Sum.inr.inj h13_eq
            have hs2_ne1 : s₂ ≠ 1 := fun h ↦ by
              rw [h] at hm2; rw [hm2] at hm1; exact Sum.inl_ne_inr hm1
            subst hs0_3 h0; exact hs2_ne1 hs2
          · rw [← h0] at hm2; rw [hm2] at h13_eq; exact Sum.inl_ne_inr h13_eq
          · rw [← h0] at hm3; rw [hm3] at h13_eq; exact Sum.inl_ne_inr h13_eq
        · rcases hmem_lem 1 s₀ s₁ s₂ s₃ h01 h02' h03 h12 h13' h23 with h1 | h1 | h1 | h1
          · rw [← h1] at hm01; rw [hm01] at hm1
            have hs1_3 := Sum.inr.inj hm1; subst hs1_3 h1; revert hs1; decide
          · rw [← h1] at hm10; rw [hm10] at hm1
            have hs0_3 := Sum.inr.inj hm1; subst hs0_3 hs1; revert h1; decide
          · rw [← h1] at hm2; rw [hm2] at hm1; exact Sum.inl_ne_inr hm1
          · rw [← h1] at hm3; rw [hm3] at hm1; exact Sum.inl_ne_inr hm1
    obtain ⟨k, hk⟩ : ∃ k : Fin 4, k = -s₂ := ⟨-s₂, rfl⟩
    let b₀ : Bool := if k.val % 2 == 0 then b else !b
    let W₀ : OrientedPDCode (n + 1) := V.reidemeisterOne u b₀
    let W : OrientedPDCode (n + 1) :=
      match k with
      | 0 => W₀
      | 1 => rotLast W₀
      | 2 => rotLast (rotLast W₀)
      | 3 => rotLast (rotLast (rotLast W₀))
    have hW₀_half : W₀.toPDCode.halfEdge = 1 := by
      ext z; dsimp only [W₀, V]
      simp [toPDCode_reidemeisterOne, PDCode.reidemeisterOne_halfEdge, Equiv.permCongr_apply]
    have hW_half : W.toPDCode.halfEdge = 1 := by
      fin_cases k <;> simp [W, hW₀_half, hrot_half]
    have hW_equiv : VirtualReidemeisterEquiv V W := by
      have hV_W₀ : VirtualReidemeisterEquiv V W₀ :=
        (virtualReidemeisterEquiv_def _ _).mpr
          (Relation.EqvGen.rel _ _ (IsVirtualReidemeisterMove.reidemeisterOne V u b₀))
      fin_cases k
      · exact hV_W₀
      · exact hV_W₀.trans (hrot_equiv W₀)
      · exact (hV_W₀.trans (hrot_equiv W₀)).trans (hrot_equiv _)
      · exact ((hV_W₀.trans (hrot_equiv W₀)).trans (hrot_equiv _)).trans (hrot_equiv _)
    have hrot1 : ∀ z, rotPerm z = rotPow 1 z := fun z ↦ by
      obtain ⟨w, rfl⟩ := e.surjective z
      rcases w with x | s <;> simp [rotPerm, rotPow, Equiv.permCongr_apply]
    have hrotPow_symm_comm : ∀ (m : Fin 4) (y : Fin (4 * (n + 1))),
        (rotPow m).symm (rotPerm.symm y) = rotPerm.symm ((rotPow m).symm y) := fun m y ↦ by
      rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, hrotPow_comm,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hW_ep : ∀ z, W.toPDCode.edgePair.val z =
        (rotPow k).symm (W₀.toPDCode.edgePair.val (rotPow k z)) := by
      intro z; fin_cases k
      · have hr0 : rotPow 0 = Equiv.refl _ := by
          ext1 w; rcases w with x | s <;> simp [rotPow, Equiv.permCongr_apply]
        simp [W, hr0]
      · simpa [W, rotPow, rotPerm] using hrot_edgePair hW₀_half z
      · dsimp only [W]
        rw [hrot_edgePair (hrot_half W₀), hrot_edgePair hW₀_half, hrot1, hrotPow_step 1 z,
          hrotPow_symm_step 1]; rfl
      · dsimp only [W]
        rw [hrot_edgePair (hrot_half _), hrot_edgePair (hrot_half W₀), hrot_edgePair hW₀_half,
          hrot1, hrotPow_step 1 z]
        simp only [Fin.reduceAdd]
        rw [hrotPow_step 2 z, hrotPow_symm_step 1]
        simp only [Fin.reduceAdd]
        rw [hrotPow_symm_comm 2, hrotPow_symm_step 2]; rfl
    have hW_orient : ∀ z, W.orientation z = W₀.orientation (rotPow k z) := by
      intro z; fin_cases k
      · simp [W, rotPow, Equiv.permCongr_apply]
      · simpa [W, rotPow, rotPerm] using hrot_orientation hW₀_half z
      · dsimp only [W]
        rw [hrot_orientation (hrot_half W₀), hrot_orientation hW₀_half, hrot1,
          hrotPow_step 1 z]; rfl
      · dsimp only [W]
        rw [hrot_orientation (hrot_half _), hrot_orientation (hrot_half W₀),
          hrot_orientation hW₀_half, hrot1, hrotPow_step 1 z]
        simp only [Fin.reduceAdd]; rw [hrotPow_step 2 z]; rfl
    have hk_s2 : s₂ + k = 0 := by rw [hk]; exact add_neg_cancel s₂
    have hk_s3 : s₃ + k = 1 := by rw [hk, hs3, hs2]; exact hfin_k1 s₀
    have hk_s0 : s₀ + k = 2 := by rw [hk, hs2]; exact hfin_k0 s₀
    have hk_s1 : s₁ + k = 3 := by rw [hk, hs1, hs2]; exact hfin_k3 s₀
    have hDW : D = W := by
      apply OrientedPDCode.ext
      · refine PDCode.ext ?_ ?_ ?_ (funext fun j ↦ ?_)
        · rw [hhalf, hW_half]
        · apply Subtype.ext; ext z
          obtain ⟨w, rfl⟩ := e.surjective z
          rw [hW_ep]
          rcases w with x | slot
          · have hrx : rotPow k (e (.inl x)) = e (.inl x) := by simp [rotPow, Equiv.permCongr_apply]
            rw [hrx]
            by_cases hxu : x = u
            · subst x
              have hw0 : W₀.toPDCode.edgePair.val (e (.inl u)) = e (.inr 0) := by simp [W₀, e]
              have hr0 : (rotPow k).symm (e (.inr 0)) = e (.inr s₂) := by
                rw [Equiv.symm_apply_eq]; simp [rotPow, Equiv.permCongr_apply, hk_s2]
              rw [hw0, hr0]; exact congrArg Fin.val (D.edgePair.apply_eq_of_apply_eq hp2)
            · by_cases hxv : x = v
              · subst x
                have hw0 : W₀.toPDCode.edgePair.val (e (.inl v)) = e (.inr 1) := by
                  rw [← hVv]; simp [W₀, e]
                have hr1 : (rotPow k).symm (e (.inr 1)) = e (.inr s₃) := by
                  rw [Equiv.symm_apply_eq]; simp [rotPow, Equiv.permCongr_apply, hk_s3]
                rw [hw0, hr1]; exact congrArg Fin.val (D.edgePair.apply_eq_of_apply_eq hp3)
              · have hw0 : W₀.toPDCode.edgePair.val (e (.inl x)) =
                    e (.inl (V.toPDCode.edgePair.val x)) := by
                  dsimp only [W₀, e]; rw [toPDCode_reidemeisterOne]
                  exact PDCode.reidemeisterOne_edgePair_inl_of_ne V.toPDCode u b₀ hxu
                    (hVv ▸ hxv)
                rw [hw0]
                have hne_inr : ∀ t : Fin 4,
                    (virtSlotMatching D.toPDCode (Fin.last n)).val (.inl x) ≠ .inr t := by
                  intro t hc; rw [hmatch_inl] at hc
                  have hxe := D.edgePair.apply_eq_of_apply_eq hc
                  rcases hmem_lem t s₀ s₁ s₂ s₃ h01 h02' h03 h12 h13' h23 with
                    rfl | rfl | rfl | rfl
                  · rw [hp01] at hxe; exact Sum.inr_ne_inl (e.injective hxe)
                  · rw [D.edgePair.apply_eq_of_apply_eq hp01] at hxe
                    exact Sum.inr_ne_inl (e.injective hxe)
                  · rw [hp2] at hxe; exact hxu (Sum.inl.inj (e.injective hxe)).symm
                  · rw [hp3] at hxe; exact hxv (Sum.inl.inj (e.injective hxe)).symm
                rcases hm : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inl x) with y | t
                · have hx0 : (Sum.inl x : Fin (4 * n) ⊕ Fin 4) ≠ .inr 0 := Sum.inl_ne_inr
                  have hx1 : (Sum.inl x : Fin (4 * n) ⊕ Fin 4) ≠ .inr 1 := Sum.inl_ne_inr
                  have hx2 : (Sum.inl x : Fin (4 * n) ⊕ Fin 4) ≠ .inr 2 := Sum.inl_ne_inr
                  have hx3 : (Sum.inl x : Fin (4 * n) ⊕ Fin 4) ≠ .inr 3 := Sum.inl_ne_inr
                  have hm_ne_inl : ∀ q : Fin 4,
                      (Sum.inl x : Fin (4 * n) ⊕ Fin 4) ≠
                        (virtSlotMatching D.toPDCode (Fin.last n)).val (Sum.inr q) := by
                    intro q hq
                    exact Sum.inr_ne_inl
                      (((virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq
                        hq.symm).symm.trans hm)
                  have h1 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inl x) = .inl y := by
                    rw [virtPinchedOnce_def, PerfectMatching.reconnect_val_of_ne hx0 hx2
                      (hm_ne_inl 0) (hm_ne_inl 2), hm]
                  have h1_ne_inl : ∀ q : Fin 4,
                      (Sum.inl x : Fin (4 * n) ⊕ Fin 4) ≠
                        (virtPinchedOnce D.toPDCode (Fin.last n)).val (Sum.inr q) := by
                    intro q hq
                    exact Sum.inr_ne_inl
                      (((virtPinchedOnce D.toPDCode (Fin.last n)).apply_eq_of_apply_eq
                        hq.symm).symm.trans h1)
                  have h2 : (virtPinchedTwice D.toPDCode (Fin.last n)).val (.inl x) = .inl y := by
                    rw [virtPinchedTwice_def, PerfectMatching.reconnect_val_of_ne hx1 hx3
                      (h1_ne_inl 1) (h1_ne_inl 3), h1]
                  have hy := Sum.inl.inj (h2.symm.trans (hV_ep x)); subst y
                  have hr_inl : (rotPow k).symm (e (.inl (V.toPDCode.edgePair.val x))) =
                      e (.inl (V.toPDCode.edgePair.val x)) := by
                    rw [Equiv.symm_apply_eq]; simp [rotPow, Equiv.permCongr_apply]
                  rw [hr_inl]
                  exact congrArg Fin.val ((hmatch_inl x).mp hm)
                · exact absurd hm (hne_inr t)
          · have hrs : rotPow k (e (.inr slot)) = e (.inr (slot + k)) := by
              simp [rotPow, Equiv.permCongr_apply]
            rw [hrs]
            rcases hmem_lem slot s₀ s₁ s₂ s₃ h01 h02' h03 h12 h13' h23 with
              rfl | rfl | rfl | rfl
            · rw [hk_s0, hp01]
              have hw0 : W₀.toPDCode.edgePair.val (e (.inr 2)) = e (.inr 3) := by simp [W₀, e]
              apply congrArg Fin.val; rw [hw0, Equiv.eq_symm_apply]
              simp [rotPow, Equiv.permCongr_apply, hk_s1]
            · rw [hk_s1, D.edgePair.apply_eq_of_apply_eq hp01]
              have hw0 : W₀.toPDCode.edgePair.val (e (.inr 3)) = e (.inr 2) := by simp [W₀, e]
              apply congrArg Fin.val; rw [hw0, Equiv.eq_symm_apply]
              simp [rotPow, Equiv.permCongr_apply, hk_s0]
            · rw [hk_s2, hp2]
              have hw0 : W₀.toPDCode.edgePair.val (e (.inr 0)) = e (.inl u) := by simp [W₀, e]
              apply congrArg Fin.val; rw [hw0, Equiv.eq_symm_apply]
              simp [rotPow, Equiv.permCongr_apply]
            · rw [hk_s3, hp3]
              have hw0 : W₀.toPDCode.edgePair.val (e (.inr 1)) = e (.inl v) := by
                rw [← hVv]; simp [W₀, e]
              apply congrArg Fin.val; rw [hw0, Equiv.eq_symm_apply]
              simp [rotPow, Equiv.permCongr_apply]
        · rw [← D.card_crossinglessComponents, ← W.card_crossinglessComponents]
          fin_cases k <;>
            simp [W, W₀, V, hrot_cc, crossinglessComponents_reidemeisterOne,
              crossinglessComponents_virtualizeCrossing, hnot02, hnot13]
        · induction j using Fin.lastCases with
          | last => fin_cases k <;> simp [W, W₀, b₀, hrot_overPair_last, b]
          | cast j => fin_cases k <;> simp [W, W₀, V, hrot_overPair_cast]
      · funext z
        obtain ⟨w, rfl⟩ := e.surjective z
        rw [hW_orient]
        rcases w with x | slot
        · have hrx : rotPow k (e (.inl x)) = e (.inl x) := by
            simp [rotPow, Equiv.permCongr_apply]
          rw [hrx]
          dsimp only [W₀, V, e]
          rw [orientation_reidemeisterOne_inl, orientation_virtualizeCrossing, hslot_inl]
        · have hrs : rotPow k (e (.inr slot)) = e (.inr (slot + k)) := by
            simp [rotPow, Equiv.permCongr_apply]
          rw [hrs]
          have ho_u : V.orientation u = !D.orientation (e (.inr s₂)) := by
            dsimp only [V, e]
            rw [orientation_virtualizeCrossing, hslot_inl, ← hp2, D.orientation_edgePair]
          have ho_s0 : D.orientation (e (.inr s₀)) = V.orientation u := by
            have hopp_s : PDCode.oppositeCrossingSlot s₀ = s₂ :=
              hs2 ▸ fin4_oppositeCrossingSlot_eq s₀
            have h := ho_opp s₀
            rw [hopp_s] at h
            rw [h, Bool.not_not] at ho_u
            exact ho_u.symm
          have ho_s1 : D.orientation (e (.inr s₁)) = !V.orientation u := by
            have h := D.orientation_edgePair (e (.inr s₀))
            rw [hp01, ho_s0] at h; exact h
          have ho_v : D.orientation (e (.inr s₃)) = V.orientation u := by
            have hv_ori : V.orientation v = !V.orientation u := by
              rw [← hVv, V.orientation_edgePair]
            dsimp only [V, e] at hv_ori ⊢
            rw [orientation_virtualizeCrossing, hslot_inl, ← hp3, D.orientation_edgePair] at hv_ori
            exact Bool.not_inj hv_ori
          rcases hmem_lem slot s₀ s₁ s₂ s₃ h01 h02' h03 h12 h13' h23 with
            rfl | rfl | rfl | rfl
          · rw [hk_s0]; dsimp only [W₀, e]; rw [orientation_reidemeisterOne_two, ho_s0]
          · rw [hk_s1]; dsimp only [W₀, e]; rw [orientation_reidemeisterOne_three, ho_s1]
          · rw [hk_s2]; dsimp only [W₀, e]
            rw [orientation_reidemeisterOne_zero, ho_u, Bool.not_not]
          · rw [hk_s3]; dsimp only [W₀, e]; rw [orientation_reidemeisterOne_one, ho_v]
      · fin_cases k <;> simp [W, W₀, V, hnot02, hnot13, hrot_cc]
    rw [hDW]
    exact hW_equiv.symm
  have hr1_case : ∀ (s₀ s₁ s₂ s₃ : Fin 4),
      s₀ ≠ s₁ → s₀ ≠ s₂ → s₀ ≠ s₃ → s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ →
      s₁ ≠ PDCode.oppositeCrossingSlot s₀ →
      D.edgePair.val (e (.inr s₀)) = e (.inr s₁) →
      (∃ u : Fin (4 * n), D.edgePair.val (e (.inr s₂)) = e (.inl u)) →
      VirtualReidemeisterEquiv D V := by
    intro s₀ s₁ s₂ s₃ h01 h02' h03 h12 h13' h23 hnot_opp hp01 ⟨u, hp2⟩
    have hadj_or : s₁ = s₀ + 1 ∨ s₁ = s₀ + 3 :=
      fin4_adj_of_ne_opp s₀ s₁ h01 (fin4_oppositeCrossingSlot_eq s₀ ▸ hnot_opp)
    have normalize_rem : ∀ (a₀ a₁ b₂ b₃ : Fin 4),
        a₁ = a₀ + 1 →
        a₀ ≠ a₁ → a₀ ≠ b₂ → a₀ ≠ b₃ → a₁ ≠ b₂ → a₁ ≠ b₃ → b₂ ≠ b₃ →
        D.edgePair.val (e (.inr a₀)) = e (.inr a₁) →
        (∃ u : Fin (4 * n), D.edgePair.val (e (.inr b₂)) = e (.inl u)) →
        VirtualReidemeisterEquiv D V := by
      intro a₀ a₁ b₂ b₃ ha1 ha01 ha02 ha03 ha12 ha13 hb23 hap01 ⟨u', hap2⟩
      have hrem_lem : ∀ (a b c : Fin 4),
          a ≠ a + 1 → a ≠ b → a ≠ c → a + 1 ≠ b → a + 1 ≠ c → b ≠ c →
          (b = a + 2 ∧ c = a + 3) ∨ (b = a + 3 ∧ c = a + 2) := by decide
      have hrem := hrem_lem a₀ b₂ b₃ (ha1 ▸ ha01) ha02 ha03 (ha1 ▸ ha12) (ha1 ▸ ha13) hb23
      rcases hrem with ⟨hb2, hb3⟩ | ⟨hb2, hb3⟩
      · exact hr1_case_cyc a₀ a₁ b₂ b₃ ha1 hb2 hb3 hap01 ⟨u', hap2⟩
      · have hmem4 : ∀ (t x₀ x₁ x₂ x₃ : Fin 4),
            x₀ ≠ x₁ → x₀ ≠ x₂ → x₀ ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
            t = x₀ ∨ t = x₁ ∨ t = x₂ ∨ t = x₃ := by decide
        have hex_v' : ∃ v' : Fin (4 * n), D.edgePair.val (e (.inr b₃)) = e (.inl v') := by
          rcases h3 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr b₃) with v' | t
          · exact ⟨v', (hmatch_inr b₃).mp h3⟩
          · exfalso
            have hm01' := (hmatch_inr a₀).mpr hap01
            have hm10' : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr a₁) = .inr a₀ := by
              rw [← hm01', PerfectMatching.apply_apply]
            have hm2' := (hmatch_inr b₂).mpr hap2
            rcases hmem4 t a₀ a₁ b₂ b₃ ha01 ha02 ha03 ha12 ha13 hb23 with
              ht | ht | ht | ht
            · rw [ht] at h3
              have h03_m := (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h3
              rw [hm01'] at h03_m; exact ha13 (Sum.inr.inj h03_m)
            · rw [ht] at h3
              have h13_m := (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h3
              rw [hm10'] at h13_m; exact ha03 (Sum.inr.inj h13_m)
            · rw [ht] at h3
              have h23_m := (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h3
              rw [hm2'] at h23_m; exact Sum.inl_ne_inr h23_m
            · rw [ht] at h3
              exact (virtSlotMatching D.toPDCode (Fin.last n)).apply_ne (.inr b₃) h3
        exact hr1_case_cyc a₀ a₁ b₃ b₂ ha1 hb3 hb2 hap01 hex_v'
    rcases hadj_or with hs1 | hs1
    · exact normalize_rem s₀ s₁ s₂ s₃ hs1 h01 h02' h03 h12 h13' h23 hp01 ⟨u, hp2⟩
    · have hs0_lem : ∀ a b : Fin 4, b = a + 3 → a = b + 1 := by decide
      have hs0 := hs0_lem s₀ s₁ hs1
      exact normalize_rem s₁ s₀ s₂ s₃ hs0 h01.symm h12 h13' h02' h03 h23
        (D.edgePair.apply_eq_of_apply_eq hp01) ⟨u, hp2⟩
  -- Helper for the figure-8 `adjoinKink` reduction when `(0, s₁)` and `(s₂, s₃)` are paired
  -- with `D.orientation (e (.inr s₂)) = D.orientation (e (.inr 0))`.
  have hadj_case : ∀ (s₁ s₂ s₃ : Fin 4),
      s₁ ≠ 2 →
      (0 : Fin 4) ≠ s₁ → (0 : Fin 4) ≠ s₂ → (0 : Fin 4) ≠ s₃ →
      s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ →
      D.edgePair.val (e (.inr 0)) = e (.inr s₁) →
      D.edgePair.val (e (.inr s₂)) = e (.inr s₃) →
      D.orientation (e (.inr s₂)) = D.orientation (e (.inr 0)) →
      detachedVirtualCircleCount D.toPDCode (Fin.last n) = 1 →
      V.crossinglessComponents =
        D.orientation (D.crossing (Fin.last n) 1) ::ₘ D.crossinglessComponents →
      VirtualReidemeisterEquiv D V := by
    intro s₁ s₂ s₃ hs1_ne2 h01 h02' h03 h12 h13' h23 hp01 hp23 ho_s2 h_loop hV_cc
    let o := D.orientation (e (.inr 0))
    let o₁ := D.orientation (D.crossing (Fin.last n) 1)
    let V_base : OrientedPDCode n :=
      { toPDCode := { V.toPDCode with crossinglessComponentCount := D.crossinglessComponentCount }
        orientation := V.orientation
        orientation_edgePair := V.orientation_edgePair
        orientation_oppositeCrossingSlot := V.orientation_oppositeCrossingSlot
        crossinglessComponents := D.crossinglessComponents
        card_crossinglessComponents := D.card_crossinglessComponents }
    have hV_adjoin : V = V_base.adjoinCircle o₁ := by
      apply OrientedPDCode.ext
      · refine PDCode.ext ?_ ?_ ?_ (funext fun j ↦ ?_)
        · rw [toPDCode_adjoinCircle, PDCode.adjoinCircle_halfEdge]
        · rw [toPDCode_adjoinCircle, PDCode.adjoinCircle_edgePair]
        · rw [toPDCode_adjoinCircle, PDCode.adjoinCircle_crossinglessComponentCount]
          simp [V, V_base, virtualizeCrossing_crossinglessComponentCount, h_loop]
        · rw [toPDCode_adjoinCircle, PDCode.adjoinCircle_overPair]
      · rw [orientation_adjoinCircle]
      · rw [crossinglessComponents_adjoinCircle]; exact hV_cc
    have ho_s1 : D.orientation (e (.inr s₁)) = !o := by
      have h := D.orientation_edgePair (e (.inr 0)); rw [hp01] at h; exact h
    have ho_s3 : D.orientation (e (.inr s₃)) = !o := by
      have h := D.orientation_edgePair (e (.inr s₂)); rw [hp23, ho_s2] at h; exact h
    have hV_half : V.toPDCode.halfEdge = 1 := by
      dsimp only [V]; rw [toPDCode_virtualizeCrossing, Unoriented.virtualizeCrossing_halfEdge]
    have hV_ep : ∀ x : Fin (4 * n), (virtPinchedTwice D.toPDCode (Fin.last n)).val (.inl x) =
        .inl (V.toPDCode.edgePair.val x) := fun x ↦ by
      rw [virtPinchedTwice_val, Perm.sumCongr_apply, Sum.map_inl]; simp [V]
    have hD_ep_inl : ∀ x : Fin (4 * n),
        D.edgePair.val (e (.inl x)) = e (.inl (V.edgePair.val x)) := by
      have hm0 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 0) = .inr s₁ :=
        (hmatch_inr 0).mpr hp01
      have hm2 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr s₂) = .inr s₃ :=
        (hmatch_inr s₂).mpr hp23
      have hmem : ∀ q : Fin 4, q = 0 ∨ q = s₁ ∨ q = s₂ ∨ q = s₃ := by
        have h : ∀ q a b c : Fin 4, (0 : Fin 4) ≠ a → (0 : Fin 4) ≠ b → (0 : Fin 4) ≠ c →
            a ≠ b → a ≠ c → b ≠ c → q = 0 ∨ q = a ∨ q = b ∨ q = c := by decide
        exact fun q ↦ h q s₁ s₂ s₃ h01 h02' h03 h12 h13' h23
      refine edgePair_inl_of_virtSlot_inr_closed D hhalf fun q ↦ ?_
      rcases hmem q with rfl | rfl | rfl | rfl
      · exact ⟨s₁, hm0⟩
      · exact ⟨0, (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hm0⟩
      · exact ⟨s₃, hm2⟩
      · exact ⟨s₂, (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hm2⟩
    have hs1_lem : ∀ x : Fin 4, (0 : Fin 4) ≠ x → x = 1 ∨ x = 2 ∨ x = 3 := by decide
    rcases hs1_lem s₁ h01 with rfl | rfl | rfl
    · -- `s₁ = 1`, so `{s₂, s₃} = {2, 3}` and `ho_opp 0 : D.orientation 2 = !o`
      -- forces `s₂ = 3, s₃ = 2`.
      have hs23_lem : ∀ x y : Fin 4,
          (0 : Fin 4) ≠ x → (0 : Fin 4) ≠ y → (1 : Fin 4) ≠ x → (1 : Fin 4) ≠ y → x ≠ y →
          (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) := by decide
      rcases hs23_lem s₂ s₃ h02' h03 h12 h13' h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exfalso; have h := ho_opp 0
        have hopp0 : PDCode.oppositeCrossingSlot 0 = 2 := by
          simp [PDCode.oppositeCrossingSlot_apply]
        rw [hopp0, ho_s2] at h; cases o <;> simp at h
      · let W₀ : OrientedPDCode (n + 1) := V_base.adjoinKink (!o) b
        have hDW : D = W₀ := by
          apply OrientedPDCode.ext
          · refine PDCode.ext ?_ ?_ ?_ (funext fun j ↦ ?_)
            · ext z; dsimp only [W₀, V_base]
              simp [toPDCode_adjoinKink, PDCode.adjoinKink_halfEdge, hV_half, hhalf,
                Equiv.permCongr_apply]
            · apply Subtype.ext; ext z
              obtain ⟨w, rfl⟩ := e.surjective z
              rcases w with x | slot
              · simp [W₀, V_base, e, hD_ep_inl]
              · fin_cases slot <;>
                  simp [W₀, V_base, e, hp01, D.edgePair.apply_eq_of_apply_eq hp01, hp23,
                    D.edgePair.apply_eq_of_apply_eq hp23, Equiv.swap_apply_of_ne_of_ne]
            · simp [W₀, V_base]
            · induction j using Fin.lastCases with
              | last => simp [W₀, V_base, b]
              | cast j => simp [W₀, V_base, V]
          · funext z
            obtain ⟨w, rfl⟩ := e.surjective z
            rcases w with x | slot
            · dsimp only [W₀, V_base, V, e]
              rw [orientation_adjoinKink_inl, orientation_virtualizeCrossing, hslot_inl]
            · fin_cases slot <;>
                simp [W₀, e, orientation_adjoinKink_inr, ho_s1, ho_s2, ho_s3, o]
          · simp [W₀, V_base]
        rw [hDW, hV_adjoin]
        exact (virtualReidemeisterEquiv_def _ _).mpr
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _
            (Relation.EqvGen.rel _ _ (IsVirtualReidemeisterMove.adjoinKink V_base (!o) b)))
            ((virtualReidemeisterEquiv_def _ _).mp
              ((virtualReidemeisterEquiv_adjoinCircle_true V_base (!o)).trans
                (virtualReidemeisterEquiv_adjoinCircle_true V_base o₁).symm)))
    · exact absurd rfl hs1_ne2
    · -- `s₁ = 3`, so `{s₂, s₃} = {1, 2}` and `ho_opp 0 : D.orientation 2 = !o`
      -- forces `s₂ = 1, s₃ = 2`.
      have hs23_lem : ∀ x y : Fin 4,
          (0 : Fin 4) ≠ x → (0 : Fin 4) ≠ y → (3 : Fin 4) ≠ x → (3 : Fin 4) ≠ y → x ≠ y →
          (x = 2 ∧ y = 1) ∨ (x = 1 ∧ y = 2) := by decide
      rcases hs23_lem s₂ s₃ h02' h03 h12 h13' h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exfalso; have h := ho_opp 0
        have hopp0 : PDCode.oppositeCrossingSlot 0 = 2 := by
          simp [PDCode.oppositeCrossingSlot_apply]
        rw [hopp0, ho_s2] at h; cases o <;> simp at h
      · let W₀ : OrientedPDCode (n + 1) := V_base.adjoinKink o (!b)
        have hW₀_half : W₀.toPDCode.halfEdge = 1 := by
          ext z; dsimp only [W₀, V_base]
          simp [toPDCode_adjoinKink, PDCode.adjoinKink_halfEdge, hV_half, Equiv.permCongr_apply]
        let W : OrientedPDCode (n + 1) := rotLast W₀
        have hDW : D = W := by
          apply OrientedPDCode.ext
          · refine PDCode.ext ?_ ?_ ?_ (funext fun j ↦ ?_)
            · rw [hhalf, hrot_half]
            · apply Subtype.ext; ext1 z
              obtain ⟨w, rfl⟩ := e.surjective z
              rw [hrot_edgePair hW₀_half]
              rcases w with x | slot
              · have hrx : rotPerm (e (.inl x)) = e (.inl x) := by
                  simp [rotPerm, Equiv.permCongr_apply]
                rw [hrx, hD_ep_inl]
                have hw0 : W₀.toPDCode.edgePair.val (e (.inl x)) =
                    e (.inl (V.toPDCode.edgePair.val x)) := by simp [W₀, V_base, e]
                rw [hw0, Equiv.eq_symm_apply]; simp [rotPerm, Equiv.permCongr_apply]
              · have hrs : rotPerm (e (.inr slot)) = e (.inr (slot + 1)) := by
                  simp [rotPerm, Equiv.permCongr_apply]
                rw [hrs, Equiv.eq_symm_apply]
                fin_cases slot <;>
                  simp [W₀, V_base, rotPerm, e, Equiv.permCongr_apply, hp01,
                    D.edgePair.apply_eq_of_apply_eq hp01, hp23,
                    D.edgePair.apply_eq_of_apply_eq hp23, Equiv.swap_apply_of_ne_of_ne]
            · simp [W, rotLast, W₀, V_base]
            · induction j using Fin.lastCases with
              | last => simp [W, W₀, V_base, hrot_overPair_last, b]
              | cast j => simp [W, W₀, V_base, V, hrot_overPair_cast]
          · funext z
            obtain ⟨w, rfl⟩ := e.surjective z
            rw [hrot_orientation hW₀_half]
            rcases w with x | slot
            · have hrx : rotPerm (e (.inl x)) = e (.inl x) := by
                simp [rotPerm, Equiv.permCongr_apply]
              rw [hrx]; dsimp only [W₀, V_base, V, e]
              rw [orientation_adjoinKink_inl, orientation_virtualizeCrossing, hslot_inl]
            · have hrs : rotPerm (e (.inr slot)) = e (.inr (slot + 1)) := by
                simp [rotPerm, Equiv.permCongr_apply]
              rw [hrs]
              fin_cases slot <;>
                simp [W₀, e, orientation_adjoinKink_inr, ho_s1, ho_s2, ho_s3, o]
          · simp [W, W₀, V_base, hrot_cc]
        rw [hDW, hV_adjoin]
        exact (hrot_equiv W₀).symm.trans ((virtualReidemeisterEquiv_def _ _).mpr
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _
            (Relation.EqvGen.rel _ _ (IsVirtualReidemeisterMove.adjoinKink V_base o (!b))))
            ((virtualReidemeisterEquiv_def _ _).mp
              ((virtualReidemeisterEquiv_adjoinCircle_true V_base o).trans
                (virtualReidemeisterEquiv_adjoinCircle_true V_base o₁).symm))))
  -- First handle all cases where slot `0` pairs with another slot `r ∈ {1, 2, 3}`.
  have hslot0 : ∀ r : Fin 4, D.edgePair.val (e (.inr 0)) = e (.inr r) →
      VirtualReidemeisterEquiv D V := by
    intro r hr0
    have hr_ne0 : r ≠ 0 := fun h ↦ D.edgePair.apply_ne (e (.inr 0)) (hr0.trans (by rw [h]))
    have hq_cases : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    have hopp13 : PDCode.oppositeCrossingSlot 1 = 3 := by
      simp [PDCode.oppositeCrossingSlot_apply]
    rcases hq_cases r with rfl | rfl | rfl | rfl
    · exact absurd rfl hr_ne0
    · -- (0, 1)
      rcases h2 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 2) with u | q
      · exact hr1_case 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by simp [PDCode.oppositeCrossingSlot_apply]) hr0 ⟨u, (hmatch_inr 2).mp h2⟩
      · have hp2 : D.edgePair.val (e (.inr 2)) = e (.inr q) := (hmatch_inr 2).mp h2
        have hm01 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 0) = .inr 1 :=
          (hmatch_inr 0).mpr hr0
        have hq3 : q = 3 := by
          rcases hq_cases q with rfl | rfl | rfl | rfl
          · exact absurd
              (((virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h2).symm.trans hm01)
              (Sum.inr_injective.ne (by decide))
          · exact absurd
              ((virtSlotMatching D.toPDCode (Fin.last n)).val.injective (h2.trans hm01.symm))
              (Sum.inr_injective.ne (by decide))
          · exact absurd h2 ((virtSlotMatching D.toPDCode (Fin.last n)).apply_ne (.inr 2))
          · rfl
        subst q
        have ho_3 : D.orientation (e (.inr 3)) = D.orientation (e (.inr 0)) := by
          have h := D.orientation_edgePair (e (.inr 0)); rw [hr0] at h
          have h3 : D.orientation (e (.inr 3)) = !D.orientation (e (.inr 1)) := by
            rw [← hopp13, ho_opp 1]
          rw [h, Bool.not_not] at h3; exact h3
        have hp1_3 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 1) = .inr 3 := by
          rw [virtPinchedOnce_def, ← hm01, PerfectMatching.reconnect_val_val_self h02, h2]
        have hV_cc : V.crossinglessComponents =
            D.orientation (D.crossing (Fin.last n) 1) ::ₘ D.crossinglessComponents := by
          dsimp only [V]; rw [crossinglessComponents_virtualizeCrossing, hm01, hp1_3]; simp
        have hdet1 : detachedVirtualCircleCount D.toPDCode (Fin.last n) = 1 := by
          rw [detachedVirtualCircleCount_def, hm01, hp1_3]; simp
        exact hadj_case 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) hr0 (D.edgePair.apply_eq_of_apply_eq hp2) ho_3 hdet1 hV_cc
    · -- (0, 2) impossible when an adjacent self-edge exists
      exfalso
      obtain ⟨s, t, ht_opp, hst⟩ := hself
      have hm02 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 0) = .inr 2 :=
        (hmatch_inr 0).mpr hr0
      have hm20 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 2) = .inr 0 :=
        (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hm02
      have hst' : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr s) = .inr t :=
        (hmatch_inr s).mpr hst
      have hst_ne : s ≠ t := fun h ↦
        (virtSlotMatching D.toPDCode (Fin.last n)).apply_ne (.inr s) (hst'.trans (by rw [h]))
      have hcontra : ∀ a b : Fin 4, a ≠ b → b ≠ PDCode.oppositeCrossingSlot a →
          ((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a ≠ 0 ∧ a ≠ 2 ∧ b ≠ 0 ∧ b ≠ 2)) → False := by
        intro a b hab hopp hdisj
        simp only [PDCode.oppositeCrossingSlot_apply] at hopp
        rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha0, ha2, hb0, hb2⟩
        · exact hopp rfl
        · exact hopp rfl
        · revert a b hab hopp ha0 ha2 hb0 hb2; decide
      refine hcontra s t hst_ne ht_opp ?_
      rcases eq_or_ne s 0 with rfl | hs0
      · exact Or.inl ⟨rfl, (Sum.inr.inj (hm02.symm.trans hst')).symm⟩
      · rcases eq_or_ne s 2 with rfl | hs2
        · exact Or.inr (Or.inl ⟨rfl, (Sum.inr.inj (hm20.symm.trans hst')).symm⟩)
        · refine Or.inr (Or.inr ⟨hs0, hs2, fun ht0 ↦ ?_, fun ht2 ↦ ?_⟩)
          · have h1 := (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hst'
            rw [ht0, hm02] at h1; exact hs2 (Sum.inr.inj h1).symm
          · have h1 := (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hst'
            rw [ht2, hm20] at h1; exact hs0 (Sum.inr.inj h1).symm
    · -- (0, 3)
      rcases h1 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 1) with u | q
      · exact hr1_case 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by simp [PDCode.oppositeCrossingSlot_apply]) hr0 ⟨u, (hmatch_inr 1).mp h1⟩
      · have hp1 : D.edgePair.val (e (.inr 1)) = e (.inr q) := (hmatch_inr 1).mp h1
        have hm03 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 0) = .inr 3 :=
          (hmatch_inr 0).mpr hr0
        have hq2 : q = 2 := by
          rcases hq_cases q with rfl | rfl | rfl | rfl
          · exact absurd
              (((virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h1).symm.trans hm03)
              (Sum.inr_injective.ne (by decide))
          · exact absurd h1 ((virtSlotMatching D.toPDCode (Fin.last n)).apply_ne (.inr 1))
          · rfl
          · exact absurd
              ((virtSlotMatching D.toPDCode (Fin.last n)).val.injective (h1.trans hm03.symm))
              (Sum.inr_injective.ne (by decide))
        subst q
        have ho_1 : D.orientation (e (.inr 1)) = D.orientation (e (.inr 0)) := by
          have h := D.orientation_edgePair (e (.inr 0)); rw [hr0] at h
          have h3 : D.orientation (e (.inr 3)) = !D.orientation (e (.inr 1)) := by
            rw [← hopp13, ho_opp 1]
          rw [h] at h3; exact (Bool.not_inj h3).symm
        have hm21 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 2) = .inr 1 :=
          (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq h1
        have hp1_3 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 1) = .inr 3 := by
          rw [virtPinchedOnce_def, ← hm21, PerfectMatching.reconnect_val_val_right h02, hm03]
        have hV_cc : V.crossinglessComponents =
            D.orientation (D.crossing (Fin.last n) 1) ::ₘ D.crossinglessComponents := by
          dsimp only [V]; rw [crossinglessComponents_virtualizeCrossing, hm03, hp1_3]; simp
        have hdet1 : detachedVirtualCircleCount D.toPDCode (Fin.last n) = 1 := by
          rw [detachedVirtualCircleCount_def, hm03, hp1_3]; simp
        exact hadj_case 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) hr0 hp1 ho_1 hdet1 hV_cc
  -- Now if slot `0` pairs with another slot `r`, apply `hslot0`; otherwise slot `0` goes to an
  -- external half-edge `u`, and `hr1_case` resolves any remaining adjacent pair `(s, t)`
  -- in `{1, 2, 3}`.
  rcases h0 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 0) with u | r
  · obtain ⟨s, t, ht_opp, hst⟩ := hself
    have hst_ne : s ≠ t := fun h ↦ D.edgePair.apply_ne (e (.inr s)) (hst.trans (by rw [h]))
    have hs_ne0 : s ≠ 0 := fun h ↦ by subst s; rw [(hmatch_inr 0).mpr hst] at h0; cases h0
    have ht_ne0 : t ≠ 0 := fun h ↦ by
      subst t; rw [(hmatch_inr 0).mpr (D.edgePair.apply_eq_of_apply_eq hst)] at h0; cases h0
    rcases fin4_hst_cases s t hs_ne0 ht_ne0 hst_ne ht_opp with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hr1_case 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ht_opp hst ⟨u, (hmatch_inr 0).mp h0⟩
    · exact hr1_case 2 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ht_opp hst ⟨u, (hmatch_inr 0).mp h0⟩
    · exact hr1_case 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ht_opp hst ⟨u, (hmatch_inr 0).mp h0⟩
    · exact hr1_case 3 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ht_opp hst ⟨u, (hmatch_inr 0).mp h0⟩
  · exact hslot0 r ((hmatch_inr 0).mp h0)

end Oriented

end Papers.arxiv_2211_00459
