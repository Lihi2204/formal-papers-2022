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

public import Papers.arxiv_2211_00459.VirtualizationRealization

/-!
# Lemma 2.2: Isolated Virtual Hopf Link Case in `SH(3)`

This module establishes the isolated 2-component virtual Hopf link case (`0 ↔ 2 ∧ 1 ↔ 3` at
crossing `Fin.last n`) of Lemma 2.2 of Ali–Yang–Hussain–Sheikh: `virtualizeCrossing D (Fin.last n)`
is realized in `Oriented.VirtualSHmEquiv 3` by one `VR1` kink insertion, one `$SH(3)$` move, and
two `VR1` kink removals.
-/

public section

namespace Papers.arxiv_2211_00459

open TauCeti Equiv Equiv.Perm

namespace Oriented

open TauCeti.OrientedPDCode Unoriented

private def stripVirtualizeCircles {n : ℕ} (D : OrientedPDCode (n + 1))
    (c : Fin (n + 1)) : OrientedPDCode n :=
  let V := virtualizeCrossing D c
  { toPDCode := { V.toPDCode with crossinglessComponentCount := D.crossinglessComponentCount }
    orientation := V.orientation
    orientation_edgePair := V.orientation_edgePair
    orientation_oppositeCrossingSlot := V.orientation_oppositeCrossingSlot
    crossinglessComponents := D.crossinglessComponents
    card_crossinglessComponents := D.card_crossinglessComponents }

attribute [local simp] stripVirtualizeCircles

private lemma orientation_oppositeCrossingSlot_of_halfEdge_one {n : ℕ}
    (D : OrientedPDCode (n + 1)) (hhalf : D.halfEdge = 1) (q : Fin 4) :
    D.orientation (PDCode.halfEdgeSuccEquiv n (.inr (PDCode.oppositeCrossingSlot q))) =
      !D.orientation (PDCode.halfEdgeSuccEquiv n (.inr q)) := by
  have h := D.orientation_oppositeCrossingSlot (Fin.last n) q
  rw [← PDCode.crossing_apply, ← PDCode.crossing_apply,
    show D.crossing (Fin.last n) q = PDCode.halfEdgeSuccEquiv n (.inr q) by
      rw [PDCode.crossing_apply, hhalf, Perm.one_apply]
      exact PDCode.crossingSlotEquiv_succ_last q,
    show D.crossing (Fin.last n) (PDCode.oppositeCrossingSlot q) =
        PDCode.halfEdgeSuccEquiv n (.inr (PDCode.oppositeCrossingSlot q)) by
      rw [PDCode.crossing_apply, hhalf, Perm.one_apply]
      exact PDCode.crossingSlotEquiv_succ_last _] at h
  cases h0 : D.orientation (PDCode.halfEdgeSuccEquiv n (.inr (PDCode.oppositeCrossingSlot q))) <;>
    cases h1 : D.orientation (PDCode.halfEdgeSuccEquiv n (.inr q)) <;> simp_all

/-- Isolated 2-component virtual Hopf link case (`0 ↔ 2 ∧ 1 ↔ 3` at `Fin.last n`) of Lemma 2.2:
one `VR1` kink + one `SH(3)` move + two `VR1` kink removals. -/
theorem virtualSHmEquiv_three_virtualizeCrossing_last_of_hopf {n : ℕ}
    (D : OrientedPDCode (n + 1)) (hhalf : D.halfEdge = 1)
    (h02 : D.edgePair.val (PDCode.halfEdgeSuccEquiv n (.inr 0)) =
      PDCode.halfEdgeSuccEquiv n (.inr 2))
    (h13 : D.edgePair.val (PDCode.halfEdgeSuccEquiv n (.inr 1)) =
      PDCode.halfEdgeSuccEquiv n (.inr 3)) :
    VirtualSHmEquiv 3 D (virtualizeCrossing D (Fin.last n)) := by
  let e := PDCode.halfEdgeSuccEquiv n
  let a₀ := e (.inr 0); let b₀ := e (.inr 2); let a₁ := e (.inr 1); let b₁ := e (.inr 3)
  let V := virtualizeCrossing D (Fin.last n); let b := D.overPair (Fin.last n)
  let o₀ := D.orientation a₀; let o₁ := D.orientation a₁
  have hb₀_ori : D.orientation b₀ = !o₀ := by
    simpa [a₀, b₀, o₀, e, PDCode.oppositeCrossingSlot_apply] using
      orientation_oppositeCrossingSlot_of_halfEdge_one D hhalf 0
  have hb₁_ori : D.orientation b₁ = !o₁ := by
    simpa [a₁, b₁, o₁, e, PDCode.oppositeCrossingSlot_apply] using
      orientation_oppositeCrossingSlot_of_halfEdge_one D hhalf 1
  let D' : OrientedPDCode (n + 2) := D.reidemeisterOne a₀ true
  let e' := PDCode.halfEdgeSuccEquiv (n + 1)
  let x₀ := e' (.inl a₀); let x₁ := e' (.inl a₁); let x₂ := e' (.inl b₀); let x₃ := e' (.inl b₁)
  let y₀ := e' (.inr 0); let y₁ := e' (.inr 1); let y₂ := e' (.inr 2); let y₃ := e' (.inr 3)
  have hD'_x0 : D'.edgePair.val x₀ = y₀ := by
    dsimp only [D', x₀, y₀]; rw [toPDCode_reidemeisterOne]
    exact PDCode.reidemeisterOne_edgePair_inl_self D.toPDCode a₀ true
  have hD'_y0 : D'.edgePair.val y₀ = x₀ := by
    dsimp only [D', y₀, x₀]; rw [toPDCode_reidemeisterOne]
    exact PDCode.reidemeisterOne_edgePair_inr_zero D.toPDCode a₀ true
  have hD'_y1 : D'.edgePair.val y₁ = x₂ := by
    dsimp only [D', y₁, x₂]; rw [toPDCode_reidemeisterOne]
    exact (PDCode.reidemeisterOne_edgePair_inr_one D.toPDCode a₀ true).trans
      (congrArg (e' ∘ Sum.inl) h02)
  have hD'_x2 : D'.edgePair.val x₂ = y₁ := D'.edgePair.apply_eq_of_apply_eq hD'_y1
  have hD'_y2 : D'.edgePair.val y₂ = y₃ := by
    dsimp only [D', y₂, y₃]; rw [toPDCode_reidemeisterOne]
    exact PDCode.reidemeisterOne_edgePair_inr_two D.toPDCode a₀ true
  have hD'_x1 : D'.edgePair.val x₁ = x₃ := by
    have ha1_ne0 : a₁ ≠ a₀ := e.injective.ne (Sum.inr_injective.ne (by decide))
    have ha1_ne2 : a₁ ≠ b₀ := e.injective.ne (Sum.inr_injective.ne (by decide))
    have h := PDCode.reidemeisterOne_edgePair_inl_of_ne D.toPDCode a₀ true
      ha1_ne0 (h02 ▸ ha1_ne2)
    dsimp only [D', x₁, x₃]; rw [toPDCode_reidemeisterOne]
    exact h.trans (congrArg (e' ∘ Sum.inl) h13)
  have hD'_x3 : D'.edgePair.val x₃ = x₁ := D'.edgePair.apply_eq_of_apply_eq hD'_x1
  let sc : Fin 4 := if o₁ = !o₀ then 1 else 3
  let sd : Fin 4 := if o₁ = !o₀ then 3 else 1
  let xc := e' (.inl (e (.inr sc)))
  let xd := e' (.inl (e (.inr sd)))
  have hxd_ori : D'.orientation xd = o₀ := by
    dsimp only [D', xd, sd]; rw [orientation_reidemeisterOne_inl]
    split_ifs with h
    · simpa [b₁] using hb₁_ori.trans (congrArg Bool.not h)
    · change D.orientation a₁ = o₀
      cases ho1 : o₁ <;> cases ho0 : o₀ <;> simp_all [o₁, o₀]
  have hxd_ep : D'.edgePair.val xd = xc := by
    dsimp only [xd, xc, sd, sc]; split_ifs with h
    · exact hD'_x3
    · exact hD'_x1
  have hxc_ori : D'.orientation xc = !o₀ := by
    rw [← hxd_ep, D'.orientation_edgePair, hxd_ori]
  let emb : Fin 3 ↪ Fin (4 * (n + 2)) :=
    { toFun := ![x₀, y₁, xd]
      inj' i j hij := by
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij (e'.injective.ne Sum.inl_ne_inr)
        · dsimp only [x₀, xd, sd, a₀] at hij
          by_cases ho : o₁ = !o₀ <;> simp only [ho, ↓reduceIte] at hij
          · exact absurd hij (e'.injective.ne (Sum.inl_injective.ne
              (e.injective.ne (Sum.inr_injective.ne (by decide : (0 : Fin 4) ≠ 3)))))
          · exact absurd hij (e'.injective.ne (Sum.inl_injective.ne
              (e.injective.ne (Sum.inr_injective.ne (by decide : (0 : Fin 4) ≠ 1)))))
        · exact absurd hij (e'.injective.ne Sum.inr_ne_inl)
        · rfl
        · exact absurd hij (e'.injective.ne Sum.inr_ne_inl)
        · dsimp only [xd, x₀, sd, a₀] at hij
          by_cases ho : o₁ = !o₀ <;> simp only [ho, ↓reduceIte] at hij
          · exact absurd hij (e'.injective.ne (Sum.inl_injective.ne
              (e.injective.ne (Sum.inr_injective.ne (by decide : (3 : Fin 4) ≠ 0)))))
          · exact absurd hij (e'.injective.ne (Sum.inl_injective.ne
              (e.injective.ne (Sum.inr_injective.ne (by decide : (1 : Fin 4) ≠ 0)))))
        · exact absurd hij (e'.injective.ne Sum.inl_ne_inr)
        · rfl }
  have hh_emb : HasDistinctArcs D'.toPDCode emb := by
    rw [Unoriented.hasDistinctArcs_iff]
    intro i j hij
    have hvals : ∀ r : Fin 3, D'.edgePair.val (emb r) = ![y₀, x₂, xc] r := fun r ↦ by
      fin_cases r
      · exact hD'_x0
      · exact hD'_y1
      · exact hxd_ep
    rw [hvals] at hij
    dsimp only [emb] at hij
    fin_cases i <;> fin_cases j <;> dsimp only at hij
    · exact e'.injective.ne Sum.inl_ne_inr hij
    · exact e'.injective.ne (Sum.inl_injective.ne
        (e.injective.ne (Sum.inr_injective.ne (by decide)))) hij
    · dsimp only [x₀, xc, sc, a₀] at hij
      by_cases ho : o₁ = !o₀ <;>
        simp only [ho, ↓reduceIte] at hij <;>
        exact e'.injective.ne (Sum.inl_injective.ne
          (e.injective.ne (Sum.inr_injective.ne (by decide)))) hij
    · exact e'.injective.ne (Sum.inr_injective.ne (by decide)) hij
    · exact e'.injective.ne Sum.inr_ne_inl hij
    · exact e'.injective.ne Sum.inr_ne_inl hij
    · exact e'.injective.ne Sum.inl_ne_inr hij
    · dsimp only [xd, x₂, sd, b₀] at hij
      by_cases ho : o₁ = !o₀ <;>
        simp only [ho, ↓reduceIte] at hij <;>
        exact e'.injective.ne (Sum.inl_injective.ne
          (e.injective.ne (Sum.inr_injective.ne (by decide)))) hij
    · dsimp only [xd, xc, sd, sc] at hij
      by_cases ho : o₁ = !o₀ <;>
        simp only [ho, ↓reduceIte] at hij <;>
        exact e'.injective.ne (Sum.inl_injective.ne
          (e.injective.ne (Sum.inr_injective.ne (by decide)))) hij
  have hori_emb : ∀ r : Fin 3,
      D'.orientation (D'.edgePair.val (emb r)) = !D'.orientation (emb (finRotate 3 r)) := by
    intro r
    have hsrc : ∀ k : Fin 3, D'.orientation (emb k) = o₀ := fun k ↦ by
      fin_cases k
      · exact orientation_reidemeisterOne_inl D a₀ true a₀
      · exact orientation_reidemeisterOne_one D a₀ true
      · exact hxd_ori
    rw [D'.orientation_edgePair, hsrc r, hsrc (finRotate 3 r)]
  let E' : OrientedPDCode (n + 2) := shmRewire D' emb hh_emb hori_emb
  let V_base : OrientedPDCode n := stripVirtualizeCircles D (Fin.last n)
  let W₁_true : OrientedPDCode (n + 1) := V_base.adjoinKink (!o₀) b
  let W₁_false₀ : OrientedPDCode (n + 1) := V_base.adjoinKink o₀ (!b)
  let rot4 : Fin (4 * n) ⊕ Fin 4 ≃ Fin (4 * n) ⊕ Fin 4 :=
    Equiv.sumCongr (Equiv.refl (Fin (4 * n))) (finRotate 4)
  let ρ : Fin (4 * (n + 1)) ≃ Fin (4 * (n + 1)) := e.permCongr rot4
  let W₁_false : OrientedPDCode (n + 1) :=
    (W₁_false₀.rotateCrossing (Fin.last n)).relabel ρ.symm (Equiv.refl (Fin (n + 1)))
  let W₁ : OrientedPDCode (n + 1) := if o₁ = !o₀ then W₁_true else W₁_false
  let W₂ : OrientedPDCode (n + 2) := W₁.adjoinKink o₀ true
  have hρ_inl (x : Fin (4 * n)) : ρ (e (.inl x)) = e (.inl x) := by simp [ρ, rot4]
  have hρ_inr (s : Fin 4) : ρ (e (.inr s)) = e (.inr (s + 1)) := by
    simp only [ρ, rot4, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
      Sum.map_inr]
    fin_cases s <;> rfl
  have hρ_symm_inl (x : Fin (4 * n)) : ρ.symm (e (.inl x)) = e (.inl x) := by
    rw [Equiv.symm_apply_eq, hρ_inl]
  have hρ_symm_inr (s : Fin 4) : ρ.symm (e (.inr (s + 1))) = e (.inr s) := by
    rw [Equiv.symm_apply_eq, hρ_inr]
  have hslot_inl (x : Fin (4 * n)) :
      virtSlotEquiv D.toPDCode (Fin.last n) (.inl x) = e (.inl x) := by
    obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective x
    rw [virtSlotEquiv_inl, PDCode.crossing_apply, hhalf, Perm.one_apply, Fin.succAbove_last]
    exact PDCode.crossingSlotEquiv_succ_castSucc i s
  have hslot_inr (s : Fin 4) : virtSlotEquiv D.toPDCode (Fin.last n) (.inr s) = e (.inr s) := by
    rw [virtSlotEquiv_inr, PDCode.crossing_apply, hhalf, Perm.one_apply]
    exact PDCode.crossingSlotEquiv_succ_last s
  have hm_inr (s : Fin 4) {y : Fin (4 * n) ⊕ Fin 4} :
      (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr s) = y ↔
        D.edgePair.val (e (.inr s)) = e y := by
    rw [virtSlotMatching_val, Equiv.permCongr_apply, Equiv.symm_symm, hslot_inr,
      Equiv.symm_apply_eq]
    rcases y with x | t <;> simp [hslot_inl, hslot_inr]
  have hm02 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 0) = .inr 2 :=
    (hm_inr 0).mpr h02
  have hm13 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 1) = .inr 3 :=
    (hm_inr 1).mpr h13
  have hp1_1 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 1) = .inr 3 := by
    rw [virtPinchedOnce_def,
      PerfectMatching.reconnect_val_of_ne (Sum.inr_injective.ne (by decide))
        (Sum.inr_injective.ne (by decide))
        (by rw [hm02]; exact Sum.inr_injective.ne (by decide))
        (by rw [(virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hm02]
            exact Sum.inr_injective.ne (by decide)), hm13]
  have hdet : detachedVirtualCircleCount D.toPDCode (Fin.last n) = 2 := by
    rw [detachedVirtualCircleCount_def, hm02, hp1_1]; simp
  have hV_half : V.toPDCode.halfEdge = 1 := by
    dsimp only [V]; rw [toPDCode_virtualizeCrossing, Unoriented.virtualizeCrossing_halfEdge]
  have h1_eq :
      (PDCode.halfEdgeSuccEquiv n).permCongr (V_base.toPDCode.halfEdge.sumCongr 1) = 1 := by
    ext z; simp [V_base, stripVirtualizeCircles, Equiv.permCongr_apply]
  have hW₁_false_half : W₁_false.toPDCode.halfEdge = 1 := by
    dsimp only [W₁_false]
    rw [relabel_toPDCode, PDCode.relabel_halfEdge, PDCode.crossingBlockEquiv_refl]
    refine Equiv.ext fun z ↦ ?_
    obtain ⟨w, rfl⟩ := e.surjective z
    change ρ.symm ((W₁_false₀.rotateCrossing (Fin.last n)).toPDCode.halfEdge (e w)) = e w
    rcases w with x | s
    · obtain ⟨⟨i, r⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective x
      have hx : e (.inl (PDCode.crossingSlotEquiv n (i, r))) =
          PDCode.crossingSlotEquiv (n + 1) (i.castSucc, r) :=
        (PDCode.crossingSlotEquiv_succ_castSucc i r).symm
      rw [hx]; dsimp only [W₁_false₀]
      rw [toPDCode_rotateCrossing,
        PDCode.rotateCrossing_crossing_of_ne (V_base.adjoinKink o₀ (!b)).toPDCode
          (Fin.last n) (Fin.castSucc_ne_last i) r,
        toPDCode_adjoinKink, PDCode.adjoinKink_halfEdge, h1_eq, Perm.one_apply, ← hx, hρ_symm_inl]
    · have hs : e (.inr s) = PDCode.crossingSlotEquiv (n + 1) (Fin.last n, s) :=
        (PDCode.crossingSlotEquiv_succ_last s).symm
      rw [hs]; dsimp only [W₁_false₀]
      rw [toPDCode_rotateCrossing,
        PDCode.rotateCrossing_crossing_self (V_base.adjoinKink o₀ (!b)).toPDCode (Fin.last n) s,
        toPDCode_adjoinKink, PDCode.adjoinKink_halfEdge, h1_eq, Perm.one_apply,
        PDCode.crossingSlotEquiv_succ_last, hρ_symm_inr, hs]
  have hW₁_half : W₁.toPDCode.halfEdge = 1 := by
    dsimp only [W₁]; split_ifs
    · dsimp only [W₁_true]
      rw [toPDCode_adjoinKink, PDCode.adjoinKink_halfEdge, h1_eq]
    · exact hW₁_false_half
  have hW₂_pd : E'.toPDCode = W₂.toPDCode := by
    refine PDCode.ext ?_ ?_ ?_ (funext fun j ↦ ?_)
    · have hE'_half : E'.toPDCode.halfEdge = 1 := by
        dsimp only [E', D']
        rw [toPDCode_shmRewire, Unoriented.hmRewire_halfEdge,
          toPDCode_reidemeisterOne, PDCode.reidemeisterOne_halfEdge, hhalf]
        ext z; simp [Equiv.permCongr_apply]
      have hW₂_half : W₂.toPDCode.halfEdge = 1 := by
        dsimp only [W₂]
        rw [toPDCode_adjoinKink, PDCode.adjoinKink_halfEdge, hW₁_half]
        ext z; simp [Equiv.permCongr_apply]
      exact hE'_half.trans hW₂_half.symm
    · apply Subtype.ext; refine Equiv.ext fun z ↦ ?_
      obtain ⟨w, rfl⟩ := e'.surjective z
      rw [toPDCode_shmRewire, Unoriented.hmRewire_edgePair]
      have h0 : emb 0 = x₀ := rfl
      have h1 : emb 1 = y₁ := rfl
      have h2 : emb 2 = xd := rfl
      rcases w with w | sy
      · obtain ⟨u, rfl⟩ := e.surjective w
        rcases u with x | sx
        · have hx_not_h : ∀ r : Fin 3, e' (.inl (e (.inl x))) ≠ emb r := by
            intro r; fin_cases r <;> simp [h0, h1, h2, x₀, y₁, xd, a₀, sd, e', e]
          have hx_not_eh : ∀ r : Fin 3,
              e' (.inl (e (.inl x))) ≠ D'.toPDCode.edgePair.val (emb r) := by
            intro r; fin_cases r
            · simp [h0, hD'_x0, y₀, e']
            · simp [h1, hD'_y1, x₂, b₀, e', e]
            · simp [h2, hxd_ep, xc, sc, e', e]
          rw [Unoriented.hmMatching_apply_of_ne D'.toPDCode emb hh_emb hx_not_h hx_not_eh]
          have hx_ne0 : e (.inl x) ≠ a₀ := by simp [a₀, e]
          have hx_ne2 : e (.inl x) ≠ b₀ := by simp [b₀, e]
          dsimp only [D']; rw [toPDCode_reidemeisterOne]
          rw [PDCode.reidemeisterOne_edgePair_inl_of_ne D.toPDCode a₀ true hx_ne0 (h02 ▸ hx_ne2)]
          have hDx : D.toPDCode.edgePair.val (e (.inl x)) =
              e (.inl (V.toPDCode.edgePair.val x)) := by
            have hv :
                (((virtSlotMatching D.toPDCode (Fin.last n)).reconnect (.inr 0) (.inr 2)).reconnect
                  (.inr 1) (.inr 3)).val (.inl x) = .inl (V.toPDCode.edgePair.val x) := by
              rw [← virtPinchedOnce_def, ← virtPinchedTwice_def, virtPinchedTwice_val,
                Perm.sumCongr_apply, Sum.map_inl]
              simp [V]
            have hne_inr : ∀ q : Fin 4,
                (virtSlotMatching D.toPDCode (Fin.last n)).val (.inl x) ≠ .inr q := by
              intro q hc
              rw [virtSlotMatching_val, Equiv.permCongr_apply, Equiv.symm_symm, hslot_inl,
                Equiv.symm_apply_eq, hslot_inr] at hc
              have hxe := D.edgePair.apply_eq_of_apply_eq hc
              fin_cases q <;> simp_all [e, D.edgePair.apply_eq_of_apply_eq h02,
                D.edgePair.apply_eq_of_apply_eq h13]
            rcases hm : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inl x) with y | q
            · rw [PerfectMatching.reconnect_val_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
                  (by rw [← virtPinchedOnce_def, hp1_1]; exact Sum.inl_ne_inr)
                  (by rw [← virtPinchedOnce_def,
                        (virtPinchedOnce D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hp1_1]
                      exact Sum.inl_ne_inr),
                PerfectMatching.reconnect_val_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
                  (by rw [hm02]; exact Sum.inl_ne_inr)
                  (by rw [(virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hm02]
                      exact Sum.inl_ne_inr),
                hm] at hv
              have hy := Sum.inl.inj hv; subst y
              rw [virtSlotMatching_val, Equiv.permCongr_apply, Equiv.symm_symm, hslot_inl,
                Equiv.symm_apply_eq, hslot_inl] at hm
              exact hm
            · exact absurd hm (hne_inr q)
          rw [hDx]
          dsimp only [W₂, W₁, W₁_true, W₁_false, W₁_false₀]
          rw [toPDCode_adjoinKink, PDCode.adjoinKink_edgePair_inl]
          split_ifs
          · rw [toPDCode_adjoinKink, PDCode.adjoinKink_edgePair_inl]
            simp only [V_base, stripVirtualizeCircles, V]
            rfl
          · rw [relabel_toPDCode, PDCode.relabel_edgePair, PerfectMatching.congr_val,
              Equiv.permCongr_apply, Equiv.symm_symm, hρ_inl, toPDCode_rotateCrossing,
              PDCode.rotateCrossing_edgePair, toPDCode_adjoinKink, PDCode.adjoinKink_edgePair_inl]
            dsimp only [V_base, stripVirtualizeCircles, V]
            change (PDCode.halfEdgeSuccEquiv (n + 1)) (Sum.inl (e (Sum.inl _))) =
              (PDCode.halfEdgeSuccEquiv (n + 1)) (Sum.inl (ρ.symm (e (Sum.inl _))))
            rw [hρ_symm_inl]
        · dsimp only [W₂, W₁, W₁_true, W₁_false, W₁_false₀]
          rw [toPDCode_adjoinKink, PDCode.adjoinKink_edgePair_inl]
          by_cases ho : o₁ = !o₀
          · simp only [ho, ↓reduceIte, toPDCode_adjoinKink]
            have hxc : xc = x₁ := by dsimp only [xc, x₁, a₁, sc]; simp [ho]
            have hxd : xd = x₃ := by dsimp only [xd, x₃, b₁, sd]; simp [ho]
            fin_cases sx <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
              dsimp only [e]
            · change (hmMatching D'.toPDCode emb hh_emb).val x₀ = _
              have h := Unoriented.hmMatching_apply_h D'.toPDCode emb hh_emb 0
              rw [h0, show (Equiv.symm (finRotate 3)) 0 = 2 by decide, h2, hxd, hD'_x3] at h
              rw [h, PDCode.adjoinKink_edgePair_inr, PDCode.slotSmoothing_true,
                show (swap 0 1 * swap 2 3 : Perm (Fin 4)) 0 = 1 by decide]
            · change (hmMatching D'.toPDCode emb hh_emb).val x₁ = _
              have h := Unoriented.hmMatching_apply_edgePair_h D'.toPDCode emb hh_emb 2
              rw [h2, hxd_ep, hxc, show (finRotate 3) 2 = 0 by decide, h0] at h
              rw [h, PDCode.adjoinKink_edgePair_inr, PDCode.slotSmoothing_true,
                show (swap 0 1 * swap 2 3 : Perm (Fin 4)) 1 = 0 by decide]
            · change (hmMatching D'.toPDCode emb hh_emb).val x₂ = _
              have h := Unoriented.hmMatching_apply_edgePair_h D'.toPDCode emb hh_emb 1
              rw [h1, hD'_y1, show (finRotate 3) 1 = 2 by decide, h2, hxd] at h
              rw [h, PDCode.adjoinKink_edgePair_inr, PDCode.slotSmoothing_true,
                show (swap 0 1 * swap 2 3 : Perm (Fin 4)) 2 = 3 by decide]
            · change (hmMatching D'.toPDCode emb hh_emb).val x₃ = _
              have h := Unoriented.hmMatching_apply_h D'.toPDCode emb hh_emb 2
              rw [h2, hxd, show (Equiv.symm (finRotate 3)) 2 = 1 by decide, h1, hD'_y1] at h
              rw [h, PDCode.adjoinKink_edgePair_inr, PDCode.slotSmoothing_true,
                show (swap 0 1 * swap 2 3 : Perm (Fin 4)) 3 = 2 by decide]
          · simp only [ho, ↓reduceIte, relabel_toPDCode, PDCode.relabel_edgePair,
              PerfectMatching.congr_val, Equiv.permCongr_apply, Equiv.symm_symm,
              toPDCode_rotateCrossing, PDCode.rotateCrossing_edgePair, toPDCode_adjoinKink]
            have hxc : xc = x₃ := by dsimp only [xc, x₃, b₁, sc]; simp [ho]
            have hxd : xd = x₁ := by dsimp only [xd, x₁, a₁, sd]; simp [ho]
            have hρs0 : ρ.symm (e (Sum.inr 1)) = e (Sum.inr 0) := by simpa using hρ_symm_inr 0
            have hρs1 : ρ.symm (e (Sum.inr 2)) = e (Sum.inr 1) := by simpa using hρ_symm_inr 1
            have hρs2 : ρ.symm (e (Sum.inr 3)) = e (Sum.inr 2) := by simpa using hρ_symm_inr 2
            have hρs3 : ρ.symm (e (Sum.inr 0)) = e (Sum.inr 3) := by simpa using hρ_symm_inr 3
            dsimp only [e] at hρs0 hρs1 hρs2 hρs3
            fin_cases sx <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
            · change (hmMatching D'.toPDCode emb hh_emb).val x₀ = _
              have h := Unoriented.hmMatching_apply_h D'.toPDCode emb hh_emb 0
              rw [h0, show (Equiv.symm (finRotate 3)) 0 = 2 by decide, h2, hxd_ep, hxc] at h
              rw [h, hρ_inr 0, PDCode.adjoinKink_edgePair_inr, PDCode.slotSmoothing_true,
                show (swap 0 1 * swap 2 3 : Perm (Fin 4)) (0 + 1) = 0 by decide, hρs3]
            · change (hmMatching D'.toPDCode emb hh_emb).val x₁ = _
              have h := Unoriented.hmMatching_apply_h D'.toPDCode emb hh_emb 2
              rw [h2, hxd, show (Equiv.symm (finRotate 3)) 2 = 1 by decide, h1, hD'_y1] at h
              rw [h, hρ_inr 1, PDCode.adjoinKink_edgePair_inr, PDCode.slotSmoothing_true,
                show (swap 0 1 * swap 2 3 : Perm (Fin 4)) (1 + 1) = 3 by decide, hρs2]
            · change (hmMatching D'.toPDCode emb hh_emb).val x₂ = _
              have h := Unoriented.hmMatching_apply_edgePair_h D'.toPDCode emb hh_emb 1
              rw [h1, hD'_y1, show (finRotate 3) 1 = 2 by decide, h2, hxd] at h
              rw [h, hρ_inr 2, PDCode.adjoinKink_edgePair_inr, PDCode.slotSmoothing_true,
                show (swap 0 1 * swap 2 3 : Perm (Fin 4)) (2 + 1) = 2 by decide, hρs1]
            · change (hmMatching D'.toPDCode emb hh_emb).val x₃ = _
              have h := Unoriented.hmMatching_apply_edgePair_h D'.toPDCode emb hh_emb 2
              rw [h2, hxd_ep, hxc, show (finRotate 3) 2 = 0 by decide, h0] at h
              rw [h, hρ_inr 3, PDCode.adjoinKink_edgePair_inr, PDCode.slotSmoothing_true,
                show (swap 0 1 * swap 2 3 : Perm (Fin 4)) (3 + 1) = 1 by decide, hρs0]
      · dsimp only [W₂]
        rw [toPDCode_adjoinKink, PDCode.adjoinKink_edgePair_inr, PDCode.slotSmoothing_true]
        fin_cases sy <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · change (hmMatching D'.toPDCode emb hh_emb).val y₀ = _
          have h := Unoriented.hmMatching_apply_edgePair_h D'.toPDCode emb hh_emb 0
          rw [h0, hD'_x0] at h; rw [h, show (finRotate 3) 0 = 1 by decide, h1]
          rw [show (swap 0 1 * swap 2 3 : Perm (Fin 4)) 0 = 1 by decide]
        · change (hmMatching D'.toPDCode emb hh_emb).val y₁ = _
          have h := Unoriented.hmMatching_apply_h D'.toPDCode emb hh_emb 1
          rw [h1] at h; rw [h, show (Equiv.symm (finRotate 3)) 1 = 0 by decide, h0, hD'_x0]
          rw [show (swap 0 1 * swap 2 3 : Perm (Fin 4)) 1 = 0 by decide]
        · change (hmMatching D'.toPDCode emb hh_emb).val y₂ = _
          have hy2_not_h : ∀ r : Fin 3, y₂ ≠ emb r := by
            intro r; fin_cases r <;> simp [h0, h1, h2, x₀, y₁, xd, y₂, e']
          have hy2_not_eh : ∀ r : Fin 3, y₂ ≠ D'.toPDCode.edgePair.val (emb r) := by
            intro r; fin_cases r
            · simp [h0, hD'_x0, y₀, y₂, e']
            · simp [h1, hD'_y1, x₂, y₂, e']
            · simp [h2, hxd_ep, xc, y₂, e']
          rw [Unoriented.hmMatching_apply_of_ne D'.toPDCode emb hh_emb hy2_not_h hy2_not_eh, hD'_y2,
            show (swap 0 1 * swap 2 3 : Perm (Fin 4)) 2 = 3 by decide]
        · change (hmMatching D'.toPDCode emb hh_emb).val y₃ = _
          have hy3_not_h : ∀ r : Fin 3, y₃ ≠ emb r := by
            intro r; fin_cases r <;> simp [h0, h1, h2, x₀, y₁, xd, y₃, e']
          have hy3_not_eh : ∀ r : Fin 3, y₃ ≠ D'.toPDCode.edgePair.val (emb r) := by
            intro r; fin_cases r
            · simp [h0, hD'_x0, y₀, y₃, e']
            · simp [h1, hD'_y1, x₂, y₃, e']
            · simp [h2, hxd_ep, xc, y₃, e']
          rw [Unoriented.hmMatching_apply_of_ne D'.toPDCode emb hh_emb hy3_not_h hy3_not_eh,
            D'.toPDCode.edgePair.apply_eq_of_apply_eq hD'_y2,
            show (swap 0 1 * swap 2 3 : Perm (Fin 4)) 3 = 2 by decide]
    · dsimp only [E', D', W₂, W₁, W₁_true, W₁_false, W₁_false₀]
      rw [toPDCode_shmRewire, Unoriented.hmRewire_crossinglessComponentCount,
        toPDCode_reidemeisterOne, PDCode.reidemeisterOne_crossinglessComponentCount,
        toPDCode_adjoinKink, PDCode.adjoinKink_crossinglessComponentCount]
      split_ifs
      · rw [toPDCode_adjoinKink, PDCode.adjoinKink_crossinglessComponentCount]
        simp [V_base, stripVirtualizeCircles, toPDCode_virtualizeCrossing]
      · rw [relabel_toPDCode, PDCode.relabel_crossinglessComponentCount,
          toPDCode_rotateCrossing, PDCode.rotateCrossing_crossinglessComponentCount,
          toPDCode_adjoinKink, PDCode.adjoinKink_crossinglessComponentCount]
        simp [V_base, stripVirtualizeCircles, toPDCode_virtualizeCrossing]
    · induction j using Fin.lastCases with
      | last => simp [E', D', W₂, W₁, W₁_true, W₁_false, W₁_false₀, V_base, stripVirtualizeCircles]
      | cast j =>
        induction j using Fin.lastCases with
        | last =>
          dsimp only [E', D', W₂, W₁, W₁_true, W₁_false, W₁_false₀, V_base, stripVirtualizeCircles]
          rw [toPDCode_shmRewire, Unoriented.hmRewire_overPair, toPDCode_reidemeisterOne,
            PDCode.reidemeisterOne_overPair_castSucc, toPDCode_adjoinKink]
          split_ifs
          · simp [toPDCode_adjoinKink, PDCode.adjoinKink_overPair, b]
          · simp [relabel_toPDCode, PDCode.relabel_overPair, toPDCode_rotateCrossing,
              PDCode.rotateCrossing_overPair_self, toPDCode_adjoinKink,
              PDCode.adjoinKink_overPair, b]
        | cast j =>
          dsimp only [E', D', W₂, W₁, W₁_true, W₁_false, W₁_false₀, V_base, stripVirtualizeCircles]
          rw [toPDCode_shmRewire, Unoriented.hmRewire_overPair, toPDCode_reidemeisterOne,
            PDCode.reidemeisterOne_overPair_castSucc, toPDCode_adjoinKink]
          split_ifs
          · simp [toPDCode_adjoinKink, PDCode.adjoinKink_overPair]
          · simp [relabel_toPDCode, PDCode.relabel_overPair, toPDCode_rotateCrossing,
              toPDCode_adjoinKink, PDCode.adjoinKink_overPair]
  have hcomp_E' :
      (hmRewire D'.toPDCode emb hh_emb).componentCount = D'.toPDCode.componentCount := by
    rw [← toPDCode_shmRewire]
    change E'.toPDCode.componentCount = D'.toPDCode.componentCount
    rw [hW₂_pd]; dsimp only [W₂, W₁, W₁_true, W₁_false, W₁_false₀]
    rw [toPDCode_adjoinKink, PDCode.componentCount_adjoinKink, PDCode.componentCount_adjoinCircle]
    split_ifs
    · rw [toPDCode_adjoinKink, PDCode.componentCount_adjoinKink, PDCode.componentCount_adjoinCircle]
      have hcomp_D' : D'.toPDCode.componentCount = D.toPDCode.componentCount :=
        (IsVirtualReidemeisterMove.reidemeisterOne D a₀ true).componentCount_eq.symm
      have hV_cc : V.toPDCode.componentCount = D.toPDCode.componentCount := by
        dsimp only [V]; rw [toPDCode_virtualizeCrossing]
        exact Unoriented.componentCount_virtualizeCrossing D.toPDCode (Fin.last n)
      have hV_eq : V.toPDCode = V_base.toPDCode.adjoinCircle.adjoinCircle := by
        apply PDCode.ext <;>
          simp [V_base, stripVirtualizeCircles, V, toPDCode_virtualizeCrossing,
            Unoriented.virtualizeCrossing_crossinglessComponentCount, hdet,
            PDCode.adjoinCircle_halfEdge, PDCode.adjoinCircle_edgePair,
            PDCode.adjoinCircle_crossinglessComponentCount, PDCode.adjoinCircle_overPair]
      rw [hV_eq, PDCode.componentCount_adjoinCircle, PDCode.componentCount_adjoinCircle] at hV_cc
      omega
    · rw [relabel_toPDCode, PDCode.componentCount_relabel, toPDCode_rotateCrossing,
        PDCode.componentCount_rotateCrossing, toPDCode_adjoinKink,
        PDCode.componentCount_adjoinKink, PDCode.componentCount_adjoinCircle]
      have hcomp_D' : D'.toPDCode.componentCount = D.toPDCode.componentCount :=
        (IsVirtualReidemeisterMove.reidemeisterOne D a₀ true).componentCount_eq.symm
      have hV_cc : V.toPDCode.componentCount = D.toPDCode.componentCount := by
        dsimp only [V]; rw [toPDCode_virtualizeCrossing]
        exact Unoriented.componentCount_virtualizeCrossing D.toPDCode (Fin.last n)
      have hV_eq : V.toPDCode = V_base.toPDCode.adjoinCircle.adjoinCircle := by
        apply PDCode.ext <;>
          simp [V_base, stripVirtualizeCircles, V, toPDCode_virtualizeCrossing,
            Unoriented.virtualizeCrossing_crossinglessComponentCount, hdet,
            PDCode.adjoinCircle_halfEdge, PDCode.adjoinCircle_edgePair,
            PDCode.adjoinCircle_crossinglessComponentCount, PDCode.adjoinCircle_overPair]
      rw [hV_eq, PDCode.componentCount_adjoinCircle, PDCode.componentCount_adjoinCircle] at hV_cc
      omega
  have hE'_ori : E'.orientation = W₂.orientation := by
    funext z
    obtain ⟨w, rfl⟩ := e'.surjective z
    dsimp only [E', D', W₂, W₁, W₁_true, W₁_false, W₁_false₀, e']
    rw [orientation_shmRewire]
    rcases w with w | sy
    · rw [orientation_adjoinKink_inl]
      obtain ⟨u, rfl⟩ := e.surjective w
      rw [orientation_reidemeisterOne_inl]
      rcases u with x | sx
      · split_ifs
        · dsimp only [V_base, stripVirtualizeCircles, e]
          rw [orientation_adjoinKink_inl, orientation_virtualizeCrossing, hslot_inl]
        · rw [relabel_orientation, Equiv.symm_symm, hρ_inl, rotateCrossing_orientation,
            orientation_adjoinKink_inl]
          dsimp only [V_base, stripVirtualizeCircles, e]
          rw [orientation_virtualizeCrossing, hslot_inl]
      · split_ifs with ho
        · fin_cases sx <;> dsimp only <;>
            simp [e, a₀, a₁, b₀, b₁, hb₀_ori, hb₁_ori, ho, o₀, o₁, orientation_adjoinKink_inr]
        · have ho1 : o₁ = o₀ := by
            revert ho; generalize o₁ = x₁, o₀ = x₀
            cases x₁ <;> cases x₀ <;> simp
          rw [relabel_orientation, Equiv.symm_symm, hρ_inr, rotateCrossing_orientation]
          fin_cases sx <;> dsimp only <;>
            simp [e, a₀, a₁, b₀, b₁, hb₀_ori, hb₁_ori, ho1, o₀, o₁, orientation_adjoinKink_inr]
    · rw [orientation_adjoinKink_inr]
      fin_cases sy
      · exact orientation_reidemeisterOne_zero D a₀ true
      · exact orientation_reidemeisterOne_one D a₀ true
      · exact orientation_reidemeisterOne_two D a₀ true
      · exact orientation_reidemeisterOne_three D a₀ true
  have s1 : VirtualSHmEquiv 3 D D' :=
    VirtualReidemeisterEquiv.toVirtualSHmEquiv 3
      ((virtualReidemeisterEquiv_def _ _).mpr
        (Relation.EqvGen.rel _ _ (.reidemeisterOne D a₀ true)))
  have s2 : VirtualSHmEquiv 3 D' E' :=
    (virtualSHmEquiv_def 3 _ _).mpr
      (Relation.EqvGen.rel _ _
        (Or.inr (isSHmMove_mk_iff.mpr ⟨emb, hh_emb, hori_emb, hcomp_E', rfl⟩)))
  have hvr_E'W₂ : VirtualReidemeisterEquiv E' W₂ :=
    virtualReidemeisterEquiv_of_toPDCode_eq_orientation_eq hW₂_pd hE'_ori
  have hvr_W₂V : VirtualReidemeisterEquiv W₂ V := by
    have hcircles : (V_base.adjoinCircle o₀).adjoinCircle o₁ = V := by
      apply OrientedPDCode.ext
      · refine PDCode.ext (by simp [V, V_base, stripVirtualizeCircles])
          (by simp [V, V_base, stripVirtualizeCircles]) ?_
          (funext fun _ ↦ by simp [V, V_base, stripVirtualizeCircles])
        rw [toPDCode_adjoinCircle, PDCode.adjoinCircle_crossinglessComponentCount,
          toPDCode_adjoinCircle, PDCode.adjoinCircle_crossinglessComponentCount]
        simp [V, V_base, Unoriented.virtualizeCrossing_crossinglessComponentCount, hdet,
          Nat.add_assoc]
      · funext _; simp [V, V_base, stripVirtualizeCircles]
      · rw [crossinglessComponents_adjoinCircle, crossinglessComponents_adjoinCircle]
        dsimp only [V, V_base, stripVirtualizeCircles]
        rw [crossinglessComponents_virtualizeCrossing, hm02, hp1_1]
        simp [o₀, o₁, a₀, a₁, PDCode.crossing_apply, hhalf, PDCode.crossingSlotEquiv_succ_last, e,
          Multiset.cons_swap]
    have hflip : VirtualReidemeisterEquiv ((V_base.adjoinCircle o₀).adjoinCircle (!o₀))
        ((V_base.adjoinCircle o₀).adjoinCircle o₁) := by
      by_cases ho : o₁ = !o₀
      · rw [ho]
      · have ho_eq : o₁ = o₀ := by
          revert ho; generalize o₁ = x₁, o₀ = x₀
          cases x₁ <;> cases x₀ <;> simp
        rw [ho_eq]
        exact (virtualReidemeisterEquiv_adjoinCircle_not (V_base.adjoinCircle o₀) o₀).symm
    have sA : VirtualReidemeisterEquiv W₂ (W₁.adjoinCircle o₀) :=
      (virtualReidemeisterEquiv_def _ _).mpr
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (.adjoinKink W₁ o₀ true)))
    have hcomm_sign : ∀ (o_k s : Bool),
        (V_base.adjoinKink o_k s).adjoinCircle o₀ =
          (V_base.adjoinCircle o₀).adjoinKink o_k s := fun o_k s ↦ by
      apply OrientedPDCode.ext
      · refine PDCode.ext ?_ ?_ ?_ (funext fun j ↦ ?_)
        · simp [toPDCode_adjoinCircle, PDCode.adjoinCircle_halfEdge,
            toPDCode_adjoinKink, PDCode.adjoinKink_halfEdge]
        · apply Subtype.ext; refine Equiv.ext fun u ↦ ?_
          obtain ⟨v, rfl⟩ := e.surjective u
          rcases v with x | slot <;>
            simp [e, PDCode.adjoinKink_edgePair_inl, PDCode.adjoinKink_edgePair_inr,
              toPDCode_adjoinCircle, PDCode.adjoinCircle_edgePair]
        · simp [toPDCode_adjoinCircle, PDCode.adjoinCircle_crossinglessComponentCount,
            toPDCode_adjoinKink, PDCode.adjoinKink_crossinglessComponentCount]
        · simp [toPDCode_adjoinCircle, PDCode.adjoinCircle_overPair,
            toPDCode_adjoinKink, PDCode.adjoinKink_overPair]
      · funext u
        obtain ⟨v, rfl⟩ := e.surjective u
        rw [orientation_adjoinCircle]
        rcases v with x | slot <;>
          simp [e, orientation_adjoinKink_inl, orientation_adjoinKink_inr, orientation_adjoinCircle]
      · rw [crossinglessComponents_adjoinCircle, crossinglessComponents_adjoinKink,
          crossinglessComponents_adjoinKink, crossinglessComponents_adjoinCircle]
    have sW₁ : VirtualReidemeisterEquiv (W₁.adjoinCircle o₀)
        ((V_base.adjoinCircle o₀).adjoinCircle (!o₀)) := by
      dsimp only [W₁]; split_ifs
      · dsimp only [W₁_true]; rw [hcomm_sign (!o₀) b]
        exact (virtualReidemeisterEquiv_def _ _).mpr
          (Relation.EqvGen.symm _ _
            (Relation.EqvGen.rel _ _ (.adjoinKink (V_base.adjoinCircle o₀) (!o₀) b)))
      · have hrel_comm :
            W₁_false.adjoinCircle o₀ =
              ((W₁_false₀.rotateCrossing (Fin.last n)).adjoinCircle o₀).relabel
                ρ.symm (Equiv.refl (Fin (n + 1))) := by
          apply OrientedPDCode.ext
          · refine PDCode.ext ?_ ?_ ?_ (funext fun j ↦ ?_)
            · simp [W₁_false, relabel_toPDCode, PDCode.relabel_halfEdge,
                toPDCode_adjoinCircle, PDCode.adjoinCircle_halfEdge]
            · apply Subtype.ext; refine Equiv.ext fun u ↦ ?_
              simp [W₁_false, relabel_toPDCode, PDCode.relabel_edgePair,
                toPDCode_adjoinCircle, PDCode.adjoinCircle_edgePair]
            · simp [W₁_false, relabel_toPDCode, PDCode.relabel_crossinglessComponentCount,
                toPDCode_adjoinCircle, PDCode.adjoinCircle_crossinglessComponentCount]
            · simp [W₁_false, relabel_toPDCode, PDCode.relabel_overPair,
                toPDCode_adjoinCircle, PDCode.adjoinCircle_overPair]
          · funext u
            simp [W₁_false, relabel_orientation, orientation_adjoinCircle]
          · simp [W₁_false, relabel_crossinglessComponents, crossinglessComponents_adjoinCircle]
        have hrot_comm :
            (W₁_false₀.rotateCrossing (Fin.last n)).adjoinCircle o₀ =
              (W₁_false₀.adjoinCircle o₀).rotateCrossing (Fin.last n) := by
          apply OrientedPDCode.ext
          · refine PDCode.ext ?_ ?_ ?_ (funext fun j ↦ ?_)
            · ext z
              obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv (n + 1)).surjective z
              rw [toPDCode_adjoinCircle, PDCode.adjoinCircle_halfEdge,
                toPDCode_rotateCrossing, toPDCode_rotateCrossing]
              by_cases hc : c = Fin.last n
              · subst hc
                rw [PDCode.rotateCrossing_crossing_self, PDCode.rotateCrossing_crossing_self]
                simp [toPDCode_adjoinCircle, PDCode.adjoinCircle_halfEdge]
              · rw [PDCode.rotateCrossing_crossing_of_ne _ (Fin.last n) hc,
                  PDCode.rotateCrossing_crossing_of_ne _ (Fin.last n) hc]
                simp [toPDCode_adjoinCircle, PDCode.adjoinCircle_halfEdge]
            · apply Subtype.ext; refine Equiv.ext fun u ↦ ?_
              simp [toPDCode_rotateCrossing, PDCode.rotateCrossing_edgePair,
                toPDCode_adjoinCircle, PDCode.adjoinCircle_edgePair]
            · simp [toPDCode_rotateCrossing, PDCode.rotateCrossing_crossinglessComponentCount,
                toPDCode_adjoinCircle, PDCode.adjoinCircle_crossinglessComponentCount]
            · rw [toPDCode_adjoinCircle, PDCode.adjoinCircle_overPair,
                toPDCode_rotateCrossing, toPDCode_rotateCrossing]
              by_cases hj : j = Fin.last n
              · subst hj
                rw [PDCode.rotateCrossing_overPair_self, PDCode.rotateCrossing_overPair_self]
                simp [toPDCode_adjoinCircle, PDCode.adjoinCircle_overPair]
              · rw [PDCode.rotateCrossing_overPair_of_ne _ (Fin.last n) hj,
                  PDCode.rotateCrossing_overPair_of_ne _ (Fin.last n) hj]
                simp [toPDCode_adjoinCircle, PDCode.adjoinCircle_overPair]
          · funext u
            simp [rotateCrossing_orientation, orientation_adjoinCircle]
          · simp [rotateCrossing_crossinglessComponents, crossinglessComponents_adjoinCircle]
        have s1' : VirtualReidemeisterEquiv (W₁_false.adjoinCircle o₀)
            ((W₁_false₀.rotateCrossing (Fin.last n)).adjoinCircle o₀) := by
          rw [hrel_comm]
          exact (virtualReidemeisterEquiv_def _ _).mpr
            (Relation.EqvGen.symm _ _
              (Relation.EqvGen.rel _ _
                (.relabel ((W₁_false₀.rotateCrossing (Fin.last n)).adjoinCircle o₀) ρ.symm
                  (Equiv.refl (Fin (n + 1))))))
        have s2' : VirtualReidemeisterEquiv
            ((W₁_false₀.rotateCrossing (Fin.last n)).adjoinCircle o₀)
            (W₁_false₀.adjoinCircle o₀) := by
          rw [hrot_comm]
          exact (virtualReidemeisterEquiv_def _ _).mpr
            (Relation.EqvGen.symm _ _
              (Relation.EqvGen.rel _ _
                (.rotateCrossing (W₁_false₀.adjoinCircle o₀) (Fin.last n))))
        have s3' : VirtualReidemeisterEquiv (W₁_false₀.adjoinCircle o₀)
            ((V_base.adjoinCircle o₀).adjoinCircle (!o₀)) := by
          dsimp only [W₁_false₀]; rw [hcomm_sign o₀ (!b)]
          exact ((virtualReidemeisterEquiv_def _ _).mpr
            (Relation.EqvGen.symm _ _
              (Relation.EqvGen.rel _ _ (.adjoinKink (V_base.adjoinCircle o₀) o₀ (!b))))).trans
            (virtualReidemeisterEquiv_adjoinCircle_not (V_base.adjoinCircle o₀) o₀)
        exact s1'.trans (s2'.trans s3')
    rw [hcircles] at hflip
    exact sA.trans (sW₁.trans hflip)
  exact s1.trans (s2.trans (VirtualReidemeisterEquiv.toVirtualSHmEquiv 3 (hvr_E'W₂.trans hvr_W₂V)))

end Oriented

end Papers.arxiv_2211_00459
