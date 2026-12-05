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

public import Papers.arxiv_2211_00459.IsolatedHopfVirtualization

/-!
# Lemma 2.2: Opposite-Slot Self-Edge Cases in `SH(3)`

This module handles the opposite-slot self-edge configurations (`0 ↔ 2` with `1, 3` external,
or `1 ↔ 3` with `0, 2` external) at crossing `Fin.last n` in Lemma 2.2 of
Ali–Yang–Hussain–Sheikh, realizing `virtualizeCrossing D (Fin.last n)` in
`Oriented.VirtualSHmEquiv 3` by one `$SH(3)$` move and one `VR1` kink removal (after a
slot-rotation relabelling when `1 ↔ 3`).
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

/-- Opposite-slot `(0, 2)` self-edge case of Lemma 2.2: when `0 ↔ 2` is a self-edge at `Fin.last n`
and `1` connects to an external half-edge `u₁`, one `$SH(3)$` move followed by one `VR1` kink
removal realizes `virtualizeCrossing D (Fin.last n)`. -/
theorem virtualSHmEquiv_three_virtualizeCrossing_last_of_opp02 {n : ℕ}
    (D : OrientedPDCode (n + 1)) (hhalf : D.halfEdge = 1)
    (h02 : D.edgePair.val (PDCode.halfEdgeSuccEquiv n (.inr 0)) =
      PDCode.halfEdgeSuccEquiv n (.inr 2))
    (u₁ : Fin (4 * n))
    (hu1 : D.edgePair.val (PDCode.halfEdgeSuccEquiv n (.inr 1)) =
      PDCode.halfEdgeSuccEquiv n (.inl u₁)) :
    VirtualSHmEquiv 3 D (virtualizeCrossing D (Fin.last n)) := by
  let e := PDCode.halfEdgeSuccEquiv n
  let a₀ := e (.inr 0); let b₀ := e (.inr 2); let a₁ := e (.inr 1); let b₁ := e (.inr 3)
  let V := virtualizeCrossing D (Fin.last n)
  let b := D.overPair (Fin.last n)
  let o₀ := D.orientation a₀
  let o₁ := D.orientation a₁
  have hslot_inl (x : Fin (4 * n)) :
      virtSlotEquiv D.toPDCode (Fin.last n) (.inl x) = e (.inl x) := by
    obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective x
    rw [virtSlotEquiv_inl, PDCode.crossing_apply, hhalf, Perm.one_apply, Fin.succAbove_last]
    exact PDCode.crossingSlotEquiv_succ_castSucc i s
  have hslot_inr (s : Fin 4) :
      virtSlotEquiv D.toPDCode (Fin.last n) (.inr s) = e (.inr s) := by
    rw [virtSlotEquiv_inr, PDCode.crossing_apply, hhalf, Perm.one_apply]
    exact PDCode.crossingSlotEquiv_succ_last s
  have hslot_all : virtSlotEquiv D.toPDCode (Fin.last n) = e :=
    Equiv.ext fun w ↦ by
      rcases w with x | s
      · exact hslot_inl x
      · exact hslot_inr s
  have hm_inr (s : Fin 4) {y : Fin (4 * n) ⊕ Fin 4} :
      (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr s) = y ↔
        D.edgePair.val (e (.inr s)) = e y := by
    rw [virtSlotMatching_val, Equiv.permCongr_apply, Equiv.symm_symm, hslot_all,
      Equiv.symm_apply_eq]
  have hm_inl (x : Fin (4 * n)) {y : Fin (4 * n) ⊕ Fin 4} :
      (virtSlotMatching D.toPDCode (Fin.last n)).val (.inl x) = y ↔
        D.edgePair.val (e (.inl x)) = e y := by
    rw [virtSlotMatching_val, Equiv.permCongr_apply, Equiv.symm_symm, hslot_all,
      Equiv.symm_apply_eq]
  have h02e : D.edgePair.val a₀ = b₀ := h02
  have hu1e : D.edgePair.val a₁ = e (.inl u₁) := hu1
  have hex_v1 : ∃ v₁ : Fin (4 * n), D.edgePair.val b₁ = e (.inl v₁) := by
    obtain ⟨w, hw⟩ := e.surjective (D.edgePair.val b₁)
    replace hw := hw.symm
    rcases w with v₁ | t
    · exact ⟨v₁, hw⟩
    · fin_cases t
      · exact absurd ((D.edgePair.apply_eq_of_apply_eq hw).symm.trans h02e)
          (e.injective.ne (Sum.inr_injective.ne (by decide)))
      · exact absurd ((D.edgePair.apply_eq_of_apply_eq hw).symm.trans hu1e)
          (e.injective.ne Sum.inr_ne_inl)
      · exact absurd ((D.edgePair.apply_eq_of_apply_eq hw).symm.trans
          (D.edgePair.apply_eq_of_apply_eq h02e))
          (e.injective.ne (Sum.inr_injective.ne (by decide)))
      · exact absurd hw (D.edgePair.apply_ne b₁)
  obtain ⟨v₁, hv1⟩ := hex_v1
  have hu1v1 : u₁ ≠ v₁ := by
    intro h; subst h
    have := D.edgePair.val.injective (hu1.trans hv1.symm)
    exact e.injective.ne (Sum.inr_injective.ne (by decide)) this
  let z₁ := e (.inl u₁)
  let z₃ := e (.inl v₁)
  have hb₀_ori : D.orientation b₀ = !o₀ := by
    simpa [a₀, b₀, o₀, e, PDCode.oppositeCrossingSlot_apply] using
      orientation_oppositeCrossingSlot_of_halfEdge_one D hhalf 0
  have hb₁_ori : D.orientation b₁ = !o₁ := by
    simpa [a₁, b₁, o₁, e, PDCode.oppositeCrossingSlot_apply] using
      orientation_oppositeCrossingSlot_of_halfEdge_one D hhalf 1
  have hz₁_ori : D.orientation z₁ = !o₁ := by
    have h := D.orientation_edgePair a₁; rw [hu1] at h; exact h
  have hz₃_ori : D.orientation z₃ = o₁ := by
    have h := D.orientation_edgePair b₁; rw [hv1, hb₁_ori, Bool.not_not] at h; exact h
  have hm0 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 0) = .inr 2 := (hm_inr 0).mpr h02
  have hm1 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 1) = .inl u₁ := (hm_inr 1).mpr hu1
  have hm3 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 3) = .inl v₁ := (hm_inr 3).mpr hv1
  have h02' : (Sum.inr 2 : Fin (4 * n) ⊕ Fin 4) ≠ .inr 0 := Sum.inr_injective.ne (by decide)
  have h13' : (Sum.inr 3 : Fin (4 * n) ⊕ Fin 4) ≠ .inr 1 := Sum.inr_injective.ne (by decide)
  have h10' : (Sum.inr 1 : Fin (4 * n) ⊕ Fin 4) ≠ .inr 0 := Sum.inr_injective.ne (by decide)
  have h12' : (Sum.inr 1 : Fin (4 * n) ⊕ Fin 4) ≠ .inr 2 := Sum.inr_injective.ne (by decide)
  have hp1_1 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 1) = .inl u₁ := by
    have hm2 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 2) = .inr 0 :=
      (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hm0
    rw [virtPinchedOnce_def,
      PerfectMatching.reconnect_val_of_ne h10' h12'
        (by rw [hm0]; exact Sum.inr_injective.ne (by decide))
        (by rw [hm2]; exact Sum.inr_injective.ne (by decide)), hm1]
  have hp1_3 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 3) = .inl v₁ := by
    have hm2 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 2) = .inr 0 :=
      (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hm0
    rw [virtPinchedOnce_def,
      PerfectMatching.reconnect_val_of_ne (Sum.inr_injective.ne (by decide))
        (Sum.inr_injective.ne (by decide))
        (by rw [hm0]; exact Sum.inr_injective.ne (by decide))
        (by rw [hm2]; exact Sum.inr_injective.ne (by decide)), hm3]
  have hdet : detachedVirtualCircleCount D.toPDCode (Fin.last n) = 1 := by
    rw [detachedVirtualCircleCount_def, hm0, hp1_1]; simp
  have hV_ep_u1 : V.toPDCode.edgePair.val u₁ = v₁ := by
    apply Sum.inl_injective (β := Fin 4)
    have hv : (virtPinchedTwice D.toPDCode (Fin.last n)).val (.inl u₁) =
        .inl (V.toPDCode.edgePair.val u₁) := by
      rw [virtPinchedTwice_val, Perm.sumCongr_apply, Sum.map_inl]; simp [V]
    rw [← hv, virtPinchedTwice_def, ← hp1_1, PerfectMatching.reconnect_val_val_self h13', hp1_3]
  let V_base : OrientedPDCode n := stripVirtualizeCircles D (Fin.last n)
  have hV_adjoin : V = V_base.adjoinCircle o₀ := by
    apply OrientedPDCode.ext
    · refine PDCode.ext (by simp [V, V_base, stripVirtualizeCircles])
        (by simp [V, V_base, stripVirtualizeCircles]) ?_
        (funext fun _ ↦ by simp [V, V_base, stripVirtualizeCircles])
      rw [toPDCode_adjoinCircle, PDCode.adjoinCircle_crossinglessComponentCount]
      simp [V, V_base, Unoriented.virtualizeCrossing_crossinglessComponentCount, hdet]
    · funext _; simp [V, V_base, stripVirtualizeCircles]
    · rw [crossinglessComponents_adjoinCircle]
      dsimp only [V, V_base, stripVirtualizeCircles]
      rw [crossinglessComponents_virtualizeCrossing, hm0, hp1_1]
      simp [o₀, a₀, PDCode.crossing_apply, hhalf, PDCode.crossingSlotEquiv_succ_last, e]
  let use3 : Bool := decide (o₁ = !o₀)
  let emb : Fin 3 ↪ Fin (4 * (n + 1)) :=
    { toFun := ![if use3 then b₀ else a₀, a₁, z₃]
      inj' i j hij := by
        dsimp only [use3] at hij
        split_ifs at hij <;> fin_cases i <;> fin_cases j <;>
          simp_all [a₀, b₀, a₁, z₃, e] }
  have hh_emb : HasDistinctArcs D.toPDCode emb := by
    rw [Unoriented.hasDistinctArcs_iff]
    intro i j hij
    have hvals : ∀ r : Fin 3, D.edgePair.val (emb r) =
        ![if use3 then a₀ else b₀, z₁, b₁] r := fun r ↦ by
      fin_cases r
      · dsimp only [emb, use3]; split_ifs
        · exact D.edgePair.apply_eq_of_apply_eq h02
        · exact h02
      · exact hu1
      · exact D.edgePair.apply_eq_of_apply_eq hv1
    rw [hvals] at hij
    fin_cases i <;> fin_cases j <;> simp only [emb, Function.Embedding.coeFn_mk,
      use3, a₀, b₀, a₁, b₁, z₁, z₃] at hij
    all_goals first
      | exact e.injective.ne (Sum.inr_injective.ne (by decide)) hij
      | exact e.injective.ne Sum.inl_ne_inr hij
      | exact e.injective.ne Sum.inr_ne_inl hij
      | exact hu1v1.symm (Sum.inl.inj (e.injective hij))
      | (split_ifs at hij <;>
          first
          | exact e.injective.ne (Sum.inr_injective.ne (by decide)) hij
          | exact e.injective.ne Sum.inl_ne_inr hij
          | exact e.injective.ne Sum.inr_ne_inl hij)
  have hori_emb : ∀ r : Fin 3,
      D.orientation (D.edgePair.val (emb r)) = !D.orientation (emb (finRotate 3 r)) := by
    intro r
    have hsrc : ∀ k : Fin 3, D.orientation (emb k) = o₁ := fun k ↦ by
      fin_cases k
      · change D.orientation (if use3 then b₀ else a₀) = o₁
        dsimp only [use3]; split_ifs with h
        · rw [hb₀_ori]
          revert h; generalize o₁ = x₁, o₀ = x₀
          cases x₁ <;> cases x₀ <;> simp
        · change o₀ = o₁
          revert h; generalize o₁ = x₁, o₀ = x₀
          cases x₁ <;> cases x₀ <;> simp
      · rfl
      · exact hz₃_ori
    rw [D.orientation_edgePair, hsrc r, hsrc (finRotate 3 r)]
  let E : OrientedPDCode (n + 1) := shmRewire D emb hh_emb hori_emb
  let W_true : OrientedPDCode (n + 1) := V_base.adjoinKink (!o₀) b
  let W₀ : OrientedPDCode (n + 1) := V_base.adjoinKink o₀ (!b)
  let rot4 : Fin (4 * n) ⊕ Fin 4 ≃ Fin (4 * n) ⊕ Fin 4 :=
    Equiv.sumCongr (Equiv.refl (Fin (4 * n))) (finRotate 4)
  let ρ : Fin (4 * (n + 1)) ≃ Fin (4 * (n + 1)) := e.permCongr rot4
  let W₁ : OrientedPDCode (n + 1) := W₀.rotateCrossing (Fin.last n)
  let W_false : OrientedPDCode (n + 1) := W₁.relabel ρ.symm (Equiv.refl (Fin (n + 1)))
  let W : OrientedPDCode (n + 1) := if use3 then W_true else W_false
  have hρ_inl (x : Fin (4 * n)) : ρ (e (.inl x)) = e (.inl x) := by simp [ρ, rot4]
  have hρ_inr (s : Fin 4) : ρ (e (.inr s)) = e (.inr (s + 1)) := by
    simp only [ρ, rot4, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
      Sum.map_inr]
    fin_cases s <;> rfl
  have hρ_symm_inl (x : Fin (4 * n)) : ρ.symm (e (.inl x)) = e (.inl x) := by
    rw [Equiv.symm_apply_eq, hρ_inl]
  have hρ_symm_inr (s : Fin 4) : ρ.symm (e (.inr (s + 1))) = e (.inr s) := by
    rw [Equiv.symm_apply_eq, hρ_inr]
  have hV_base_half : V_base.toPDCode.halfEdge = 1 := by
    dsimp only [V_base, stripVirtualizeCircles, V]
    rw [toPDCode_virtualizeCrossing, Unoriented.virtualizeCrossing_halfEdge]
  have h1_eq :
      (PDCode.halfEdgeSuccEquiv n).permCongr (V_base.toPDCode.halfEdge.sumCongr 1) = 1 := by
    ext z; simp [hV_base_half, Equiv.permCongr_apply]
  have hW_false_half : W_false.toPDCode.halfEdge = 1 := by
    dsimp only [W_false]
    rw [relabel_toPDCode, PDCode.relabel_halfEdge, PDCode.crossingBlockEquiv_refl]
    refine Equiv.ext fun z ↦ ?_
    obtain ⟨w, rfl⟩ := e.surjective z
    change ρ.symm (W₁.toPDCode.halfEdge (e w)) = e w
    rcases w with x | s
    · obtain ⟨⟨i, r⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective x
      have hx : e (.inl (PDCode.crossingSlotEquiv n (i, r))) =
          PDCode.crossingSlotEquiv (n + 1) (i.castSucc, r) :=
        (PDCode.crossingSlotEquiv_succ_castSucc i r).symm
      rw [hx]
      dsimp only [W₁, W₀]
      rw [toPDCode_rotateCrossing,
        PDCode.rotateCrossing_crossing_of_ne (V_base.adjoinKink o₀ (!b)).toPDCode
          (Fin.last n) (Fin.castSucc_ne_last i) r,
        toPDCode_adjoinKink, PDCode.adjoinKink_halfEdge, h1_eq, Perm.one_apply, ← hx, hρ_symm_inl]
    · have hs : e (.inr s) = PDCode.crossingSlotEquiv (n + 1) (Fin.last n, s) :=
        (PDCode.crossingSlotEquiv_succ_last s).symm
      rw [hs]
      dsimp only [W₁, W₀]
      rw [toPDCode_rotateCrossing,
        PDCode.rotateCrossing_crossing_self (V_base.adjoinKink o₀ (!b)).toPDCode (Fin.last n) s,
        toPDCode_adjoinKink, PDCode.adjoinKink_halfEdge, h1_eq, Perm.one_apply,
        PDCode.crossingSlotEquiv_succ_last, hρ_symm_inr, hs]
  have hEW_pd : E.toPDCode = W.toPDCode := by
    refine PDCode.ext ?_ ?_ ?_ (funext fun j ↦ ?_)
    · dsimp only [E, W, W_true]
      rw [toPDCode_shmRewire, Unoriented.hmRewire_halfEdge, hhalf]
      split_ifs
      · rw [toPDCode_adjoinKink, PDCode.adjoinKink_halfEdge, h1_eq]
      · exact hW_false_half.symm
    · apply Subtype.ext; refine Equiv.ext fun z ↦ ?_
      obtain ⟨w, rfl⟩ := e.surjective z
      dsimp only [E]
      rw [toPDCode_shmRewire, Unoriented.hmRewire_edgePair]
      have h1 : emb 1 = a₁ := rfl
      have h2 : emb 2 = z₃ := rfl
      rcases w with x | s
      · by_cases hxu1 : x = u₁
        · subst x
          have h := Unoriented.hmMatching_apply_edgePair_h D.toPDCode emb hh_emb 1
          rw [h1, hu1] at h
          rw [h]
          change emb 2 = W.toPDCode.edgePair.val (e (.inl u₁))
          rw [h2]
          dsimp only [z₃, W, W_true, W_false, W₁, W₀, V_base, stripVirtualizeCircles]
          split_ifs
          · simp only [toPDCode_virtualizeCrossing, Unoriented.virtualizeCrossing_halfEdge,
              toPDCode_adjoinKink, PDCode.adjoinKink_edgePair_inl, e]
            exact congrArg (PDCode.halfEdgeSuccEquiv n ∘ Sum.inl)
              (by simpa [V] using hV_ep_u1 :
                (Unoriented.virtualizeCrossing D.toPDCode (Fin.last n)).edgePair.val u₁ = v₁).symm
          · simp only [toPDCode_virtualizeCrossing, Unoriented.virtualizeCrossing_halfEdge,
              relabel_toPDCode, toPDCode_rotateCrossing, toPDCode_adjoinKink,
              PDCode.relabel_edgePair, PDCode.rotateCrossing_edgePair,
              PerfectMatching.congr_val, Equiv.permCongr_apply, Equiv.symm_symm,
              hρ_inl, hρ_symm_inl, PDCode.adjoinKink_edgePair_inl, e]
            exact congrArg (PDCode.halfEdgeSuccEquiv n ∘ Sum.inl)
              (by simpa [V] using hV_ep_u1 :
                (Unoriented.virtualizeCrossing D.toPDCode (Fin.last n)).edgePair.val u₁ = v₁).symm
        · by_cases hxv1 : x = v₁
          · subst x
            have h := Unoriented.hmMatching_apply_h D.toPDCode emb hh_emb 2
            rw [h2] at h
            rw [h]
            change D.toPDCode.edgePair.val (emb 1) = W.toPDCode.edgePair.val (e (.inl v₁))
            rw [h1, hu1]
            have hV_ep_v1 : V.toPDCode.edgePair.val v₁ = u₁ :=
              V.toPDCode.edgePair.apply_eq_of_apply_eq hV_ep_u1
            dsimp only [W, W_true, W_false, W₁, W₀, V_base, stripVirtualizeCircles]
            split_ifs
            · simp only [toPDCode_virtualizeCrossing, Unoriented.virtualizeCrossing_halfEdge,
                toPDCode_adjoinKink, PDCode.adjoinKink_edgePair_inl, e]
              exact congrArg (PDCode.halfEdgeSuccEquiv n ∘ Sum.inl)
                (by simpa [V] using hV_ep_v1 :
                  (Unoriented.virtualizeCrossing D.toPDCode (Fin.last n)).edgePair.val v₁ = u₁).symm
            · simp only [toPDCode_virtualizeCrossing, Unoriented.virtualizeCrossing_halfEdge,
                relabel_toPDCode, toPDCode_rotateCrossing, toPDCode_adjoinKink,
                PDCode.relabel_edgePair, PDCode.rotateCrossing_edgePair,
                PerfectMatching.congr_val, Equiv.permCongr_apply, Equiv.symm_symm,
                hρ_inl, hρ_symm_inl, PDCode.adjoinKink_edgePair_inl, e]
              exact congrArg (PDCode.halfEdgeSuccEquiv n ∘ Sum.inl)
                (by simpa [V] using hV_ep_v1 :
                  (Unoriented.virtualizeCrossing D.toPDCode (Fin.last n)).edgePair.val v₁ = u₁).symm
          · have hx_not_h : ∀ r : Fin 3, e (.inl x) ≠ emb r := fun r ↦ by
              fin_cases r <;> simp [emb, a₀, b₀, a₁, z₃, hxv1]; split_ifs <;> simp [e]
            have hx_not_eh : ∀ r : Fin 3, e (.inl x) ≠ D.toPDCode.edgePair.val (emb r) := by
              intro r
              rcases r with ⟨_ | _ | _ | k, hk⟩
              · change e (.inl x) ≠ D.toPDCode.edgePair.val (emb 0)
                by_cases huse : use3 = true
                · have he0 : emb 0 = b₀ := ite_eq_left huse
                  rw [he0, D.edgePair.apply_eq_of_apply_eq h02]; simp [e]
                · have he0 : emb 0 = a₀ := ite_eq_right huse
                  rw [he0, h02]; simp [e]
              · change e (.inl x) ≠ D.toPDCode.edgePair.val (emb 1)
                rw [h1, hu1]; exact e.injective.ne (Sum.inl_injective.ne hxu1)
              · change e (.inl x) ≠ D.toPDCode.edgePair.val (emb 2)
                rw [h2, D.edgePair.apply_eq_of_apply_eq hv1]; simp [b₁, e]
              · omega
            rw [Unoriented.hmMatching_apply_of_ne D.toPDCode emb hh_emb hx_not_h hx_not_eh]
            have hDx : D.toPDCode.edgePair.val (e (.inl x)) =
                e (.inl (V.toPDCode.edgePair.val x)) := by
              have hv : (virtPinchedTwice D.toPDCode (Fin.last n)).val (.inl x) =
                  .inl (V.toPDCode.edgePair.val x) := by
                rw [virtPinchedTwice_val, Perm.sumCongr_apply, Sum.map_inl]; simp [V]
              have hne_inr : ∀ q : Fin 4,
                  (virtSlotMatching D.toPDCode (Fin.last n)).val (.inl x) ≠ .inr q := by
                intro q hc
                have hm' : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr q) = .inl x := by
                  rw [← hc, PerfectMatching.apply_apply]
                have hm2 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 2) = .inr 0 :=
                  (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hm0
                rcases q with ⟨_ | _ | _ | _ | k, hk⟩
                · change (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 0) = .inl x at hm'
                  rw [hm0] at hm'; cases hm'
                · change (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 1) = .inl x at hm'
                  rw [hm1] at hm'; exact hxu1 (Sum.inl.inj hm').symm
                · change (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 2) = .inl x at hm'
                  rw [hm2] at hm'; cases hm'
                · change (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 3) = .inl x at hm'
                  rw [hm3] at hm'; exact hxv1 (Sum.inl.inj hm').symm
                · omega
              have hne_of {p : PerfectMatching (Fin (4 * n) ⊕ Fin 4)} {z}
                  (hz : p.val (.inl x) ≠ z) : Sum.inl x ≠ p.val z :=
                fun h ↦ hz (by rw [h, PerfectMatching.apply_apply])
              rcases hm : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inl x) with y | q
              · have hp1 :
                    ((virtSlotMatching D.toPDCode (Fin.last n)).reconnect (.inr 0) (.inr 2)).val
                      (.inl x) = .inl y := by
                  rw [PerfectMatching.reconnect_val_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
                    (hne_of (by rw [hm]; exact Sum.inl_ne_inr))
                    (hne_of (by rw [hm]; exact Sum.inl_ne_inr)), hm]
                rw [virtPinchedTwice_def, virtPinchedOnce_def,
                  PerfectMatching.reconnect_val_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
                    (hne_of (by rw [hp1]; exact Sum.inl_ne_inr))
                    (hne_of (by rw [hp1]; exact Sum.inl_ne_inr)), hp1] at hv
                have hy := Sum.inl.inj hv; subst y
                exact (hm_inl x).mp hm
              · exact absurd hm (hne_inr q)
            rw [hDx]
            dsimp only [W, W_true, W_false, W₁, W₀, V_base, stripVirtualizeCircles]
            split_ifs
            · simp [e, toPDCode_adjoinKink, PDCode.adjoinKink_edgePair_inl, V]
            · simp [e, relabel_toPDCode, PDCode.relabel_edgePair, PerfectMatching.congr_val,
                toPDCode_rotateCrossing, PDCode.rotateCrossing_edgePair, hρ_inl, hρ_symm_inl,
                toPDCode_adjoinKink, PDCode.adjoinKink_edgePair_inl, V]
      · rcases s with ⟨_ | _ | _ | _ | k, hk⟩
        · have hs0 : (⟨0, hk⟩ : Fin 4) = 0 := rfl
          rw [hs0]; dsimp only [W, W_true, W_false, W₁, W₀]; split_ifs with huse
          · have h := Unoriented.hmMatching_apply_edgePair_h D.toPDCode emb hh_emb 0
            have he0 : emb 0 = b₀ := ite_eq_left huse
            rw [he0, D.edgePair.apply_eq_of_apply_eq h02] at h
            rw [h, toPDCode_adjoinKink, PDCode.adjoinKink_edgePair_inr,
              show PDCode.slotSmoothing true 0 = 1 by simp only [PDCode.slotSmoothing_true]; decide]
            exact h1
          · have h := Unoriented.hmMatching_apply_h D.toPDCode emb hh_emb 0
            have he0 : emb 0 = a₀ := ite_eq_right huse
            rw [he0] at h
            rw [h, relabel_toPDCode, PDCode.relabel_edgePair, PerfectMatching.congr_val,
              Equiv.permCongr_apply, Equiv.symm_symm, toPDCode_rotateCrossing,
              PDCode.rotateCrossing_edgePair, hρ_inr 0, toPDCode_adjoinKink,
              PDCode.adjoinKink_edgePair_inr,
              show PDCode.slotSmoothing true (0 + 1) = 0 by
                simp only [PDCode.slotSmoothing_true]; decide]
            exact (D.edgePair.apply_eq_of_apply_eq hv1).trans (hρ_symm_inr 3).symm
        · have hs1 : (⟨1, hk⟩ : Fin 4) = 1 := rfl
          rw [hs1]; dsimp only [W, W_true, W_false, W₁, W₀]; split_ifs with huse
          · have h := Unoriented.hmMatching_apply_h D.toPDCode emb hh_emb 1
            have he0 : emb 0 = b₀ := ite_eq_left huse
            rw [h1] at h
            rw [h, toPDCode_adjoinKink, PDCode.adjoinKink_edgePair_inr,
              show PDCode.slotSmoothing true 1 = 0 by simp only [PDCode.slotSmoothing_true]; decide,
              show (Equiv.symm (finRotate 3)) 1 = 0 from rfl, he0]
            exact D.edgePair.apply_eq_of_apply_eq h02
          · have h := Unoriented.hmMatching_apply_h D.toPDCode emb hh_emb 1
            have he0 : emb 0 = a₀ := ite_eq_right huse
            rw [h1] at h
            rw [h, relabel_toPDCode, PDCode.relabel_edgePair, PerfectMatching.congr_val,
              Equiv.permCongr_apply, Equiv.symm_symm, toPDCode_rotateCrossing,
              PDCode.rotateCrossing_edgePair, hρ_inr 1, toPDCode_adjoinKink,
              PDCode.adjoinKink_edgePair_inr,
              show PDCode.slotSmoothing true (1 + 1) = 3 by
                simp only [PDCode.slotSmoothing_true]; decide,
              show (Equiv.symm (finRotate 3)) 1 = 0 from rfl, he0, h02]
            exact (hρ_symm_inr 2).symm
        · have hs2 : (⟨2, hk⟩ : Fin 4) = 2 := rfl
          rw [hs2]; dsimp only [W, W_true, W_false, W₁, W₀]; split_ifs with huse
          · have h := Unoriented.hmMatching_apply_h D.toPDCode emb hh_emb 0
            have he0 : emb 0 = b₀ := ite_eq_left huse
            rw [he0] at h
            rw [h, toPDCode_adjoinKink, PDCode.adjoinKink_edgePair_inr,
              show PDCode.slotSmoothing true 2 = 3 by simp only [PDCode.slotSmoothing_true]; decide]
            exact D.edgePair.apply_eq_of_apply_eq hv1
          · have h := Unoriented.hmMatching_apply_edgePair_h D.toPDCode emb hh_emb 0
            have he0 : emb 0 = a₀ := ite_eq_right huse
            rw [he0, h02] at h
            rw [h, relabel_toPDCode, PDCode.relabel_edgePair, PerfectMatching.congr_val,
              Equiv.permCongr_apply, Equiv.symm_symm, toPDCode_rotateCrossing,
              PDCode.rotateCrossing_edgePair, hρ_inr 2, toPDCode_adjoinKink,
              PDCode.adjoinKink_edgePair_inr,
              show PDCode.slotSmoothing true (2 + 1) = 2 by
                simp only [PDCode.slotSmoothing_true]; decide]
            exact h1.trans (hρ_symm_inr 1).symm
        · have hs3 : (⟨3, hk⟩ : Fin 4) = 3 := rfl
          rw [hs3]; dsimp only [W, W_true, W_false, W₁, W₀]; split_ifs with huse
          · have h := Unoriented.hmMatching_apply_edgePair_h D.toPDCode emb hh_emb 2
            have he0 : emb 0 = b₀ := ite_eq_left huse
            rw [h2, D.edgePair.apply_eq_of_apply_eq hv1] at h
            rw [h, toPDCode_adjoinKink, PDCode.adjoinKink_edgePair_inr,
              show PDCode.slotSmoothing true 3 = 2 by simp only [PDCode.slotSmoothing_true]; decide]
            exact he0
          · have h := Unoriented.hmMatching_apply_edgePair_h D.toPDCode emb hh_emb 2
            have he0 : emb 0 = a₀ := ite_eq_right huse
            rw [h2, D.edgePair.apply_eq_of_apply_eq hv1] at h
            rw [h, relabel_toPDCode, PDCode.relabel_edgePair, PerfectMatching.congr_val,
              Equiv.permCongr_apply, Equiv.symm_symm, toPDCode_rotateCrossing,
              PDCode.rotateCrossing_edgePair, hρ_inr 3, toPDCode_adjoinKink,
              PDCode.adjoinKink_edgePair_inr,
              show PDCode.slotSmoothing true (3 + 1) = 1 by
                simp only [PDCode.slotSmoothing_true]; decide]
            exact he0.trans (hρ_symm_inr 0).symm
        · omega
    · dsimp only [E, W, W_true, W_false, W₁, W₀, V_base, stripVirtualizeCircles]
      rw [toPDCode_shmRewire, Unoriented.hmRewire_crossinglessComponentCount]
      split_ifs
      · rw [toPDCode_adjoinKink, PDCode.adjoinKink_crossinglessComponentCount]
      · rw [relabel_toPDCode, PDCode.relabel_crossinglessComponentCount,
          toPDCode_rotateCrossing, PDCode.rotateCrossing_crossinglessComponentCount,
          toPDCode_adjoinKink, PDCode.adjoinKink_crossinglessComponentCount]
    · dsimp only [E, W, W_true, W_false, W₁, W₀, V_base, stripVirtualizeCircles]
      induction j using Fin.lastCases with
      | last =>
        split_ifs
        · simp [toPDCode_adjoinKink, PDCode.adjoinKink_overPair, b]
        · simp [relabel_toPDCode, PDCode.relabel_overPair, toPDCode_rotateCrossing,
            PDCode.rotateCrossing_overPair_self, toPDCode_adjoinKink,
            PDCode.adjoinKink_overPair, b]
      | cast j =>
        split_ifs
        · simp [toPDCode_adjoinKink, PDCode.adjoinKink_overPair]
        · rw [relabel_toPDCode, PDCode.relabel_overPair, Equiv.refl_symm, Equiv.refl_apply,
            toPDCode_rotateCrossing,
            PDCode.rotateCrossing_overPair_of_ne _ (Fin.last n) (Fin.castSucc_ne_last j)]
          simp [toPDCode_adjoinKink, PDCode.adjoinKink_overPair]
  have hcomp_E :
      (hmRewire D.toPDCode emb hh_emb).componentCount = D.toPDCode.componentCount := by
    rw [← toPDCode_shmRewire (h := emb) (hh := hh_emb) (hori := hori_emb), hEW_pd]
    have hV_cc : V.toPDCode.componentCount = D.toPDCode.componentCount := by
      dsimp only [V]; rw [toPDCode_virtualizeCrossing]
      exact Unoriented.componentCount_virtualizeCrossing D.toPDCode (Fin.last n)
    have hV_base_cc : V_base.toPDCode.componentCount + 1 = D.toPDCode.componentCount := by
      rw [hV_adjoin, toPDCode_adjoinCircle, PDCode.componentCount_adjoinCircle] at hV_cc
      exact hV_cc
    dsimp only [W, W_true, W_false, W₁, W₀]
    split_ifs
    · rw [toPDCode_adjoinKink, PDCode.componentCount_adjoinKink,
        PDCode.componentCount_adjoinCircle]
      omega
    · rw [relabel_toPDCode, PDCode.componentCount_relabel, toPDCode_rotateCrossing,
        PDCode.componentCount_rotateCrossing, toPDCode_adjoinKink,
        PDCode.componentCount_adjoinKink, PDCode.componentCount_adjoinCircle]
      omega
  have hEW_ori : E.orientation = W.orientation := by
    funext z
    obtain ⟨w, rfl⟩ := e.surjective z
    dsimp only [E, W, W_true, W_false, W₁, W₀]
    rw [orientation_shmRewire]
    rcases w with x | s
    · split_ifs
      · rw [orientation_adjoinKink_inl]
        simp [V_base, stripVirtualizeCircles, orientation_virtualizeCrossing, hslot_inl]
      · rw [relabel_orientation, Equiv.symm_symm, hρ_inl, rotateCrossing_orientation,
          orientation_adjoinKink_inl]
        simp [V_base, stripVirtualizeCircles, orientation_virtualizeCrossing, hslot_inl]
    · split_ifs with huse
      · have ho1 : o₁ = !o₀ := of_decide_eq_true huse
        fin_cases s <;>
          simp [e, a₀, a₁, b₀, b₁, o₀, o₁, hb₀_ori, hb₁_ori, ho1, orientation_adjoinKink_inr]
      · have ho1 : o₁ = o₀ := by
          have hne : o₁ ≠ !o₀ := of_decide_eq_false (Bool.eq_false_iff.mpr huse)
          revert hne; generalize o₁ = x₁, o₀ = x₀
          cases x₁ <;> cases x₀ <;> simp
        rw [relabel_orientation, Equiv.symm_symm, hρ_inr, rotateCrossing_orientation]
        fin_cases s <;>
          simp [e, a₀, a₁, b₀, b₁, o₀, o₁, hb₀_ori, hb₁_ori, ho1, orientation_adjoinKink_inr]
  have s1 : VirtualSHmEquiv 3 D E :=
    (virtualSHmEquiv_def 3 _ _).mpr
      (Relation.EqvGen.rel _ _
        (Or.inr (isSHmMove_mk_iff.mpr ⟨emb, hh_emb, hori_emb, hcomp_E, rfl⟩)))
  have hvr_EW : VirtualReidemeisterEquiv E W :=
    virtualReidemeisterEquiv_of_toPDCode_eq_orientation_eq hEW_pd hEW_ori
  have hvr_WV : VirtualReidemeisterEquiv W V := by
    rw [hV_adjoin]
    dsimp only [W]
    split_ifs
    · exact ((virtualReidemeisterEquiv_def _ _).mpr
          (Relation.EqvGen.symm _ _
            (Relation.EqvGen.rel _ _ (.adjoinKink V_base (!o₀) b)))).trans
        (virtualReidemeisterEquiv_adjoinCircle_not V_base o₀).symm
    · exact (((virtualReidemeisterEquiv_def _ _).mpr
          (Relation.EqvGen.symm _ _
            (Relation.EqvGen.rel _ _ (.relabel W₁ ρ.symm (Equiv.refl (Fin (n + 1)))))))).trans
        (((virtualReidemeisterEquiv_def _ _).mpr
          (Relation.EqvGen.symm _ _
            (Relation.EqvGen.rel _ _ (.rotateCrossing W₀ (Fin.last n))))).trans
          ((virtualReidemeisterEquiv_def _ _).mpr
            (Relation.EqvGen.symm _ _
              (Relation.EqvGen.rel _ _ (.adjoinKink V_base o₀ (!b))))))
  exact s1.trans (VirtualReidemeisterEquiv.toVirtualSHmEquiv 3 (hvr_EW.trans hvr_WV))

/-- Opposite-slot `(1, 3)` self-edge case of Lemma 2.2: reduced to `opp02` by rotating crossing
`Fin.last n` via `rotateCrossing` and relabelling its half-edges by `(finRotate 4).symm`. -/
theorem virtualSHmEquiv_three_virtualizeCrossing_last_of_opp13 {n : ℕ}
    (D : OrientedPDCode (n + 1)) (hhalf : D.halfEdge = 1)
    (h13 : D.edgePair.val (PDCode.halfEdgeSuccEquiv n (.inr 1)) =
      PDCode.halfEdgeSuccEquiv n (.inr 3))
    (u₀ : Fin (4 * n))
    (hu0 : D.edgePair.val (PDCode.halfEdgeSuccEquiv n (.inr 0)) =
      PDCode.halfEdgeSuccEquiv n (.inl u₀)) :
    VirtualSHmEquiv 3 D (virtualizeCrossing D (Fin.last n)) := by
  let e := PDCode.halfEdgeSuccEquiv n
  let rot4 : Fin (4 * n) ⊕ Fin 4 ≃ Fin (4 * n) ⊕ Fin 4 :=
    Equiv.sumCongr (Equiv.refl (Fin (4 * n))) (finRotate 4)
  let ρ : Fin (4 * (n + 1)) ≃ Fin (4 * (n + 1)) := e.permCongr rot4
  let D₁ : OrientedPDCode (n + 1) := D.rotateCrossing (Fin.last n)
  let D' : OrientedPDCode (n + 1) := D₁.relabel ρ.symm (Equiv.refl (Fin (n + 1)))
  have hρ_inl (x : Fin (4 * n)) : ρ (e (.inl x)) = e (.inl x) := by simp [ρ, rot4]
  have hρ_inr (s : Fin 4) : ρ (e (.inr s)) = e (.inr (s + 1)) := by
    simp only [ρ, rot4, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
      Sum.map_inr]
    fin_cases s <;> rfl
  have hρ_symm_inl (x : Fin (4 * n)) : ρ.symm (e (.inl x)) = e (.inl x) := by
    rw [Equiv.symm_apply_eq, hρ_inl]
  have hρ_symm_inr (s : Fin 4) : ρ.symm (e (.inr (s + 1))) = e (.inr s) := by
    rw [Equiv.symm_apply_eq, hρ_inr]
  have hD'_half : D'.halfEdge = 1 := by
    dsimp only [D']
    rw [relabel_toPDCode, PDCode.relabel_halfEdge, PDCode.crossingBlockEquiv_refl]
    refine Equiv.ext fun z ↦ ?_
    obtain ⟨w, rfl⟩ := e.surjective z
    change ρ.symm (D₁.toPDCode.halfEdge (e w)) = e w
    rcases w with x | s
    · obtain ⟨⟨i, r⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective x
      have hx : e (.inl (PDCode.crossingSlotEquiv n (i, r))) =
          PDCode.crossingSlotEquiv (n + 1) (i.castSucc, r) :=
        (PDCode.crossingSlotEquiv_succ_castSucc i r).symm
      rw [hx]
      dsimp only [D₁]
      rw [toPDCode_rotateCrossing,
        PDCode.rotateCrossing_crossing_of_ne D.toPDCode (Fin.last n) (Fin.castSucc_ne_last i) r,
        hhalf, Perm.one_apply, ← hx, hρ_symm_inl]
    · have hs : e (.inr s) = PDCode.crossingSlotEquiv (n + 1) (Fin.last n, s) :=
        (PDCode.crossingSlotEquiv_succ_last s).symm
      rw [hs]
      dsimp only [D₁]
      rw [toPDCode_rotateCrossing, PDCode.rotateCrossing_crossing_self D.toPDCode (Fin.last n) s,
        hhalf, Perm.one_apply, PDCode.crossingSlotEquiv_succ_last, hρ_symm_inr, hs]
  have hD'_02 : D'.edgePair.val (e (.inr 0)) = e (.inr 2) := by
    dsimp only [D', D₁]
    rw [relabel_toPDCode, PDCode.relabel_edgePair, PerfectMatching.congr_val,
      Equiv.permCongr_apply, Equiv.symm_symm, toPDCode_rotateCrossing,
      PDCode.rotateCrossing_edgePair]
    have h0 : ρ (e (.inr 0)) = e (.inr 1) := hρ_inr 0
    have h2 : ρ.symm (e (.inr 3)) = e (.inr 2) := hρ_symm_inr 2
    rw [h0, h13, h2]
  have hD'_u0 : D'.edgePair.val (e (.inr 3)) = e (.inl u₀) := by
    dsimp only [D', D₁]
    rw [relabel_toPDCode, PDCode.relabel_edgePair, PerfectMatching.congr_val,
      Equiv.permCongr_apply, Equiv.symm_symm, toPDCode_rotateCrossing,
      PDCode.rotateCrossing_edgePair]
    have h3 : ρ (e (.inr 3)) = e (.inr 0) := hρ_inr 3
    rw [h3, hu0, hρ_symm_inl]
  have hslot : virtSlotEquiv D.toPDCode (Fin.last n) = e :=
    Equiv.ext fun x ↦ by
      rcases x with y | s
      · obtain ⟨⟨i, r⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective y
        rw [virtSlotEquiv_inl, PDCode.crossing_apply, hhalf, Perm.one_apply, Fin.succAbove_last]
        dsimp only [e]; exact PDCode.crossingSlotEquiv_succ_castSucc i r
      · rw [virtSlotEquiv_inr, PDCode.crossing_apply, hhalf, Perm.one_apply]
        dsimp only [e]; exact PDCode.crossingSlotEquiv_succ_last s
  have hslot' : virtSlotEquiv D'.toPDCode (Fin.last n) = e :=
    Equiv.ext fun x ↦ by
      rcases x with y | s
      · obtain ⟨⟨i, r⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective y
        rw [virtSlotEquiv_inl, PDCode.crossing_apply, hD'_half, Perm.one_apply, Fin.succAbove_last]
        dsimp only [e]; exact PDCode.crossingSlotEquiv_succ_castSucc i r
      · rw [virtSlotEquiv_inr, PDCode.crossing_apply, hD'_half, Perm.one_apply]
        dsimp only [e]; exact PDCode.crossingSlotEquiv_succ_last s
  have hmatch' : virtSlotMatching D'.toPDCode (Fin.last n) =
      (virtSlotMatching D.toPDCode (Fin.last n)).congr rot4.symm := by
    apply Subtype.ext; refine Equiv.ext fun x ↦ ?_
    rw [virtSlotMatching_val, hslot', PerfectMatching.congr_val, virtSlotMatching_val, hslot]
    simp only [Equiv.permCongr_apply, Equiv.symm_symm]
    dsimp only [D', D₁, ρ]
    rw [relabel_toPDCode, PDCode.relabel_edgePair, PerfectMatching.congr_val,
      Equiv.permCongr_apply, Equiv.symm_symm, toPDCode_rotateCrossing,
      PDCode.rotateCrossing_edgePair]
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    have hsymm (y : Fin (4 * (n + 1))) :
        e.symm ((e.permCongr rot4).symm y) = rot4.symm (e.symm y) := by
      apply rot4.injective; rw [Equiv.apply_symm_apply]
      apply e.injective; rw [Equiv.apply_symm_apply]
      change (e.permCongr rot4) ((e.permCongr rot4).symm y) = y
      exact (e.permCongr rot4).apply_symm_apply y
    exact hsymm _
  have hm0 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 0) = .inl u₀ := by
    rw [virtSlotMatching_val, Equiv.permCongr_apply, Equiv.symm_symm, hslot, Equiv.symm_apply_eq]
    exact hu0
  have hm1 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 1) = .inr 3 := by
    rw [virtSlotMatching_val, Equiv.permCongr_apply, Equiv.symm_symm, hslot, Equiv.symm_apply_eq]
    exact h13
  have hm3 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 3) = .inr 1 :=
    (virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hm1
  have hm0' : (virtSlotMatching D'.toPDCode (Fin.last n)).val (.inr 0) = .inr 2 := by
    rw [hmatch', PerfectMatching.congr_val, Equiv.permCongr_apply, Equiv.symm_symm]
    simp only [rot4, Equiv.sumCongr_apply, Sum.map_inr]
    have h1 : (finRotate 4 0 : Fin 4) = 1 := rfl
    rw [h1, hm1]; rfl
  have hm2' : (virtSlotMatching D'.toPDCode (Fin.last n)).val (.inr 2) = .inr 0 :=
    (virtSlotMatching D'.toPDCode (Fin.last n)).apply_eq_of_apply_eq hm0'
  have hm3' : (virtSlotMatching D'.toPDCode (Fin.last n)).val (.inr 3) = .inl u₀ := by
    rw [hmatch', PerfectMatching.congr_val, Equiv.permCongr_apply, Equiv.symm_symm]
    simp only [rot4, Equiv.sumCongr_apply, Sum.map_inr]
    have h0 : (finRotate 4 3 : Fin 4) = 0 := rfl
    rw [h0, hm0]; rfl
  have hex_v0 : ∃ v₀ : Fin (4 * n),
      (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 2) = .inl v₀ := by
    rcases hm2 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 2) with v₀ | t
    · exact ⟨v₀, rfl⟩
    · rcases t with ⟨_ | _ | _ | _ | k, hk⟩
      · change (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 2) = .inr 0 at hm2
        rw [(virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hm2] at hm0; cases hm0
      · change (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 2) = .inr 1 at hm2
        rw [(virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hm2] at hm1; cases hm1
      · change (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 2) = .inr 2 at hm2
        exact absurd hm2 ((virtSlotMatching D.toPDCode (Fin.last n)).apply_ne (.inr 2))
      · change (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 2) = .inr 3 at hm2
        rw [(virtSlotMatching D.toPDCode (Fin.last n)).apply_eq_of_apply_eq hm2] at hm3; cases hm3
      · omega
  obtain ⟨v₀, hm2⟩ := hex_v0
  have hm1' : (virtSlotMatching D'.toPDCode (Fin.last n)).val (.inr 1) = .inl v₀ := by
    rw [hmatch', PerfectMatching.congr_val, Equiv.permCongr_apply, Equiv.symm_symm]
    simp only [rot4, Equiv.sumCongr_apply, Sum.map_inr]
    have h2 : (finRotate 4 1 : Fin 4) = 2 := rfl
    rw [h2, hm2]; rfl
  have hD'_v1 : D'.edgePair.val (e (.inr 1)) = e (.inl v₀) := by
    have h := hm1'
    rw [virtSlotMatching_val, Equiv.permCongr_apply, Equiv.symm_symm, hslot',
      Equiv.symm_apply_eq] at h
    exact h
  have hvc_eq : virtualizeCrossing D' (Fin.last n) = virtualizeCrossing D (Fin.last n) := by
    have h02' : (Sum.inr 2 : Fin (4 * n) ⊕ Fin 4) ≠ .inr 0 := Sum.inr_injective.ne (by decide)
    have h13' : (Sum.inr 3 : Fin (4 * n) ⊕ Fin 4) ≠ .inr 1 := Sum.inr_injective.ne (by decide)
    have h10' : (Sum.inr 1 : Fin (4 * n) ⊕ Fin 4) ≠ .inr 0 := Sum.inr_injective.ne (by decide)
    have h12' : (Sum.inr 1 : Fin (4 * n) ⊕ Fin 4) ≠ .inr 2 := Sum.inr_injective.ne (by decide)
    have h30' : (Sum.inr 3 : Fin (4 * n) ⊕ Fin 4) ≠ .inr 0 := Sum.inr_injective.ne (by decide)
    have h32' : (Sum.inr 3 : Fin (4 * n) ⊕ Fin 4) ≠ .inr 2 := Sum.inr_injective.ne (by decide)
    have hp1_1' : (virtPinchedOnce D'.toPDCode (Fin.last n)).val (.inr 1) = .inl v₀ := by
      rw [virtPinchedOnce_def,
        PerfectMatching.reconnect_val_of_ne h10' h12'
          (by rw [hm0']; exact h12') (by rw [hm2']; exact h10'), hm1']
    have hp1_1 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 1) = .inr 3 := by
      rw [virtPinchedOnce_def,
        PerfectMatching.reconnect_val_of_ne h10' h12'
          (by rw [hm0]; exact Sum.inr_ne_inl) (by rw [hm2]; exact Sum.inr_ne_inl), hm1]
    have hpd_eq : (virtualizeCrossing D' (Fin.last n)).toPDCode =
        (virtualizeCrossing D (Fin.last n)).toPDCode := by
      refine PDCode.ext ?_ ?_ ?_ (funext fun j ↦ ?_)
      · rw [toPDCode_virtualizeCrossing, toPDCode_virtualizeCrossing,
          Unoriented.virtualizeCrossing_halfEdge, Unoriented.virtualizeCrossing_halfEdge]
      · apply Subtype.ext; refine Equiv.ext fun x ↦ ?_
        have hL : (virtPinchedTwice D'.toPDCode (Fin.last n)).val (.inl x) =
            .inl ((virtualizeCrossing D' (Fin.last n)).toPDCode.edgePair.val x) := by
          rw [virtPinchedTwice_val, Perm.sumCongr_apply, Sum.map_inl]; simp
        have hR : (virtPinchedTwice D.toPDCode (Fin.last n)).val (.inl x) =
            .inl ((virtualizeCrossing D (Fin.last n)).toPDCode.edgePair.val x) := by
          rw [virtPinchedTwice_val, Perm.sumCongr_apply, Sum.map_inl]; simp
        have h_twice : (virtPinchedTwice D'.toPDCode (Fin.last n)).val (.inl x) =
            (virtPinchedTwice D.toPDCode (Fin.last n)).val (.inl x) := by
          rw [virtPinchedTwice_def, virtPinchedTwice_def, virtPinchedOnce_def,
            virtPinchedOnce_def]
          by_cases hxu0 : x = u₀
          · subst x
            have hmu0' : (virtSlotMatching D'.toPDCode (Fin.last n)).val (.inl u₀) = .inr 3 :=
              (virtSlotMatching D'.toPDCode (Fin.last n)).apply_eq_of_apply_eq hm3'
            have hp1L :
                ((virtSlotMatching D'.toPDCode (Fin.last n)).reconnect (.inr 0) (.inr 2)).val
                  (.inl u₀) = .inr 3 := by
              rw [PerfectMatching.reconnect_val_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
                (by rw [hm0']; exact Sum.inl_ne_inr) (by rw [hm2']; exact Sum.inl_ne_inr), hmu0']
            have hp1L' :
                ((virtSlotMatching D'.toPDCode (Fin.last n)).reconnect (.inr 0) (.inr 2)).val
                  (.inr 3) = .inl u₀ :=
              ((virtSlotMatching D'.toPDCode (Fin.last n)).reconnect (.inr 0)
                (.inr 2)).apply_eq_of_apply_eq hp1L
            have hp1R :
                ((virtSlotMatching D.toPDCode (Fin.last n)).reconnect (.inr 0) (.inr 2)).val
                  (.inl u₀) = .inl v₀ := by
              rw [show (Sum.inl u₀ : Fin (4 * n) ⊕ Fin 4) =
                  (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 0) from hm0.symm,
                PerfectMatching.reconnect_val_val_self h02', hm2]
            have hp2L :
                (((virtSlotMatching D'.toPDCode (Fin.last n)).reconnect (.inr 0) (.inr 2)).reconnect
                  (.inr 1) (.inr 3)).val (.inl u₀) = .inl v₀ := by
              rw [show (Sum.inl u₀ : Fin (4 * n) ⊕ Fin 4) =
                  ((virtSlotMatching D'.toPDCode (Fin.last n)).reconnect (.inr 0) (.inr 2)).val
                    (.inr 3) from hp1L'.symm,
                PerfectMatching.reconnect_val_val_right h13',
                PerfectMatching.reconnect_val_of_ne h10' h12'
                  (by rw [hm0']; exact h12') (by rw [hm2']; exact h10'), hm1']
            have hm1_3 :
                ((virtSlotMatching D.toPDCode (Fin.last n)).reconnect (.inr 0) (.inr 2)).val
                  (.inr 3) = .inr 1 := by
              rw [PerfectMatching.reconnect_val_of_ne h30' h32'
                (by rw [hm0]; exact Sum.inr_ne_inl) (by rw [hm2]; exact Sum.inr_ne_inl), hm3]
            have hp2R :
                (((virtSlotMatching D.toPDCode (Fin.last n)).reconnect (.inr 0) (.inr 2)).reconnect
                  (.inr 1) (.inr 3)).val (.inl u₀) = .inl v₀ := by
              rw [PerfectMatching.reconnect_val_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
                (by rw [← virtPinchedOnce_def, hp1_1]; exact Sum.inl_ne_inr)
                (by rw [hm1_3]; exact Sum.inl_ne_inr), hp1R]
            exact hp2L.trans hp2R.symm
          · by_cases hxv0 : x = v₀
            · subst x
              have hmv0' : (virtSlotMatching D'.toPDCode (Fin.last n)).val (.inl v₀) = .inr 1 :=
                (virtSlotMatching D'.toPDCode (Fin.last n)).apply_eq_of_apply_eq hm1'
              have hp1L :
                  ((virtSlotMatching D'.toPDCode (Fin.last n)).reconnect (.inr 0) (.inr 2)).val
                    (.inl v₀) = .inr 1 := by
                rw [PerfectMatching.reconnect_val_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
                  (by rw [hm0']; exact Sum.inl_ne_inr) (by rw [hm2']; exact Sum.inl_ne_inr), hmv0']
              have hp1L' :
                  ((virtSlotMatching D'.toPDCode (Fin.last n)).reconnect (.inr 0) (.inr 2)).val
                    (.inr 1) = .inl v₀ :=
                ((virtSlotMatching D'.toPDCode (Fin.last n)).reconnect (.inr 0)
                  (.inr 2)).apply_eq_of_apply_eq hp1L
              have hp1R :
                  ((virtSlotMatching D.toPDCode (Fin.last n)).reconnect (.inr 0) (.inr 2)).val
                    (.inl v₀) = .inl u₀ := by
                rw [show (Sum.inl v₀ : Fin (4 * n) ⊕ Fin 4) =
                    (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 2) from hm2.symm,
                  PerfectMatching.reconnect_val_val_right h02', hm0]
              have hp2L :
                  (((virtSlotMatching D'.toPDCode (Fin.last n)).reconnect
                    (.inr 0) (.inr 2)).reconnect (.inr 1) (.inr 3)).val (.inl v₀) = .inl u₀ := by
                rw [show (Sum.inl v₀ : Fin (4 * n) ⊕ Fin 4) =
                    ((virtSlotMatching D'.toPDCode (Fin.last n)).reconnect (.inr 0) (.inr 2)).val
                      (.inr 1) from hp1L'.symm,
                  PerfectMatching.reconnect_val_val_self h13',
                  PerfectMatching.reconnect_val_of_ne h30' h32'
                    (by rw [hm0']; exact h32') (by rw [hm2']; exact h30'), hm3']
              have hm1_3 :
                  ((virtSlotMatching D.toPDCode (Fin.last n)).reconnect (.inr 0) (.inr 2)).val
                    (.inr 3) = .inr 1 := by
                rw [PerfectMatching.reconnect_val_of_ne h30' h32'
                  (by rw [hm0]; exact Sum.inr_ne_inl) (by rw [hm2]; exact Sum.inr_ne_inl), hm3]
              have hp2R :
                  (((virtSlotMatching D.toPDCode (Fin.last n)).reconnect
                    (.inr 0) (.inr 2)).reconnect (.inr 1) (.inr 3)).val (.inl v₀) = .inl u₀ := by
                rw [PerfectMatching.reconnect_val_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
                  (by rw [← virtPinchedOnce_def, hp1_1]; exact Sum.inl_ne_inr)
                  (by rw [hm1_3]; exact Sum.inl_ne_inr), hp1R]
              exact hp2L.trans hp2R.symm
            · have hne_inr : ∀ q : Fin 4,
                  (virtSlotMatching D.toPDCode (Fin.last n)).val (.inl x) ≠ .inr q := by
                intro q hc
                have hm' : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr q) = .inl x := by
                  rw [← hc, PerfectMatching.apply_apply]
                rcases q with ⟨_ | _ | _ | _ | k, hk⟩
                · change (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 0) = .inl x at hm'
                  rw [hm0] at hm'; exact hxu0 (Sum.inl.inj hm').symm
                · change (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 1) = .inl x at hm'
                  rw [hm1] at hm'; cases hm'
                · change (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 2) = .inl x at hm'
                  rw [hm2] at hm'; exact hxv0 (Sum.inl.inj hm').symm
                · change (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 3) = .inl x at hm'
                  rw [hm3] at hm'; cases hm'
                · omega
              have hne_of {p : PerfectMatching (Fin (4 * n) ⊕ Fin 4)} {z}
                  (hz : p.val (.inl x) ≠ z) : Sum.inl x ≠ p.val z :=
                fun h ↦ hz (by rw [h, PerfectMatching.apply_apply])
              rcases hmx : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inl x) with y | q
              · have hmx' : (virtSlotMatching D'.toPDCode (Fin.last n)).val (.inl x) = .inl y := by
                  rw [hmatch', PerfectMatching.congr_val]; simp [rot4, hmx]
                have hp1L :
                    ((virtSlotMatching D'.toPDCode (Fin.last n)).reconnect (.inr 0) (.inr 2)).val
                      (.inl x) = .inl y := by
                  rw [PerfectMatching.reconnect_val_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
                    (hne_of (by rw [hmx']; exact Sum.inl_ne_inr))
                    (hne_of (by rw [hmx']; exact Sum.inl_ne_inr)), hmx']
                have hp1R :
                    ((virtSlotMatching D.toPDCode (Fin.last n)).reconnect (.inr 0) (.inr 2)).val
                      (.inl x) = .inl y := by
                  rw [PerfectMatching.reconnect_val_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
                    (hne_of (by rw [hmx]; exact Sum.inl_ne_inr))
                    (hne_of (by rw [hmx]; exact Sum.inl_ne_inr)), hmx]
                rw [PerfectMatching.reconnect_val_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
                    (hne_of (by rw [hp1L]; exact Sum.inl_ne_inr))
                    (hne_of (by rw [hp1L]; exact Sum.inl_ne_inr)), hp1L,
                  PerfectMatching.reconnect_val_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
                    (hne_of (by rw [hp1R]; exact Sum.inl_ne_inr))
                    (hne_of (by rw [hp1R]; exact Sum.inl_ne_inr)), hp1R]
              · exact absurd hmx (hne_inr q)
        exact Sum.inl_injective (β := Fin 4) (hL.symm.trans (h_twice.trans hR))
      · rw [toPDCode_virtualizeCrossing, toPDCode_virtualizeCrossing,
          Unoriented.virtualizeCrossing_crossinglessComponentCount,
          Unoriented.virtualizeCrossing_crossinglessComponentCount,
          detachedVirtualCircleCount_def, detachedVirtualCircleCount_def,
          hm0', hp1_1', hm0, hp1_1]
        dsimp only [D', D₁]
        rw [relabel_toPDCode, PDCode.relabel_crossinglessComponentCount,
          toPDCode_rotateCrossing, PDCode.rotateCrossing_crossinglessComponentCount]
        simp
      · dsimp only [D', D₁]
        rw [toPDCode_virtualizeCrossing, toPDCode_virtualizeCrossing,
          Unoriented.virtualizeCrossing_overPair, Unoriented.virtualizeCrossing_overPair,
          relabel_toPDCode, PDCode.relabel_overPair, toPDCode_rotateCrossing]
        simp only [Equiv.refl_symm, Equiv.refl_apply, Fin.succAbove_last]
        exact PDCode.rotateCrossing_overPair_of_ne D.toPDCode (Fin.last n) (Fin.castSucc_ne_last j)
    have hori_eq : (virtualizeCrossing D' (Fin.last n)).orientation =
        (virtualizeCrossing D (Fin.last n)).orientation := by
      funext x
      rw [orientation_virtualizeCrossing, orientation_virtualizeCrossing, hslot, hslot']
      dsimp only [D', D₁]
      rw [relabel_orientation, Equiv.symm_symm, hρ_inl, rotateCrossing_orientation]
    have hD_c1 : D.crossing (Fin.last n) 1 = e (.inr 1) := by
      rw [PDCode.crossing_apply, hhalf, Perm.one_apply]
      dsimp only [e]; exact PDCode.crossingSlotEquiv_succ_last 1
    have hD'_c0 : D'.crossing (Fin.last n) 0 = e (.inr 0) := by
      rw [PDCode.crossing_apply, hD'_half, Perm.one_apply]
      dsimp only [e]; exact PDCode.crossingSlotEquiv_succ_last 0
    apply OrientedPDCode.ext hpd_eq hori_eq
    rw [crossinglessComponents_virtualizeCrossing, hm0', hp1_1', hD'_c0,
      crossinglessComponents_virtualizeCrossing, hm0, hp1_1, hD_c1]
    dsimp only [D', D₁]
    rw [relabel_crossinglessComponents, relabel_orientation, Equiv.symm_symm, hρ_inr 0,
      rotateCrossing_crossinglessComponents, rotateCrossing_orientation]
    simp
  have s1 : VirtualSHmEquiv 3 D D' :=
    VirtualReidemeisterEquiv.toVirtualSHmEquiv 3
      (((virtualReidemeisterEquiv_def _ _).mpr
          (Relation.EqvGen.rel _ _ (.rotateCrossing D (Fin.last n)))).trans
        ((virtualReidemeisterEquiv_def _ _).mpr
          (Relation.EqvGen.rel _ _ (.relabel D₁ ρ.symm (Equiv.refl (Fin (n + 1)))))))
  have s2 : VirtualSHmEquiv 3 D' (virtualizeCrossing D' (Fin.last n)) :=
    virtualSHmEquiv_three_virtualizeCrossing_last_of_opp02 D' hD'_half hD'_02 v₀ hD'_v1
  rw [← hvc_eq]
  exact s1.trans s2

end Oriented

end Papers.arxiv_2211_00459
