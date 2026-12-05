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

public import Papers.arxiv_2211_00459.SelfEdgeVirtualization

/-!
# Lemma 2.2: Crossing Virtualization in `SH(m)` and `H(m)` (`m ≥ 3`)

This module completes the proof of Lemma 2.2 of Ali–Yang–Hussain–Sheikh for arbitrary
multi-component virtual link diagrams:

1. **Generic 4-arc case** (all four incident half-edges of `Fin.last n` connect to distinct
   external half-edges): realized in `Oriented.VirtualSHmEquiv 3` by one coherent `SH(3)` move
   (`shmRewire`), followed by generalized Reidemeister moves (`rotateCrossing`, `relabel`, and
   `VR1` kink removal).
2. **Lemma 2.2**: combining the adjacent self-edge reduction
   (`VirtualizationRealization`), the isolated Hopf and opposite-slot self-edge reductions
   (`SelfEdgeVirtualization`), and the generic 4-arc case establishes
   `Oriented.virtualSHmEquiv_three_virtualizeCrossing` for every oriented virtual link diagram
   `D : OrientedPDCode (n + 1)` (with arbitrarily many components) and every crossing `c`,
   extending to `Oriented.VirtualSHmEquiv m` for all odd $m \ge 3$ and to
   `Oriented.VirtualHmEquiv m` and `Unoriented.VirtualHmEquiv m` for all $m \ge 3$.

## Main declarations

* `Oriented.virtualSHmEquiv_three_virtualizeCrossing` (Lemma 2.2).
* `Oriented.virtualSHmEquiv_virtualizeCrossing` (all odd $m \ge 3$).
* `Oriented.virtualHmEquiv_virtualizeCrossing` (all $m \ge 3$).
* `Unoriented.virtualHmEquiv_virtualizeCrossing` (all $m \ge 3$).
-/

public section

namespace Papers.arxiv_2211_00459

open TauCeti Equiv Equiv.Perm

namespace Oriented

open TauCeti.OrientedPDCode Unoriented

/-! ### Lemma 2.2: Realizing crossing virtualization in `SH(3)` -/

private theorem generic_shmRewire_one_eq {n : ℕ}
    (D : OrientedPDCode (n + 1)) (hhalf : D.halfEdge = 1)
    (hgen : ∀ s t : Fin 4,
      D.edgePair.val (PDCode.halfEdgeSuccEquiv n (.inr s)) ≠ PDCode.halfEdgeSuccEquiv n (.inr t)) :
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
  have hex_ext (s : Fin 4) : ∃ u : Fin (4 * n), D.edgePair.val (e (.inr s)) = e (.inl u) := by
    obtain ⟨w, hw⟩ := e.surjective (D.edgePair.val (e (.inr s)))
    rcases w with u | t
    · exact ⟨u, hw.symm⟩
    · exact absurd hw.symm (hgen s t)
  obtain ⟨u₀, hp₀⟩ := hex_ext 0
  obtain ⟨v₀, hq₀⟩ := hex_ext 2
  obtain ⟨u₁, hp₁⟩ := hex_ext 1
  obtain ⟨v₁, hq₁⟩ := hex_ext 3
  have huv_ne : u₀ ≠ v₀ ∧ u₀ ≠ u₁ ∧ u₀ ≠ v₁ ∧ v₀ ≠ u₁ ∧ v₀ ≠ v₁ ∧ u₁ ≠ v₁ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h
    · exact absurd (D.edgePair.val.injective (hp₀.trans hq₀.symm))
        (e.injective.ne (Sum.inr_injective.ne (by decide)))
    · exact absurd (D.edgePair.val.injective (hp₀.trans hp₁.symm))
        (e.injective.ne (Sum.inr_injective.ne (by decide)))
    · exact absurd (D.edgePair.val.injective (hp₀.trans hq₁.symm))
        (e.injective.ne (Sum.inr_injective.ne (by decide)))
    · exact absurd (D.edgePair.val.injective (hq₀.trans hp₁.symm))
        (e.injective.ne (Sum.inr_injective.ne (by decide)))
    · exact absurd (D.edgePair.val.injective (hq₀.trans hq₁.symm))
        (e.injective.ne (Sum.inr_injective.ne (by decide)))
    · exact absurd (D.edgePair.val.injective (hp₁.trans hq₁.symm))
        (e.injective.ne (Sum.inr_injective.ne (by decide)))
  rcases huv_ne with ⟨hu₀v₀, hu₀u₁, hu₀v₁, hv₀u₁, hv₀v₁, hu₁v₁⟩
  have hm_slot : ∀ s : Fin 4,
      (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr s) =
        .inl (![u₀, u₁, v₀, v₁] s) := fun s ↦ by
    rw [virtSlotMatching_val, Equiv.permCongr_apply, Equiv.symm_symm, hslot_inr,
      Equiv.symm_apply_eq, hslot_inl]
    fin_cases s <;> simp [hp₀, hp₁, hq₀, hq₁]
  have hm_ext : ∀ s : Fin 4,
      (virtSlotMatching D.toPDCode (Fin.last n)).val (.inl (![u₀, u₁, v₀, v₁] s)) = .inr s :=
    fun s ↦ by rw [← hm_slot s, PerfectMatching.apply_apply]
  have h02 : (Sum.inr 2 : Fin (4 * n) ⊕ Fin 4) ≠ .inr 0 := Sum.inr_injective.ne (by decide)
  have h13 : (Sum.inr 3 : Fin (4 * n) ⊕ Fin 4) ≠ .inr 1 := Sum.inr_injective.ne (by decide)
  have h_not_loop : detachedVirtualCircleCount D.toPDCode (Fin.last n) = 0 := by
    simp [detachedVirtualCircleCount_def, virtPinchedOnce_def, hm_slot 0, hm_slot 1, hm_slot 2,
      PerfectMatching.reconnect_val_of_ne]
  have hV_half : V.toPDCode.halfEdge = 1 := by
    dsimp only [V]; rw [toPDCode_virtualizeCrossing, Unoriented.virtualizeCrossing_halfEdge]
  have hp1_1 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 1) = .inl u₁ := by
    rw [virtPinchedOnce_def,
      PerfectMatching.reconnect_val_of_ne (Sum.inr_injective.ne (by decide))
        (Sum.inr_injective.ne (by decide))
        (by rw [hm_slot 0]; exact Sum.inr_ne_inl)
        (by rw [hm_slot 2]; exact Sum.inr_ne_inl),
      hm_slot 1]; rfl
  have hp1_3 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr 3) = .inl v₁ := by
    rw [virtPinchedOnce_def,
      PerfectMatching.reconnect_val_of_ne (Sum.inr_injective.ne (by decide))
        (Sum.inr_injective.ne (by decide))
        (by rw [hm_slot 0]; exact Sum.inr_ne_inl)
        (by rw [hm_slot 2]; exact Sum.inr_ne_inl),
      hm_slot 3]; rfl
  have hV_ep_u0 : V.toPDCode.edgePair.val u₀ = v₀ := by
    apply Sum.inl_injective (β := Fin 4)
    have hv : (virtPinchedTwice D.toPDCode (Fin.last n)).val (.inl u₀) =
        .inl (V.toPDCode.edgePair.val u₀) := by
      rw [virtPinchedTwice_val, Perm.sumCongr_apply, Sum.map_inl]; simp [V]
    rw [← hv, virtPinchedTwice_def]
    have hp1_u0 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inl u₀) = .inl v₀ := by
      have hm_slot_0 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 0) = .inl u₀ :=
        hm_slot 0
      have hm_slot_2 : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr 2) = .inl v₀ :=
        hm_slot 2
      rw [virtPinchedOnce_def, ← hm_slot_0, PerfectMatching.reconnect_val_val_self h02, hm_slot_2]
    rw [PerfectMatching.reconnect_val_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
      (by rw [hp1_1]; exact Sum.inl_injective.ne hu₀u₁)
      (by rw [hp1_3]; exact Sum.inl_injective.ne hu₀v₁), hp1_u0]
  have hV_ep_u1 : V.toPDCode.edgePair.val u₁ = v₁ := by
    apply Sum.inl_injective (β := Fin 4)
    have hv : (virtPinchedTwice D.toPDCode (Fin.last n)).val (.inl u₁) =
        .inl (V.toPDCode.edgePair.val u₁) := by
      rw [virtPinchedTwice_val, Perm.sumCongr_apply, Sum.map_inl]; simp [V]
    rw [← hv, virtPinchedTwice_def, ← hp1_1, PerfectMatching.reconnect_val_val_self h13, hp1_3]
  have hV_ep_v1 : V.toPDCode.edgePair.val v₁ = u₁ :=
    V.toPDCode.edgePair.apply_eq_of_apply_eq hV_ep_u1
  have hV_ep_other : ∀ x : Fin (4 * n), x ≠ u₀ → x ≠ v₀ → x ≠ u₁ → x ≠ v₁ →
      D.toPDCode.edgePair.val (e (.inl x)) = e (.inl (V.toPDCode.edgePair.val x)) := by
    intro x hxu0 hxv0 hxu1 hxv1
    have hv : (virtPinchedTwice D.toPDCode (Fin.last n)).val (.inl x) =
        .inl (V.toPDCode.edgePair.val x) := by
      rw [virtPinchedTwice_val, Perm.sumCongr_apply, Sum.map_inl]; simp [V]
    have hne_inr : ∀ q : Fin 4,
        (virtSlotMatching D.toPDCode (Fin.last n)).val (.inl x) ≠ .inr q := by
      intro q hc
      have hm' : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr q) = .inl x := by
        rw [← hc, PerfectMatching.apply_apply]
      rw [hm_slot q] at hm'
      have hx_eq := Sum.inl.inj hm'
      fin_cases q <;> simp_all
    rcases hm : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inl x) with y | q
    · have hp1 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inl x) = .inl y := by
        rw [virtPinchedOnce_def,
          PerfectMatching.reconnect_val_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
            (fun hc ↦ hne_inr 0 (by rw [hc, PerfectMatching.apply_apply]))
            (fun hc ↦ hne_inr 2 (by rw [hc, PerfectMatching.apply_apply])), hm]
      have hp1_ne : ∀ q : Fin 4,
          (Sum.inl x : Fin (4 * n) ⊕ Fin 4) ≠
            (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr q) := fun q hc ↦
        Sum.inr_ne_inl (((virtPinchedOnce D.toPDCode (Fin.last n)).apply_eq_of_apply_eq
          hc.symm).symm.trans hp1)
      rw [virtPinchedTwice_def,
        PerfectMatching.reconnect_val_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
          (hp1_ne 1) (hp1_ne 3), hp1] at hv
      have hy := Sum.inl.inj hv; subst y
      rw [virtSlotMatching_val, Equiv.permCongr_apply, Equiv.symm_symm, hslot_inl,
        Equiv.symm_apply_eq, hslot_inl] at hm
      exact hm
    · exact absurd hm (hne_inr q)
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
  have hb₀_ori : D.orientation b₀ = !o₀ := by
    simpa [a₀, b₀, o₀, PDCode.oppositeCrossingSlot_apply] using ho_opp 0
  have hb₁_ori : D.orientation b₁ = !o₁ := by
    simpa [a₁, b₁, o₁, PDCode.oppositeCrossingSlot_apply] using ho_opp 1
  have hv₀_ori : D.orientation (e (.inl v₀)) = o₀ := by
    have h := D.orientation_edgePair b₀
    rw [hq₀, hb₀_ori] at h; exact h.trans (Bool.not_not o₀)
  have hv₁_ori : V.orientation v₁ = o₁ := by
    dsimp only [V]
    rw [orientation_virtualizeCrossing, hslot_inl]
    have h := D.orientation_edgePair b₁
    rw [hq₁, hb₁_ori] at h; exact h.trans (Bool.not_not o₁)
  let sd : Fin 4 := if o₁ = !o₀ then 3 else 1
  let v₁' : Fin (4 * n) := if o₁ = !o₀ then v₁ else u₁
  let d₁ := e (.inr sd)
  have hd₁_ori : D.orientation d₁ = o₀ := by
    dsimp only [d₁, sd]; split_ifs with h
    · simpa [b₁] using hb₁_ori.trans (congrArg Bool.not h)
    · have ho_eq : o₁ = o₀ := by cases ho1 : o₁ <;> cases ho0 : o₀ <;> simp_all
      simpa [o₁, a₁] using ho_eq
  have hd₁_ep : D.edgePair.val d₁ = e (.inl v₁') := by
    dsimp only [d₁, sd, v₁']; split_ifs <;> [exact hq₁; exact hp₁]
  let embFun : Fin 3 → Fin (4 * n) ⊕ Fin 4 := ![.inr 0, .inl v₀, .inr sd]
  let emb : Fin 3 ↪ Fin (4 * (n + 1)) :=
    { toFun := fun r ↦ e (embFun r)
      inj' i j hij := by
        have hij' := e.injective hij
        fin_cases i <;> fin_cases j <;>
          simp only [embFun, sd] at hij' <;>
          try rfl
        all_goals first | cases hij' | (split_ifs at hij' <;> cases hij') }
  have hh_emb : HasDistinctArcs D.toPDCode emb := by
    rw [Unoriented.hasDistinctArcs_iff]
    intro i j hij
    have hvals : ∀ r : Fin 3, D.edgePair.val (emb r) = ![e (.inl u₀), b₀, e (.inl v₁')] r :=
      fun r ↦ by
        rcases r with ⟨_ | _ | _ | r, hr⟩
        · exact hp₀
        · exact D.edgePair.apply_eq_of_apply_eq hq₀
        · exact hd₁_ep
        · omega
    have hemb : ∀ r : Fin 3, emb r = ![a₀, e (.inl v₀), d₁] r := fun r ↦ by
      rcases r with ⟨_ | _ | _ | r, hr⟩
      · rfl
      · rfl
      · rfl
      · omega
    rw [hemb i, hvals j] at hij
    rcases i with ⟨_ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
      dsimp only [a₀, b₀, d₁, sd, v₁', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hij
    · exact absurd (e.injective hij) Sum.inr_ne_inl
    · exact absurd (e.injective hij) (Sum.inr_injective.ne (by decide))
    · exact absurd (e.injective hij) Sum.inr_ne_inl
    · omega
    · exact absurd (e.injective hij) (Sum.inl_injective.ne hu₀v₀.symm)
    · exact absurd (e.injective hij) Sum.inl_ne_inr
    · split_ifs at hij
      · exact absurd (e.injective hij) (Sum.inl_injective.ne hv₀v₁)
      · exact absurd (e.injective hij) (Sum.inl_injective.ne hv₀u₁)
    · omega
    · exact absurd (e.injective hij) Sum.inr_ne_inl
    · split_ifs at hij <;>
        exact absurd (e.injective hij) (Sum.inr_injective.ne (by decide))
    · exact absurd (e.injective hij) Sum.inr_ne_inl
    · omega
    · omega
    · omega
    · omega
    · omega
  have hori_emb : ∀ r : Fin 3,
      D.orientation (D.edgePair.val (emb r)) = !D.orientation (emb (finRotate 3 r)) := by
    intro r
    have hsrc : ∀ k : Fin 3, D.orientation (emb k) = o₀ := fun k ↦ by
      rcases k with ⟨_ | _ | _ | k, hk⟩
      · rfl
      · exact hv₀_ori
      · exact hd₁_ori
      · omega
    rw [D.orientation_edgePair, hsrc r, hsrc (finRotate 3 r)]
  let E : OrientedPDCode (n + 1) := shmRewire D emb hh_emb hori_emb
  let rotLast (A : OrientedPDCode (n + 1)) : OrientedPDCode (n + 1) :=
    (A.rotateCrossing (Fin.last n)).relabel
      (A.rotateCrossing (Fin.last n)).halfEdge.symm (Equiv.refl (Fin (n + 1)))
  let rotPerm : Fin (4 * (n + 1)) ≃ Fin (4 * (n + 1)) :=
    e.permCongr (Equiv.sumCongr (Equiv.refl (Fin (4 * n))) (Equiv.addRight (1 : Fin 4)))
  have hrot_inl (x : Fin (4 * n)) : rotPerm (e (.inl x)) = e (.inl x) := by
    simp [rotPerm, Equiv.permCongr_apply]
  have hrot_inr (s : Fin 4) : rotPerm (e (.inr s)) = e (.inr (s + 1)) := by
    simp [rotPerm, Equiv.permCongr_apply]
  have hrot_symm_inl (x : Fin (4 * n)) : rotPerm.symm (e (.inl x)) = e (.inl x) := by
    rw [Equiv.symm_apply_eq, hrot_inl]
  have hrot_symm_inr (s : Fin 4) : rotPerm.symm (e (.inr (s + 1))) = e (.inr s) := by
    rw [Equiv.symm_apply_eq, hrot_inr]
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
  let W_true : OrientedPDCode (n + 1) := V.reidemeisterOne v₁ b
  let W_false₀ : OrientedPDCode (n + 1) := V.reidemeisterOne v₁ (!b)
  let W_false : OrientedPDCode (n + 1) := rotLast W_false₀
  let W : OrientedPDCode (n + 1) := if o₁ = !o₀ then W_true else W_false
  have hW_true_half : W_true.toPDCode.halfEdge = 1 := by
    ext z; dsimp only [W_true]
    simp [toPDCode_reidemeisterOne, PDCode.reidemeisterOne_halfEdge, hV_half,
      Equiv.permCongr_apply]
  have hW_false₀_half : W_false₀.toPDCode.halfEdge = 1 := by
    ext z; dsimp only [W_false₀]
    simp [toPDCode_reidemeisterOne, PDCode.reidemeisterOne_halfEdge, hV_half,
      Equiv.permCongr_apply]
  have hW_false_half : W_false.toPDCode.halfEdge = 1 := by
    ext z; simp [W_false, rotLast, relabel_toPDCode, PDCode.relabel_halfEdge]
  have hW_false_ep (z : Fin (4 * (n + 1))) :
      W_false.toPDCode.edgePair.val z =
        rotPerm.symm (W_false₀.toPDCode.edgePair.val (rotPerm z)) := by
    dsimp only [W_false, rotLast]
    rw [relabel_toPDCode, PDCode.relabel_edgePair, hrot_raw_half hW_false₀_half,
      PerfectMatching.congr_val]
    simp
  have hEW_pd : E.toPDCode = W.toPDCode := by
    refine PDCode.ext ?_ ?_ ?_ (funext fun j ↦ ?_)
    · dsimp only [E, W]
      rw [toPDCode_shmRewire, Unoriented.hmRewire_halfEdge, hhalf]
      split_ifs <;> [exact hW_true_half.symm; exact hW_false_half.symm]
    · apply Subtype.ext; refine Equiv.ext fun z ↦ ?_
      obtain ⟨w, rfl⟩ := e.surjective z
      dsimp only [E]
      rw [toPDCode_shmRewire, Unoriented.hmRewire_edgePair]
      have h0 : emb 0 = a₀ := rfl
      have h1 : emb 1 = e (.inl v₀) := rfl
      have h2 : emb 2 = d₁ := rfl
      have hemb_ep : ∀ r : Fin 3,
          D.toPDCode.edgePair.val (emb r) = ![e (.inl u₀), b₀, e (.inl v₁')] r := fun r ↦ by
        rcases r with ⟨_ | _ | _ | r, hr⟩
        · exact hp₀
        · exact D.edgePair.apply_eq_of_apply_eq hq₀
        · exact hd₁_ep
        · omega
      have hemb_val : ∀ r : Fin 3, emb r = ![a₀, e (.inl v₀), d₁] r := fun r ↦ by
        rcases r with ⟨_ | _ | _ | r, hr⟩
        · rfl
        · rfl
        · rfl
        · omega
      have hm_u0 : (hmMatching D.toPDCode emb hh_emb).val (e (.inl u₀)) = e (.inl v₀) := by
        have h := Unoriented.hmMatching_apply_edgePair_h D.toPDCode emb hh_emb 0
        rw [h0, hp₀, show finRotate 3 0 = 1 by decide, h1] at h
        exact h
      have hm_v0 : (hmMatching D.toPDCode emb hh_emb).val (e (.inl v₀)) = e (.inl u₀) := by
        have h := Unoriented.hmMatching_apply_h D.toPDCode emb hh_emb 1
        rw [h1, show (finRotate 3).symm 1 = 0 by decide, h0, hp₀] at h
        exact h
      have hm_v1' : (hmMatching D.toPDCode emb hh_emb).val (e (.inl v₁')) = a₀ := by
        have h := Unoriented.hmMatching_apply_edgePair_h D.toPDCode emb hh_emb 2
        rw [h2, hd₁_ep, show finRotate 3 2 = 0 by decide, h0] at h
        exact h
      have hm_a0 : (hmMatching D.toPDCode emb hh_emb).val a₀ = e (.inl v₁') := by
        have h := Unoriented.hmMatching_apply_h D.toPDCode emb hh_emb 0
        rw [h0, show (finRotate 3).symm 0 = 2 by decide, h2, hd₁_ep] at h
        exact h
      have hm_b0 : (hmMatching D.toPDCode emb hh_emb).val b₀ = d₁ := by
        have h := Unoriented.hmMatching_apply_edgePair_h D.toPDCode emb hh_emb 1
        rw [h1, D.edgePair.apply_eq_of_apply_eq hq₀, show finRotate 3 1 = 2 by decide, h2] at h
        exact h
      have hm_d1 : (hmMatching D.toPDCode emb hh_emb).val d₁ = b₀ := by
        have h := Unoriented.hmMatching_apply_h D.toPDCode emb hh_emb 2
        rw [h2, show (finRotate 3).symm 2 = 1 by decide, h1,
          D.edgePair.apply_eq_of_apply_eq hq₀] at h
        exact h
      rcases w with x | s
      · by_cases hxu0 : x = u₀
        · subst x; rw [hm_u0]; dsimp only [W, W_true, W_false, W_false₀]; split_ifs
          · rw [toPDCode_reidemeisterOne,
              PDCode.reidemeisterOne_edgePair_inl_of_ne V.toPDCode v₁ b hu₀v₁
                (by rw [hV_ep_v1]; exact hu₀u₁), hV_ep_u0]
          · rw [hW_false_ep, hrot_inl, toPDCode_reidemeisterOne,
              PDCode.reidemeisterOne_edgePair_inl_of_ne V.toPDCode v₁ (!b) hu₀v₁
                (by rw [hV_ep_v1]; exact hu₀u₁),
              hV_ep_u0, hrot_symm_inl]
        by_cases hxv0 : x = v₀
        · subst x; rw [hm_v0]; dsimp only [W, W_true, W_false, W_false₀]; split_ifs
          · rw [toPDCode_reidemeisterOne,
              PDCode.reidemeisterOne_edgePair_inl_of_ne V.toPDCode v₁ b hv₀v₁
                (by rw [hV_ep_v1]; exact hv₀u₁),
              V.toPDCode.edgePair.apply_eq_of_apply_eq hV_ep_u0]
          · rw [hW_false_ep, hrot_inl, toPDCode_reidemeisterOne,
              PDCode.reidemeisterOne_edgePair_inl_of_ne V.toPDCode v₁ (!b) hv₀v₁
                (by rw [hV_ep_v1]; exact hv₀u₁),
              V.toPDCode.edgePair.apply_eq_of_apply_eq hV_ep_u0, hrot_symm_inl]
        by_cases hxu1 : x = u₁
        · subst x; dsimp only [W, W_true, W_false, W_false₀]; split_ifs with ho
          · have hneq_h : ∀ r : Fin 3, e (.inl u₁) ≠ emb r := fun r ↦ by
              rw [hemb_val r]
              rcases r with ⟨_ | _ | _ | r, hr⟩ <;> simp [a₀, d₁, e, hv₀u₁.symm]
            have hneq_eh : ∀ r : Fin 3, e (.inl u₁) ≠ D.toPDCode.edgePair.val (emb r) := fun r ↦ by
              rw [hemb_ep r]
              rcases r with ⟨_ | _ | _ | r, hr⟩
              · exact e.injective.ne (Sum.inl_injective.ne hu₀u₁.symm)
              · exact e.injective.ne Sum.inl_ne_inr
              · dsimp only [v₁']; rw [ite_eq_left ho]
                exact e.injective.ne (Sum.inl_injective.ne hu₁v₁)
              · omega
            rw [Unoriented.hmMatching_apply_of_ne D.toPDCode emb hh_emb hneq_h hneq_eh,
              D.edgePair.apply_eq_of_apply_eq hp₁, toPDCode_reidemeisterOne, ← hV_ep_v1,
              PDCode.reidemeisterOne_edgePair_inl_edgePair]
          · have hv1'_eq : v₁' = u₁ := by dsimp only [v₁']; rw [ite_eq_right ho]
            have hm_u1 : (hmMatching D.toPDCode emb hh_emb).val (e (.inl u₁)) = a₀ := by
              simpa [hv1'_eq] using hm_v1'
            rw [hm_u1, hW_false_ep, hrot_inl, toPDCode_reidemeisterOne, ← hV_ep_v1,
              PDCode.reidemeisterOne_edgePair_inl_edgePair]
            simpa [a₀, e] using (hrot_symm_inr 0).symm
        by_cases hxv1 : x = v₁
        · subst x; dsimp only [W, W_true, W_false, W_false₀]; split_ifs with ho
          · have hv1'_eq : v₁' = v₁ := by dsimp only [v₁']; rw [ite_eq_left ho]
            have hm_v1 : (hmMatching D.toPDCode emb hh_emb).val (e (.inl v₁)) = a₀ := by
              simpa [hv1'_eq] using hm_v1'
            rw [hm_v1, toPDCode_reidemeisterOne, PDCode.reidemeisterOne_edgePair_inl_self]
          · have hneq_h : ∀ r : Fin 3, e (.inl v₁) ≠ emb r := fun r ↦ by
              rw [hemb_val r]
              rcases r with ⟨_ | _ | _ | r, hr⟩ <;> simp [a₀, d₁, e, hxv0]
            have hneq_eh : ∀ r : Fin 3, e (.inl v₁) ≠ D.toPDCode.edgePair.val (emb r) := fun r ↦ by
              rw [hemb_ep r]
              rcases r with ⟨_ | _ | _ | r, hr⟩
              · exact e.injective.ne (Sum.inl_injective.ne hu₀v₁.symm)
              · exact e.injective.ne Sum.inl_ne_inr
              · dsimp only [v₁']; rw [ite_eq_right ho]
                exact e.injective.ne (Sum.inl_injective.ne hu₁v₁.symm)
              · omega
            rw [Unoriented.hmMatching_apply_of_ne D.toPDCode emb hh_emb hneq_h hneq_eh,
              D.edgePair.apply_eq_of_apply_eq hq₁, hW_false_ep, hrot_inl, toPDCode_reidemeisterOne,
              PDCode.reidemeisterOne_edgePair_inl_self]
            simpa [b₁, e] using (hrot_symm_inr 3).symm
        · have hneq_h : ∀ r : Fin 3, e (.inl x) ≠ emb r := fun r ↦ by
            rw [hemb_val r]
            rcases r with ⟨_ | _ | _ | r, hr⟩ <;> simp [a₀, d₁, e, hxv0]
          have hneq_eh : ∀ r : Fin 3, e (.inl x) ≠ D.toPDCode.edgePair.val (emb r) := fun r ↦ by
            rw [hemb_ep r]
            rcases r with ⟨_ | _ | _ | r, hr⟩
            · exact e.injective.ne (Sum.inl_injective.ne hxu0)
            · exact e.injective.ne Sum.inl_ne_inr
            · dsimp only [v₁']
              split_ifs <;> [exact e.injective.ne (Sum.inl_injective.ne hxv1);
                exact e.injective.ne (Sum.inl_injective.ne hxu1)]
            · omega
          rw [Unoriented.hmMatching_apply_of_ne D.toPDCode emb hh_emb hneq_h hneq_eh,
            hV_ep_other x hxu0 hxv0 hxu1 hxv1]
          dsimp only [W, W_true, W_false, W_false₀]; split_ifs
          · rw [toPDCode_reidemeisterOne,
              PDCode.reidemeisterOne_edgePair_inl_of_ne V.toPDCode v₁ b hxv1
                (by rw [hV_ep_v1]; exact hxu1)]
          · rw [hW_false_ep, hrot_inl, toPDCode_reidemeisterOne,
              PDCode.reidemeisterOne_edgePair_inl_of_ne V.toPDCode v₁ (!b) hxv1
                (by rw [hV_ep_v1]; exact hxu1),
              hrot_symm_inl]
      · dsimp only [W, W_true, W_false, W_false₀]
        by_cases ho : o₁ = !o₀
        · simp only [ho, ↓reduceIte, toPDCode_reidemeisterOne]
          have hv1'_eq : v₁' = v₁ := by dsimp only [v₁']; rw [ite_eq_left ho]
          have hd1_eq : d₁ = b₁ := by dsimp only [d₁, sd]; rw [ite_eq_left ho]
          rcases s with ⟨_ | _ | _ | _ | s, hs⟩
          · rw [show (⟨0, hs⟩ : Fin 4) = 0 from rfl]
            change (hmMatching D.toPDCode emb hh_emb).val a₀ = _
            rw [hm_a0, hv1'_eq, PDCode.reidemeisterOne_edgePair_inr_zero]
          · rw [show (⟨0 + 1, hs⟩ : Fin 4) = 1 from rfl]
            have hneq_h : ∀ r : Fin 3, a₁ ≠ emb r := fun r ↦ by
              rw [hemb_val r]
              rcases r with ⟨_ | _ | _ | r, hr⟩ <;> simp [a₀, a₁, d₁, sd, ho, e]
            have hneq_eh : ∀ r : Fin 3, a₁ ≠ D.toPDCode.edgePair.val (emb r) := fun r ↦ by
              rw [hemb_ep r]
              rcases r with ⟨_ | _ | _ | r, hr⟩
              · exact e.injective.ne Sum.inr_ne_inl
              · exact e.injective.ne (Sum.inr_injective.ne (by decide))
              · exact e.injective.ne Sum.inr_ne_inl
              · omega
            change (hmMatching D.toPDCode emb hh_emb).val a₁ = _
            rw [Unoriented.hmMatching_apply_of_ne D.toPDCode emb hh_emb hneq_h hneq_eh, hp₁,
              PDCode.reidemeisterOne_edgePair_inr_one, hV_ep_v1]
          · rw [show (⟨0 + 1 + 1, hs⟩ : Fin 4) = 2 from rfl]
            change (hmMatching D.toPDCode emb hh_emb).val b₀ = _
            rw [hm_b0, hd1_eq, PDCode.reidemeisterOne_edgePair_inr_two]
          · rw [show (⟨0 + 1 + 1 + 1, hs⟩ : Fin 4) = 3 from rfl]
            change (hmMatching D.toPDCode emb hh_emb).val b₁ = _
            rw [← hd1_eq, hm_d1, PDCode.reidemeisterOne_edgePair_inr_three]
          · omega
        · simp only [ho, ↓reduceIte]
          have hv1'_eq : v₁' = u₁ := by dsimp only [v₁']; rw [ite_eq_right ho]
          have hd1_eq : d₁ = a₁ := by dsimp only [d₁, sd]; rw [ite_eq_right ho]
          rcases s with ⟨_ | _ | _ | _ | s, hs⟩
          · rw [show (⟨0, hs⟩ : Fin 4) = 0 from rfl]
            change (hmMatching D.toPDCode emb hh_emb).val a₀ = _
            rw [hm_a0, hv1'_eq, hW_false_ep, hrot_inr 0,
              show (0 + 1 : Fin 4) = 1 by rfl, toPDCode_reidemeisterOne,
              PDCode.reidemeisterOne_edgePair_inr_one, hV_ep_v1, hrot_symm_inl]
          · rw [show (⟨0 + 1, hs⟩ : Fin 4) = 1 from rfl]
            change (hmMatching D.toPDCode emb hh_emb).val a₁ = _
            rw [← hd1_eq, hm_d1, hW_false_ep, hrot_inr 1,
              show (1 + 1 : Fin 4) = 2 by rfl, toPDCode_reidemeisterOne,
              PDCode.reidemeisterOne_edgePair_inr_two]
            simpa [b₀, e] using (hrot_symm_inr 2).symm
          · rw [show (⟨0 + 1 + 1, hs⟩ : Fin 4) = 2 from rfl]
            change (hmMatching D.toPDCode emb hh_emb).val b₀ = _
            rw [hm_b0, hd1_eq, hW_false_ep, hrot_inr 2,
              show (2 + 1 : Fin 4) = 3 by rfl, toPDCode_reidemeisterOne,
              PDCode.reidemeisterOne_edgePair_inr_three]
            simpa [a₁, e] using (hrot_symm_inr 1).symm
          · rw [show (⟨0 + 1 + 1 + 1, hs⟩ : Fin 4) = 3 from rfl]
            have hneq_h : ∀ r : Fin 3, b₁ ≠ emb r := fun r ↦ by
              rw [hemb_val r]
              rcases r with ⟨_ | _ | _ | r, hr⟩ <;> simp [a₀, b₁, d₁, sd, ho, e]
            have hneq_eh : ∀ r : Fin 3, b₁ ≠ D.toPDCode.edgePair.val (emb r) := fun r ↦ by
              rw [hemb_ep r]
              rcases r with ⟨_ | _ | _ | r, hr⟩
              · exact e.injective.ne Sum.inr_ne_inl
              · exact e.injective.ne (Sum.inr_injective.ne (by decide))
              · exact e.injective.ne Sum.inr_ne_inl
              · omega
            change (hmMatching D.toPDCode emb hh_emb).val b₁ = _
            rw [Unoriented.hmMatching_apply_of_ne D.toPDCode emb hh_emb hneq_h hneq_eh, hq₁,
              hW_false_ep, hrot_inr 3, show (3 + 1 : Fin 4) = 0 by decide,
              toPDCode_reidemeisterOne, PDCode.reidemeisterOne_edgePair_inr_zero, hrot_symm_inl]
          · omega
    · dsimp only [E, W, W_true, W_false, W_false₀]
      rw [toPDCode_shmRewire, Unoriented.hmRewire_crossinglessComponentCount]
      split_ifs
      · rw [toPDCode_reidemeisterOne, PDCode.reidemeisterOne_crossinglessComponentCount]
        simp [V, toPDCode_virtualizeCrossing, h_not_loop]
      · simp [rotLast, relabel_toPDCode, PDCode.relabel_crossinglessComponentCount,
          toPDCode_rotateCrossing, PDCode.rotateCrossing_crossinglessComponentCount,
          toPDCode_reidemeisterOne, PDCode.reidemeisterOne_crossinglessComponentCount, V,
          toPDCode_virtualizeCrossing, h_not_loop]
    · dsimp only [E, W, W_true, W_false, W_false₀]
      rw [toPDCode_shmRewire, Unoriented.hmRewire_overPair]
      induction j using Fin.lastCases with
      | last =>
        split_ifs
        · simp [toPDCode_reidemeisterOne, b]
        · simp [rotLast, relabel_toPDCode, PDCode.relabel_overPair, toPDCode_rotateCrossing,
            PDCode.rotateCrossing_overPair_self, toPDCode_reidemeisterOne, b]
      | cast j =>
        split_ifs
        · simp [toPDCode_reidemeisterOne, V, toPDCode_virtualizeCrossing]
        · simp [rotLast, relabel_toPDCode, PDCode.relabel_overPair, toPDCode_rotateCrossing,
            toPDCode_reidemeisterOne, V, toPDCode_virtualizeCrossing]
  have hEW_ori : E.orientation = W.orientation := by
    funext z
    obtain ⟨w, rfl⟩ := e.surjective z
    dsimp only [E, W, W_true, W_false, W_false₀]
    rw [orientation_shmRewire]
    rcases w with x | s
    · split_ifs
      · rw [orientation_reidemeisterOne_inl]; dsimp only [V]
        rw [orientation_virtualizeCrossing, hslot_inl]
      · rw [relabel_orientation, Equiv.symm_symm, hrot_raw_half hW_false₀_half, hrot_inl,
          rotateCrossing_orientation, orientation_reidemeisterOne_inl]
        dsimp only [V]; rw [orientation_virtualizeCrossing, hslot_inl]
    · split_ifs with ho
      · rcases s with ⟨_ | _ | _ | _ | s, hs⟩
        · rw [show (⟨0, hs⟩ : Fin 4) = 0 from rfl, orientation_reidemeisterOne_zero, hv₁_ori]
          cases ho1 : o₁ <;> cases ho0 : o₀ <;> simp_all [o₁, o₀, a₀, a₁]
        · rw [show (⟨0 + 1, hs⟩ : Fin 4) = 1 from rfl, orientation_reidemeisterOne_one, hv₁_ori]
        · rw [show (⟨0 + 1 + 1, hs⟩ : Fin 4) = 2 from rfl, orientation_reidemeisterOne_two,
            hv₁_ori, hb₀_ori]
          cases ho1 : o₁ <;> cases ho0 : o₀ <;> simp_all [o₁, o₀]
        · rw [show (⟨0 + 1 + 1 + 1, hs⟩ : Fin 4) = 3 from rfl, orientation_reidemeisterOne_three,
            hv₁_ori, hb₁_ori]
        · omega
      · have ho1 : o₁ = o₀ := by
          cases ho1 : o₁ <;> cases ho0 : o₀ <;> simp_all
        rw [relabel_orientation, Equiv.symm_symm, hrot_raw_half hW_false₀_half, hrot_inr,
          rotateCrossing_orientation]
        rcases s with ⟨_ | _ | _ | _ | s, hs⟩
        · rw [show (⟨0, hs⟩ : Fin 4) = 0 from rfl, show (0 + 1 : Fin 4) = 1 by rfl,
            orientation_reidemeisterOne_one, hv₁_ori, ho1]
        · rw [show (⟨0 + 1, hs⟩ : Fin 4) = 1 from rfl, show (1 + 1 : Fin 4) = 2 by rfl,
            orientation_reidemeisterOne_two, hv₁_ori]
        · rw [show (⟨0 + 1 + 1, hs⟩ : Fin 4) = 2 from rfl, show (2 + 1 : Fin 4) = 3 by rfl,
            orientation_reidemeisterOne_three, hv₁_ori, hb₀_ori, ho1]
        · rw [show (⟨0 + 1 + 1 + 1, hs⟩ : Fin 4) = 3 from rfl, show (3 + 1 : Fin 4) = 0 by decide,
            orientation_reidemeisterOne_zero, hv₁_ori, hb₁_ori]
        · omega
  have hcomp_E : (hmRewire D.toPDCode emb hh_emb).componentCount = D.toPDCode.componentCount := by
    rw [← toPDCode_shmRewire D emb hh_emb hori_emb, hEW_pd]
    dsimp only [W, W_true, W_false, W_false₀]
    have hV_cc : V.toPDCode.componentCount = D.toPDCode.componentCount := by
      dsimp only [V]; rw [toPDCode_virtualizeCrossing]
      exact Unoriented.componentCount_virtualizeCrossing D.toPDCode (Fin.last n)
    have hr1_cc (b' : Bool) : (V.reidemeisterOne v₁ b').toPDCode.componentCount =
        V.toPDCode.componentCount := by
      rw [toPDCode_reidemeisterOne, PDCode.componentCount_eq, PDCode.componentCount_eq,
        PDCode.crossingComponentCount_reidemeisterOne,
        PDCode.reidemeisterOne_crossinglessComponentCount]
    split_ifs
    · rw [hr1_cc, hV_cc]
    · simp only [rotLast, relabel_toPDCode, PDCode.componentCount_relabel,
        toPDCode_rotateCrossing, PDCode.componentCount_rotateCrossing]
      rw [hr1_cc, hV_cc]
  have s1 : VirtualSHmEquiv 3 D E :=
    (virtualSHmEquiv_def 3 D E).mpr
      (Relation.EqvGen.rel _ _
        (Or.inr (isSHmMove_mk_iff.mpr ⟨emb, hh_emb, hori_emb, hcomp_E, rfl⟩)))
  have s2 : VirtualReidemeisterEquiv E W :=
    virtualReidemeisterEquiv_of_toPDCode_eq_orientation_eq hEW_pd hEW_ori
  have s3 : VirtualReidemeisterEquiv W V := by
    dsimp only [W]; split_ifs
    · exact ((virtualReidemeisterEquiv_def _ _).mpr
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (.reidemeisterOne V v₁ b))))
    · have hV_W0 : VirtualReidemeisterEquiv V W_false₀ :=
        (virtualReidemeisterEquiv_def _ _).mpr
          (Relation.EqvGen.rel _ _ (.reidemeisterOne V v₁ (!b)))
      have hW0_rot : VirtualReidemeisterEquiv W_false₀ (W_false₀.rotateCrossing (Fin.last n)) :=
        (virtualReidemeisterEquiv_def _ _).mpr
          (Relation.EqvGen.rel _ _ (.rotateCrossing W_false₀ (Fin.last n)))
      have hrot_rel :
          VirtualReidemeisterEquiv (W_false₀.rotateCrossing (Fin.last n)) W_false :=
        (virtualReidemeisterEquiv_def _ _).mpr
          (Relation.EqvGen.rel _ _ (.relabel _ _ (Equiv.refl (Fin (n + 1)))))
      exact (hV_W0.trans (hW0_rot.trans hrot_rel)).symm
  exact s1.trans (VirtualReidemeisterEquiv.toVirtualSHmEquiv 3 (s2.trans s3))

private theorem virtualSHmEquiv_three_virtualizeCrossing_last_of_halfEdge_one {n : ℕ}
    (D : OrientedPDCode (n + 1)) (hhalf : D.halfEdge = 1) :
    VirtualSHmEquiv 3 D (virtualizeCrossing D (Fin.last n)) := by
  let e := PDCode.halfEdgeSuccEquiv n
  by_cases hadj : ∃ s t : Fin 4, t ≠ PDCode.oppositeCrossingSlot s ∧
      D.edgePair.val (e (.inr s)) = e (.inr t)
  · exact VirtualReidemeisterEquiv.toVirtualSHmEquiv 3
      (virtualReidemeisterEquiv_virtualizeCrossing_last_of_adjSelfEdge D hhalf hadj)
  · by_cases h02 : D.edgePair.val (e (.inr 0)) = e (.inr 2)
    · obtain ⟨w, hw⟩ := e.surjective (D.edgePair.val (e (.inr 1)))
      rcases w with u₁ | t
      · exact virtualSHmEquiv_three_virtualizeCrossing_last_of_opp02 D hhalf h02 u₁ hw.symm
      · fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hw
        · exact absurd (h02.symm.trans (D.edgePair.apply_eq_of_apply_eq hw.symm))
            (e.injective.ne (Sum.inr_injective.ne (by decide : (2 : Fin 4) ≠ 1)))
        · exact absurd hw.symm (D.edgePair.apply_ne (e (.inr 1)))
        · exact absurd ((D.edgePair.apply_eq_of_apply_eq h02).symm.trans
            (D.edgePair.apply_eq_of_apply_eq hw.symm))
            (e.injective.ne (Sum.inr_injective.ne (by decide : (0 : Fin 4) ≠ 1)))
        · exact virtualSHmEquiv_three_virtualizeCrossing_last_of_hopf D hhalf h02 hw.symm
    · by_cases h13 : D.edgePair.val (e (.inr 1)) = e (.inr 3)
      · obtain ⟨w, hw⟩ := e.surjective (D.edgePair.val (e (.inr 0)))
        rcases w with u₀ | t
        · exact virtualSHmEquiv_three_virtualizeCrossing_last_of_opp13 D hhalf h13 u₀ hw.symm
        · fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hw
          · exact absurd hw.symm (D.edgePair.apply_ne (e (.inr 0)))
          · exact absurd (h13.symm.trans (D.edgePair.apply_eq_of_apply_eq hw.symm))
              (e.injective.ne (Sum.inr_injective.ne (by decide : (3 : Fin 4) ≠ 0)))
          · exact absurd hw.symm h02
          · exact absurd ((D.edgePair.apply_eq_of_apply_eq h13).symm.trans
              (D.edgePair.apply_eq_of_apply_eq hw.symm))
              (e.injective.ne (Sum.inr_injective.ne (by decide : (1 : Fin 4) ≠ 0)))
      · have hgen : ∀ s t : Fin 4, D.edgePair.val (e (.inr s)) ≠ e (.inr t) := by
          intro s t hst
          by_cases ht_opp : t ≠ PDCode.oppositeCrossingSlot s
          · exact hadj ⟨s, t, ht_opp, hst⟩
          · push Not at ht_opp
            subst ht_opp
            fin_cases s <;> simp only [PDCode.oppositeCrossingSlot_apply] at hst
            · exact h02 hst
            · exact h13 hst
            · exact h02 (D.edgePair.apply_eq_of_apply_eq hst)
            · exact h13 (D.edgePair.apply_eq_of_apply_eq hst)
        exact generic_shmRewire_one_eq D hhalf hgen

/-- **Lemma 2.2**: for any oriented virtual link diagram
`D : OrientedPDCode (n + 1)` (with arbitrarily many components) and any crossing `c`, replacing
`c` by a virtual crossing is realized by generalized Reidemeister moves and $SH(3)$-moves. -/
theorem virtualSHmEquiv_three_virtualizeCrossing {n : ℕ} (D : OrientedPDCode (n + 1))
    (c : Fin (n + 1)) : VirtualSHmEquiv 3 D (virtualizeCrossing D c) := by
  let D₁ := D.relabel (Equiv.refl _) (Equiv.swap c (Fin.last n))
  let D₂ := D₁.relabel D₁.halfEdge.symm (Equiv.refl (Fin (n + 1)))
  have hD₂_half : D₂.halfEdge = 1 := by simp [D₂]; rfl
  have s1 : VirtualSHmEquiv 3 D D₁ :=
    VirtualReidemeisterEquiv.toVirtualSHmEquiv 3
      ((virtualReidemeisterEquiv_def _ _).mpr
        (Relation.EqvGen.rel _ _ (.relabel D (Equiv.refl _) (Equiv.swap c (Fin.last n)))))
  have s2 : VirtualSHmEquiv 3 D₁ D₂ :=
    VirtualReidemeisterEquiv.toVirtualSHmEquiv 3
      ((virtualReidemeisterEquiv_def _ _).mpr
        (Relation.EqvGen.rel _ _ (.relabel D₁ D₁.halfEdge.symm (Equiv.refl _))))
  have s3 : VirtualSHmEquiv 3 D₂ (virtualizeCrossing D₂ (Fin.last n)) :=
    virtualSHmEquiv_three_virtualizeCrossing_last_of_halfEdge_one D₂ hD₂_half
  have hvc : virtualizeCrossing D₂ (Fin.last n) = virtualizeCrossing D₁ (Fin.last n) :=
    virtualizeCrossing_relabel_halfEdge D₁ (Fin.last n)
  have s4 : VirtualSHmEquiv 3 (virtualizeCrossing D₁ (Fin.last n)) (virtualizeCrossing D c) :=
    VirtualReidemeisterEquiv.toVirtualSHmEquiv 3 (virtualizeCrossing_relabel_swap_last D c)
  rw [hvc] at s3
  exact s1.trans (s2.trans (s3.trans s4))

/-- For every odd `m ≥ 3`, crossing virtualization is realized in `Oriented.VirtualSHmEquiv m`. -/
theorem virtualSHmEquiv_virtualizeCrossing {m n : ℕ} (hm : 3 ≤ m) (hm_odd : m % 2 = 1)
    (D : OrientedPDCode (n + 1)) (c : Fin (n + 1)) :
    VirtualSHmEquiv m D (virtualizeCrossing D c) :=
  VirtualSHmEquiv.of_le_of_same_parity (by omega) hm (by omega)
    (virtualSHmEquiv_three_virtualizeCrossing D c)

/-- For every `m ≥ 3`, crossing virtualization is realized in `Oriented.VirtualHmEquiv m`. -/
theorem virtualHmEquiv_virtualizeCrossing {m n : ℕ} (hm : 3 ≤ m)
    (D : OrientedPDCode (n + 1)) (c : Fin (n + 1)) :
    VirtualHmEquiv m D (virtualizeCrossing D c) :=
  (virtualSHmEquiv_three_virtualizeCrossing D c).toVirtualHmEquiv_of_le (by omega) hm

end Oriented

namespace Unoriented

open TauCeti.PDCode

/-- For every `m ≥ 3`, crossing virtualization on unoriented virtual link diagrams is realized
in `Unoriented.VirtualHmEquiv m`. -/
theorem virtualHmEquiv_virtualizeCrossing {m n : ℕ} (hm : 3 ≤ m)
    (D : PDCode (n + 1)) (c : Fin (n + 1)) :
    VirtualHmEquiv m D (virtualizeCrossing D c) := by
  obtain ⟨D₀, hD₀⟩ := Unoriented.exists_orientedPDCode D
  subst hD₀
  rw [← Oriented.toPDCode_virtualizeCrossing]
  exact (Oriented.virtualHmEquiv_virtualizeCrossing hm D₀ c).toPDCode

end Unoriented

end Papers.arxiv_2211_00459
