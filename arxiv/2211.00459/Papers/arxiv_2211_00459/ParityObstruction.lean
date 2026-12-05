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

public import Papers.arxiv_2211_00459.MainTheorems

/-!
# Mixed-Crossing Parity Obstruction at $m = 2$ for Multi-Component Links

This module establishes a sharp boundary at $m = 2$ between 1-component virtual/welded knots
(`Oriented.virtualHmEquiv_two_unknot`, `Unoriented.virtualHmEquiv_two_unknot`) and multi-component
virtual/welded links under full $H(2)$-equivalence (`Unoriented.VirtualHmEquiv 2`,
`Oriented.VirtualHmEquiv 2`, and `Oriented.WeldedHmEquiv 2`):

1. **Invariance of `Unoriented.mixedCrossingCount % 2`**:
   * Every generalized Reidemeister move (`Unoriented.IsVirtualReidemeisterMove`) changes
     `mixedCrossingCount` by `0` or `+2` (`relabel`, `rotateCrossing`, `reidemeisterOne`,
     `adjoinKink`, `reidemeisterThree` preserve it identically; `insertClasp`, `insertCircleClasp`,
     and `adjoinTwoCircleClasp` add `0` or `2`).
   * Every component-count-preserving unoriented $H(2)$-move (`Unoriented.IsHmMove 2`) and every
     forbidden move $F_O$ / $F_U$ (`IsForbiddenOverMove`, `IsForbiddenUnderMove`) preserves
     `mixedCrossingCount` identically.
   * Consequently, `mixedCrossingCount D % 2` is an exact invariant of
     `Unoriented.VirtualHmEquiv 2`, `Oriented.VirtualHmEquiv 2`, and `Oriented.WeldedHmEquiv 2`.
2. **Refutation of multi-component unlinking and virtualization at $m = 2$**:
   * On the 2-component virtual Hopf link `Oriented.virtualHopfLink`,
     `mixedCrossingCount = 1`, whereas every 0-crossing unlink has `mixedCrossingCount = 0`.
   * Hence `virtualHopfLink` cannot be unlinked and its single crossing cannot be virtualized
     under `Unoriented.VirtualHmEquiv 2`, `Oriented.VirtualHmEquiv 2`, or
     `Oriented.WeldedHmEquiv 2`, refuting the $n = 2$ multi-component link claim in Theorem 2.1
     of `arXiv:2211.00459v2` (while unlinking succeeds for all $m \ge 3$).

## Main declarations

* `Unoriented.mixedCrossingCount`
* `Unoriented.sameCrossingComponent_insertClasp_castSucc_castSucc`,
  `Unoriented.sameCrossingComponent_insertClasp_castSucc_last`,
  `Unoriented.sameCrossingComponent_insertClasp_last`,
  `Unoriented.sameCrossingComponent_forbiddenMove_crossing_iff`,
  `Oriented.overComponent_ne_underComponent_iff`
* `Unoriented.IsVirtualReidemeisterMove.mixedCrossingCount_mod_two_eq`
* `Unoriented.VirtualHmEquiv.mixedCrossingCount_mod_two_eq_of_two`
* `Oriented.VirtualHmEquiv.mixedCrossingCount_mod_two_eq_of_two`
* `Oriented.WeldedHmEquiv.mixedCrossingCount_mod_two_eq_of_two`
* `Oriented.not_virtualHmEquiv_two_virtualHopfLink_virtualize`,
  `Oriented.not_virtualHmEquiv_two_virtualHopfLink_unlink`,
  `Oriented.not_weldedHmEquiv_two_virtualHopfLink_virtualize`,
  `Oriented.not_weldedHmEquiv_two_virtualHopfLink_unlink`,
  `Unoriented.not_virtualHmEquiv_two_virtualHopfLink_virtualize`,
  `Unoriented.not_virtualHmEquiv_two_virtualHopfLink_unlink`
-/

public section

namespace Papers.arxiv_2211_00459

open TauCeti Equiv Equiv.Perm

namespace Unoriented

open TauCeti.PDCode

/-! ### Mixed-crossing count and general `SameCrossingComponent` transport -/

/-- Number of mixed crossings of `D : PDCode n`, i.e., crossings whose over- and under-strands
lie in distinct crossing-bearing link components. -/
noncomputable def mixedCrossingCount {n : ℕ} (D : PDCode n) : ℕ :=
  ∑ i : Fin n,
    if ¬ SameCrossingComponent D (D.crossing i 0) (D.crossing i 1) then 1 else 0

theorem mixedCrossingCount_def {n : ℕ} (D : PDCode n) :
    mixedCrossingCount D =
      ∑ i : Fin n,
        if ¬ SameCrossingComponent D (D.crossing i 0) (D.crossing i 1) then 1 else 0 := by
  unfold mixedCrossingCount
  rfl

@[simp] theorem mixedCrossingCount_of_zero (D : PDCode 0) : mixedCrossingCount D = 0 := by
  simp [mixedCrossingCount_def]

@[simp] theorem mixedCrossingCount_adjoinCircle {n : ℕ} (D : PDCode n) :
    mixedCrossingCount D.adjoinCircle = mixedCrossingCount D := by
  have hsame (x y : Fin (4 * n)) :
      SameCrossingComponent D.adjoinCircle x y ↔ SameCrossingComponent D x y := by
    simp only [sameCrossingComponent_def, componentPerm_def, crossingTurn_def,
      adjoinCircle_halfEdge, adjoinCircle_edgePair]
  simp only [mixedCrossingCount_def, crossing_apply, adjoinCircle_halfEdge, hsame]

private theorem ite_one_zero_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then 1 else 0) = if Q then 1 else 0 := by
  by_cases hQ : Q
  · rw [ite_eq_left (h.mpr hQ), ite_eq_left hQ]
  · rw [ite_eq_right (mt h.mp hQ), ite_eq_right hQ]

private theorem sameCycle_of_rel_step {α β : Type*} (σ : Perm α)
    (R : β → β → Prop) (hR : Equivalence R) (f : α → β)
    (hstep : ∀ u, R (f (σ u)) (f u)) {x y : α} (h : σ.SameCycle x y) :
    R (f x) (f y) := by
  have hpow (τ : Perm α) (hτ : ∀ u, R (f (τ u)) (f u)) (k : ℕ) :
      R (f ((τ ^ k) x)) (f x) := by
    induction k with
    | zero => simpa using hR.refl (f x)
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact hR.trans (hτ ((τ ^ k) x)) ih
  obtain ⟨k, rfl⟩ := h
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact hR.symm (hpow σ hstep n)
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    have hinv : ∀ v, R (f (σ⁻¹ v)) (f v) := fun v ↦ hR.symm (by simpa using hstep (σ⁻¹ v))
    exact hR.symm (hpow σ⁻¹ hinv (n + 1))

private theorem sameCrossingComponent_of_proj_rel {m : ℕ} {α : Type*} {E : PDCode m}
    (R : α → α → Prop) (hR : Equivalence R) (f : Fin (4 * m) → α)
    (hedge : ∀ u, R (f (E.edgePair.val u)) (f u))
    (hturn : ∀ u, R (f (E.crossingTurn u)) (f u))
    {x y : Fin (4 * m)} (h : SameCrossingComponent E x y) :
    R (f x) (f y) := by
  have hstep (u : Fin (4 * m)) : R (f (E.componentPerm u)) (f u) := by
    rw [E.componentPerm_apply]
    exact hR.trans (hturn (E.edgePair.val u)) (hedge u)
  rw [sameCrossingComponent_def] at h
  rcases h with hcyc | hcyc
  · exact sameCycle_of_rel_step E.componentPerm R hR f hstep hcyc
  · exact hR.trans (sameCycle_of_rel_step E.componentPerm R hR f hstep hcyc) (hedge y)

private theorem sameCrossingComponent_of_proj {n m : ℕ} {D : PDCode n} {E : PDCode m}
    (π : Fin (4 * m) → Fin (4 * n))
    (hedge : ∀ u, SameCrossingComponent D (π (E.edgePair.val u)) (π u))
    (hturn : ∀ u, SameCrossingComponent D (π (E.crossingTurn u)) (π u))
    {x y : Fin (4 * m)} (h : SameCrossingComponent E x y) :
    SameCrossingComponent D (π x) (π y) :=
  sameCrossingComponent_of_proj_rel (SameCrossingComponent D)
    (equivalence_sameCrossingComponent D) π hedge hturn h

private theorem sameCrossingComponent_iff_of_proj_sec {n m : ℕ} {D : PDCode n} {E : PDCode m}
    (π : Fin (4 * m) → Fin (4 * n)) (ι : Fin (4 * n) → Fin (4 * m))
    (hπ_edge : ∀ u, SameCrossingComponent D (π (E.edgePair.val u)) (π u))
    (hπ_turn : ∀ u, SameCrossingComponent D (π (E.crossingTurn u)) (π u))
    (hι_edge : ∀ z, SameCrossingComponent E (ι (D.edgePair.val z)) (ι z))
    (hι_turn : ∀ z, SameCrossingComponent E (ι (D.crossingTurn z)) (ι z))
    (hsec : ∀ u, SameCrossingComponent E u (ι (π u)))
    (x y : Fin (4 * m)) :
    SameCrossingComponent E x y ↔ SameCrossingComponent D (π x) (π y) :=
  ⟨sameCrossingComponent_of_proj π hπ_edge hπ_turn, fun h ↦
    (hsec x).trans ((sameCrossingComponent_of_proj ι hι_edge hι_turn h).trans (hsec y).symm)⟩

private theorem crossingTurn_crossing_eq {n : ℕ} (D : PDCode n) (i : Fin n) (s : Fin 4) :
    D.crossingTurn (D.crossing i s) = D.crossing i (oppositeCrossingSlot s) := by
  rw [crossing_apply, crossingTurn_crossing, crossing_apply]

/-! ### Behavior under all generalized Reidemeister moves -/

@[simp] theorem mixedCrossingCount_relabel {n m : ℕ} (D : PDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    mixedCrossingCount (D.relabel half cross) = mixedCrossingCount D := by
  rw [mixedCrossingCount_def, mixedCrossingCount_def, ← cross.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ite_one_zero_congr (not_congr ?_)
  have h0 : (D.relabel half cross).crossing (cross i) 0 = half (D.crossing i 0) := by
    simp [crossing_apply]
  have h1 : (D.relabel half cross).crossing (cross i) 1 = half (D.crossing i 1) := by
    simp [crossing_apply]
  rw [h0, h1, sameCrossingComponent_relabel]

@[simp] theorem mixedCrossingCount_rotateCrossing {n : ℕ} (D : PDCode n) (i : Fin n) :
    mixedCrossingCount (D.rotateCrossing i) = mixedCrossingCount D := by
  rw [mixedCrossingCount_def, mixedCrossingCount_def]
  refine Finset.sum_congr rfl fun j _ ↦ ite_one_zero_congr (not_congr ?_)
  rw [sameCrossingComponent_rotateCrossing]
  by_cases hji : j = i
  · subst hji
    have h0 : (D.rotateCrossing j).crossing j 0 = D.crossing j 1 := by
      simp [crossing_apply, rotateCrossing_crossing_self]
    have h1 : (D.rotateCrossing j).crossing j 1 = D.crossing j 2 := by
      simp [crossing_apply, rotateCrossing_crossing_self]
    have h2 : D.crossing j 2 = D.crossingTurn (D.crossing j 0) := by
      have ht := D.crossingTurn_crossing j 0
      simp only [← crossing_apply,
        show oppositeCrossingSlot 0 = 2 by simp [oppositeCrossingSlot_apply]] at ht
      exact ht.symm
    rw [h0, h1, h2, sameCrossingComponent_crossingTurn_right]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  · have h0 : (D.rotateCrossing i).crossing j 0 = D.crossing j 0 := by
      simp [crossing_apply, rotateCrossing_crossing_of_ne D i hji]
    have h1 : (D.rotateCrossing i).crossing j 1 = D.crossing j 1 := by
      simp [crossing_apply, rotateCrossing_crossing_of_ne D i hji]
    rw [h0, h1]

@[simp] theorem mixedCrossingCount_reidemeisterOne {n : ℕ} (D : PDCode n)
    (h : Fin (4 * n)) (b : Bool) :
    mixedCrossingCount (D.reidemeisterOne h b) = mixedCrossingCount D := by
  set E := D.reidemeisterOne h b
  let π : Fin (4 * (n + 1)) → Fin (4 * n) :=
    Sum.elim id (fun _ ↦ h) ∘ (halfEdgeSuccEquiv n).symm
  let ι : Fin (4 * n) → Fin (4 * (n + 1)) := fun z ↦ halfEdgeSuccEquiv n (.inl z)
  have hturn : E.crossingTurn = (halfEdgeSuccEquiv n).permCongr
      (Perm.sumCongr D.crossingTurn oppositeCrossingSlot) :=
    crossingTurn_eq_permCongr_sumCongr (reidemeisterOne_halfEdge D h b)
  have h02 : SameCrossingComponent E (halfEdgeSuccEquiv n (.inr 0))
      (halfEdgeSuccEquiv n (.inr 2)) := by
    have ht : E.crossingTurn (halfEdgeSuccEquiv n (.inr 0)) =
        halfEdgeSuccEquiv n (.inr 2) := by
      rw [hturn, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
        Sum.map_inr, show oppositeCrossingSlot 0 = 2 by simp [oppositeCrossingSlot_apply]]
    rw [← ht]
    exact (sameCrossingComponent_crossingTurn_right E _ _).mpr (.refl _ _)
  have h23 : SameCrossingComponent E (halfEdgeSuccEquiv n (.inr 2))
      (halfEdgeSuccEquiv n (.inr 3)) := by
    rw [← show E.edgePair.val (halfEdgeSuccEquiv n (.inr 2)) = halfEdgeSuccEquiv n (.inr 3) from
      reidemeisterOne_edgePair_inr_two D h b]
    exact (sameCrossingComponent_edgePair_right E _ _).mpr (.refl _ _)
  have h31 : SameCrossingComponent E (halfEdgeSuccEquiv n (.inr 3))
      (halfEdgeSuccEquiv n (.inr 1)) := by
    have ht : E.crossingTurn (halfEdgeSuccEquiv n (.inr 3)) =
        halfEdgeSuccEquiv n (.inr 1) := by
      rw [hturn, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
        Sum.map_inr, show oppositeCrossingSlot 3 = 1 by simp [oppositeCrossingSlot_apply]]
    rw [← ht]
    exact (sameCrossingComponent_crossingTurn_right E _ _).mpr (.refl _ _)
  have h0_h : SameCrossingComponent E (halfEdgeSuccEquiv n (.inr 0)) (ι h) := by
    dsimp only [ι]
    rw [← show E.edgePair.val (halfEdgeSuccEquiv n (.inr 0)) = halfEdgeSuccEquiv n (.inl h) from
      reidemeisterOne_edgePair_inr_zero D h b]
    exact (sameCrossingComponent_edgePair_right E _ _).mpr (.refl _ _)
  have h1_eh : SameCrossingComponent E (halfEdgeSuccEquiv n (.inr 1))
      (ι (D.edgePair.val h)) := by
    dsimp only [ι]
    rw [← show E.edgePair.val (halfEdgeSuccEquiv n (.inr 1)) =
        halfEdgeSuccEquiv n (.inl (D.edgePair.val h)) from reidemeisterOne_edgePair_inr_one D h b]
    exact (sameCrossingComponent_edgePair_right E _ _).mpr (.refl _ _)
  have h_chain : SameCrossingComponent E (ι h) (ι (D.edgePair.val h)) :=
    h0_h.symm.trans (h02.trans (h23.trans (h31.trans h1_eh)))
  have hsame : ∀ x y, SameCrossingComponent E x y ↔ SameCrossingComponent D (π x) (π y) :=
    sameCrossingComponent_iff_of_proj_sec π ι
      (fun u ↦ by
        obtain ⟨z | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective u
        · by_cases hzh : z = h
          · subst hzh
            rw [show π (E.edgePair.val (halfEdgeSuccEquiv n (.inl z))) = z by
                simp [E, π, reidemeisterOne_edgePair_inl_self],
              show π (halfEdgeSuccEquiv n (.inl z)) = z by simp [π]]
          by_cases hze : z = D.edgePair.val h
          · subst hze
            rw [show π (E.edgePair.val (halfEdgeSuccEquiv n (.inl (D.edgePair.val h)))) = h by
                simp [E, π, reidemeisterOne_edgePair_inl_edgePair],
              show π (halfEdgeSuccEquiv n (.inl (D.edgePair.val h))) = D.edgePair.val h by
                simp [π]]
            exact (sameCrossingComponent_edgePair_right D _ _).mpr (.refl _ _)
          · rw [show π (E.edgePair.val (halfEdgeSuccEquiv n (.inl z))) = D.edgePair.val z by
                simp [E, π, reidemeisterOne_edgePair_inl_of_ne D h b hzh hze],
              show π (halfEdgeSuccEquiv n (.inl z)) = z by simp [π]]
            exact (sameCrossingComponent_edgePair_left D _ _).mpr (.refl _ _)
        · rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with
            rfl | rfl | rfl | rfl
          · rw [show π (E.edgePair.val (halfEdgeSuccEquiv n (.inr 0))) = h by
                simp [E, π, reidemeisterOne_edgePair_inr_zero],
              show π (halfEdgeSuccEquiv n (.inr 0)) = h by simp [π]]
          · rw [show π (E.edgePair.val (halfEdgeSuccEquiv n (.inr 1))) = D.edgePair.val h by
                simp [E, π, reidemeisterOne_edgePair_inr_one],
              show π (halfEdgeSuccEquiv n (.inr 1)) = h by simp [π]]
            exact (sameCrossingComponent_edgePair_left D _ _).mpr (.refl _ _)
          · rw [show π (E.edgePair.val (halfEdgeSuccEquiv n (.inr 2))) = h by
                simp [E, π, reidemeisterOne_edgePair_inr_two],
              show π (halfEdgeSuccEquiv n (.inr 2)) = h by simp [π]]
          · rw [show π (E.edgePair.val (halfEdgeSuccEquiv n (.inr 3))) = h by
                simp [E, π, reidemeisterOne_edgePair_inr_three],
              show π (halfEdgeSuccEquiv n (.inr 3)) = h by simp [π]])
      (fun u ↦ by
        obtain ⟨z | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective u
        · rw [show π (E.crossingTurn (halfEdgeSuccEquiv n (.inl z))) = D.crossingTurn z by
              simp [hturn, π],
            show π (halfEdgeSuccEquiv n (.inl z)) = z by simp [π]]
          exact (sameCrossingComponent_crossingTurn_left D _ _).mpr (.refl _ _)
        · rw [show π (E.crossingTurn (halfEdgeSuccEquiv n (.inr s))) =
              π (halfEdgeSuccEquiv n (.inr s)) by simp [hturn, π]])
      (fun z ↦ by
        by_cases hzh : z = h
        · subst hzh; exact h_chain.symm
        by_cases hze : z = D.edgePair.val h
        · subst hze; rw [D.edgePair.apply_apply]; exact h_chain
        · dsimp only [ι]
          rw [← show E.edgePair.val (halfEdgeSuccEquiv n (.inl z)) =
              halfEdgeSuccEquiv n (.inl (D.edgePair.val z)) from
            reidemeisterOne_edgePair_inl_of_ne D h b hzh hze]
          exact (sameCrossingComponent_edgePair_left E _ _).mpr (.refl _ _))
      (fun z ↦ by
        have ht : E.crossingTurn (ι z) = ι (D.crossingTurn z) := by
          simp [ι, hturn, Equiv.permCongr_apply]
        rw [← ht]
        exact (sameCrossingComponent_crossingTurn_left E _ _).mpr (.refl _ _))
      (fun u ↦ by
        obtain ⟨z | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective u
        · rw [show ι (π (halfEdgeSuccEquiv n (.inl z))) = halfEdgeSuccEquiv n (.inl z) by
              simp [π, ι]]
        · rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with
            rfl | rfl | rfl | rfl <;>
            simp only [π, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
          · exact h0_h
          · exact (h02.trans (h23.trans h31)).symm.trans h0_h
          · exact h02.symm.trans h0_h
          · exact (h02.trans h23).symm.trans h0_h)
  rw [mixedCrossingCount_def, mixedCrossingCount_def, Fin.sum_univ_castSucc]
  have hlast : SameCrossingComponent E (E.crossing (Fin.last n) 0)
      (E.crossing (Fin.last n) 1) := by
    rw [hsame]
    have hc0 : π (E.crossing (Fin.last n) 0) = h := by
      simp [E, π, crossing_apply, reidemeisterOne_halfEdge]
    have hc1 : π (E.crossing (Fin.last n) 1) = h := by
      simp [E, π, crossing_apply, reidemeisterOne_halfEdge]
    rw [hc0, hc1]
  rw [ite_eq_right (not_not.mpr hlast), add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ite_one_zero_congr (not_congr ?_)
  have hc0 : π (E.crossing i.castSucc 0) = D.crossing i 0 := by
    simp [E, π, crossing_apply, reidemeisterOne_halfEdge]
  have hc1 : π (E.crossing i.castSucc 1) = D.crossing i 1 := by
    simp [E, π, crossing_apply, reidemeisterOne_halfEdge]
  rw [hsame, hc0, hc1]

@[simp] theorem mixedCrossingCount_adjoinKink {n : ℕ} (D : PDCode n) (b : Bool) :
    mixedCrossingCount (D.adjoinKink b) = mixedCrossingCount D := by
  set E := D.adjoinKink b
  let R : Fin (4 * n) ⊕ Fin 4 → Fin (4 * n) ⊕ Fin 4 → Prop
    | .inl x, .inl y => SameCrossingComponent D x y
    | .inr _, .inr _ => True
    | _, _ => False
  have hR : Equivalence R :=
    { refl := by
        rintro (x | s)
        · exact .refl _ _
        · trivial
      symm := by
        rintro (x | s) (y | t) h
        · exact h.symm
        · exact False.elim h
        · exact False.elim h
        · trivial
      trans := by
        rintro (x | s) (y | t) (z | u) h1 h2
        · exact h1.trans h2
        · exact False.elim h2
        · exact False.elim h1
        · exact False.elim h1
        · exact False.elim h1
        · exact False.elim h2
        · exact False.elim h2
        · trivial }
  have hturn : E.crossingTurn = (halfEdgeSuccEquiv n).permCongr
      (Perm.sumCongr D.crossingTurn oppositeCrossingSlot) :=
    crossingTurn_eq_permCongr_sumCongr (adjoinKink_halfEdge D b)
  have hproj : ∀ {x y : Fin (4 * (n + 1))},
      SameCrossingComponent E x y →
      R ((halfEdgeSuccEquiv n).symm x) ((halfEdgeSuccEquiv n).symm y) :=
    sameCrossingComponent_of_proj_rel R hR (halfEdgeSuccEquiv n).symm
      (fun u ↦ by
        obtain ⟨z | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective u
        · rw [show E.edgePair.val (halfEdgeSuccEquiv n (.inl z)) =
              halfEdgeSuccEquiv n (.inl (D.edgePair.val z)) from D.adjoinKink_edgePair_inl b z,
            Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact (sameCrossingComponent_edgePair_left D _ _).mpr (.refl _ _)
        · rw [show E.edgePair.val (halfEdgeSuccEquiv n (.inr s)) =
              halfEdgeSuccEquiv n (.inr (slotSmoothing true s)) from D.adjoinKink_edgePair_inr b s,
            Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          trivial)
      (fun u ↦ by
        obtain ⟨z | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective u
        · simp only [hturn, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
            Sum.map_inl, R]
          exact (sameCrossingComponent_crossingTurn_left D _ _).mpr (.refl _ _)
        · simp only [hturn, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
            Sum.map_inr, R])
  have hι : ∀ {x y : Fin (4 * n)}, SameCrossingComponent D x y →
      SameCrossingComponent E (halfEdgeSuccEquiv n (.inl x))
        (halfEdgeSuccEquiv n (.inl y)) :=
    sameCrossingComponent_of_proj (fun z ↦ halfEdgeSuccEquiv n (.inl z))
      (fun z ↦ by
        rw [← show E.edgePair.val (halfEdgeSuccEquiv n (.inl z)) =
            halfEdgeSuccEquiv n (.inl (D.edgePair.val z)) from D.adjoinKink_edgePair_inl b z]
        exact (sameCrossingComponent_edgePair_left E _ _).mpr (.refl _ _))
      (fun z ↦ by
        have ht : E.crossingTurn (halfEdgeSuccEquiv n (.inl z)) =
            halfEdgeSuccEquiv n (.inl (D.crossingTurn z)) := by
          simp [hturn, Equiv.permCongr_apply]
        rw [← ht]
        exact (sameCrossingComponent_crossingTurn_left E _ _).mpr (.refl _ _))
  have hlast : SameCrossingComponent E (E.crossing (Fin.last n) 0)
      (E.crossing (Fin.last n) 1) := by
    rw [adjoinKink_crossing_last, adjoinKink_crossing_last,
      ← show E.edgePair.val (halfEdgeSuccEquiv n (.inr 0)) = halfEdgeSuccEquiv n (.inr 1) by
        rw [D.adjoinKink_edgePair_inr b 0, slotSmoothing_true]; rfl]
    exact (sameCrossingComponent_edgePair_right E _ _).mpr (.refl _ _)
  rw [mixedCrossingCount_def, mixedCrossingCount_def, Fin.sum_univ_castSucc,
    ite_eq_right (not_not.mpr hlast), add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ite_one_zero_congr (not_congr ?_)
  rw [adjoinKink_crossing_castSucc, adjoinKink_crossing_castSucc]
  exact ⟨fun h ↦ by simpa [R] using hproj h, hι⟩

private def claspProj {n : ℕ} (p q : Fin (4 * n)) (u : Fin (4 * (n + 2))) : Fin (4 * n) :=
  match (halfEdgeSuccEquiv (n + 1)).symm u with
  | .inl y' => match (halfEdgeSuccEquiv n).symm y' with
    | .inl z => z
    | .inr s => if s = 0 ∨ s = 2 then p else q
  | .inr s => if s = 1 ∨ s = 3 then p else q

private theorem sameCrossingComponent_insertClasp_claspProj {n : ℕ} (D : PDCode n)
    (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p)
    (x y : Fin (4 * (n + 2))) :
    SameCrossingComponent (D.insertClasp p q b hqp hqe) x y ↔
      SameCrossingComponent D (claspProj p q x) (claspProj p q y) := by
  set E := D.insertClasp p q b hqp hqe
  let π := claspProj p q
  let ι : Fin (4 * n) → Fin (4 * (n + 2)) := fun z ↦
    halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl z)))
  let f1 : Fin 4 → Fin (4 * (n + 2)) := fun s ↦
    halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inr s)))
  let f2 : Fin 4 → Fin (4 * (n + 2)) := fun s ↦ halfEdgeSuccEquiv (n + 1) (.inr s)
  have hf1_turn (s : Fin 4) : E.crossingTurn (f1 s) = f1 (oppositeCrossingSlot s) := by
    have hc : f1 s = E.crossing (Fin.last n).castSucc s := by simp [E, f1, crossing_apply]
    have hc' : f1 (oppositeCrossingSlot s) =
        E.crossing (Fin.last n).castSucc (oppositeCrossingSlot s) := by
      simp [E, f1, crossing_apply]
    rw [hc, hc']
    exact crossingTurn_crossing_eq E (Fin.last n).castSucc s
  have hf2_turn (s : Fin 4) : E.crossingTurn (f2 s) = f2 (oppositeCrossingSlot s) := by
    have hc : f2 s = E.crossing (Fin.last (n + 1)) s := by simp [E, f2, crossing_apply]
    have hc' : f2 (oppositeCrossingSlot s) =
        E.crossing (Fin.last (n + 1)) (oppositeCrossingSlot s) := by
      simp [E, f2, crossing_apply]
    rw [hc, hc']
    exact crossingTurn_crossing_eq E (Fin.last (n + 1)) s
  have hp_f10 : SameCrossingComponent E (ι p) (f1 0) := by
    rw [← show E.edgePair.val (ι p) = f1 0 from
      D.insertClasp_edgePair_inl_inl_self p q b hqp hqe]
    exact (sameCrossingComponent_edgePair_right E _ _).mpr (.refl _ _)
  have hf10_2 : SameCrossingComponent E (f1 0) (f1 2) := by
    have ht : E.crossingTurn (f1 0) = f1 2 := by
      rw [hf1_turn]; simp [oppositeCrossingSlot_apply]
    rw [← ht]
    exact (sameCrossingComponent_crossingTurn_right E _ _).mpr (.refl _ _)
  have hf12_21 : SameCrossingComponent E (f1 2) (f2 1) := by
    rw [← show E.edgePair.val (f1 2) = f2 1 from
      D.insertClasp_edgePair_inl_inr_two p q b hqp hqe]
    exact (sameCrossingComponent_edgePair_right E _ _).mpr (.refl _ _)
  have hf21_3 : SameCrossingComponent E (f2 1) (f2 3) := by
    have ht : E.crossingTurn (f2 1) = f2 3 := by
      rw [hf2_turn]; simp [oppositeCrossingSlot_apply]
    rw [← ht]
    exact (sameCrossingComponent_crossingTurn_right E _ _).mpr (.refl _ _)
  have hf23_ep : SameCrossingComponent E (f2 3) (ι (D.edgePair.val p)) := by
    rw [← show E.edgePair.val (f2 3) = ι (D.edgePair.val p) from
      D.insertClasp_edgePair_inr_three p q b hqp hqe]
    exact (sameCrossingComponent_edgePair_right E _ _).mpr (.refl _ _)
  have hq_f11 : SameCrossingComponent E (ι q) (f1 1) := by
    rw [← show E.edgePair.val (ι q) = f1 1 from
      D.insertClasp_edgePair_inl_inl_right p q b hqp hqe]
    exact (sameCrossingComponent_edgePair_right E _ _).mpr (.refl _ _)
  have hf11_3 : SameCrossingComponent E (f1 1) (f1 3) := by
    have ht : E.crossingTurn (f1 1) = f1 3 := by
      rw [hf1_turn]; simp [oppositeCrossingSlot_apply]
    rw [← ht]
    exact (sameCrossingComponent_crossingTurn_right E _ _).mpr (.refl _ _)
  have hf13_20 : SameCrossingComponent E (f1 3) (f2 0) := by
    rw [← show E.edgePair.val (f1 3) = f2 0 from
      D.insertClasp_edgePair_inl_inr_three p q b hqp hqe]
    exact (sameCrossingComponent_edgePair_right E _ _).mpr (.refl _ _)
  have hf20_2 : SameCrossingComponent E (f2 0) (f2 2) := by
    have ht : E.crossingTurn (f2 0) = f2 2 := by
      rw [hf2_turn]; simp [oppositeCrossingSlot_apply]
    rw [← ht]
    exact (sameCrossingComponent_crossingTurn_right E _ _).mpr (.refl _ _)
  have hf22_eq : SameCrossingComponent E (f2 2) (ι (D.edgePair.val q)) := by
    rw [← show E.edgePair.val (f2 2) = ι (D.edgePair.val q) from
      D.insertClasp_edgePair_inr_two p q b hqp hqe]
    exact (sameCrossingComponent_edgePair_right E _ _).mpr (.refl _ _)
  have hp_chain : SameCrossingComponent E (ι p) (ι (D.edgePair.val p)) :=
    hp_f10.trans (hf10_2.trans (hf12_21.trans (hf21_3.trans hf23_ep)))
  have hq_chain : SameCrossingComponent E (ι q) (ι (D.edgePair.val q)) :=
    hq_f11.trans (hf11_3.trans (hf13_20.trans (hf20_2.trans hf22_eq)))
  refine sameCrossingComponent_iff_of_proj_sec π ι ?_ ?_ ?_ ?_ ?_ x y
  · intro u
    obtain ⟨y' | s, rfl⟩ := (halfEdgeSuccEquiv (n + 1)).surjective u
    · obtain ⟨z | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective y'
      · by_cases hzp : z = p
        · subst hzp
          rw [show π (E.edgePair.val (ι z)) = z by simp [E, π, ι, claspProj],
            show π (ι z) = z by simp [π, ι, claspProj]]
        by_cases hze : z = D.edgePair.val p
        · subst hze
          rw [show π (E.edgePair.val (ι (D.edgePair.val p))) = p by
              simp [E, π, ι, claspProj],
            show π (ι (D.edgePair.val p)) = D.edgePair.val p by simp [π, ι, claspProj]]
          exact (sameCrossingComponent_edgePair_right D _ _).mpr (.refl _ _)
        by_cases hzq : z = q
        · subst hzq
          rw [show π (E.edgePair.val (ι z)) = z by simp [E, π, ι, claspProj],
            show π (ι z) = z by simp [π, ι, claspProj]]
        by_cases hze' : z = D.edgePair.val q
        · subst hze'
          rw [show π (E.edgePair.val (ι (D.edgePair.val q))) = q by
              simp [E, π, ι, claspProj],
            show π (ι (D.edgePair.val q)) = D.edgePair.val q by simp [π, ι, claspProj]]
          exact (sameCrossingComponent_edgePair_right D _ _).mpr (.refl _ _)
        · rw [show π (E.edgePair.val (ι z)) = D.edgePair.val z by
              simp [E, π, ι, claspProj,
                D.insertClasp_edgePair_inl_inl_of_ne p q b hqp hqe hzp hze hzq hze'],
            show π (ι z) = z by simp [π, ι, claspProj]]
          exact (sameCrossingComponent_edgePair_left D _ _).mpr (.refl _ _)
      · rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with
          rfl | rfl | rfl | rfl
        · rw [show π (E.edgePair.val (f1 0)) = p by simp [E, π, f1, claspProj],
            show π (f1 0) = p by simp [π, f1, claspProj]]
        · rw [show π (E.edgePair.val (f1 1)) = q by simp [E, π, f1, claspProj],
            show π (f1 1) = q by simp [π, f1, claspProj]]
        · rw [show π (E.edgePair.val (f1 2)) = p by simp [E, π, f1, claspProj],
            show π (f1 2) = p by simp [π, f1, claspProj]]
        · rw [show π (E.edgePair.val (f1 3)) = q by simp [E, π, f1, claspProj],
            show π (f1 3) = q by simp [π, f1, claspProj]]
    · rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with
        rfl | rfl | rfl | rfl
      · rw [show π (E.edgePair.val (f2 0)) = q by simp [E, π, f2, claspProj],
          show π (f2 0) = q by simp [π, f2, claspProj]]
      · rw [show π (E.edgePair.val (f2 1)) = p by simp [E, π, f2, claspProj],
          show π (f2 1) = p by simp [π, f2, claspProj]]
      · rw [show π (E.edgePair.val (f2 2)) = D.edgePair.val q by simp [E, π, f2, claspProj],
          show π (f2 2) = q by simp [π, f2, claspProj]]
        exact (sameCrossingComponent_edgePair_left D _ _).mpr (.refl _ _)
      · rw [show π (E.edgePair.val (f2 3)) = D.edgePair.val p by simp [E, π, f2, claspProj],
          show π (f2 3) = p by simp [π, f2, claspProj]]
        exact (sameCrossingComponent_edgePair_left D _ _).mpr (.refl _ _)
  · intro u
    obtain ⟨⟨i, s⟩, rfl⟩ := ((crossingSlotEquiv (n + 2)).trans E.halfEdge).surjective u
    simp only [Equiv.trans_apply, crossingTurn_crossing]
    rw [← crossing_apply]
    induction i using Fin.lastCases with
    | last =>
      have hc : E.crossing (Fin.last (n + 1)) s = f2 s := by simp [E, f2, crossing_apply]
      have hc' : E.crossing (Fin.last (n + 1)) (oppositeCrossingSlot s) =
          f2 (oppositeCrossingSlot s) := by simp [E, f2, crossing_apply]
      rw [hc', hc,
        show π (f2 (oppositeCrossingSlot s)) = π (f2 s) by
          rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with
            rfl | rfl | rfl | rfl <;>
            simp [π, claspProj, f2, oppositeCrossingSlot_apply]]
    | cast i =>
      induction i using Fin.lastCases with
      | last =>
        have hc : E.crossing (Fin.last n).castSucc s = f1 s := by simp [E, f1, crossing_apply]
        have hc' : E.crossing (Fin.last n).castSucc (oppositeCrossingSlot s) =
            f1 (oppositeCrossingSlot s) := by simp [E, f1, crossing_apply]
        rw [hc', hc,
          show π (f1 (oppositeCrossingSlot s)) = π (f1 s) by
            rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with
              rfl | rfl | rfl | rfl <;>
              simp [π, claspProj, f1, oppositeCrossingSlot_apply]]
      | cast i =>
        have hc : E.crossing i.castSucc.castSucc s = ι (D.crossing i s) := by
          simp [E, ι, crossing_apply]
        have hc' : E.crossing i.castSucc.castSucc (oppositeCrossingSlot s) =
            ι (D.crossing i (oppositeCrossingSlot s)) := by simp [E, ι, crossing_apply]
        rw [hc', hc,
          show π (ι (D.crossing i (oppositeCrossingSlot s))) =
              D.crossingTurn (D.crossing i s) by
            simp only [π, claspProj, ι, Equiv.symm_apply_apply]
            exact (crossingTurn_crossing_eq D i s).symm,
          show π (ι (D.crossing i s)) = D.crossing i s by simp [π, claspProj, ι]]
        exact (sameCrossingComponent_crossingTurn_left D _ _).mpr (.refl _ _)
  · intro z
    by_cases hzp : z = p
    · subst hzp; exact hp_chain.symm
    by_cases hze : z = D.edgePair.val p
    · subst hze; rw [D.edgePair.apply_apply]; exact hp_chain
    by_cases hzq : z = q
    · subst hzq; exact hq_chain.symm
    by_cases hze' : z = D.edgePair.val q
    · subst hze'; rw [D.edgePair.apply_apply]; exact hq_chain
    · dsimp only [ι]
      rw [← show E.edgePair.val
            (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl z)))) =
          halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl (D.edgePair.val z)))) from
        D.insertClasp_edgePair_inl_inl_of_ne p q b hqp hqe hzp hze hzq hze']
      exact (sameCrossingComponent_edgePair_left E _ _).mpr (.refl _ _)
  · intro z
    obtain ⟨⟨i, s⟩, rfl⟩ := ((crossingSlotEquiv n).trans D.halfEdge).surjective z
    simp only [Equiv.trans_apply, crossingTurn_crossing]
    rw [← crossing_apply]
    have hc : ι (D.crossing i s) = E.crossing i.castSucc.castSucc s := by
      simp [E, ι, crossing_apply]
    have hc' : ι (D.crossing i (oppositeCrossingSlot s)) =
        E.crossing i.castSucc.castSucc (oppositeCrossingSlot s) := by
      simp [E, ι, crossing_apply]
    rw [hc, hc', ← crossingTurn_crossing_eq E i.castSucc.castSucc s]
    exact (sameCrossingComponent_crossingTurn_left E _ _).mpr (.refl _ _)
  · intro u
    obtain ⟨y' | s, rfl⟩ := (halfEdgeSuccEquiv (n + 1)).surjective u
    · obtain ⟨z | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective y'
      · rw [show ι (π (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl z))))) =
            halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl z))) by
          simp [π, claspProj, ι]]
      · rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with
          rfl | rfl | rfl | rfl
        · rw [show π (f1 0) = p by simp [π, claspProj, f1]]
          exact hp_f10.symm
        · rw [show π (f1 1) = q by simp [π, claspProj, f1]]
          exact hq_f11.symm
        · rw [show π (f1 2) = p by simp [π, claspProj, f1]]
          exact (hp_f10.trans hf10_2).symm
        · rw [show π (f1 3) = q by simp [π, claspProj, f1]]
          exact (hq_f11.trans hf11_3).symm
    · rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with
        rfl | rfl | rfl | rfl
      · rw [show π (f2 0) = q by simp [π, claspProj, f2]]
        exact (hq_f11.trans (hf11_3.trans hf13_20)).symm
      · rw [show π (f2 1) = p by simp [π, claspProj, f2]]
        exact (hp_f10.trans (hf10_2.trans hf12_21)).symm
      · rw [show π (f2 2) = q by simp [π, claspProj, f2]]
        exact (hq_f11.trans (hf11_3.trans (hf13_20.trans hf20_2))).symm
      · rw [show π (f2 3) = p by simp [π, claspProj, f2]]
        exact (hp_f10.trans (hf10_2.trans (hf12_21.trans hf21_3))).symm

theorem sameCrossingComponent_insertClasp_castSucc_castSucc {n : ℕ} (D : PDCode n)
    (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) (i : Fin n) :
    SameCrossingComponent (D.insertClasp p q b hqp hqe)
        ((D.insertClasp p q b hqp hqe).crossing i.castSucc.castSucc 0)
        ((D.insertClasp p q b hqp hqe).crossing i.castSucc.castSucc 1) ↔
      SameCrossingComponent D (D.crossing i 0) (D.crossing i 1) := by
  rw [sameCrossingComponent_insertClasp_claspProj,
    show claspProj p q ((D.insertClasp p q b hqp hqe).crossing i.castSucc.castSucc 0) =
      D.crossing i 0 by simp [claspProj, crossing_apply],
    show claspProj p q ((D.insertClasp p q b hqp hqe).crossing i.castSucc.castSucc 1) =
      D.crossing i 1 by simp [claspProj, crossing_apply]]

theorem sameCrossingComponent_insertClasp_castSucc_last {n : ℕ} (D : PDCode n)
    (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) :
    SameCrossingComponent (D.insertClasp p q b hqp hqe)
        ((D.insertClasp p q b hqp hqe).crossing (Fin.last n).castSucc 0)
        ((D.insertClasp p q b hqp hqe).crossing (Fin.last n).castSucc 1) ↔
      SameCrossingComponent D p q := by
  rw [sameCrossingComponent_insertClasp_claspProj,
    show claspProj p q ((D.insertClasp p q b hqp hqe).crossing (Fin.last n).castSucc 0) = p by
      simp [claspProj, crossing_apply],
    show claspProj p q ((D.insertClasp p q b hqp hqe).crossing (Fin.last n).castSucc 1) = q by
      simp [claspProj, crossing_apply]]

theorem sameCrossingComponent_insertClasp_last {n : ℕ} (D : PDCode n)
    (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) :
    SameCrossingComponent (D.insertClasp p q b hqp hqe)
        ((D.insertClasp p q b hqp hqe).crossing (Fin.last (n + 1)) 0)
        ((D.insertClasp p q b hqp hqe).crossing (Fin.last (n + 1)) 1) ↔
      SameCrossingComponent D p q := by
  rw [sameCrossingComponent_insertClasp_claspProj,
    show claspProj p q ((D.insertClasp p q b hqp hqe).crossing (Fin.last (n + 1)) 0) = q by
      simp [claspProj, crossing_apply],
    show claspProj p q ((D.insertClasp p q b hqp hqe).crossing (Fin.last (n + 1)) 1) = p by
      simp [claspProj, crossing_apply]]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

theorem mixedCrossingCount_insertClasp {n : ℕ} (D : PDCode n)
    (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) :
    mixedCrossingCount (D.insertClasp p q b hqp hqe) =
      mixedCrossingCount D + if ¬ SameCrossingComponent D p q then 2 else 0 := by
  set E := D.insertClasp p q b hqp hqe
  rw [mixedCrossingCount_def, mixedCrossingCount_def, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc]
  have hold : ∑ i : Fin n,
      (if ¬ SameCrossingComponent E (E.crossing i.castSucc.castSucc 0)
          (E.crossing i.castSucc.castSucc 1) then 1 else 0) =
      ∑ i : Fin n,
        if ¬ SameCrossingComponent D (D.crossing i 0) (D.crossing i 1) then 1 else 0 :=
    Finset.sum_congr rfl fun i _ ↦ ite_one_zero_congr
      (not_congr (sameCrossingComponent_insertClasp_castSucc_castSucc D p q b hqp hqe i))
  have h1 : (if ¬ SameCrossingComponent E (E.crossing (Fin.last n).castSucc 0)
        (E.crossing (Fin.last n).castSucc 1) then 1 else 0) =
      if ¬ SameCrossingComponent D p q then 1 else 0 :=
    ite_one_zero_congr (not_congr (sameCrossingComponent_insertClasp_castSucc_last D p q b hqp hqe))
  have h2 : (if ¬ SameCrossingComponent E (E.crossing (Fin.last (n + 1)) 0)
        (E.crossing (Fin.last (n + 1)) 1) then 1 else 0) =
      if ¬ SameCrossingComponent D p q then 1 else 0 :=
    ite_one_zero_congr (not_congr (sameCrossingComponent_insertClasp_last D p q b hqp hqe))
  rw [hold, h1, h2]
  by_cases hpq : SameCrossingComponent D p q
  · simp only [ite_eq_right (not_not.mpr hpq), add_zero]
  · simp only [ite_eq_left hpq]

@[simp] theorem mixedCrossingCount_insertCircleClasp {n : ℕ} (D : PDCode n)
    (p : Fin (4 * n)) (b : Bool) :
    mixedCrossingCount (D.insertCircleClasp p b) = mixedCrossingCount D + 2 := by
  set E := D.insertCircleClasp p b
  let f : Fin (4 * (n + 2)) → Option (Fin (4 * n)) := fun u ↦
    match (halfEdgeSuccEquiv (n + 1)).symm u with
    | .inl y' => match (halfEdgeSuccEquiv n).symm y' with
      | .inl z => some z
      | .inr s => if s = 0 ∨ s = 2 then some p else none
    | .inr s => if s = 1 ∨ s = 3 then some p else none
  let R : Option (Fin (4 * n)) → Option (Fin (4 * n)) → Prop
    | some x, some y => SameCrossingComponent D x y
    | none, none => True
    | _, _ => False
  have hR : Equivalence R :=
    { refl := by
        rintro (_ | x)
        · trivial
        · exact .refl _ _
      symm := by
        rintro (x | _) (y | _) h
        · trivial
        · exact False.elim h
        · exact False.elim h
        · exact h.symm
      trans := by
        rintro (x | _) (y | _) (z | _) h1 h2
        · trivial
        · exact False.elim h2
        · exact False.elim h1
        · exact False.elim h1
        · exact False.elim h1
        · exact False.elim h2
        · exact False.elim h2
        · exact h1.trans h2 }
  let ι : Fin (4 * n) → Fin (4 * (n + 2)) := fun z ↦
    halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl z)))
  let f1 : Fin 4 → Fin (4 * (n + 2)) := fun s ↦
    halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inr s)))
  let f2 : Fin 4 → Fin (4 * (n + 2)) := fun s ↦ halfEdgeSuccEquiv (n + 1) (.inr s)
  have hf1_turn (s : Fin 4) : E.crossingTurn (f1 s) = f1 (oppositeCrossingSlot s) := by
    have hc : f1 s = E.crossing (Fin.last n).castSucc s := by simp [E, f1, crossing_apply]
    have hc' : f1 (oppositeCrossingSlot s) =
        E.crossing (Fin.last n).castSucc (oppositeCrossingSlot s) := by
      simp [E, f1, crossing_apply]
    rw [hc, hc']
    exact crossingTurn_crossing_eq E (Fin.last n).castSucc s
  have hf2_turn (s : Fin 4) : E.crossingTurn (f2 s) = f2 (oppositeCrossingSlot s) := by
    have hc : f2 s = E.crossing (Fin.last (n + 1)) s := by simp [E, f2, crossing_apply]
    have hc' : f2 (oppositeCrossingSlot s) =
        E.crossing (Fin.last (n + 1)) (oppositeCrossingSlot s) := by
      simp [E, f2, crossing_apply]
    rw [hc, hc']
    exact crossingTurn_crossing_eq E (Fin.last (n + 1)) s
  have hproj : ∀ {x y : Fin (4 * (n + 2))}, SameCrossingComponent E x y → R (f x) (f y) :=
    sameCrossingComponent_of_proj_rel R hR f
      (fun u ↦ by
        obtain ⟨y' | s, rfl⟩ := (halfEdgeSuccEquiv (n + 1)).surjective u
        · obtain ⟨z | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective y'
          · by_cases hzp : z = p
            · subst hzp
              rw [show f (E.edgePair.val (ι z)) = some z by simp [E, f, ι],
                show f (ι z) = some z by simp [f, ι]]
            by_cases hze : z = D.edgePair.val p
            · subst hze
              rw [show f (E.edgePair.val (ι (D.edgePair.val p))) = some p by simp [E, f, ι],
                show f (ι (D.edgePair.val p)) = some (D.edgePair.val p) by simp [f, ι]]
              exact (sameCrossingComponent_edgePair_right D _ _).mpr (.refl _ _)
            · rw [show f (E.edgePair.val (ι z)) = some (D.edgePair.val z) by
                  simp [E, f, ι, D.insertCircleClasp_edgePair_old p b hzp hze],
                show f (ι z) = some z by simp [f, ι]]
              exact (sameCrossingComponent_edgePair_left D _ _).mpr (.refl _ _)
          · rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with
              rfl | rfl | rfl | rfl
            · rw [show f (E.edgePair.val (f1 0)) = some p by simp [E, f, f1],
                show f (f1 0) = some p by simp [f, f1]]
            · rw [show f (E.edgePair.val (f1 1)) = none by simp [E, f, f1],
                show f (f1 1) = none by simp [f, f1]]
              trivial
            · rw [show f (E.edgePair.val (f1 2)) = some p by simp [E, f, f1],
                show f (f1 2) = some p by simp [f, f1]]
            · rw [show f (E.edgePair.val (f1 3)) = none by simp [E, f, f1],
                show f (f1 3) = none by simp [f, f1]]
              trivial
        · rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with
            rfl | rfl | rfl | rfl
          · rw [show f (E.edgePair.val (f2 0)) = none by simp [E, f, f2],
              show f (f2 0) = none by simp [f, f2]]
            trivial
          · rw [show f (E.edgePair.val (f2 1)) = some p by simp [E, f, f2],
              show f (f2 1) = some p by simp [f, f2]]
          · rw [show f (E.edgePair.val (f2 2)) = none by simp [E, f, f2],
              show f (f2 2) = none by simp [f, f2]]
            trivial
          · rw [show f (E.edgePair.val (f2 3)) = some (D.edgePair.val p) by simp [E, f, f2],
              show f (f2 3) = some p by simp [f, f2]]
            exact (sameCrossingComponent_edgePair_left D _ _).mpr (.refl _ _))
      (fun u ↦ by
        obtain ⟨⟨i, s⟩, rfl⟩ := ((crossingSlotEquiv (n + 2)).trans E.halfEdge).surjective u
        simp only [Equiv.trans_apply, crossingTurn_crossing]
        rw [← crossing_apply]
        induction i using Fin.lastCases with
        | last =>
          have hc : E.crossing (Fin.last (n + 1)) s = f2 s := by simp [E, f2, crossing_apply]
          have hc' : E.crossing (Fin.last (n + 1)) (oppositeCrossingSlot s) =
              f2 (oppositeCrossingSlot s) := by simp [E, f2, crossing_apply]
          have hfeq : f (f2 (oppositeCrossingSlot s)) = f (f2 s) := by
            rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with
              rfl | rfl | rfl | rfl <;>
              simp [f, f2, oppositeCrossingSlot_apply]
          rw [hc', hc, hfeq]
          exact hR.refl _
        | cast i =>
          induction i using Fin.lastCases with
          | last =>
            have hc : E.crossing (Fin.last n).castSucc s = f1 s := by
              simp [E, f1, crossing_apply]
            have hc' : E.crossing (Fin.last n).castSucc (oppositeCrossingSlot s) =
                f1 (oppositeCrossingSlot s) := by simp [E, f1, crossing_apply]
            have hfeq : f (f1 (oppositeCrossingSlot s)) = f (f1 s) := by
              rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with
                rfl | rfl | rfl | rfl <;>
                simp [f, f1, oppositeCrossingSlot_apply]
            rw [hc', hc, hfeq]
            exact hR.refl _
          | cast i =>
            have hc : E.crossing i.castSucc.castSucc s = ι (D.crossing i s) := by
              simp [E, ι, crossing_apply]
            have hc' : E.crossing i.castSucc.castSucc (oppositeCrossingSlot s) =
                ι (D.crossing i (oppositeCrossingSlot s)) := by simp [E, ι, crossing_apply]
            rw [hc', hc,
              show f (ι (D.crossing i (oppositeCrossingSlot s))) =
                  some (D.crossingTurn (D.crossing i s)) by
                simp only [f, ι, Equiv.symm_apply_apply]
                exact congrArg some (crossingTurn_crossing_eq D i s).symm,
              show f (ι (D.crossing i s)) = some (D.crossing i s) by simp [f, ι]]
            exact (sameCrossingComponent_crossingTurn_left D _ _).mpr (.refl _ _))
  have hp_chain : SameCrossingComponent E (ι p) (ι (D.edgePair.val p)) := by
    have s1 : SameCrossingComponent E (ι p) (f1 0) := by
      rw [← show E.edgePair.val (ι p) = f1 0 from D.insertCircleClasp_edgePair_old_self p b]
      exact (sameCrossingComponent_edgePair_right E _ _).mpr (.refl _ _)
    have s2 : SameCrossingComponent E (f1 0) (f1 2) := by
      have ht : E.crossingTurn (f1 0) = f1 2 := by
        rw [hf1_turn]; simp [oppositeCrossingSlot_apply]
      rw [← ht]
      exact (sameCrossingComponent_crossingTurn_right E _ _).mpr (.refl _ _)
    have s3 : SameCrossingComponent E (f1 2) (f2 1) := by
      rw [← show E.edgePair.val (f1 2) = f2 1 by
        simp [E, f1, f2, insertCircleClasp_edgePair_first]]
      exact (sameCrossingComponent_edgePair_right E _ _).mpr (.refl _ _)
    have s4 : SameCrossingComponent E (f2 1) (f2 3) := by
      have ht : E.crossingTurn (f2 1) = f2 3 := by
        rw [hf2_turn]; simp [oppositeCrossingSlot_apply]
      rw [← ht]
      exact (sameCrossingComponent_crossingTurn_right E _ _).mpr (.refl _ _)
    have s5 : SameCrossingComponent E (f2 3) (ι (D.edgePair.val p)) := by
      rw [← show E.edgePair.val (ι (D.edgePair.val p)) = f2 3 by
        simp [E, ι, f2, insertCircleClasp_edgePair_old_partner]]
      exact (sameCrossingComponent_edgePair_left E _ _).mpr (.refl _ _)
    exact s1.trans (s2.trans (s3.trans (s4.trans s5)))
  have hι : ∀ {x y : Fin (4 * n)}, SameCrossingComponent D x y →
      SameCrossingComponent E (ι x) (ι y) :=
    sameCrossingComponent_of_proj ι
      (fun z ↦ by
        by_cases hzp : z = p
        · subst hzp; exact hp_chain.symm
        by_cases hze : z = D.edgePair.val p
        · subst hze; rw [D.edgePair.apply_apply]; exact hp_chain
        · dsimp only [ι]
          rw [← show E.edgePair.val
                (halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl z)))) =
              halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl (D.edgePair.val z)))) from
            D.insertCircleClasp_edgePair_old p b hzp hze]
          exact (sameCrossingComponent_edgePair_left E _ _).mpr (.refl _ _))
      (fun z ↦ by
        obtain ⟨⟨i, s⟩, rfl⟩ := ((crossingSlotEquiv n).trans D.halfEdge).surjective z
        simp only [Equiv.trans_apply, crossingTurn_crossing]
        rw [← crossing_apply]
        have hc : ι (D.crossing i s) = E.crossing i.castSucc.castSucc s := by
          simp [E, ι, crossing_apply]
        have hc' : ι (D.crossing i (oppositeCrossingSlot s)) =
            E.crossing i.castSucc.castSucc (oppositeCrossingSlot s) := by
          simp [E, ι, crossing_apply]
        rw [hc, hc', ← crossingTurn_crossing_eq E i.castSucc.castSucc s]
        exact (sameCrossingComponent_crossingTurn_left E _ _).mpr (.refl _ _))
  have hmix1 : ¬ SameCrossingComponent E (E.crossing (Fin.last n).castSucc 0)
      (E.crossing (Fin.last n).castSucc 1) := by
    intro h
    have hr := hproj h
    have hc0 : E.crossing (Fin.last n).castSucc 0 = f1 0 := by simp [E, f1, crossing_apply]
    have hc1 : E.crossing (Fin.last n).castSucc 1 = f1 1 := by simp [E, f1, crossing_apply]
    rw [hc0, hc1] at hr
    simp [f, f1, R] at hr
  have hmix2 : ¬ SameCrossingComponent E (E.crossing (Fin.last (n + 1)) 0)
      (E.crossing (Fin.last (n + 1)) 1) := by
    intro h
    have hr := hproj h
    have hc0 : E.crossing (Fin.last (n + 1)) 0 = f2 0 := by simp [E, f2, crossing_apply]
    have hc1 : E.crossing (Fin.last (n + 1)) 1 = f2 1 := by simp [E, f2, crossing_apply]
    rw [hc0, hc1] at hr
    simp [f, f2, R] at hr
  rw [mixedCrossingCount_def, mixedCrossingCount_def, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc, ite_eq_left hmix1, ite_eq_left hmix2]
  have hold : ∑ i : Fin n,
      (if ¬ SameCrossingComponent E (E.crossing i.castSucc.castSucc 0)
          (E.crossing i.castSucc.castSucc 1) then 1 else 0) =
      ∑ i : Fin n,
        if ¬ SameCrossingComponent D (D.crossing i 0) (D.crossing i 1) then 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ite_one_zero_congr (not_congr ?_)
    have hc0 : E.crossing i.castSucc.castSucc 0 = ι (D.crossing i 0) := by
      simp [E, ι, crossing_apply]
    have hc1 : E.crossing i.castSucc.castSucc 1 = ι (D.crossing i 1) := by
      simp [E, ι, crossing_apply]
    rw [hc0, hc1]
    exact ⟨fun h ↦ by simpa [f, ι, R] using hproj h, hι⟩
  rw [hold]

@[simp] theorem mixedCrossingCount_disjointUnion {n m : ℕ} (D : PDCode n) (E : PDCode m) :
    mixedCrossingCount (D.disjointUnion E) = mixedCrossingCount D + mixedCrossingCount E := by
  let R : Fin (4 * n) ⊕ Fin (4 * m) → Fin (4 * n) ⊕ Fin (4 * m) → Prop
    | .inl x, .inl y => SameCrossingComponent D x y
    | .inr u, .inr v => SameCrossingComponent E u v
    | _, _ => False
  have hR : Equivalence R :=
    { refl := by rintro (x | u) <;> exact .refl _ _
      symm := by
        rintro (x | u) (y | v) h
        · exact h.symm
        · exact False.elim h
        · exact False.elim h
        · exact h.symm
      trans := by
        rintro (x | u) (y | v) (z | w) h1 h2
        · exact h1.trans h2
        · exact False.elim h2
        · exact False.elim h1
        · exact False.elim h1
        · exact False.elim h1
        · exact False.elim h2
        · exact False.elim h2
        · exact h1.trans h2 }
  have hproj : ∀ {x y : Fin (4 * (n + m))},
      SameCrossingComponent (D.disjointUnion E) x y →
      R ((disjointUnionHalfEdgeEquiv n m).symm x) ((disjointUnionHalfEdgeEquiv n m).symm y) :=
    sameCrossingComponent_of_proj_rel R hR (disjointUnionHalfEdgeEquiv n m).symm
      (fun u ↦ by
        obtain ⟨z | w, rfl⟩ := (disjointUnionHalfEdgeEquiv n m).surjective u
        · rw [show (disjointUnionHalfEdgeEquiv n m).symm ((D.disjointUnion E).edgePair.val
              (disjointUnionHalfEdgeEquiv n m (.inl z))) = .inl (D.edgePair.val z) by
              simp [disjointUnion_edgePair_val, Equiv.permCongr_apply],
            Equiv.symm_apply_apply]
          exact (sameCrossingComponent_edgePair_left D _ _).mpr (.refl _ _)
        · rw [show (disjointUnionHalfEdgeEquiv n m).symm ((D.disjointUnion E).edgePair.val
              (disjointUnionHalfEdgeEquiv n m (.inr w))) = .inr (E.edgePair.val w) by
              simp [disjointUnion_edgePair_val, Equiv.permCongr_apply],
            Equiv.symm_apply_apply]
          exact (sameCrossingComponent_edgePair_left E _ _).mpr (.refl _ _))
      (fun u ↦ by
        obtain ⟨z | w, rfl⟩ := (disjointUnionHalfEdgeEquiv n m).surjective u
        · rw [show (disjointUnionHalfEdgeEquiv n m).symm ((D.disjointUnion E).crossingTurn
              (disjointUnionHalfEdgeEquiv n m (.inl z))) = .inl (D.crossingTurn z) by
              simp [crossingTurn_disjointUnion, Equiv.permCongr_apply],
            Equiv.symm_apply_apply]
          exact (sameCrossingComponent_crossingTurn_left D _ _).mpr (.refl _ _)
        · rw [show (disjointUnionHalfEdgeEquiv n m).symm ((D.disjointUnion E).crossingTurn
              (disjointUnionHalfEdgeEquiv n m (.inr w))) = .inr (E.crossingTurn w) by
              simp [crossingTurn_disjointUnion, Equiv.permCongr_apply],
            Equiv.symm_apply_apply]
          exact (sameCrossingComponent_crossingTurn_left E _ _).mpr (.refl _ _))
  have hιD : ∀ {x y : Fin (4 * n)}, SameCrossingComponent D x y →
      SameCrossingComponent (D.disjointUnion E) (disjointUnionHalfEdgeEquiv n m (.inl x))
        (disjointUnionHalfEdgeEquiv n m (.inl y)) :=
    sameCrossingComponent_of_proj (fun z ↦ disjointUnionHalfEdgeEquiv n m (.inl z))
      (fun z ↦ by
        have he : (D.disjointUnion E).edgePair.val (disjointUnionHalfEdgeEquiv n m (.inl z)) =
            disjointUnionHalfEdgeEquiv n m (.inl (D.edgePair.val z)) := by
          simp [disjointUnion_edgePair_val, Equiv.permCongr_apply]
        rw [← he]
        exact (sameCrossingComponent_edgePair_left _ _ _).mpr (.refl _ _))
      (fun z ↦ by
        have ht : (D.disjointUnion E).crossingTurn (disjointUnionHalfEdgeEquiv n m (.inl z)) =
            disjointUnionHalfEdgeEquiv n m (.inl (D.crossingTurn z)) := by
          simp [crossingTurn_disjointUnion, Equiv.permCongr_apply]
        rw [← ht]
        exact (sameCrossingComponent_crossingTurn_left _ _ _).mpr (.refl _ _))
  have hιE : ∀ {x y : Fin (4 * m)}, SameCrossingComponent E x y →
      SameCrossingComponent (D.disjointUnion E) (disjointUnionHalfEdgeEquiv n m (.inr x))
        (disjointUnionHalfEdgeEquiv n m (.inr y)) :=
    sameCrossingComponent_of_proj (fun w ↦ disjointUnionHalfEdgeEquiv n m (.inr w))
      (fun w ↦ by
        have he : (D.disjointUnion E).edgePair.val (disjointUnionHalfEdgeEquiv n m (.inr w)) =
            disjointUnionHalfEdgeEquiv n m (.inr (E.edgePair.val w)) := by
          simp [disjointUnion_edgePair_val, Equiv.permCongr_apply]
        rw [← he]
        exact (sameCrossingComponent_edgePair_left _ _ _).mpr (.refl _ _))
      (fun w ↦ by
        have ht : (D.disjointUnion E).crossingTurn (disjointUnionHalfEdgeEquiv n m (.inr w)) =
            disjointUnionHalfEdgeEquiv n m (.inr (E.crossingTurn w)) := by
          simp [crossingTurn_disjointUnion, Equiv.permCongr_apply]
        rw [← ht]
        exact (sameCrossingComponent_crossingTurn_left _ _ _).mpr (.refl _ _))
  rw [mixedCrossingCount_def, mixedCrossingCount_def, mixedCrossingCount_def, Fin.sum_univ_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ ↦ ite_one_zero_congr (not_congr ?_)
    rw [crossing_disjointUnion_castAdd, crossing_disjointUnion_castAdd]
    exact ⟨fun h ↦ by simpa [R] using hproj h, hιD⟩
  · refine Finset.sum_congr rfl fun i _ ↦ ite_one_zero_congr (not_congr ?_)
    rw [crossing_disjointUnion_natAdd, crossing_disjointUnion_natAdd]
    exact ⟨fun h ↦ by simpa [R] using hproj h, hιE⟩

@[simp] theorem mixedCrossingCount_twoCircleClasp (b : Bool) :
    mixedCrossingCount (twoCircleClasp b) = 2 := by
  let f : Fin (4 * 2) → Bool := fun u ↦
    let p := (crossingSlotEquiv 2).symm u
    decide ((p.1 = 0 ∧ (p.2 = 1 ∨ p.2 = 3)) ∨ (p.1 = 1 ∧ (p.2 = 0 ∨ p.2 = 2)))
  have hproj : ∀ {x y : Fin (4 * 2)},
      SameCrossingComponent (twoCircleClasp b) x y → f x = f y :=
    sameCrossingComponent_of_proj_rel (fun a b : Bool ↦ a = b)
      ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ f
      (fun u ↦ by
        obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv 2).surjective u
        simp only [twoCircleClasp_edgePair_val, Equiv.permCongr_apply, Equiv.symm_apply_apply,
          Equiv.prodCongr_apply, Prod.map_apply, Fin.revPerm_apply, f]
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
          rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with
            rfl | rfl | rfl | rfl <;> decide)
      (fun u ↦ by
        obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv 2).surjective u
        have ht : (twoCircleClasp b).crossingTurn (crossingSlotEquiv 2 (i, s)) =
            crossingSlotEquiv 2 (i, oppositeCrossingSlot s) := by
          have hc := (twoCircleClasp b).crossingTurn_crossing i s
          simpa [crossing_apply] using hc
        rw [ht]
        simp only [oppositeCrossingSlot_apply, f, Equiv.symm_apply_apply]
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
          rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with
            rfl | rfl | rfl | rfl <;> decide)
  have h0 : ¬ SameCrossingComponent (twoCircleClasp b)
      ((twoCircleClasp b).crossing 0 0) ((twoCircleClasp b).crossing 0 1) := fun h ↦ by
    have hf := hproj h
    simp only [crossing_apply, twoCircleClasp_halfEdge, Perm.one_apply, f,
      Equiv.symm_apply_apply] at hf
    revert hf; decide
  have h1 : ¬ SameCrossingComponent (twoCircleClasp b)
      ((twoCircleClasp b).crossing 1 0) ((twoCircleClasp b).crossing 1 1) := fun h ↦ by
    have hf := hproj h
    simp only [crossing_apply, twoCircleClasp_halfEdge, Perm.one_apply, f,
      Equiv.symm_apply_apply] at hf
    revert hf; decide
  rw [mixedCrossingCount_def, Fin.sum_univ_two, ite_eq_left h0, ite_eq_left h1]

@[simp] theorem mixedCrossingCount_adjoinTwoCircleClasp {n : ℕ} (D : PDCode n) (b : Bool) :
    mixedCrossingCount (D.adjoinTwoCircleClasp b) = mixedCrossingCount D + 2 := by
  rw [adjoinTwoCircleClasp_def, mixedCrossingCount_disjointUnion, mixedCrossingCount_twoCircleClasp]

@[simp] theorem mixedCrossingCount_reidemeisterThree {n : ℕ} (D : PDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangle c) :
    mixedCrossingCount (D.reidemeisterThree c) = mixedCrossingCount D := by
  set E := D.reidemeisterThree c
  set π := D.reidemeisterThreePerm c
  have hturnE (z : Fin (4 * n)) : E.crossingTurn (π z) = π (D.crossingTurn z) := by
    have h1 : E.crossingTurn = D.crossingTurn := by
      rw [crossingTurn_def, crossingTurn_def, reidemeisterThree_halfEdge]
    have h2 : π.permCongr D.crossingTurn = D.crossingTurn :=
      D.reidemeisterThreePerm_crossingTurn c
    rw [h1]
    calc D.crossingTurn (π z) = (π.permCongr D.crossingTurn) (π z) := by rw [h2]
      _ = π (D.crossingTurn z) := by rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have hsame (x y : Fin (4 * n)) :
      SameCrossingComponent E (π x) (π y) ↔ SameCrossingComponent D x y :=
    sameCrossingComponent_iff_of_proj_sec π.symm π
      (fun u ↦ by
        obtain ⟨z, rfl⟩ := π.surjective u
        rw [reidemeisterThree_edgePair_transport, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact (sameCrossingComponent_edgePair_left D _ _).mpr (.refl _ _))
      (fun u ↦ by
        obtain ⟨z, rfl⟩ := π.surjective u
        rw [hturnE, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact (sameCrossingComponent_crossingTurn_left D _ _).mpr (.refl _ _))
      (fun z ↦ by
        rw [← D.reidemeisterThree_edgePair_transport c z]
        exact (sameCrossingComponent_edgePair_left E _ _).mpr (.refl _ _))
      (fun z ↦ by
        rw [← hturnE z]
        exact (sameCrossingComponent_crossingTurn_left E _ _).mpr (.refl _ _))
      (fun u ↦ by rw [Equiv.apply_symm_apply])
      (π x) (π y) |>.trans (by simp only [Equiv.symm_apply_apply])
  obtain ⟨ha, hb, hc⟩ := (hasReidemeisterThreeTriangleArcs_iff D c).mp h.arcs
  have hturn (j : Fin 3) (s : Fin 4) :
      D.crossingTurn (D.crossing (c j) s) = D.crossing (c j) (oppositeCrossingSlot s) := by
    rw [crossing_apply, crossingTurn_crossing, crossing_apply]
  have hturn_same (j : Fin 3) (s : Fin 4) :
      SameCrossingComponent D (D.crossing (c j) s)
        (D.crossing (c j) (oppositeCrossingSlot s)) := by
    rw [← hturn j s]
    exact (sameCrossingComponent_crossingTurn_right D _ _).mpr (.refl _ _)
  have ha' : SameCrossingComponent D (D.crossing (c 0) 0) (D.crossing (c 1) 0) := by
    have h02 : SameCrossingComponent D (D.crossing (c 0) 0) (D.crossing (c 0) 2) := by
      simpa [oppositeCrossingSlot_apply] using hturn_same 0 0
    exact h02.trans (ha ▸ (sameCrossingComponent_edgePair_right D _ _).mpr (.refl _ _))
  have hb' : SameCrossingComponent D (D.crossing (c 1) 1) (D.crossing (c 2) 1) := by
    have h31 : SameCrossingComponent D (D.crossing (c 2) 3) (D.crossing (c 2) 1) := by
      simpa [oppositeCrossingSlot_apply] using hturn_same 2 3
    exact (hb ▸ (sameCrossingComponent_edgePair_right D _ _).mpr (.refl _ _)).trans h31
  have hc' : SameCrossingComponent D (D.crossing (c 0) 1) (D.crossing (c 2) 0) :=
    hc ▸ (sameCrossingComponent_edgePair_right D _ _).mpr (.refl _ _)
  have hc32 : SameCrossingComponent D (D.crossing (c 0) 3) (D.crossing (c 2) 2) := by
    have h31 : SameCrossingComponent D (D.crossing (c 0) 3) (D.crossing (c 0) 1) := by
      simpa [oppositeCrossingSlot_apply] using hturn_same 0 3
    have h02 : SameCrossingComponent D (D.crossing (c 2) 0) (D.crossing (c 2) 2) := by
      simpa [oppositeCrossingSlot_apply] using hturn_same 2 0
    exact h31.trans (hc'.trans h02)
  rw [mixedCrossingCount_def, mixedCrossingCount_def]
  refine Fintype.sum_equiv (Equiv.swap (c 0) (c 2)) _ _ fun i ↦
    ite_one_zero_congr (not_congr ?_)
  by_cases hi : i ∈ Set.range c
  · obtain ⟨j, rfl⟩ := hi
    have hcross (s : Fin 4) :
        E.crossing (c j) s =
          π (D.crossing (c (reidemeisterThreeSlots.symm (j, s)).1)
            (reidemeisterThreeSlots.symm (j, s)).2) := by
      rw [reidemeisterThree_crossing, reidemeisterThreePerm_apply_crossing,
        Equiv.apply_symm_apply]
    rw [hcross 0, hcross 1, hsame]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [Equiv.swap_apply_left, reidemeisterThreeSlots_symm_apply,
        reidemeisterThreeSlots_symm_apply]
      dsimp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h_l : SameCrossingComponent D (D.crossing (c 0) 3) (D.crossing (c 2) 0) :=
        hc32.trans (by simpa [oppositeCrossingSlot_apply] using hturn_same 2 2)
      exact ⟨fun h ↦ h_l.symm.trans (h.trans hb'), fun h ↦ h_l.trans (h.trans hb'.symm)⟩
    · rw [Equiv.swap_apply_of_ne_of_ne (c.injective.ne (by decide))
          (c.injective.ne (by decide)),
        reidemeisterThreeSlots_symm_apply, reidemeisterThreeSlots_symm_apply]
      dsimp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h_r : SameCrossingComponent D (D.crossing (c 2) 1) (D.crossing (c 1) 1) := hb'.symm
      exact ⟨fun h ↦ ha'.symm.trans (h.trans h_r), fun h ↦ ha'.trans (h.trans h_r.symm)⟩
    · rw [Equiv.swap_apply_right, reidemeisterThreeSlots_symm_apply,
        reidemeisterThreeSlots_symm_apply]
      dsimp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h20 : SameCrossingComponent D (D.crossing (c 2) 2) (D.crossing (c 2) 0) := by
        simpa [oppositeCrossingSlot_apply] using hturn_same 2 2
      have h_r : SameCrossingComponent D (D.crossing (c 2) 2) (D.crossing (c 0) 1) :=
        h20.trans hc'.symm
      exact ⟨fun h ↦ ha'.trans (h.trans h_r), fun h ↦ ha'.symm.trans (h.trans h_r.symm)⟩
  · rw [Equiv.swap_apply_of_ne_of_ne (fun h0 ↦ hi ⟨0, h0.symm⟩) (fun h2 ↦ hi ⟨2, h2.symm⟩)]
    conv_lhs =>
      rw [reidemeisterThree_crossing, reidemeisterThree_crossing,
        ← D.reidemeisterThreePerm_crossing_of_notMem c hi 0,
        ← D.reidemeisterThreePerm_crossing_of_notMem c hi 1]
    exact hsame _ _

/-! ### Parity invariance under generalized Reidemeister, $H(2)$, and forbidden moves -/

/-- Every unoriented generalized Reidemeister move preserves `mixedCrossingCount % 2`. -/
theorem IsVirtualReidemeisterMove.mixedCrossingCount_mod_two_eq {x y : Σ n, PDCode n}
    (h : IsVirtualReidemeisterMove x y) :
    mixedCrossingCount x.2 % 2 = mixedCrossingCount y.2 % 2 := by
  rcases h with ⟨D, half, cross⟩ | ⟨D, i⟩ | ⟨D, h, b⟩ | ⟨D, b⟩ |
    ⟨D, p, q, b, hqp, hqe⟩ | ⟨D, p, b⟩ | ⟨D, b⟩ | ⟨D, c, htri⟩ <;> dsimp only
  · rw [mixedCrossingCount_relabel]
  · rw [mixedCrossingCount_rotateCrossing]
  · rw [mixedCrossingCount_reidemeisterOne]
  · rw [mixedCrossingCount_adjoinKink, mixedCrossingCount_adjoinCircle]
  · rw [mixedCrossingCount_insertClasp]; split_ifs <;> omega
  · rw [mixedCrossingCount_insertCircleClasp, mixedCrossingCount_adjoinCircle]; omega
  · rw [mixedCrossingCount_adjoinTwoCircleClasp, mixedCrossingCount_adjoinCircle,
      mixedCrossingCount_adjoinCircle]; omega
  · rw [mixedCrossingCount_reidemeisterThree D c htri]

/-- Every component-count-preserving unoriented $H(2)$-move preserves `mixedCrossingCount`
identically. -/
theorem IsHmMove.mixedCrossingCount_eq_of_two {n : ℕ} {D D' : PDCode n}
    (h : IsHmMove 2 ⟨n, D⟩ ⟨n, D'⟩) :
    mixedCrossingCount D' = mixedCrossingCount D := by
  have hhalf : D'.halfEdge = D.halfEdge := h.halfEdge_eq
  have hsame : SameCrossingComponent D' = SameCrossingComponent D :=
    h.sameCrossingComponent_eq_of_two
  rw [mixedCrossingCount_def, mixedCrossingCount_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [crossing_apply, hhalf, hsame]

/-- Unoriented $H(2)$-equivalence preserves `mixedCrossingCount % 2`. -/
theorem VirtualHmEquiv.mixedCrossingCount_mod_two_eq_of_two {n m : ℕ}
    {D : PDCode n} {D' : PDCode m} (h : VirtualHmEquiv 2 D D') :
    mixedCrossingCount D % 2 = mixedCrossingCount D' % 2 := by
  rw [virtualHmEquiv_def] at h
  suffices ∀ a b : Σ k, PDCode k,
      Relation.EqvGen (fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsHmMove 2 x y) a b →
      mixedCrossingCount a.2 % 2 = mixedCrossingCount b.2 % 2 from this _ _ h
  intro a b hab
  induction hab with
  | rel a' b' hm =>
    rcases hm with hvr | hhm
    · exact hvr.mixedCrossingCount_mod_two_eq
    · rcases a' with ⟨k, A⟩; rcases b' with ⟨l, B⟩
      have hce : k = l := hhm.crossing_eq
      subst hce
      exact hhm.mixedCrossingCount_eq_of_two.symm ▸ rfl
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Transport of crossing-strand `SameCrossingComponent` under an unoriented forbidden move along
`c` when `D.edgePair.val (D.crossing (c 0) 2) = D.crossing (c 1) 0`: crossings `c 0` and `c 1`
swap their same-component status while all other crossings are unchanged. -/
theorem sameCrossingComponent_forbiddenMove_crossing_iff {n : ℕ} (D : PDCode n)
    (c : Fin 2 ↪ Fin n) (harc : D.edgePair.val (D.crossing (c 0) 2) = D.crossing (c 1) 0)
    (i : Fin n) :
    SameCrossingComponent (forbiddenMove D c)
        ((forbiddenMove D c).crossing i 0) ((forbiddenMove D c).crossing i 1) ↔
      SameCrossingComponent D
        (D.crossing (Equiv.swap (c 0) (c 1) i) 0) (D.crossing (Equiv.swap (c 0) (c 1) i) 1) := by
  let E := forbiddenMove D c
  let π := forbiddenMovePerm D c
  have hππ (w : Fin (4 * n)) : π (π w) = w := by
    rw [← Perm.mul_apply, forbiddenMovePerm_mul_self, Perm.one_apply]
  have hE_edge (w : Fin (4 * n)) : E.edgePair.val (π w) = π (D.edgePair.val w) := by
    have he : E.edgePair.val = π.permCongr D.edgePair.val := by
      rw [show E.edgePair = PerfectMatching.congr π D.edgePair from forbiddenMove_edgePair D c,
        PerfectMatching.congr_val]
    rw [he, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have hE_edge' (w : Fin (4 * n)) : E.edgePair.val w = π (D.edgePair.val (π w)) := by
    calc E.edgePair.val w = E.edgePair.val (π (π w)) := by rw [hππ w]
      _ = π (D.edgePair.val (π w)) := hE_edge (π w)
  have hE_turn (w : Fin (4 * n)) : E.crossingTurn (π w) = π (D.crossingTurn w) := by
    have h1 : E.crossingTurn = D.crossingTurn := by
      rw [crossingTurn_def, crossingTurn_def, forbiddenMove_halfEdge]
    have h2 : π.permCongr D.crossingTurn = D.crossingTurn :=
      permCongr_crossingTurn_forbiddenMovePerm D c
    rw [h1]
    calc D.crossingTurn (π w) = (π.permCongr D.crossingTurn) (π w) := by rw [h2]
      _ = π (D.crossingTurn w) := by rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have hE_turn' (w : Fin (4 * n)) : π (E.crossingTurn w) = D.crossingTurn (π w) := by
    calc π (E.crossingTurn w) = π (E.crossingTurn (π (π w))) := by rw [hππ w]
      _ = π (π (D.crossingTurn (π w))) := by rw [hE_turn (π w)]
      _ = D.crossingTurn (π w) := hππ _
  have hsame (x y : Fin (4 * n)) :
      SameCrossingComponent E (π x) (π y) ↔ SameCrossingComponent D x y :=
    (sameCrossingComponent_iff_of_proj_sec π π
      (fun u ↦ by
        rw [hE_edge' u, hππ]
        exact (sameCrossingComponent_edgePair_left D _ _).mpr (.refl _ _))
      (fun u ↦ by
        rw [hE_turn' u]
        exact (sameCrossingComponent_crossingTurn_left D _ _).mpr (.refl _ _))
      (fun z ↦ by
        rw [← hE_edge z]
        exact (sameCrossingComponent_edgePair_left E _ _).mpr (.refl _ _))
      (fun z ↦ by
        rw [← hE_turn z]
        exact (sameCrossingComponent_crossingTurn_left E _ _).mpr (.refl _ _))
      (fun u ↦ by rw [hππ u])
      (π x) (π y)).trans (by simp only [hππ])
  have h01 : SameCrossingComponent D (D.crossing (c 0) 0) (D.crossing (c 1) 0) := by
    have ht : D.crossingTurn (D.crossing (c 0) 0) = D.crossing (c 0) 2 := by
      rw [crossing_apply, crossingTurn_crossing,
        show oppositeCrossingSlot 0 = 2 by simp [oppositeCrossingSlot_apply]]
    have h02 : SameCrossingComponent D (D.crossing (c 0) 0) (D.crossing (c 0) 2) := by
      rw [← ht]
      exact (sameCrossingComponent_crossingTurn_right D _ _).mpr (.refl _ _)
    exact h02.trans (harc ▸ (sameCrossingComponent_edgePair_right D _ _).mpr (.refl _ _))
  have hc0 (s : Fin 4) : E.crossing i s = D.crossing i s := by simp [E, crossing_apply]
  change SameCrossingComponent E (E.crossing i 0) (E.crossing i 1) ↔ _
  rw [hc0 0, hc0 1]
  by_cases hi₀ : i = c 0
  · subst hi₀
    rw [Equiv.swap_apply_left]
    conv_lhs =>
      rw [← forbiddenMovePerm_apply_c0_zero D c, ← forbiddenMovePerm_apply_c1_one D c]
    rw [show SameCrossingComponent E (π (D.crossing (c 0) 0)) (π (D.crossing (c 1) 1)) ↔
        SameCrossingComponent D (D.crossing (c 0) 0) (D.crossing (c 1) 1) from hsame _ _]
    exact ⟨fun h ↦ h01.symm.trans h, fun h ↦ h01.trans h⟩
  · by_cases hi₁ : i = c 1
    · subst hi₁
      rw [Equiv.swap_apply_right]
      conv_lhs =>
        rw [← forbiddenMovePerm_apply_c1_zero D c, ← forbiddenMovePerm_apply_c0_one D c]
      rw [show SameCrossingComponent E (π (D.crossing (c 1) 0)) (π (D.crossing (c 0) 1)) ↔
          SameCrossingComponent D (D.crossing (c 1) 0) (D.crossing (c 0) 1) from hsame _ _]
      exact ⟨fun h ↦ h01.trans h, fun h ↦ h01.symm.trans h⟩
    · rw [Equiv.swap_apply_of_ne_of_ne hi₀ hi₁]
      conv_lhs =>
        rw [← forbiddenMovePerm_apply_of_ne_idx D c hi₀ hi₁ 0,
          ← forbiddenMovePerm_apply_of_ne_idx D c hi₀ hi₁ 1]
      exact hsame _ _

theorem mixedCrossingCount_forbiddenMove {n : ℕ} (D : PDCode n) (c : Fin 2 ↪ Fin n)
    (harc : D.edgePair.val (D.crossing (c 0) 2) = D.crossing (c 1) 0) :
    mixedCrossingCount (forbiddenMove D c) = mixedCrossingCount D := by
  rw [mixedCrossingCount_def, mixedCrossingCount_def]
  exact Fintype.sum_equiv (Equiv.swap (c 0) (c 1)) _ _ fun i ↦
    ite_one_zero_congr (not_congr (sameCrossingComponent_forbiddenMove_crossing_iff D c harc i))

end Unoriented

namespace Oriented

open TauCeti.OrientedPDCode Unoriented

/-- Characterization of distinct over/under components of crossing `i` via
`SameCrossingComponent`. -/
theorem overComponent_ne_underComponent_iff {n : ℕ} (D : OrientedPDCode n) (i : Fin n) :
    D.overComponent i ≠ D.underComponent i ↔
      ¬ SameCrossingComponent D.toPDCode (D.crossing i 0) (D.crossing i 1) := by
  rw [overComponent_eq_crossing, underComponent_eq_crossing, ne_eq,
    ← sameCrossingComponent_iff_componentOfHalfEdge_eq D rfl]
  cases D.overPair i
  · exact Iff.rfl
  · exact ⟨fun h h01 ↦ h h01.symm, fun h h10 ↦ h h10.symm⟩

theorem IsForbiddenOverMove.mixedCrossingCount_eq {n : ℕ} {D D' : OrientedPDCode n}
    (h : IsForbiddenOverMove D D') :
    mixedCrossingCount D'.toPDCode = mixedCrossingCount D.toPDCode := by
  rw [isForbiddenOverMove_def] at h
  rcases h with ⟨c, harc, -, -, rfl⟩
  rw [toPDCode_forbiddenMove]
  exact Unoriented.mixedCrossingCount_forbiddenMove D.toPDCode c harc

theorem IsForbiddenUnderMove.mixedCrossingCount_eq {n : ℕ} {D D' : OrientedPDCode n}
    (h : IsForbiddenUnderMove D D') :
    mixedCrossingCount D'.toPDCode = mixedCrossingCount D.toPDCode := by
  rw [isForbiddenUnderMove_def] at h
  rcases h with ⟨c, harc, -, -, rfl⟩
  rw [toPDCode_forbiddenMove]
  exact Unoriented.mixedCrossingCount_forbiddenMove D.toPDCode c harc

/-- Every welded Reidemeister move preserves `mixedCrossingCount % 2`. -/
theorem IsWeldedReidemeisterMove.mixedCrossingCount_mod_two_eq {x y : Σ n, OrientedPDCode n}
    (h : IsWeldedReidemeisterMove x y) :
    mixedCrossingCount x.2.toPDCode % 2 = mixedCrossingCount y.2.toPDCode % 2 := by
  rw [isWeldedReidemeisterMove_def] at h
  rcases h with hvr | ⟨n, D, D', rfl, rfl, hfo⟩
  · exact hvr.toPDCode.mixedCrossingCount_mod_two_eq
  · exact hfo.mixedCrossingCount_eq ▸ rfl

/-- **Exact parity invariant of full oriented $H(2)$-equivalence**:
`Oriented.VirtualHmEquiv 2 D D'` implies `mixedCrossingCount D.toPDCode % 2 =
mixedCrossingCount D'.toPDCode % 2`. -/
theorem VirtualHmEquiv.mixedCrossingCount_mod_two_eq_of_two {n m : ℕ}
    {D : OrientedPDCode n} {D' : OrientedPDCode m} (h : VirtualHmEquiv 2 D D') :
    mixedCrossingCount D.toPDCode % 2 = mixedCrossingCount D'.toPDCode % 2 :=
  h.toPDCode.mixedCrossingCount_mod_two_eq_of_two

/-- **Exact parity invariant of welded $H(2)$-equivalence**:
`Oriented.WeldedHmEquiv 2 D D'` implies `mixedCrossingCount D.toPDCode % 2 =
mixedCrossingCount D'.toPDCode % 2`. -/
theorem WeldedHmEquiv.mixedCrossingCount_mod_two_eq_of_two {n m : ℕ}
    {D : OrientedPDCode n} {D' : OrientedPDCode m} (h : WeldedHmEquiv 2 D D') :
    mixedCrossingCount D.toPDCode % 2 = mixedCrossingCount D'.toPDCode % 2 := by
  rw [weldedHmEquiv_def] at h
  suffices ∀ a b : Σ k, OrientedPDCode k,
      Relation.EqvGen (fun x y ↦ IsWeldedReidemeisterMove x y ∨ IsHmMove 2 x y) a b →
      mixedCrossingCount a.2.toPDCode % 2 = mixedCrossingCount b.2.toPDCode % 2 from this _ _ h
  intro a b hab
  induction hab with
  | rel a' b' hm =>
    rcases hm with hw | hhm
    · exact hw.mixedCrossingCount_mod_two_eq
    · rcases a' with ⟨k, A⟩; rcases b' with ⟨l, B⟩
      have hce : k = l := hhm.crossing_eq
      subst hce
      exact hhm.toPDCode.mixedCrossingCount_eq_of_two.symm ▸ rfl
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Oriented

namespace Unoriented

open TauCeti.OrientedPDCode
open Oriented (virtualHopfLink)

/-- On `virtualHopfLink.toPDCode`, the unique crossing is mixed, so `mixedCrossingCount = 1`. -/
@[simp] theorem mixedCrossingCount_virtualHopfLink :
    mixedCrossingCount virtualHopfLink.toPDCode = 1 := by
  rw [mixedCrossingCount_def, Fin.sum_univ_one]
  exact ite_eq_left
    ((Oriented.overComponent_ne_underComponent_iff virtualHopfLink 0).mp
      Oriented.virtualHopfLink_overComponent_ne_underComponent)

/-- **Full $H(2)$ counterexample to crossing virtualization on unoriented multi-component links**:
`virtualHopfLink.toPDCode` cannot have its crossing virtualized in `VirtualHmEquiv 2`. -/
theorem not_virtualHmEquiv_two_virtualHopfLink_virtualize :
    virtualHopfLink.toPDCode.componentCount = 2 ∧
      ¬ VirtualHmEquiv 2 virtualHopfLink.toPDCode
          (virtualizeCrossing virtualHopfLink.toPDCode 0) := by
  refine ⟨Oriented.virtualHopfLink_unlinked.1, fun hrel ↦ ?_⟩
  have hmod := VirtualHmEquiv.mixedCrossingCount_mod_two_eq_of_two hrel
  rw [mixedCrossingCount_virtualHopfLink, mixedCrossingCount_of_zero] at hmod
  exact absurd hmod (by decide)

/-- **Full $H(2)$ counterexample to unlinking of unoriented multi-component links**:
`virtualHopfLink.toPDCode` is not $H(2)$-equivalent to any 0-crossing unlink diagram `U`. -/
theorem not_virtualHmEquiv_two_virtualHopfLink_unlink (U : PDCode 0) :
    ¬ VirtualHmEquiv 2 virtualHopfLink.toPDCode U := by
  intro hrel
  have hmod := VirtualHmEquiv.mixedCrossingCount_mod_two_eq_of_two hrel
  rw [mixedCrossingCount_virtualHopfLink, mixedCrossingCount_of_zero] at hmod
  exact absurd hmod (by decide)

end Unoriented

namespace Oriented

open TauCeti.OrientedPDCode Unoriented

/-- **Full $H(2)$ counterexample to crossing virtualization on multi-component virtual links**:
`virtualHopfLink` (`2` components, `mixedCrossingCount = 1`) cannot have its crossing
virtualized even under full `Oriented.VirtualHmEquiv 2` (which allows arbitrary orientation
reversals during $H(2)$-moves). -/
theorem not_virtualHmEquiv_two_virtualHopfLink_virtualize :
    virtualHopfLink.componentCount = 2 ∧
      ¬ VirtualHmEquiv 2 virtualHopfLink (virtualizeCrossing virtualHopfLink 0) :=
  ⟨Oriented.virtualHopfLink_unlinked.1, fun hrel ↦ by
    have h' := hrel.toPDCode
    rw [toPDCode_virtualizeCrossing] at h'
    exact Unoriented.not_virtualHmEquiv_two_virtualHopfLink_virtualize.2 h'⟩

/-- **Full $H(2)$ counterexample to unlinking of multi-component virtual links**:
`virtualHopfLink` is not related to any 0-crossing unlink diagram `U : OrientedPDCode 0`
under `Oriented.VirtualHmEquiv 2`. -/
theorem not_virtualHmEquiv_two_virtualHopfLink_unlink (U : OrientedPDCode 0) :
    ¬ VirtualHmEquiv 2 virtualHopfLink U := fun hrel ↦
  Unoriented.not_virtualHmEquiv_two_virtualHopfLink_unlink U.toPDCode hrel.toPDCode

/-- **Full $H(2)$ counterexample to crossing virtualization on multi-component welded links**:
`virtualHopfLink` cannot have its crossing virtualized even under `Oriented.WeldedHmEquiv 2`
(allowing $F_O$ forbidden moves as well as arbitrary oriented $H(2)$-moves). -/
theorem not_weldedHmEquiv_two_virtualHopfLink_virtualize :
    virtualHopfLink.componentCount = 2 ∧
      ¬ WeldedHmEquiv 2 virtualHopfLink (virtualizeCrossing virtualHopfLink 0) := by
  refine ⟨Oriented.virtualHopfLink_unlinked.1, fun hrel ↦ ?_⟩
  have hmod := WeldedHmEquiv.mixedCrossingCount_mod_two_eq_of_two hrel
  rw [mixedCrossingCount_virtualHopfLink, mixedCrossingCount_of_zero] at hmod
  exact absurd hmod (by decide)

/-- **Full $H(2)$ counterexample to unlinking of multi-component welded links**:
`virtualHopfLink` is not related to any 0-crossing unlink diagram `U : OrientedPDCode 0`
under `Oriented.WeldedHmEquiv 2`. -/
theorem not_weldedHmEquiv_two_virtualHopfLink_unlink (U : OrientedPDCode 0) :
    ¬ WeldedHmEquiv 2 virtualHopfLink U := by
  intro hrel
  have hmod := WeldedHmEquiv.mixedCrossingCount_mod_two_eq_of_two hrel
  rw [mixedCrossingCount_virtualHopfLink, mixedCrossingCount_of_zero] at hmod
  exact absurd hmod (by decide)

end Oriented

end Papers.arxiv_2211_00459
