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

public import Papers.arxiv_2211_00459.ParityObstruction

/-!
# Over-Mixed Crossing Degree Parity Obstruction at $m = 2$ and $CF$-Move Refutation

This module defines the per-component over-mixed crossing degree `Unoriented.overMixedDegree` and
its parity predicate `Unoriented.HasOddOverComponent` (whether some crossing-bearing component is
the over-strand at an odd number of mixed crossings), proves invariance under all generalized
Reidemeister moves, `IsHmMove 2`, $F_O$, and $F_U$, and constructs an explicit 3-component
2-crossing link counterexample refuting the $n = 2$ multi-component link case of Theorem 2.3
(`1_main.tex:229`, realization of Oikawa's $CF$-move) in both `Oriented.VirtualHmEquiv 2` and
`Oriented.WeldedHmEquiv 2`, proved completely under standard Lean axioms.

## Main declarations

* `Unoriented.overMixedDegree`, `Unoriented.HasOddOverComponent`
* `Unoriented.IsVirtualReidemeisterMove.hasOddOverComponent_iff`
* `Unoriented.IsHmMove.overMixedDegree_eq_of_two`,
  `Unoriented.IsHmMove.hasOddOverComponent_iff_of_two`
* `Unoriented.overMixedDegree_forbiddenMove`, `Unoriented.hasOddOverComponent_forbiddenMove`
* `Unoriented.VirtualHmEquiv.hasOddOverComponent_iff_of_two`,
  `Oriented.VirtualHmEquiv.hasOddOverComponent_iff_of_two`,
  `Oriented.WeldedHmEquiv.hasOddOverComponent_iff_of_two`
* `Oriented.cfRefutationDiagram`, `Oriented.cfRefutationDiagram_componentCount`,
  `Oriented.not_hasOddOverComponent_cfRefutationDiagram`, `Oriented.cfRefutationTarget`,
  `Oriented.hasOddOverComponent_cfRefutationTarget`
* `Oriented.exists_isCFMove_not_virtualHmEquiv_two`,
  `Oriented.exists_isCFMove_not_weldedHmEquiv_two`
-/

public section

namespace Papers.arxiv_2211_00459

open TauCeti Equiv Equiv.Perm

namespace Unoriented

open TauCeti.PDCode

/-! ### Over-mixed crossing degree and component-parity predicate -/

/-- Number of mixed crossings of `D : PDCode n` whose over-strand belongs to the crossing-bearing
link component of half-edge `x`. -/
noncomputable def overMixedDegree {n : ℕ} (D : PDCode n) (x : Fin (4 * n)) : ℕ :=
  ∑ i : Fin n,
    if SameCrossingComponent D x (D.crossing i (if D.overPair i then 1 else 0)) ∧
        ¬ SameCrossingComponent D (D.crossing i 0) (D.crossing i 1) then 1 else 0

/-- Defining formula for `Unoriented.overMixedDegree`. -/
theorem overMixedDegree_def {n : ℕ} (D : PDCode n) (x : Fin (4 * n)) :
    overMixedDegree D x =
      ∑ i : Fin n,
        if SameCrossingComponent D x (D.crossing i (if D.overPair i then 1 else 0)) ∧
            ¬ SameCrossingComponent D (D.crossing i 0) (D.crossing i 1) then 1 else 0 := by
  unfold overMixedDegree; rfl

/-- Whether `D : PDCode n` has a crossing-bearing component with odd over-mixed crossing degree. -/
def HasOddOverComponent {n : ℕ} (D : PDCode n) : Prop :=
  ∃ x : Fin (4 * n), overMixedDegree D x % 2 = 1

/-- Defining characterization of `Unoriented.HasOddOverComponent`. -/
theorem hasOddOverComponent_def {n : ℕ} (D : PDCode n) :
    HasOddOverComponent D ↔ ∃ x : Fin (4 * n), overMixedDegree D x % 2 = 1 := by
  unfold HasOddOverComponent; rfl

private theorem ite_one_zero_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then 1 else 0) = if Q then 1 else 0 := by
  by_cases hP : P
  · simp [hP, h.mp hP]
  · simp [hP, mt h.mpr hP]

/-- `overMixedDegree` depends only on the `SameCrossingComponent` class of the half-edge. -/
theorem overMixedDegree_eq_of_sameCrossingComponent {n : ℕ} {D : PDCode n}
    {x y : Fin (4 * n)} (h : SameCrossingComponent D x y) :
    overMixedDegree D x = overMixedDegree D y := by
  rw [overMixedDegree_def, overMixedDegree_def]
  refine Finset.sum_congr rfl fun i _ ↦ ite_one_zero_congr (and_congr ?_ Iff.rfl)
  exact ⟨fun hx ↦ h.symm.trans hx, fun hy ↦ h.trans hy⟩

@[simp] theorem overMixedDegree_of_zero (D : PDCode 0) (x : Fin (4 * 0)) :
    overMixedDegree D x = 0 :=
  x.elim0

@[simp] theorem not_hasOddOverComponent_of_zero (D : PDCode 0) : ¬ HasOddOverComponent D := by
  rintro ⟨x, _⟩
  exact x.elim0

@[simp] theorem overMixedDegree_adjoinCircle {n : ℕ} (D : PDCode n) (x : Fin (4 * n)) :
    overMixedDegree D.adjoinCircle x = overMixedDegree D x := by
  have hsame (a b : Fin (4 * n)) :
      SameCrossingComponent D.adjoinCircle a b ↔ SameCrossingComponent D a b := by
    simp only [sameCrossingComponent_def, componentPerm_def, crossingTurn_def,
      adjoinCircle_halfEdge, adjoinCircle_edgePair]
  simp only [overMixedDegree_def, crossing_apply, adjoinCircle_halfEdge, adjoinCircle_overPair,
    hsame]

@[simp] theorem hasOddOverComponent_adjoinCircle {n : ℕ} (D : PDCode n) :
    HasOddOverComponent D.adjoinCircle ↔ HasOddOverComponent D := by
  simp only [hasOddOverComponent_def, overMixedDegree_adjoinCircle]

/-! ### Private component-transport infrastructure -/

private theorem fin4_cases (s : Fin 4) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp

private theorem scc_turn {m : ℕ} {E : PDCode m} {x y : Fin (4 * m)}
    (h : E.crossingTurn x = y) : SameCrossingComponent E x y :=
  h ▸ (sameCrossingComponent_crossingTurn_right E x x).mpr (.refl _ _)

private theorem scc_edge {m : ℕ} {E : PDCode m} {x y : Fin (4 * m)}
    (h : E.edgePair.val x = y) : SameCrossingComponent E x y :=
  h ▸ (sameCrossingComponent_edgePair_right E x x).mpr (.refl _ _)

private theorem scc_edge_self {m : ℕ} (E : PDCode m) (x : Fin (4 * m)) :
    SameCrossingComponent E (E.edgePair.val x) x :=
  (sameCrossingComponent_edgePair_left E _ _).mpr (.refl _ _)

private theorem scc_turn_self {m : ℕ} (E : PDCode m) (x : Fin (4 * m)) :
    SameCrossingComponent E (E.crossingTurn x) x :=
  (sameCrossingComponent_crossingTurn_left E _ _).mpr (.refl _ _)

private theorem crossingTurn_crossing_eq {n : ℕ} (D : PDCode n) (i : Fin n) (s : Fin 4) :
    D.crossingTurn (D.crossing i s) = D.crossing i (oppositeCrossingSlot s) := by
  rw [crossing_apply, crossingTurn_crossing, crossing_apply]

private theorem scc_crossing_opp {n : ℕ} (D : PDCode n) (i : Fin n) (s t : Fin 4)
    (hst : oppositeCrossingSlot s = t := by simp [oppositeCrossingSlot_apply]) :
    SameCrossingComponent D (D.crossing i s) (D.crossing i t) :=
  scc_turn (hst ▸ crossingTurn_crossing_eq D i s)

private theorem sameCycle_of_rel_step {α β : Type*} (σ : Perm α) (R : β → β → Prop)
    (hR : Equivalence R) (f : α → β) (hstep : ∀ u, R (f (σ u)) (f u)) {x y : α}
    (h : σ.SameCycle x y) : R (f x) (f y) := by
  have hpow (τ : Perm α) (hτ : ∀ u, R (f (τ u)) (f u)) (k : ℕ) : R (f ((τ ^ k) x)) (f x) := by
    induction k with
    | zero => simpa using hR.refl (f x)
    | succ k ih => rw [pow_succ', Perm.mul_apply]; exact hR.trans (hτ ((τ ^ k) x)) ih
  obtain ⟨k, rfl⟩ := h
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hR.symm (hpow σ hstep n)
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact hR.symm (hpow σ⁻¹ (fun v ↦ hR.symm (by simpa using hstep (σ⁻¹ v))) (n + 1))

private theorem sameCrossingComponent_of_proj_rel {m : ℕ} {α : Type*} {E : PDCode m}
    (R : α → α → Prop) (hR : Equivalence R) (f : Fin (4 * m) → α)
    (hedge : ∀ u, R (f (E.edgePair.val u)) (f u))
    (hturn : ∀ u, R (f (E.crossingTurn u)) (f u)) {x y : Fin (4 * m)}
    (h : SameCrossingComponent E x y) : R (f x) (f y) := by
  have hstep (u : Fin (4 * m)) : R (f (E.componentPerm u)) (f u) := by
    rw [E.componentPerm_apply]; exact hR.trans (hturn (E.edgePair.val u)) (hedge u)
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
    (hsec : ∀ u, SameCrossingComponent E u (ι (π u))) (x y : Fin (4 * m)) :
    SameCrossingComponent E x y ↔ SameCrossingComponent D (π x) (π y) :=
  ⟨sameCrossingComponent_of_proj π hπ_edge hπ_turn, fun h ↦
    (hsec x).trans ((sameCrossingComponent_of_proj ι hι_edge hι_turn h).trans (hsec y).symm)⟩

private theorem scc_iff_of_perm_transport {n : ℕ} {D E : PDCode n} (π : Perm (Fin (4 * n)))
    (hhalf : E.halfEdge = D.halfEdge) (hturn_conj : π.permCongr D.crossingTurn = D.crossingTurn)
    (hedge : ∀ z, E.edgePair.val (π z) = π (D.edgePair.val z)) (a b : Fin (4 * n)) :
    SameCrossingComponent E (π a) (π b) ↔ SameCrossingComponent D a b := by
  have h1 : E.crossingTurn = D.crossingTurn := by rw [crossingTurn_def, crossingTurn_def, hhalf]
  have hturn (z : Fin (4 * n)) : E.crossingTurn (π z) = π (D.crossingTurn z) := by
    rw [h1]; conv_lhs => rw [← hturn_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  refine (sameCrossingComponent_iff_of_proj_sec π.symm π
    (fun u ↦ by obtain ⟨z, rfl⟩ := π.surjective u; simp only [hedge, Equiv.symm_apply_apply]
                exact scc_edge_self D z)
    (fun u ↦ by obtain ⟨z, rfl⟩ := π.surjective u; simp only [hturn, Equiv.symm_apply_apply]
                exact scc_turn_self D z)
    (fun z ↦ (scc_edge (hedge z)).symm) (fun z ↦ (scc_turn (hturn z)).symm)
    (fun u ↦ by simp only [Equiv.apply_symm_apply]; exact .refl _ _) (π a) (π b)).trans
    (by rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])

private theorem overMixedDegree_eq_of_perm_transport {n : ℕ} {D E : PDCode n}
    (π : Perm (Fin (4 * n))) (σ : Perm (Fin n))
    (hsame : ∀ a b, SameCrossingComponent E (π a) (π b) ↔ SameCrossingComponent D a b)
    (hover : ∀ i, E.overPair i = D.overPair (σ i))
    (hslot : ∀ i s, s = 0 ∨ s = 1 →
      ∃ y, E.crossing i s = π y ∧ SameCrossingComponent D y (D.crossing (σ i) s))
    (x : Fin (4 * n)) : overMixedDegree E (π x) = overMixedDegree D x := by
  rw [overMixedDegree_def, overMixedDegree_def]
  refine Fintype.sum_equiv σ _ _ fun i ↦ ite_one_zero_congr ?_
  obtain ⟨y0, hy0, h0⟩ := hslot i 0 (Or.inl rfl)
  obtain ⟨y1, hy1, h1⟩ := hslot i 1 (Or.inr rfl)
  have hmix : SameCrossingComponent E (E.crossing i 0) (E.crossing i 1) ↔
      SameCrossingComponent D (D.crossing (σ i) 0) (D.crossing (σ i) 1) := by
    rw [hy0, hy1, hsame]
    exact ⟨fun h ↦ h0.symm.trans (h.trans h1), fun h ↦ h0.trans (h.trans h1.symm)⟩
  refine and_congr ?_ (not_congr hmix)
  rw [hover i]; cases D.overPair (σ i) <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [hy0, hsame]; exact ⟨fun h ↦ h.trans h0, fun h ↦ h.trans h0.symm⟩
  · rw [hy1, hsame]; exact ⟨fun h ↦ h.trans h1, fun h ↦ h.trans h1.symm⟩

private def SumRel {α β : Type*} (R₁ : α → α → Prop) (R₂ : β → β → Prop) :
    α ⊕ β → α ⊕ β → Prop
  | .inl a, .inl b => R₁ a b
  | .inr a, .inr b => R₂ a b
  | _, _ => False

private theorem equivalence_sumRel {α β : Type*} {R₁ : α → α → Prop} {R₂ : β → β → Prop}
    (h₁ : Equivalence R₁) (h₂ : Equivalence R₂) : Equivalence (SumRel R₁ R₂) where
  refl := by rintro (a | b) <;> [exact h₁.refl a; exact h₂.refl b]
  symm := by rintro (a | a) (b | b) h <;>
    first | exact False.elim h | exact h₁.symm h | exact h₂.symm h
  trans := by rintro (a | a) (b | b) (c | c) hab hbc <;>
    first | exact False.elim hab | exact False.elim hbc |
      exact h₁.trans hab hbc | exact h₂.trans hab hbc

private theorem hasOddOverComponent_iff_of_mod_two {n m : ℕ} {D : PDCode n} {E : PDCode m}
    (π : Fin (4 * m) → Fin (4 * n)) (ι : Fin (4 * n) → Fin (4 * m))
    (hπ : ∀ u, overMixedDegree E u % 2 = overMixedDegree D (π u) % 2)
    (hι : ∀ x, overMixedDegree E (ι x) % 2 = overMixedDegree D x % 2) :
    HasOddOverComponent E ↔ HasOddOverComponent D :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨π u, hπ u ▸ hu⟩, fun ⟨x, hx⟩ ↦ ⟨ι x, (hι x).symm ▸ hx⟩⟩

/-! ### Invariance under all 8 generalized Reidemeister moves -/

@[simp] theorem overMixedDegree_relabel {n m : ℕ} (D : PDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (x : Fin (4 * n)) :
    overMixedDegree (D.relabel half cross) (half x) = overMixedDegree D x := by
  rw [overMixedDegree_def, overMixedDegree_def, ← cross.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ite_one_zero_congr ?_
  have hc (s : Fin 4) : (D.relabel half cross).crossing (cross i) s = half (D.crossing i s) := by
    simp [crossing_apply]
  rw [relabel_overPair, cross.symm_apply_apply, hc, hc 0, hc 1,
    sameCrossingComponent_relabel, sameCrossingComponent_relabel]

theorem hasOddOverComponent_relabel {n m : ℕ} (D : PDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    HasOddOverComponent (D.relabel half cross) ↔ HasOddOverComponent D :=
  hasOddOverComponent_iff_of_mod_two half.symm half
    (fun u ↦ by conv_lhs => rw [← half.apply_symm_apply u, overMixedDegree_relabel])
    (fun x ↦ by rw [overMixedDegree_relabel])

@[simp] theorem overMixedDegree_rotateCrossing {n : ℕ} (D : PDCode n) (i : Fin n)
    (x : Fin (4 * n)) :
    overMixedDegree (D.rotateCrossing i) x = overMixedDegree D x := by
  rw [overMixedDegree_def, overMixedDegree_def]
  refine Finset.sum_congr rfl fun j _ ↦ ite_one_zero_congr ?_
  rw [sameCrossingComponent_rotateCrossing, sameCrossingComponent_rotateCrossing]
  by_cases hji : j = i
  · subst hji
    have h0 : (D.rotateCrossing j).crossing j 0 = D.crossing j 1 := by
      simp [crossing_apply, rotateCrossing_crossing_self]
    have h1 : (D.rotateCrossing j).crossing j 1 = D.crossing j 2 := by
      simp [crossing_apply, rotateCrossing_crossing_self]
    have h2 : D.crossing j 2 = D.crossingTurn (D.crossing j 0) := by
      rw [crossingTurn_crossing_eq, oppositeCrossingSlot_apply]; rfl
    have hmix : SameCrossingComponent D (D.crossing j 1) (D.crossing j 2) ↔
        SameCrossingComponent D (D.crossing j 0) (D.crossing j 1) := by
      rw [h2, sameCrossingComponent_crossingTurn_right]; exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    rw [rotateCrossing_overPair_self, h0, h1]
    refine and_congr ?_ (not_congr hmix)
    cases D.overPair j
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, h1, h2,
        sameCrossingComponent_crossingTurn_right]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, h0]
  · have hc (s : Fin 4) : (D.rotateCrossing i).crossing j s = D.crossing j s := by
      simp [crossing_apply, rotateCrossing_crossing_of_ne D i hji]
    rw [rotateCrossing_overPair_of_ne D i hji, hc, hc 0, hc 1]

theorem hasOddOverComponent_rotateCrossing {n : ℕ} (D : PDCode n) (i : Fin n) :
    HasOddOverComponent (D.rotateCrossing i) ↔ HasOddOverComponent D := by
  simp only [hasOddOverComponent_def, overMixedDegree_rotateCrossing]

private theorem sameCrossingComponent_reidemeisterOne {n : ℕ} (D : PDCode n)
    (h : Fin (4 * n)) (b : Bool) (x y : Fin (4 * (n + 1))) :
    SameCrossingComponent (D.reidemeisterOne h b) x y ↔
      SameCrossingComponent D
        (Sum.elim id (fun _ ↦ h) ((halfEdgeSuccEquiv n).symm x))
        (Sum.elim id (fun _ ↦ h) ((halfEdgeSuccEquiv n).symm y)) := by
  set E := D.reidemeisterOne h b
  let π : Fin (4 * (n + 1)) → Fin (4 * n) := Sum.elim id (fun _ ↦ h) ∘ (halfEdgeSuccEquiv n).symm
  let ι : Fin (4 * n) → Fin (4 * (n + 1)) := fun z ↦ halfEdgeSuccEquiv n (.inl z)
  let r : Fin 4 → Fin (4 * (n + 1)) := fun s ↦ halfEdgeSuccEquiv n (.inr s)
  have hπ_inl (z : Fin (4 * n)) : π (ι z) = z := by simp [π, ι]
  have hπ_inr (s : Fin 4) : π (r s) = h := by simp [π, r]
  have hturn : E.crossingTurn = (halfEdgeSuccEquiv n).permCongr
      (Perm.sumCongr D.crossingTurn oppositeCrossingSlot) :=
    crossingTurn_eq_permCongr_sumCongr (reidemeisterOne_halfEdge D h b)
  have h02 : SameCrossingComponent E (r 0) (r 2) :=
    scc_turn (by simp [r, hturn, Equiv.permCongr_apply, oppositeCrossingSlot_apply])
  have h23 : SameCrossingComponent E (r 2) (r 3) :=
    scc_edge (reidemeisterOne_edgePair_inr_two D h b)
  have h31 : SameCrossingComponent E (r 3) (r 1) :=
    scc_turn (by simp [r, hturn, Equiv.permCongr_apply, oppositeCrossingSlot_apply])
  have h0_h : SameCrossingComponent E (r 0) (ι h) :=
    scc_edge (reidemeisterOne_edgePair_inr_zero D h b)
  have h_chain := h0_h.symm.trans (h02.trans (h23.trans (h31.trans
    (scc_edge (reidemeisterOne_edgePair_inr_one D h b)))))
  refine sameCrossingComponent_iff_of_proj_sec π ι ?_ ?_ ?_ ?_ ?_ x y
  · intro u; obtain ⟨z | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective u
    · change SameCrossingComponent D (π (E.edgePair.val (ι z))) (π (ι z))
      by_cases hzh : z = h
      · rw [hzh, show E.edgePair.val (ι h) = r 0 from reidemeisterOne_edgePair_inl_self D h b,
          hπ_inr, hπ_inl]
      by_cases hze : z = D.edgePair.val h
      · rw [hze, show E.edgePair.val (ι (D.edgePair.val h)) = r 1 from
          reidemeisterOne_edgePair_inl_edgePair D h b, hπ_inr, hπ_inl]
        exact (scc_edge_self D h).symm
      · rw [show E.edgePair.val (ι z) = ι (D.edgePair.val z) from
          reidemeisterOne_edgePair_inl_of_ne D h b hzh hze, hπ_inl, hπ_inl]; exact scc_edge_self D z
    · change SameCrossingComponent D (π (E.edgePair.val (r s))) (π (r s))
      rcases fin4_cases s with rfl | rfl | rfl | rfl
      · rw [show E.edgePair.val (r 0) = ι h from reidemeisterOne_edgePair_inr_zero D h b,
          hπ_inl, hπ_inr]
      · rw [show E.edgePair.val (r 1) = ι (D.edgePair.val h) from
          reidemeisterOne_edgePair_inr_one D h b, hπ_inl, hπ_inr]; exact scc_edge_self D h
      · rw [show E.edgePair.val (r 2) = r 3 from reidemeisterOne_edgePair_inr_two D h b,
          hπ_inr, hπ_inr]
      · rw [show E.edgePair.val (r 3) = r 2 from reidemeisterOne_edgePair_inr_three D h b,
          hπ_inr, hπ_inr]
  · intro u; obtain ⟨z | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective u <;>
      simp only [π, Function.comp_apply, hturn, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, id_eq] <;>
      first | exact scc_turn_self D z | exact .refl _ _
  · intro z; by_cases hzh : z = h
    · rw [hzh]; exact h_chain.symm
    by_cases hze : z = D.edgePair.val h
    · rw [hze, D.edgePair.apply_apply]; exact h_chain
    · exact (scc_edge (reidemeisterOne_edgePair_inl_of_ne D h b hzh hze)).symm
  · intro z; exact (scc_turn (show E.crossingTurn (ι z) = ι (D.crossingTurn z) by
      simp [ι, hturn, Equiv.permCongr_apply])).symm
  · intro u; obtain ⟨z | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective u
    · rw [hπ_inl]
    · rw [hπ_inr]; rcases fin4_cases s with rfl | rfl | rfl | rfl <;>
        first | exact h0_h | exact (h02.trans (h23.trans h31)).symm.trans h0_h |
          exact h02.symm.trans h0_h | exact (h02.trans h23).symm.trans h0_h

theorem overMixedDegree_reidemeisterOne {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) (b : Bool)
    (u : Fin (4 * (n + 1))) :
    overMixedDegree (D.reidemeisterOne h b) u =
      overMixedDegree D (Sum.elim id (fun _ ↦ h) ((halfEdgeSuccEquiv n).symm u)) := by
  set E := D.reidemeisterOne h b
  rw [overMixedDegree_def, overMixedDegree_def, Fin.sum_univ_castSucc]
  have hc_last (s : Fin 4) : Sum.elim id (fun _ ↦ h)
      ((halfEdgeSuccEquiv n).symm (E.crossing (Fin.last n) s)) = h := by
    simp [E, crossing_apply, reidemeisterOne_halfEdge]
  have hlast : SameCrossingComponent E (E.crossing (Fin.last n) 0) (E.crossing (Fin.last n) 1) :=
    (sameCrossingComponent_reidemeisterOne D h b _ _).mpr (by rw [hc_last, hc_last])
  rw [ite_eq_right_iff.mpr (fun hcond ↦ False.elim (hcond.2 hlast)), add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ite_one_zero_congr ?_
  have hc (s : Fin 4) : Sum.elim id (fun _ ↦ h)
      ((halfEdgeSuccEquiv n).symm (E.crossing i.castSucc s)) = D.crossing i s := by
    simp [E, crossing_apply, reidemeisterOne_halfEdge]
  refine and_congr ?_ (not_congr ?_)
  · rw [sameCrossingComponent_reidemeisterOne, reidemeisterOne_overPair_castSucc, hc]
  · rw [sameCrossingComponent_reidemeisterOne, hc 0, hc 1]

@[simp] theorem overMixedDegree_reidemeisterOne_inl {n : ℕ} (D : PDCode n)
    (h : Fin (4 * n)) (b : Bool) (x : Fin (4 * n)) :
    overMixedDegree (D.reidemeisterOne h b) (halfEdgeSuccEquiv n (.inl x)) =
      overMixedDegree D x := by
  rw [overMixedDegree_reidemeisterOne]; simp

theorem hasOddOverComponent_reidemeisterOne {n : ℕ} (D : PDCode n) (h : Fin (4 * n))
    (b : Bool) :
    HasOddOverComponent (D.reidemeisterOne h b) ↔ HasOddOverComponent D :=
  hasOddOverComponent_iff_of_mod_two
    (fun u ↦ Sum.elim id (fun _ ↦ h) ((halfEdgeSuccEquiv n).symm u))
    (fun x ↦ halfEdgeSuccEquiv n (.inl x))
    (fun u ↦ by rw [overMixedDegree_reidemeisterOne])
    (fun x ↦ by rw [overMixedDegree_reidemeisterOne_inl])

private theorem sameCrossingComponent_adjoinKink_helper {n : ℕ} (D : PDCode n) (b : Bool) :
    (∀ {x y : Fin (4 * n)},
      SameCrossingComponent (D.adjoinKink b)
          (halfEdgeSuccEquiv n (.inl x)) (halfEdgeSuccEquiv n (.inl y)) ↔
        SameCrossingComponent D x y) ∧
    (∀ (s : Fin 4) (y : Fin (4 * n)),
      ¬ SameCrossingComponent (D.adjoinKink b)
          (halfEdgeSuccEquiv n (.inr s)) (halfEdgeSuccEquiv n (.inl y))) ∧
    SameCrossingComponent (D.adjoinKink b)
      ((D.adjoinKink b).crossing (Fin.last n) 0) ((D.adjoinKink b).crossing (Fin.last n) 1) := by
  set E := D.adjoinKink b
  let R := SumRel (SameCrossingComponent D) (fun _ _ : Fin 4 ↦ True)
  have hR : Equivalence R := equivalence_sumRel (equivalence_sameCrossingComponent D)
    ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
  have hturn : E.crossingTurn = (halfEdgeSuccEquiv n).permCongr
      (Perm.sumCongr D.crossingTurn oppositeCrossingSlot) :=
    crossingTurn_eq_permCongr_sumCongr (adjoinKink_halfEdge D b)
  have hproj {x y : Fin (4 * (n + 1))} (h : SameCrossingComponent E x y) :
      R ((halfEdgeSuccEquiv n).symm x) ((halfEdgeSuccEquiv n).symm y) :=
    sameCrossingComponent_of_proj_rel R hR (halfEdgeSuccEquiv n).symm
      (fun u ↦ by
        obtain ⟨z | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective u
        · rw [D.adjoinKink_edgePair_inl b z]; simp only [Equiv.symm_apply_apply, R, SumRel]
          exact scc_edge_self D z
        · rw [D.adjoinKink_edgePair_inr b s]; simp [R, SumRel])
      (fun u ↦ by
        obtain ⟨z | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective u <;>
          simp only [hturn, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
            Sum.map_inl, Sum.map_inr, R, SumRel]
        exact scc_turn_self D z) h
  have hι {x y : Fin (4 * n)} (h : SameCrossingComponent D x y) :
      SameCrossingComponent E (halfEdgeSuccEquiv n (.inl x)) (halfEdgeSuccEquiv n (.inl y)) :=
    sameCrossingComponent_of_proj (fun z ↦ halfEdgeSuccEquiv n (.inl z))
      (fun z ↦ (scc_edge (D.adjoinKink_edgePair_inl b z)).symm)
      (fun z ↦ (scc_turn (by simp [hturn, Equiv.permCongr_apply] :
        E.crossingTurn (halfEdgeSuccEquiv n (.inl z)) =
          halfEdgeSuccEquiv n (.inl (D.crossingTurn z)))).symm) h
  refine ⟨fun {x y} ↦ ⟨fun h ↦ by simpa only [Equiv.symm_apply_apply, R, SumRel] using hproj h,
    hι⟩, fun s y h ↦ ?_, ?_⟩
  · have hr := hproj h; simp [R, SumRel] at hr
  · rw [adjoinKink_crossing_last, adjoinKink_crossing_last]
    exact scc_edge (by rw [D.adjoinKink_edgePair_inr b 0, slotSmoothing_true]; rfl)

@[simp] theorem overMixedDegree_adjoinKink_inl {n : ℕ} (D : PDCode n) (b : Bool)
    (x : Fin (4 * n)) :
    overMixedDegree (D.adjoinKink b) (halfEdgeSuccEquiv n (.inl x)) = overMixedDegree D x := by
  obtain ⟨hι, -, hlast⟩ := sameCrossingComponent_adjoinKink_helper D b
  rw [overMixedDegree_def, overMixedDegree_def, Fin.sum_univ_castSucc,
    ite_eq_right_iff.mpr (fun hcond ↦ False.elim (hcond.2 hlast)), add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ite_one_zero_congr ?_
  rw [adjoinKink_overPair, Fin.snoc_castSucc, adjoinKink_crossing_castSucc,
    adjoinKink_crossing_castSucc, adjoinKink_crossing_castSucc]
  exact and_congr hι (not_congr hι)

@[simp] theorem overMixedDegree_adjoinKink_inr {n : ℕ} (D : PDCode n) (b : Bool) (s : Fin 4) :
    overMixedDegree (D.adjoinKink b) (halfEdgeSuccEquiv n (.inr s)) = 0 := by
  obtain ⟨-, hdisj, hlast⟩ := sameCrossingComponent_adjoinKink_helper D b
  rw [overMixedDegree_def, Fin.sum_univ_castSucc,
    ite_eq_right_iff.mpr (fun hcond ↦ False.elim (hcond.2 hlast)), add_zero]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [adjoinKink_crossing_castSucc]
  exact ite_eq_right_iff.mpr fun hcond ↦ False.elim (hdisj s _ hcond.1)

theorem hasOddOverComponent_adjoinKink {n : ℕ} (D : PDCode n) (b : Bool) :
    HasOddOverComponent (D.adjoinKink b) ↔ HasOddOverComponent D := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨halfEdgeSuccEquiv n (.inl x), by simpa⟩⟩
  obtain ⟨x | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective u
  · exact ⟨x, by rwa [overMixedDegree_adjoinKink_inl] at hu⟩
  · rw [overMixedDegree_adjoinKink_inr] at hu; exact absurd hu (by decide)

/-! ### Two-crossing additions (`insertClasp`, `insertCircleClasp`, `adjoinTwoCircleClasp`) -/

private def twoSuccInlInl {n : ℕ} (z : Fin (4 * n)) : Fin (4 * (n + 2)) :=
  halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl z)))

private def twoSuccF1 (n : ℕ) (s : Fin 4) : Fin (4 * (n + 2)) :=
  halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inr s)))

private def twoSuccF2 (n : ℕ) (s : Fin 4) : Fin (4 * (n + 2)) :=
  halfEdgeSuccEquiv (n + 1) (.inr s)

private theorem twoSucc_cases {n : ℕ} (P : Fin (4 * (n + 2)) → Prop)
    (h0 : ∀ z, P (twoSuccInlInl z)) (h1 : ∀ s, P (twoSuccF1 n s))
    (h2 : ∀ s, P (twoSuccF2 n s)) (u : Fin (4 * (n + 2))) : P u := by
  obtain ⟨y' | s, rfl⟩ := (halfEdgeSuccEquiv (n + 1)).surjective u
  · obtain ⟨z | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective y'
    · exact h0 z
    · exact h1 s
  · exact h2 s

private theorem twoSucc_turn_rel {n : ℕ} {α : Type*} (D : PDCode n) (E : PDCode (n + 2))
    (R : α → α → Prop) (f : Fin (4 * (n + 2)) → α)
    (hD : ∀ x y, SameCrossingComponent D x y → R (f (twoSuccInlInl x)) (f (twoSuccInlInl y)))
    (hf1 : ∀ s, R (f (twoSuccF1 n (oppositeCrossingSlot s))) (f (twoSuccF1 n s)))
    (hf2 : ∀ s, R (f (twoSuccF2 n (oppositeCrossingSlot s))) (f (twoSuccF2 n s)))
    (hc_old : ∀ i s, E.crossing i.castSucc.castSucc s = twoSuccInlInl (D.crossing i s))
    (hc_f1 : ∀ s, E.crossing (Fin.last n).castSucc s = twoSuccF1 n s)
    (hc_f2 : ∀ s, E.crossing (Fin.last (n + 1)) s = twoSuccF2 n s)
    (u : Fin (4 * (n + 2))) :
    R (f (E.crossingTurn u)) (f u) := by
  obtain ⟨⟨i, s⟩, rfl⟩ := ((crossingSlotEquiv (n + 2)).trans E.halfEdge).surjective u
  simp only [Equiv.trans_apply, crossingTurn_crossing]; rw [← crossing_apply]
  induction i using Fin.lastCases with
  | last => rw [hc_f2, hc_f2]; exact hf2 s
  | cast i =>
    induction i using Fin.lastCases with
    | last => rw [hc_f1, hc_f1]; exact hf1 s
    | cast i =>
      rw [hc_old, hc_old]
      exact hD _ _ (crossingTurn_crossing_eq D i s ▸ scc_turn_self D (D.crossing i s))

private theorem twoSucc_inl_turn {n : ℕ} (D : PDCode n) (E : PDCode (n + 2))
    (hc_old : ∀ i s, E.crossing i.castSucc.castSucc s = twoSuccInlInl (D.crossing i s))
    (z : Fin (4 * n)) :
    SameCrossingComponent E (twoSuccInlInl (D.crossingTurn z)) (twoSuccInlInl z) := by
  obtain ⟨⟨i, s⟩, rfl⟩ := ((crossingSlotEquiv n).trans D.halfEdge).surjective z
  simp only [Equiv.trans_apply, crossingTurn_crossing]
  rw [← crossing_apply, ← hc_old, ← hc_old, ← crossingTurn_crossing_eq E i.castSucc.castSucc s]
  exact scc_turn_self E _

private theorem twoSucc_f1_turn {n : ℕ} (E : PDCode (n + 2))
    (hc : ∀ s, E.crossing (Fin.last n).castSucc s = twoSuccF1 n s) (s : Fin 4) :
    E.crossingTurn (twoSuccF1 n s) = twoSuccF1 n (oppositeCrossingSlot s) := by
  rw [← hc, ← hc]; exact crossingTurn_crossing_eq E (Fin.last n).castSucc s

private theorem twoSucc_f2_turn {n : ℕ} (E : PDCode (n + 2))
    (hc : ∀ s, E.crossing (Fin.last (n + 1)) s = twoSuccF2 n s) (s : Fin 4) :
    E.crossingTurn (twoSuccF2 n s) = twoSuccF2 n (oppositeCrossingSlot s) := by
  rw [← hc, ← hc]; exact crossingTurn_crossing_eq E (Fin.last (n + 1)) s

private def claspProj {n : ℕ} (p q : Fin (4 * n)) (u : Fin (4 * (n + 2))) : Fin (4 * n) :=
  match (halfEdgeSuccEquiv (n + 1)).symm u with
  | .inl y' => match (halfEdgeSuccEquiv n).symm y' with
    | .inl z => z
    | .inr s => if s = 0 ∨ s = 2 then p else q
  | .inr s => if s = 1 ∨ s = 3 then p else q

private theorem claspProj_inl {n : ℕ} (p q z : Fin (4 * n)) :
    claspProj p q (twoSuccInlInl z) = z := by
  simp [claspProj, twoSuccInlInl]

private theorem claspProj_f1 {n : ℕ} (p q : Fin (4 * n)) (s : Fin 4) :
    claspProj p q (twoSuccF1 n s) = if s = 0 ∨ s = 2 then p else q := by
  simp [claspProj, twoSuccF1]

private theorem claspProj_f2 {n : ℕ} (p q : Fin (4 * n)) (s : Fin 4) :
    claspProj p q (twoSuccF2 n s) = if s = 1 ∨ s = 3 then p else q := by
  simp [claspProj, twoSuccF2]

private theorem sameCrossingComponent_insertClasp_claspProj {n : ℕ} (D : PDCode n)
    (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p)
    (x y : Fin (4 * (n + 2))) :
    SameCrossingComponent (D.insertClasp p q b hqp hqe) x y ↔
      SameCrossingComponent D (claspProj p q x) (claspProj p q y) := by
  set E := D.insertClasp p q b hqp hqe
  have hf1_turn := twoSucc_f1_turn E (fun s ↦ by simp [E, twoSuccF1, crossing_apply])
  have hf2_turn := twoSucc_f2_turn E (fun s ↦ by simp [E, twoSuccF2, crossing_apply])
  have hp_f10 := scc_edge (D.insertClasp_edgePair_inl_inl_self p q b hqp hqe)
  have hf10_2 := scc_turn (show E.crossingTurn (twoSuccF1 n 0) = twoSuccF1 n 2 by
    rw [hf1_turn]; simp [oppositeCrossingSlot_apply])
  have hf12_21 := scc_edge (D.insertClasp_edgePair_inl_inr_two p q b hqp hqe)
  have hf21_3 := scc_turn (show E.crossingTurn (twoSuccF2 n 1) = twoSuccF2 n 3 by
    rw [hf2_turn]; simp [oppositeCrossingSlot_apply])
  have hp_chain := hp_f10.trans (hf10_2.trans (hf12_21.trans (hf21_3.trans
    (scc_edge (D.insertClasp_edgePair_inr_three p q b hqp hqe)))))
  have hq_f11 := scc_edge (D.insertClasp_edgePair_inl_inl_right p q b hqp hqe)
  have hf11_3 := scc_turn (show E.crossingTurn (twoSuccF1 n 1) = twoSuccF1 n 3 by
    rw [hf1_turn]; simp [oppositeCrossingSlot_apply])
  have hf13_20 := scc_edge (D.insertClasp_edgePair_inl_inr_three p q b hqp hqe)
  have hf20_2 := scc_turn (show E.crossingTurn (twoSuccF2 n 0) = twoSuccF2 n 2 by
    rw [hf2_turn]; simp [oppositeCrossingSlot_apply])
  have hq_chain := hq_f11.trans (hf11_3.trans (hf13_20.trans (hf20_2.trans
    (scc_edge (D.insertClasp_edgePair_inr_two p q b hqp hqe)))))
  refine sameCrossingComponent_iff_of_proj_sec (claspProj p q) twoSuccInlInl ?_ ?_ ?_ ?_ ?_ x y
  · refine twoSucc_cases _ (fun z ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_)
    · by_cases hzp : z = p
      · rw [hzp, show claspProj p q (E.edgePair.val (twoSuccInlInl p)) = p by
          simp [E, claspProj, twoSuccInlInl], claspProj_inl]
      by_cases hze : z = D.edgePair.val p
      · rw [hze, show claspProj p q (E.edgePair.val (twoSuccInlInl (D.edgePair.val p))) = p by
          simp [E, claspProj, twoSuccInlInl], claspProj_inl]; exact (scc_edge_self D p).symm
      by_cases hzq : z = q
      · rw [hzq, show claspProj p q (E.edgePair.val (twoSuccInlInl q)) = q by
          simp [E, claspProj, twoSuccInlInl], claspProj_inl]
      by_cases hze' : z = D.edgePair.val q
      · rw [hze', show claspProj p q (E.edgePair.val (twoSuccInlInl (D.edgePair.val q))) = q by
          simp [E, claspProj, twoSuccInlInl], claspProj_inl]; exact (scc_edge_self D q).symm
      · rw [show claspProj p q (E.edgePair.val (twoSuccInlInl z)) = D.edgePair.val z by simp [E,
          claspProj, twoSuccInlInl, D.insertClasp_edgePair_inl_inl_of_ne p q b hqp hqe hzp hze hzq
            hze'], claspProj_inl]; exact scc_edge_self D z
    · rw [show claspProj p q (E.edgePair.val (twoSuccF1 n s)) = claspProj p q (twoSuccF1 n s) by
        fin_cases s <;> simp [E, claspProj, twoSuccF1]]
    · rcases fin4_cases s with rfl | rfl | rfl | rfl
      · exact (show claspProj p q (E.edgePair.val (twoSuccF2 n 0)) =
          claspProj p q (twoSuccF2 n 0) by simp [E, claspProj, twoSuccF2]) ▸ .refl _ _
      · exact (show claspProj p q (E.edgePair.val (twoSuccF2 n 1)) =
          claspProj p q (twoSuccF2 n 1) by simp [E, claspProj, twoSuccF2]) ▸ .refl _ _
      · rw [show claspProj p q (E.edgePair.val (twoSuccF2 n 2)) = D.edgePair.val q by
            simp [E, claspProj, twoSuccF2], claspProj_f2,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]; exact scc_edge_self D q
      · rw [show claspProj p q (E.edgePair.val (twoSuccF2 n 3)) = D.edgePair.val p by
            simp [E, claspProj, twoSuccF2], claspProj_f2,
          ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inr rfl) hn]; exact scc_edge_self D p
  · exact twoSucc_turn_rel D E (SameCrossingComponent D) (claspProj p q)
      (fun a c h ↦ by rwa [claspProj_inl, claspProj_inl])
      (fun s ↦ (show claspProj p q (twoSuccF1 n (oppositeCrossingSlot s)) =
          claspProj p q (twoSuccF1 n s) by
        fin_cases s <;> simp [claspProj_f1, oppositeCrossingSlot_apply]) ▸ .refl _ _)
      (fun s ↦ (show claspProj p q (twoSuccF2 n (oppositeCrossingSlot s)) =
          claspProj p q (twoSuccF2 n s) by
        fin_cases s <;> simp [claspProj_f2, oppositeCrossingSlot_apply]) ▸ .refl _ _)
      (fun i s ↦ by simp [E, twoSuccInlInl, crossing_apply])
      (fun s ↦ by simp [E, twoSuccF1, crossing_apply])
      (fun s ↦ by simp [E, twoSuccF2, crossing_apply])
  · intro z; by_cases hzp : z = p
    · rw [hzp]; exact hp_chain.symm
    by_cases hze : z = D.edgePair.val p
    · rw [hze, D.edgePair.apply_apply]; exact hp_chain
    by_cases hzq : z = q
    · rw [hzq]; exact hq_chain.symm
    by_cases hze' : z = D.edgePair.val q
    · rw [hze', D.edgePair.apply_apply]; exact hq_chain
    · exact (scc_edge (D.insertClasp_edgePair_inl_inl_of_ne p q b hqp hqe hzp hze hzq hze')).symm
  · exact twoSucc_inl_turn D E (fun i s ↦ by simp [E, twoSuccInlInl, crossing_apply])
  · refine twoSucc_cases _ (fun z ↦ by rw [claspProj_inl])
      (fun s ↦ by
        rcases fin4_cases s with rfl | rfl | rfl | rfl <;> rw [claspProj_f1] <;>
          split_ifs with h <;>
          first
          | exact absurd h (by decide) | exact hp_f10.symm | exact hq_f11.symm
          | exact (hp_f10.trans hf10_2).symm | exact (hq_f11.trans hf11_3).symm)
      (fun s ↦ by
        rcases fin4_cases s with rfl | rfl | rfl | rfl <;> rw [claspProj_f2] <;>
          split_ifs with h <;>
          first
          | exact absurd h (by decide) | exact (hq_f11.trans (hf11_3.trans hf13_20)).symm
          | exact (hp_f10.trans (hf10_2.trans hf12_21)).symm
          | exact (hq_f11.trans (hf11_3.trans (hf13_20.trans hf20_2))).symm
          | exact (hp_f10.trans (hf10_2.trans (hf12_21.trans hf21_3))).symm)

private theorem overMixedDegree_insertClasp_proj {n : ℕ} (D : PDCode n)
    (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p)
    (u : Fin (4 * (n + 2))) :
    overMixedDegree (D.insertClasp p q b hqp hqe) u =
      overMixedDegree D (claspProj p q u) +
        if SameCrossingComponent D (claspProj p q u) (if b then q else p) ∧
            ¬ SameCrossingComponent D p q then 2 else 0 := by
  set E := D.insertClasp p q b hqp hqe
  have hs := sameCrossingComponent_insertClasp_claspProj D p q b hqp hqe
  have hc (i : Fin n) (s : Fin 4) :
      claspProj p q (E.crossing i.castSucc.castSucc s) = D.crossing i s := by
    simp [E, claspProj, crossing_apply]
  have h1p : claspProj p q (E.crossing (Fin.last n).castSucc
      (if E.overPair (Fin.last n).castSucc then 1 else 0)) = if b then q else p := by
    rw [insertClasp_overPair_castSucc_last]; cases b <;> simp [E, claspProj, crossing_apply]
  have h2p : claspProj p q (E.crossing (Fin.last (n + 1))
      (if E.overPair (Fin.last (n + 1)) then 1 else 0)) = if b then q else p := by
    rw [insertClasp_overPair_last]; cases b <;> simp [E, claspProj, crossing_apply]
  rw [overMixedDegree_def, overMixedDegree_def, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  conv_lhs =>
    arg 1; arg 1
    rw [Finset.sum_congr rfl fun i _ ↦ ite_one_zero_congr (and_congr
      (by rw [hs, insertClasp_overPair_castSucc_castSucc, hc])
      (not_congr (sameCrossingComponent_insertClasp_castSucc_castSucc D p q b hqp hqe i)))]
  rw [ite_one_zero_congr (and_congr (by rw [hs, h1p])
        (not_congr (sameCrossingComponent_insertClasp_castSucc_last D p q b hqp hqe))),
    ite_one_zero_congr (and_congr (by rw [hs, h2p])
        (not_congr (sameCrossingComponent_insertClasp_last D p q b hqp hqe)))]
  split_ifs <;> omega

theorem hasOddOverComponent_insertClasp {n : ℕ} (D : PDCode n)
    (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) :
    HasOddOverComponent (D.insertClasp p q b hqp hqe) ↔ HasOddOverComponent D :=
  hasOddOverComponent_iff_of_mod_two (claspProj p q) twoSuccInlInl
    (fun u ↦ by rw [overMixedDegree_insertClasp_proj]; split_ifs <;> omega)
    (fun x ↦ by rw [overMixedDegree_insertClasp_proj, claspProj_inl]; split_ifs <;> omega)

private def circleClaspProj {n : ℕ} (p : Fin (4 * n)) (u : Fin (4 * (n + 2))) :
    Option (Fin (4 * n)) :=
  match (halfEdgeSuccEquiv (n + 1)).symm u with
  | .inl y' => match (halfEdgeSuccEquiv n).symm y' with
    | .inl z => some z
    | .inr s => if s = 0 ∨ s = 2 then some p else none
  | .inr s => if s = 1 ∨ s = 3 then some p else none

private theorem circleClaspProj_inl {n : ℕ} (p z : Fin (4 * n)) :
    circleClaspProj p (twoSuccInlInl z) = some z := by
  simp [circleClaspProj, twoSuccInlInl]

private theorem circleClaspProj_f1 {n : ℕ} (p : Fin (4 * n)) (s : Fin 4) :
    circleClaspProj p (twoSuccF1 n s) = if s = 0 ∨ s = 2 then some p else none := by
  simp [circleClaspProj, twoSuccF1]

private theorem circleClaspProj_f2 {n : ℕ} (p : Fin (4 * n)) (s : Fin 4) :
    circleClaspProj p (twoSuccF2 n s) = if s = 1 ∨ s = 3 then some p else none := by
  simp [circleClaspProj, twoSuccF2]

private def OptionSameCrossingComponent {n : ℕ} (D : PDCode n) :
    Option (Fin (4 * n)) → Option (Fin (4 * n)) → Prop
  | some x, some y => SameCrossingComponent D x y
  | none, none => True
  | _, _ => False

private theorem equivalence_optionSameCrossingComponent {n : ℕ} (D : PDCode n) :
    Equivalence (OptionSameCrossingComponent D) where
  refl := by rintro (_ | x) <;> [exact trivial; exact .refl _ _]
  symm := by rintro (_ | x) (_ | y) h <;> first | exact trivial | exact h | exact h.symm
  trans := by rintro (_ | x) (_ | y) (_ | z) h1 h2 <;>
    first | exact trivial | exact False.elim h1 | exact False.elim h2 | exact h1.trans h2

private theorem sameCrossingComponent_insertCircleClasp_iff {n : ℕ} (D : PDCode n)
    (p : Fin (4 * n)) (b : Bool) (x y : Fin (4 * (n + 2))) :
    SameCrossingComponent (D.insertCircleClasp p b) x y ↔
      OptionSameCrossingComponent D (circleClaspProj p x) (circleClaspProj p y) := by
  set E := D.insertCircleClasp p b
  let f := circleClaspProj p
  let R := OptionSameCrossingComponent D
  have hR := equivalence_optionSameCrossingComponent D
  have hf_inl (z : Fin (4 * n)) : f (twoSuccInlInl z) = some z := circleClaspProj_inl p z
  have hf_f1 (s : Fin 4) : f (twoSuccF1 n s) = if s = 0 ∨ s = 2 then some p else none :=
    circleClaspProj_f1 p s
  have hf_f2 (s : Fin 4) : f (twoSuccF2 n s) = if s = 1 ∨ s = 3 then some p else none :=
    circleClaspProj_f2 p s
  have hproj_edge : ∀ u, R (f (E.edgePair.val u)) (f u) := by
    refine twoSucc_cases _ (fun z ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_)
    · by_cases hzp : z = p
      · rw [hzp, show f (E.edgePair.val (twoSuccInlInl p)) = some p by
          simp [E, f, circleClaspProj, twoSuccInlInl], hf_inl]; exact hR.refl _
      by_cases hze : z = D.edgePair.val p
      · rw [hze, show f (E.edgePair.val (twoSuccInlInl (D.edgePair.val p))) = some p by
          simp [E, f, circleClaspProj, twoSuccInlInl], hf_inl]; exact (scc_edge_self D p).symm
      · rw [show f (E.edgePair.val (twoSuccInlInl z)) = some (D.edgePair.val z) by
            simp [E, f, circleClaspProj, twoSuccInlInl,
              D.insertCircleClasp_edgePair_old p b hzp hze], hf_inl]; exact scc_edge_self D z
    · rw [show f (E.edgePair.val (twoSuccF1 n s)) = f (twoSuccF1 n s) by
        fin_cases s <;> simp [E, f, circleClaspProj, twoSuccF1]]; exact hR.refl _
    · by_cases hs3 : s = 3
      · rw [hs3, show f (E.edgePair.val (twoSuccF2 n 3)) = some (D.edgePair.val p) by
            simp [E, f, circleClaspProj, twoSuccF2], hf_f2,
          ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inr rfl) hn]; exact scc_edge_self D p
      · suffices f (E.edgePair.val (twoSuccF2 n s)) = f (twoSuccF2 n s) by
          rw [this]; exact hR.refl _
        fin_cases s <;> first | exact absurd rfl hs3 | simp [E, f, circleClaspProj, twoSuccF2]
  have hproj_turn : ∀ u, R (f (E.crossingTurn u)) (f u) :=
    twoSucc_turn_rel D E R f (fun a c h ↦ by rwa [hf_inl, hf_inl])
      (fun s ↦ (show f (twoSuccF1 n (oppositeCrossingSlot s)) = f (twoSuccF1 n s) by
        fin_cases s <;> simp [hf_f1, oppositeCrossingSlot_apply]) ▸ hR.refl _)
      (fun s ↦ (show f (twoSuccF2 n (oppositeCrossingSlot s)) = f (twoSuccF2 n s) by
        fin_cases s <;> simp [hf_f2, oppositeCrossingSlot_apply]) ▸ hR.refl _)
      (fun i s ↦ by simp [E, twoSuccInlInl, crossing_apply])
      (fun s ↦ by simp [E, twoSuccF1, crossing_apply])
      (fun s ↦ by simp [E, twoSuccF2, crossing_apply])
  have hf1_turn := twoSucc_f1_turn E (fun s ↦ by simp [E, twoSuccF1, crossing_apply])
  have hf2_turn := twoSucc_f2_turn E (fun s ↦ by simp [E, twoSuccF2, crossing_apply])
  have s1 := scc_edge (D.insertCircleClasp_edgePair_old_self p b)
  have s2 := scc_turn (show E.crossingTurn (twoSuccF1 n 0) = twoSuccF1 n 2 by
    rw [hf1_turn]; simp [oppositeCrossingSlot_apply])
  have s3 : SameCrossingComponent E (twoSuccF1 n 2) (twoSuccF2 n 1) :=
    scc_edge (by simp [E, twoSuccF1, twoSuccF2, insertCircleClasp_edgePair_first])
  have s4 := scc_turn (show E.crossingTurn (twoSuccF2 n 1) = twoSuccF2 n 3 by
    rw [hf2_turn]; simp [oppositeCrossingSlot_apply])
  have s5 : SameCrossingComponent E (twoSuccF2 n 3) (twoSuccInlInl (D.edgePair.val p)) :=
    (scc_edge (by simp [E, twoSuccInlInl, twoSuccF2, insertCircleClasp_edgePair_old_partner])).symm
  have hp_chain := s1.trans (s2.trans (s3.trans (s4.trans s5)))
  have hι {a c : Fin (4 * n)} (h : SameCrossingComponent D a c) :
      SameCrossingComponent E (twoSuccInlInl a) (twoSuccInlInl c) :=
    sameCrossingComponent_of_proj twoSuccInlInl
      (fun z ↦ by
        by_cases hzp : z = p
        · rw [hzp]; exact hp_chain.symm
        by_cases hze : z = D.edgePair.val p
        · rw [hze, D.edgePair.apply_apply]; exact hp_chain
        · exact (scc_edge (D.insertCircleClasp_edgePair_old p b hzp hze)).symm)
      (twoSucc_inl_turn D E (fun i s ↦ by simp [E, twoSuccInlInl, crossing_apply])) h
  have sf1_31 := scc_turn (show E.crossingTurn (twoSuccF1 n 3) = twoSuccF1 n 1 by
    rw [hf1_turn]; simp [oppositeCrossingSlot_apply])
  have sf2_03 : SameCrossingComponent E (twoSuccF2 n 0) (twoSuccF1 n 3) :=
    scc_edge (by simp [E, twoSuccF2, twoSuccF1, insertCircleClasp_edgePair_second])
  have sf2_21 : SameCrossingComponent E (twoSuccF2 n 2) (twoSuccF1 n 1) :=
    scc_edge (by simp [E, twoSuccF2, twoSuccF1, insertCircleClasp_edgePair_second])
  have hrep : ∀ u, match f u with
      | none => SameCrossingComponent E u (twoSuccF1 n 1)
      | some z => SameCrossingComponent E u (twoSuccInlInl z) :=
    twoSucc_cases _ (fun z ↦ by rw [hf_inl])
      (fun s ↦ by
        rcases fin4_cases s with rfl | rfl | rfl | rfl <;> simp only [hf_f1] <;>
          split_ifs with h <;>
          first
          | exact absurd h (by decide) | exact .refl _ _ | exact s1.symm
          | exact (s1.trans s2).symm | exact sf1_31)
      (fun s ↦ by
        rcases fin4_cases s with rfl | rfl | rfl | rfl <;> simp only [hf_f2] <;>
          split_ifs with h <;>
          first
          | exact absurd h (by decide) | exact sf2_03.trans sf1_31
          | exact (s1.trans (s2.trans s3)).symm | exact sf2_21
          | exact (s1.trans (s2.trans (s3.trans s4))).symm)
  refine ⟨sameCrossingComponent_of_proj_rel R hR f hproj_edge hproj_turn, fun hr ↦ ?_⟩
  change OptionSameCrossingComponent D (f x) (f y) at hr
  have hrx := hrep x; have hry := hrep y
  cases hfx : f x <;> cases hfy : f y <;> simp only [hfx, hfy] at hrx hry hr <;>
    first | exact False.elim hr | exact hrx.trans hry.symm |
      exact hrx.trans ((hι hr).trans hry.symm)

private theorem overMixedDegree_insertCircleClasp_proj {n : ℕ} (D : PDCode n)
    (p : Fin (4 * n)) (b : Bool) (u : Fin (4 * (n + 2))) :
    overMixedDegree (D.insertCircleClasp p b) u =
      match circleClaspProj p u with
      | none => if b then 2 else 0
      | some x =>
        overMixedDegree D x + if b = false ∧ SameCrossingComponent D x p then 2 else 0 := by
  set E := D.insertCircleClasp p b
  classical
  have hs := sameCrossingComponent_insertCircleClasp_iff D p b
  rw [overMixedDegree_def, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hc (i : Fin n) (s : Fin 4) :
      circleClaspProj p (E.crossing i.castSucc.castSucc s) = some (D.crossing i s) := by
    simp [E, circleClaspProj, crossing_apply]
  have hmix1 : ¬ SameCrossingComponent E (E.crossing (Fin.last n).castSucc 0)
      (E.crossing (Fin.last n).castSucc 1) := by
    rw [hs]; simp [E, circleClaspProj, crossing_apply, OptionSameCrossingComponent]
  have hmix2 : ¬ SameCrossingComponent E (E.crossing (Fin.last (n + 1)) 0)
      (E.crossing (Fin.last (n + 1)) 1) := by
    rw [hs]; simp [E, circleClaspProj, crossing_apply, OptionSameCrossingComponent]
  have h1_ov : circleClaspProj p (E.crossing (Fin.last n).castSucc
      (if E.overPair (Fin.last n).castSucc then 1 else 0)) = if b then none else some p := by
    rw [insertCircleClasp_overPair_castSucc_last]
    cases b <;> simp [E, circleClaspProj, crossing_apply]
  have h2_ov : circleClaspProj p (E.crossing (Fin.last (n + 1))
      (if E.overPair (Fin.last (n + 1)) then 1 else 0)) = if b then none else some p := by
    rw [insertCircleClasp_overPair_last]
    cases b <;> simp [E, circleClaspProj, crossing_apply]
  have hterm (k : Fin (n + 2))
      (hmix : ¬ SameCrossingComponent E (E.crossing k 0) (E.crossing k 1))
      (hov : circleClaspProj p (E.crossing k (if E.overPair k then 1 else 0)) =
        if b then none else some p) :
      (SameCrossingComponent E u (E.crossing k (if E.overPair k then 1 else 0)) ∧
        ¬ SameCrossingComponent E (E.crossing k 0) (E.crossing k 1)) ↔
        OptionSameCrossingComponent D (circleClaspProj p u) (if b then none else some p) := by
    rw [and_iff_left hmix, hs, hov]
  have hsum_eq :
      (∑ i : Fin n, if SameCrossingComponent E u (E.crossing i.castSucc.castSucc
          (if E.overPair i.castSucc.castSucc then 1 else 0)) ∧
          ¬ SameCrossingComponent E (E.crossing i.castSucc.castSucc 0)
            (E.crossing i.castSucc.castSucc 1) then 1 else 0) =
        match circleClaspProj p u with | none => 0 | some x => overMixedDegree D x := by
    cases hfu : circleClaspProj p u with
    | none =>
      exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hcond ↦ by
        have h1 := (hs u _).mp hcond.1
        rw [hfu, insertCircleClasp_overPair_castSucc_castSucc, hc] at h1; exact False.elim h1
    | some x =>
      dsimp only; rw [overMixedDegree_def]
      refine Finset.sum_congr rfl fun i _ ↦ ite_one_zero_congr (and_congr ?_ (not_congr ?_))
      · rw [hs, hfu, insertCircleClasp_overPair_castSucc_castSucc, hc]; rfl
      · rw [hs, hc i 0, hc i 1]; rfl
  rw [hsum_eq, ite_one_zero_congr (hterm _ hmix1 h1_ov),
    ite_one_zero_congr (hterm _ hmix2 h2_ov)]
  cases hfu : circleClaspProj p u with
  | none => cases b <;> simp [OptionSameCrossingComponent]
  | some x =>
    dsimp only; cases b
    · simp only [OptionSameCrossingComponent, Bool.false_eq_true, ↓reduceIte, true_and]
      split_ifs <;> rfl
    · simp [OptionSameCrossingComponent]

theorem hasOddOverComponent_insertCircleClasp {n : ℕ} (D : PDCode n)
    (p : Fin (4 * n)) (b : Bool) :
    HasOddOverComponent (D.insertCircleClasp p b) ↔ HasOddOverComponent D := by
  refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨twoSuccInlInl x, ?_⟩⟩
  · rintro ⟨u, hu⟩
    rw [overMixedDegree_insertCircleClasp_proj] at hu
    cases hfu : circleClaspProj p u with
    | none => rw [hfu] at hu; cases b <;> simp at hu
    | some x =>
      rw [hfu] at hu; dsimp only at hu; refine ⟨x, ?_⟩
      split_ifs at hu with hp
      · rwa [Nat.add_mod_right] at hu
      · exact hu
  · rw [overMixedDegree_insertCircleClasp_proj, circleClaspProj_inl]; dsimp only
    split_ifs with hp
    · rwa [Nat.add_mod_right]
    · exact hx

private theorem sameCrossingComponent_disjointUnion_helper {n m : ℕ} (D : PDCode n) (E : PDCode m) :
    (∀ {x y : Fin (4 * n)},
      SameCrossingComponent (D.disjointUnion E) (disjointUnionHalfEdgeEquiv n m (.inl x))
        (disjointUnionHalfEdgeEquiv n m (.inl y)) ↔ SameCrossingComponent D x y) ∧
    (∀ {x y : Fin (4 * m)},
      SameCrossingComponent (D.disjointUnion E) (disjointUnionHalfEdgeEquiv n m (.inr x))
        (disjointUnionHalfEdgeEquiv n m (.inr y)) ↔ SameCrossingComponent E x y) ∧
    (∀ (x : Fin (4 * n)) (y : Fin (4 * m)), ¬ SameCrossingComponent (D.disjointUnion E)
        (disjointUnionHalfEdgeEquiv n m (.inl x)) (disjointUnionHalfEdgeEquiv n m (.inr y))) ∧
    (∀ (x : Fin (4 * m)) (y : Fin (4 * n)), ¬ SameCrossingComponent (D.disjointUnion E)
        (disjointUnionHalfEdgeEquiv n m (.inr x))
        (disjointUnionHalfEdgeEquiv n m (.inl y))) := by
  let e := disjointUnionHalfEdgeEquiv n m
  let R := SumRel (SameCrossingComponent D) (SameCrossingComponent E)
  have hR := equivalence_sumRel
    (equivalence_sameCrossingComponent D) (equivalence_sameCrossingComponent E)
  have hproj {x y : Fin (4 * (n + m))} (h : SameCrossingComponent (D.disjointUnion E) x y) :
      R (e.symm x) (e.symm y) :=
    sameCrossingComponent_of_proj_rel R hR e.symm
      (fun u ↦ by
        obtain ⟨z | w, rfl⟩ := e.surjective u <;> simp only [e, disjointUnion_edgePair_val,
          Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inl,
          Sum.map_inr, R, SumRel]
        · exact scc_edge_self D z
        · exact scc_edge_self E w)
      (fun u ↦ by
        obtain ⟨z | w, rfl⟩ := e.surjective u <;> simp only [e, crossingTurn_disjointUnion,
          Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inl,
          Sum.map_inr, R, SumRel]
        · exact scc_turn_self D z
        · exact scc_turn_self E w) h
  refine ⟨fun {x y} ↦ ⟨fun h ↦ by simpa only [e, Equiv.symm_apply_apply, R, SumRel] using hproj h,
      fun h ↦ sameCrossingComponent_of_proj (fun z ↦ e (.inl z))
        (fun z ↦ (scc_edge (by simp [e, disjointUnion_edgePair_val, Equiv.permCongr_apply])).symm)
        (fun z ↦ (scc_turn (by simp [e, crossingTurn_disjointUnion, Equiv.permCongr_apply])).symm)
        h⟩,
    fun {x y} ↦ ⟨fun h ↦ by simpa only [e, Equiv.symm_apply_apply, R, SumRel] using hproj h,
      fun h ↦ sameCrossingComponent_of_proj (fun w ↦ e (.inr w))
        (fun w ↦ (scc_edge (by simp [e, disjointUnion_edgePair_val, Equiv.permCongr_apply])).symm)
        (fun w ↦ (scc_turn (by simp [e, crossingTurn_disjointUnion, Equiv.permCongr_apply])).symm)
        h⟩,
    fun x y h ↦ by have hr := hproj h; simp [e, R, SumRel] at hr,
    fun x y h ↦ by have hr := hproj h; simp [e, R, SumRel] at hr⟩

@[simp] theorem overMixedDegree_disjointUnion_inl {n m : ℕ} (D : PDCode n) (E : PDCode m)
    (x : Fin (4 * n)) :
    overMixedDegree (D.disjointUnion E) (disjointUnionHalfEdgeEquiv n m (.inl x)) =
      overMixedDegree D x := by
  obtain ⟨hD, -, hdisj, -⟩ := sameCrossingComponent_disjointUnion_helper D E
  rw [overMixedDegree_def, overMixedDegree_def, Fin.sum_univ_add]
  conv_lhs => arg 2; rw [Finset.sum_eq_zero fun i _ ↦ by
    rw [crossing_disjointUnion_natAdd]
    exact ite_eq_right_iff.mpr fun hc ↦ False.elim (hdisj x _ hc.1)]
  rw [add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ite_one_zero_congr ?_
  rw [disjointUnion_overPair_castAdd, crossing_disjointUnion_castAdd,
    crossing_disjointUnion_castAdd, crossing_disjointUnion_castAdd]
  exact and_congr hD (not_congr hD)

@[simp] theorem overMixedDegree_disjointUnion_inr {n m : ℕ} (D : PDCode n) (E : PDCode m)
    (y : Fin (4 * m)) :
    overMixedDegree (D.disjointUnion E) (disjointUnionHalfEdgeEquiv n m (.inr y)) =
      overMixedDegree E y := by
  obtain ⟨-, hE, -, hdisj⟩ := sameCrossingComponent_disjointUnion_helper D E
  rw [overMixedDegree_def, overMixedDegree_def, Fin.sum_univ_add]
  conv_lhs => arg 1; rw [Finset.sum_eq_zero fun i _ ↦ by
    rw [crossing_disjointUnion_castAdd]
    exact ite_eq_right_iff.mpr fun hc ↦ False.elim (hdisj y _ hc.1)]
  rw [zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ite_one_zero_congr ?_
  rw [disjointUnion_overPair_natAdd, crossing_disjointUnion_natAdd,
    crossing_disjointUnion_natAdd, crossing_disjointUnion_natAdd]
  exact and_congr hE (not_congr hE)

theorem hasOddOverComponent_disjointUnion {n m : ℕ} (D : PDCode n) (E : PDCode m) :
    HasOddOverComponent (D.disjointUnion E) ↔
      HasOddOverComponent D ∨ HasOddOverComponent E := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, ?_⟩
  · obtain ⟨x | y, rfl⟩ := (disjointUnionHalfEdgeEquiv n m).surjective u
    · exact Or.inl ⟨x, by rwa [overMixedDegree_disjointUnion_inl] at hu⟩
    · exact Or.inr ⟨y, by rwa [overMixedDegree_disjointUnion_inr] at hu⟩
  · rintro (⟨x, hx⟩ | ⟨y, hy⟩)
    · exact ⟨disjointUnionHalfEdgeEquiv n m (.inl x), by rwa [overMixedDegree_disjointUnion_inl]⟩
    · exact ⟨disjointUnionHalfEdgeEquiv n m (.inr y), by rwa [overMixedDegree_disjointUnion_inr]⟩

theorem overMixedDegree_twoCircleClasp (b : Bool) (u : Fin (4 * 2)) :
    overMixedDegree (twoCircleClasp b) u = 0 ∨ overMixedDegree (twoCircleClasp b) u = 2 := by
  let E := twoCircleClasp b
  have hhalf : E.halfEdge = 1 := twoCircleClasp_halfEdge b
  let f : Fin (4 * 2) → Bool := fun v ↦
    let p := (crossingSlotEquiv 2).symm v
    decide ((p.1 = 0 ∧ (p.2 = 1 ∨ p.2 = 3)) ∨ (p.1 = 1 ∧ (p.2 = 0 ∨ p.2 = 2)))
  have hproj {x y : Fin (4 * 2)} (h : SameCrossingComponent E x y) : f x = f y :=
    sameCrossingComponent_of_proj_rel (fun a c : Bool ↦ a = c)
      ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ f
      (fun v ↦ by
        obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv 2).surjective v
        simp only [E, twoCircleClasp_edgePair_val, Equiv.permCongr_apply, Equiv.symm_apply_apply,
          Equiv.prodCongr_apply, Prod.map_apply, Fin.revPerm_apply, f]
        fin_cases i <;> fin_cases s <;> decide)
      (fun v ↦ by
        obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv 2).surjective v
        have ht : E.crossingTurn (crossingSlotEquiv 2 (i, s)) =
            crossingSlotEquiv 2 (i, oppositeCrossingSlot s) := by
          simpa [hhalf, Perm.one_apply] using E.crossingTurn_crossing i s
        rw [ht]; simp only [oppositeCrossingSlot_apply, f, Equiv.symm_apply_apply]
        fin_cases i <;> fin_cases s <;> decide) h
  have hcomp : ∀ x : Fin (4 * 2),
      (f x = false → SameCrossingComponent E x (E.crossing 0 0)) ∧
        (f x = true → SameCrossingComponent E x (E.crossing 0 1)) := by
    intro x; obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv 2).surjective x
    have hc (j : Fin 2) (t : Fin 4) : crossingSlotEquiv 2 (j, t) = E.crossing j t := by
      simp [crossing_apply, hhalf]
    have hfc (j : Fin 2) (t : Fin 4) : f (E.crossing j t) =
        decide ((j = 0 ∧ (t = 1 ∨ t = 3)) ∨ (j = 1 ∧ (t = 0 ∨ t = 2))) := by
      simp [f, crossing_apply, hhalf]
    have ht0 := (scc_crossing_opp E 0 0 2).symm
    have he13 : SameCrossingComponent E (E.crossing 1 3) (E.crossing 0 0) :=
      (scc_edge (by simp [E, crossing_apply, Equiv.permCongr_apply])).symm
    have ht11 := (scc_crossing_opp E 1 1 3).trans he13
    have ht03 := (scc_crossing_opp E 0 1 3).symm
    have he12 : SameCrossingComponent E (E.crossing 1 2) (E.crossing 0 1) :=
      (scc_edge (by simp [E, crossing_apply, Equiv.permCongr_apply])).symm
    have ht10 := (scc_crossing_opp E 1 0 2).trans he12
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases fin4_cases s with rfl | rfl | rfl | rfl <;>
      rw [hc, hfc] <;> refine ⟨fun hf ↦ ?_, fun ht ↦ ?_⟩ <;>
      first | exact absurd hf (by decide) | exact absurd ht (by decide) | exact .refl _ _ |
        exact ht0 | exact he13 | exact ht11 | exact ht03 | exact he12 | exact ht10
  have hsame (x y : Fin (4 * 2)) : SameCrossingComponent E x y ↔ f x = f y := by
    refine ⟨hproj, fun hxy ↦ ?_⟩; cases hfx : f x
    · exact (hcomp x).1 hfx |>.trans ((hcomp y).1 (hxy.symm.trans hfx)).symm
    · exact (hcomp x).2 hfx |>.trans ((hcomp y).2 (hxy.symm.trans hfx)).symm
  have ha (i : Fin 2) :
      (SameCrossingComponent E u (E.crossing i (if E.overPair i then 1 else 0)) ∧
        ¬ SameCrossingComponent E (E.crossing i 0) (E.crossing i 1)) ↔ f u = b := by
    have hmix : ¬ SameCrossingComponent E (E.crossing i 0) (E.crossing i 1) := by
      rw [hsame]; fin_cases i <;> simp [crossing_apply, hhalf, f]
    have hov : f (E.crossing i (if E.overPair i then 1 else 0)) = b := by
      rw [show E.overPair i = ![b, !b] i from twoCircleClasp_overPair b i]
      fin_cases i <;> cases b <;> simp [crossing_apply, hhalf, f]
    rw [and_iff_left hmix, hsame, hov]
  change overMixedDegree E u = 0 ∨ overMixedDegree E u = 2
  rw [overMixedDegree_def, Fin.sum_univ_two, ite_one_zero_congr (ha 0), ite_one_zero_congr (ha 1)]
  by_cases hfb : f u = b <;> simp [hfb]

theorem hasOddOverComponent_adjoinTwoCircleClasp {n : ℕ} (D : PDCode n) (b : Bool) :
    HasOddOverComponent (D.adjoinTwoCircleClasp b) ↔ HasOddOverComponent D := by
  rw [adjoinTwoCircleClasp_def, hasOddOverComponent_disjointUnion]
  have htwo : ¬ HasOddOverComponent (twoCircleClasp b) := fun ⟨u, hu⟩ ↦ by
    rcases overMixedDegree_twoCircleClasp b u with h0 | h2 <;> omega
  simp [htwo]

/-! ### Reidemeister III, generalized Reidemeister, $H(2)$, and forbidden moves -/

@[simp] theorem overMixedDegree_reidemeisterThree {n : ℕ} (D : PDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangle c) (x : Fin (4 * n)) :
    overMixedDegree (D.reidemeisterThree c) (D.reidemeisterThreePerm c x) =
      overMixedDegree D x := by
  set π := D.reidemeisterThreePerm c
  have hsame := scc_iff_of_perm_transport π (reidemeisterThree_halfEdge D c)
    (D.reidemeisterThreePerm_crossingTurn c) (D.reidemeisterThree_edgePair_transport c)
  obtain ⟨ha, hb, hc⟩ := (hasReidemeisterThreeTriangleArcs_iff D c).mp h.arcs
  have ha' := (scc_crossing_opp D (c 0) 0 2).trans (scc_edge ha)
  have hb' := (scc_edge hb).trans (scc_crossing_opp D (c 2) 3 1)
  have hc' : SameCrossingComponent D (D.crossing (c 0) 1) (D.crossing (c 2) 0) := scc_edge hc
  have hc32 := (scc_crossing_opp D (c 0) 3 1).trans (hc'.trans (scc_crossing_opp D (c 2) 0 2))
  have h22 := scc_crossing_opp D (c 2) 2 0
  have h10 : c 1 ≠ c 0 := c.injective.ne (by decide)
  have h12 : c 1 ≠ c 2 := c.injective.ne (by decide)
  refine overMixedDegree_eq_of_perm_transport π (Equiv.swap (c 0) (c 2)) hsame
    (fun i ↦ reidemeisterThree_overPair D c i) (fun i s hs ↦ ?_) x
  by_cases hi : i ∈ Set.range c
  · obtain ⟨j, rfl⟩ := hi
    refine ⟨D.crossing (c (reidemeisterThreeSlots.symm (j, s)).1)
        (reidemeisterThreeSlots.symm (j, s)).2, ?_, ?_⟩
    · rw [reidemeisterThree_crossing, reidemeisterThreePerm_apply_crossing, Equiv.apply_symm_apply]
    · rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        rcases hs with rfl | rfl <;> rw [reidemeisterThreeSlots_symm_apply]
      · rw [Equiv.swap_apply_left]; exact hc32.trans h22
      · rw [Equiv.swap_apply_left]; exact hb'
      · rw [Equiv.swap_apply_of_ne_of_ne h10 h12]; exact ha'
      · rw [Equiv.swap_apply_of_ne_of_ne h10 h12]; exact hb'.symm
      · rw [Equiv.swap_apply_right]; exact ha'.symm
      · rw [Equiv.swap_apply_right]; exact h22.trans hc'.symm
  · refine ⟨D.crossing i s, ?_, ?_⟩
    · rw [reidemeisterThree_crossing, D.reidemeisterThreePerm_crossing_of_notMem c hi s]
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h0 ↦ hi ⟨0, h0.symm⟩) (fun h2 ↦ hi ⟨2, h2.symm⟩)]

theorem hasOddOverComponent_reidemeisterThree {n : ℕ} (D : PDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangle c) :
    HasOddOverComponent (D.reidemeisterThree c) ↔ HasOddOverComponent D :=
  hasOddOverComponent_iff_of_mod_two (D.reidemeisterThreePerm c).symm (D.reidemeisterThreePerm c)
    (fun u ↦ by conv_lhs => rw [← (D.reidemeisterThreePerm c).apply_symm_apply u,
      overMixedDegree_reidemeisterThree D c h])
    (fun x ↦ by rw [overMixedDegree_reidemeisterThree D c h])

/-- Every unoriented generalized Reidemeister move preserves `HasOddOverComponent`. -/
theorem IsVirtualReidemeisterMove.hasOddOverComponent_iff {x y : Σ n, PDCode n}
    (h : IsVirtualReidemeisterMove x y) :
    HasOddOverComponent x.2 ↔ HasOddOverComponent y.2 := by
  rcases h with ⟨D, half, cross⟩ | ⟨D, i⟩ | ⟨D, h, b⟩ | ⟨D, b⟩ |
    ⟨D, p, q, b, hqp, hqe⟩ | ⟨D, p, b⟩ | ⟨D, b⟩ | ⟨D, c, htri⟩ <;> dsimp only
  · exact (hasOddOverComponent_relabel D half cross).symm
  · exact (hasOddOverComponent_rotateCrossing D i).symm
  · exact (hasOddOverComponent_reidemeisterOne D h b).symm
  · rw [hasOddOverComponent_adjoinKink, hasOddOverComponent_adjoinCircle]
  · exact (hasOddOverComponent_insertClasp D p q b hqp hqe).symm
  · rw [hasOddOverComponent_insertCircleClasp, hasOddOverComponent_adjoinCircle]
  · rw [hasOddOverComponent_adjoinTwoCircleClasp, hasOddOverComponent_adjoinCircle,
      hasOddOverComponent_adjoinCircle]
  · exact (hasOddOverComponent_reidemeisterThree D c htri).symm

/-- Every component-count-preserving unoriented $H(2)$-move preserves `overMixedDegree`
identically at every half-edge. -/
theorem IsHmMove.overMixedDegree_eq_of_two {n : ℕ} {D D' : PDCode n}
    (h : IsHmMove 2 ⟨n, D⟩ ⟨n, D'⟩) (x : Fin (4 * n)) :
    overMixedDegree D' x = overMixedDegree D x := by
  have hhalf := h.halfEdge_eq
  have hover := h.overPair_eq
  have hsame := h.sameCrossingComponent_eq_of_two
  rw [overMixedDegree_def, overMixedDegree_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [crossing_apply, hhalf, hover, hsame]

/-- Every component-count-preserving unoriented $H(2)$-move preserves `HasOddOverComponent`. -/
theorem IsHmMove.hasOddOverComponent_iff_of_two {n : ℕ} {D D' : PDCode n}
    (h : IsHmMove 2 ⟨n, D⟩ ⟨n, D'⟩) :
    HasOddOverComponent D' ↔ HasOddOverComponent D := by
  simp only [hasOddOverComponent_def, h.overMixedDegree_eq_of_two]

/-- Transport of `overMixedDegree` under an unoriented forbidden move along `c` when both crossings
share the same `overPair` value (`D.overPair (c 0) = D.overPair (c 1)`). -/
theorem overMixedDegree_forbiddenMove {n : ℕ} (D : PDCode n) (c : Fin 2 ↪ Fin n)
    (harc : D.edgePair.val (D.crossing (c 0) 2) = D.crossing (c 1) 0)
    (ho_eq : D.overPair (c 0) = D.overPair (c 1)) (x : Fin (4 * n)) :
    overMixedDegree (forbiddenMove D c) (forbiddenMovePerm D c x) = overMixedDegree D x := by
  let E := forbiddenMove D c
  let π := forbiddenMovePerm D c
  have hsame := scc_iff_of_perm_transport π (forbiddenMove_halfEdge D c)
    (permCongr_crossingTurn_forbiddenMovePerm D c) (fun z ↦ by
      have he : E.edgePair.val = π.permCongr D.edgePair.val := by
        rw [show E.edgePair = PerfectMatching.congr π D.edgePair from forbiddenMove_edgePair D c,
          PerfectMatching.congr_val]
      rw [he, Equiv.permCongr_apply, Equiv.symm_apply_apply])
  have h01 := (scc_crossing_opp D (c 0) 0 2).trans (scc_edge harc)
  refine overMixedDegree_eq_of_perm_transport π (Equiv.swap (c 0) (c 1)) hsame
    (fun i ↦ by
      rw [forbiddenMove_overPair]
      by_cases hi0 : i = c 0
      · subst hi0; rw [Equiv.swap_apply_left]; exact ho_eq
      · by_cases hi1 : i = c 1
        · subst hi1; rw [Equiv.swap_apply_right]; exact ho_eq.symm
        · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1])
    (fun i s hs ↦ ?_) x
  rw [show E.crossing i s = D.crossing i s by simp [E, crossing_apply]]
  by_cases hi0 : i = c 0
  · subst hi0; rw [Equiv.swap_apply_left]; rcases hs with rfl | rfl
    · exact ⟨D.crossing (c 0) 0, (forbiddenMovePerm_apply_c0_zero D c).symm, h01⟩
    · exact ⟨D.crossing (c 1) 1, (forbiddenMovePerm_apply_c1_one D c).symm, .refl _ _⟩
  · by_cases hi1 : i = c 1
    · subst hi1; rw [Equiv.swap_apply_right]; rcases hs with rfl | rfl
      · exact ⟨D.crossing (c 1) 0, (forbiddenMovePerm_apply_c1_zero D c).symm, h01.symm⟩
      · exact ⟨D.crossing (c 0) 1, (forbiddenMovePerm_apply_c0_one D c).symm, .refl _ _⟩
    · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
      exact ⟨D.crossing i s, (forbiddenMovePerm_apply_of_ne_idx D c hi0 hi1 s).symm, .refl _ _⟩

/-- An unoriented forbidden move along `c` with `D.overPair (c 0) = D.overPair (c 1)` preserves
`HasOddOverComponent`. -/
theorem hasOddOverComponent_forbiddenMove {n : ℕ} (D : PDCode n) (c : Fin 2 ↪ Fin n)
    (harc : D.edgePair.val (D.crossing (c 0) 2) = D.crossing (c 1) 0)
    (ho_eq : D.overPair (c 0) = D.overPair (c 1)) :
    HasOddOverComponent (forbiddenMove D c) ↔ HasOddOverComponent D :=
  hasOddOverComponent_iff_of_mod_two (forbiddenMovePerm D c).symm (forbiddenMovePerm D c)
    (fun u ↦ by conv_lhs => rw [← (forbiddenMovePerm D c).apply_symm_apply u,
      overMixedDegree_forbiddenMove D c harc ho_eq])
    (fun x ↦ by rw [overMixedDegree_forbiddenMove D c harc ho_eq])

private theorem eqvGen_iff_of_rel {α : Type*} {R : α → α → Prop} {P : α → Prop}
    {a b : α} (h : Relation.EqvGen R a b) (hR : ∀ a b, R a b → (P a ↔ P b)) : P a ↔ P b := by
  induction h with
  | rel _ _ hr => exact hR _ _ hr
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Exact $m = 2$ parity invariant of unoriented $H(2)$-equivalence**: `VirtualHmEquiv 2 D D'`
preserves `HasOddOverComponent`. -/
theorem VirtualHmEquiv.hasOddOverComponent_iff_of_two {n m : ℕ}
    {D : PDCode n} {D' : PDCode m} (h : VirtualHmEquiv 2 D D') :
    HasOddOverComponent D ↔ HasOddOverComponent D' :=
  eqvGen_iff_of_rel (P := fun x : Σ k, PDCode k ↦ HasOddOverComponent x.2)
    (by rw [virtualHmEquiv_def] at h; exact h) (by
    rintro ⟨k, A⟩ ⟨l, B⟩ (hvr | hhm)
    · exact hvr.hasOddOverComponent_iff
    · have hce : k = l := hhm.crossing_eq; subst hce
      exact hhm.hasOddOverComponent_iff_of_two.symm)

end Unoriented

/-! ### Oriented and welded $H(2)$-invariance and Theorem 2.3 $CF$-move refutation -/

namespace Oriented

open TauCeti.OrientedPDCode Unoriented

/-- Every forbidden over-move $F_O$ preserves `HasOddOverComponent`. -/
theorem IsForbiddenOverMove.hasOddOverComponent_iff {n : ℕ} {D D' : OrientedPDCode n}
    (h : IsForbiddenOverMove D D') :
    HasOddOverComponent D'.toPDCode ↔ HasOddOverComponent D.toPDCode := by
  rw [isForbiddenOverMove_def] at h
  rcases h with ⟨c, harc, ho₀, ho₁, rfl⟩; rw [toPDCode_forbiddenMove]
  exact Unoriented.hasOddOverComponent_forbiddenMove D.toPDCode c harc (ho₀.trans ho₁.symm)

/-- Every forbidden under-move $F_U$ preserves `HasOddOverComponent`. -/
theorem IsForbiddenUnderMove.hasOddOverComponent_iff {n : ℕ} {D D' : OrientedPDCode n}
    (h : IsForbiddenUnderMove D D') :
    HasOddOverComponent D'.toPDCode ↔ HasOddOverComponent D.toPDCode := by
  rw [isForbiddenUnderMove_def] at h
  rcases h with ⟨c, harc, ho₀, ho₁, rfl⟩; rw [toPDCode_forbiddenMove]
  exact Unoriented.hasOddOverComponent_forbiddenMove D.toPDCode c harc (ho₀.trans ho₁.symm)

/-- Every welded Reidemeister move preserves `HasOddOverComponent`. -/
theorem IsWeldedReidemeisterMove.hasOddOverComponent_iff {x y : Σ n, OrientedPDCode n}
    (h : IsWeldedReidemeisterMove x y) :
    HasOddOverComponent x.2.toPDCode ↔ HasOddOverComponent y.2.toPDCode := by
  rw [isWeldedReidemeisterMove_def] at h
  rcases h with hvr | ⟨n, D, D', rfl, rfl, hfo⟩
  · exact hvr.toPDCode.hasOddOverComponent_iff
  · exact hfo.hasOddOverComponent_iff.symm

/-- **Exact $m = 2$ parity invariant of oriented $H(2)$-equivalence**:
`Oriented.VirtualHmEquiv 2 D D'` preserves `HasOddOverComponent`. -/
theorem VirtualHmEquiv.hasOddOverComponent_iff_of_two {n m : ℕ}
    {D : OrientedPDCode n} {D' : OrientedPDCode m} (h : VirtualHmEquiv 2 D D') :
    HasOddOverComponent D.toPDCode ↔ HasOddOverComponent D'.toPDCode :=
  h.toPDCode.hasOddOverComponent_iff_of_two

/-- **Exact $m = 2$ parity invariant of welded $H(2)$-equivalence**:
`Oriented.WeldedHmEquiv 2 D D'` preserves `HasOddOverComponent`. -/
theorem WeldedHmEquiv.hasOddOverComponent_iff_of_two {n m : ℕ}
    {D : OrientedPDCode n} {D' : OrientedPDCode m} (h : WeldedHmEquiv 2 D D') :
    HasOddOverComponent D.toPDCode ↔ HasOddOverComponent D'.toPDCode :=
  eqvGen_iff_of_rel (P := fun x : Σ k, OrientedPDCode k ↦ HasOddOverComponent x.2.toPDCode)
    (by rw [weldedHmEquiv_def] at h; exact h) (by
    rintro ⟨k, A⟩ ⟨l, B⟩ (hw | hhm)
    · exact hw.hasOddOverComponent_iff
    · have hce : k = l := hhm.crossing_eq; subst hce
      exact hhm.toPDCode.hasOddOverComponent_iff_of_two.symm)

/-! ### Explicit 3-component 2-crossing link counterexample refuting Theorem 2.3 at $n = 2$ -/

private theorem fin8_cases (x : Fin 8) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
  fin_cases x <;> simp

private def cfEdgeMatching : PerfectMatching (Fin (4 * 2)) :=
  PerfectMatching.ofInvolutive (f := ![6, 3, 4, 1, 2, 7, 0, 5])
    (fun x ↦ by fin_cases x <;> decide) (fun x ↦ by fin_cases x <;> decide)

private theorem cfEdgeMatching_val (x : Fin (4 * 2)) :
    cfEdgeMatching.val x = (![6, 3, 4, 1, 2, 7, 0, 5] : Fin 8 → Fin 8) x :=
  PerfectMatching.ofInvolutive_apply _ _ x

/-- Explicit 3-component 2-crossing oriented virtual link diagram witnessing the failure of
$CF$-move realization in `VirtualHmEquiv 2` and `WeldedHmEquiv 2`: component `{0, 2, 4, 6}`
passes over component `{1, 3}` at crossing `0` and over component `{5, 7}` at crossing `1`, so
its component over-mixed degrees are `(2, 0, 0)`. -/
def cfRefutationDiagram : OrientedPDCode 2 where
  toPDCode :=
    { halfEdge := 1
      edgePair := cfEdgeMatching
      crossinglessComponentCount := 0
      overPair := fun _ ↦ false }
  orientation x := decide (2 ≤ x.val % 4)
  orientation_edgePair x := by rw [cfEdgeMatching_val]; fin_cases x <;> decide
  orientation_oppositeCrossingSlot i s := by
    simp only [Perm.one_apply, PDCode.crossingSlotEquiv_apply_val,
      PDCode.oppositeCrossingSlot_apply]
    fin_cases i <;> fin_cases s <;> decide
  crossinglessComponents := 0
  card_crossinglessComponents := rfl

private theorem cfRefutationDiagram_halfEdge : cfRefutationDiagram.halfEdge = 1 := rfl

private theorem cfRefutationDiagram_edgePair (x : Fin 8) :
    cfRefutationDiagram.edgePair.val x = (![6, 3, 4, 1, 2, 7, 0, 5] : Fin 8 → Fin 8) x :=
  cfEdgeMatching_val x

private theorem cfRefutationDiagram_crossing (i : Fin 2) (s : Fin 4) :
    cfRefutationDiagram.crossing i s = ⟨s.val + 4 * i.val, by omega⟩ :=
  Fin.ext (by
    rw [PDCode.crossing_apply, cfRefutationDiagram_halfEdge, Perm.one_apply,
      PDCode.crossingSlotEquiv_apply_val])

private theorem cfRefutationDiagram_overPair (i : Fin 2) : cfRefutationDiagram.overPair i = false :=
  rfl

private theorem cfRefutationDiagram_crossingTurn (y : Fin 8) :
    cfRefutationDiagram.toPDCode.crossingTurn y =
      (![2, 3, 0, 1, 6, 7, 4, 5] : Fin 8 → Fin 8) y := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 2).surjective y
  have ht := cfRefutationDiagram.toPDCode.crossingTurn_crossing i s
  simp only [cfRefutationDiagram_halfEdge, Perm.one_apply, PDCode.oppositeCrossingSlot_apply] at ht
  rw [ht, cfRefutationDiagram_crossing,
    show PDCode.crossingSlotEquiv 2 (i, s) = ⟨s.val + 4 * i.val, by omega⟩ from
      Fin.ext (PDCode.crossingSlotEquiv_apply_val i s)]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases fin4_cases s with rfl | rfl | rfl | rfl <;> decide

private def cfCompId (x : Fin 8) : Fin 3 :=
  if x.val % 2 = 0 then 0 else if x.val < 4 then 1 else 2

private theorem sameCrossingComponent_cfRefutationDiagram_iff (x y : Fin 8) :
    SameCrossingComponent cfRefutationDiagram.toPDCode x y ↔ cfCompId x = cfCompId y := by
  let D := cfRefutationDiagram.toPDCode
  have hproj {a c : Fin 8} (h : SameCrossingComponent D a c) : cfCompId a = cfCompId c :=
    sameCrossingComponent_of_proj_rel (fun p q : Fin 3 ↦ p = q)
      ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ cfCompId
      (fun u ↦ by rw [cfRefutationDiagram_edgePair]; fin_cases u <;> decide)
      (fun u ↦ by rw [cfRefutationDiagram_crossingTurn]; fin_cases u <;> decide) h
  have h20 : SameCrossingComponent D 2 0 :=
    (scc_turn (by rw [cfRefutationDiagram_crossingTurn]; decide)).symm
  have hrep : ∀ a : Fin 8, (cfCompId a = 0 → SameCrossingComponent D a 0) ∧
      (cfCompId a = 1 → SameCrossingComponent D a 1) ∧
      (cfCompId a = 2 → SameCrossingComponent D a 5) := fun a ↦ by
    rcases fin8_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩ <;>
      first | exact absurd h0 (by decide) | exact absurd h1 (by decide) |
        exact absurd h2 (by decide) | exact .refl _ _ | exact h20 |
        exact (scc_edge (by rw [cfRefutationDiagram_edgePair]; decide)).symm.trans h20 |
        exact (scc_edge (by rw [cfRefutationDiagram_edgePair]; decide)).symm
  have hcx : ∀ z : Fin 8, cfCompId z = 0 ∨ cfCompId z = 1 ∨ cfCompId z = 2 := by decide
  refine ⟨hproj, fun hxy ↦ ?_⟩
  rcases hcx x with hx | hx | hx <;>
    [exact (hrep x).1 hx |>.trans ((hrep y).1 (hxy.symm.trans hx)).symm;
     exact (hrep x).2.1 hx |>.trans ((hrep y).2.1 (hxy.symm.trans hx)).symm;
     exact (hrep x).2.2 hx |>.trans ((hrep y).2.2 (hxy.symm.trans hx)).symm]

/-- `cfRefutationDiagram` has `3` link components (corresponding to outgoing half-edge cycles
`{2, 6}`, `{3}`, and `{7}`). -/
theorem cfRefutationDiagram_componentCount : cfRefutationDiagram.componentCount = 3 := by
  let D := cfRefutationDiagram
  have hori_val (x : Fin 8) : D.orientation x = decide (2 ≤ x.val % 4) := rfl
  have hstep (u : {x : Fin 8 // D.orientation x = true}) :
      (D.componentPermOutgoing u).val = D.toPDCode.crossingTurn (D.edgePair.val u.val) :=
    (congrArg Subtype.val (D.componentPermOutgoing_apply u)).trans
      (PDCode.componentPerm_apply D.toPDCode u.val)
  have h2_6 : D.componentPermOutgoing ⟨2, by decide⟩ = ⟨6, by decide⟩ := Subtype.ext (by
    rw [hstep]; change D.toPDCode.crossingTurn (D.edgePair.val 2) = 6
    rw [cfRefutationDiagram_edgePair, cfRefutationDiagram_crossingTurn]; decide)
  let idx : Fin 8 → Fin 3 := fun x ↦ if x = 2 ∨ x = 6 then 0 else if x = 3 then 1 else 2
  have hidx_step (u : {x : Fin 8 // D.orientation x = true}) :
      idx (D.componentPermOutgoing u).val = idx u.val := by
    rcases u with ⟨u, hu⟩; rw [hori_val] at hu
    rw [hstep, cfRefutationDiagram_edgePair, cfRefutationDiagram_crossingTurn]
    fin_cases u <;> dsimp only <;> revert hu <;> decide
  let e : Quotient (SameCycle.setoid D.componentPermOutgoing) ≃ Fin 3 :=
    { toFun := Quotient.lift (fun u ↦ idx u.val) (fun a b hab ↦
        sameCycle_of_rel_step D.componentPermOutgoing (fun p q : Fin 3 ↦ p = q)
          ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
          (fun u ↦ idx u.val) hidx_step hab)
      invFun := ![⟦⟨2, by decide⟩⟧, ⟦⟨3, by decide⟩⟧, ⟦⟨7, by decide⟩⟧]
      left_inv := fun q ↦ Quotient.inductionOn q fun ⟨y, hy⟩ ↦ by
        rw [hori_val] at hy
        rcases fin8_cases y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd hy (by decide) | rfl | exact Quotient.sound ⟨1, by simp [h2_6]⟩
      right_inv := fun k ↦ by fin_cases k <;> rfl }
  have hcl : D.toPDCode.crossinglessComponentCount = 0 := rfl
  rw [PDCode.componentCount_eq, hcl, add_zero, ← D.orbitCount_componentPermOutgoing,
    orbitCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- On `cfRefutationDiagram`, the three components have over-mixed degrees `(2, 0, 0)`, so every
component has even over-mixed degree. -/
theorem not_hasOddOverComponent_cfRefutationDiagram :
    ¬ HasOddOverComponent cfRefutationDiagram.toPDCode := by
  rintro ⟨x, hx⟩
  rw [overMixedDegree_def, Fin.sum_univ_two] at hx
  simp only [cfRefutationDiagram_overPair, Bool.false_eq_true, ↓reduceIte,
    sameCrossingComponent_cfRefutationDiagram_iff, cfRefutationDiagram_crossing] at hx
  fin_cases x <;> revert hx <;> decide

/-- Target diagram obtained from `cfRefutationDiagram` by a single $CF$-move along crossings
`(0, 1)`. Its component over-mixed degrees become `(0, 1, 1)`. -/
def cfRefutationTarget : OrientedPDCode 2 :=
  toggleOverPair
    (toggleOverPair (forbiddenMove cfRefutationDiagram (Function.Embedding.refl _)) 0) 1

/-- Defining formula for `Oriented.cfRefutationTarget`. -/
theorem cfRefutationTarget_def :
    cfRefutationTarget =
      toggleOverPair
        (toggleOverPair (forbiddenMove cfRefutationDiagram (Function.Embedding.refl _)) 0) 1 := by
  unfold cfRefutationTarget; rfl

/-- `cfRefutationDiagram` and `cfRefutationTarget` are related by `IsCFMove`. -/
theorem isCFMove_cfRefutationDiagram_cfRefutationTarget :
    IsCFMove cfRefutationDiagram cfRefutationTarget := by
  refine (isCFMove_def _ _).mpr ⟨Function.Embedding.refl _, ?_, rfl, cfRefutationTarget_def⟩
  rw [cfRefutationDiagram_crossing, cfRefutationDiagram_crossing, cfRefutationDiagram_edgePair]
  decide

/-- `cfRefutationDiagram` and `cfRefutationTarget` are distinct (`overPair 0` is `false` vs
`true`). -/
theorem cfRefutationDiagram_ne_cfRefutationTarget : cfRefutationDiagram ≠ cfRefutationTarget := by
  intro h
  have ho := congrArg (fun E ↦ E.overPair 0) h
  have ht : cfRefutationTarget.overPair 0 = true := by
    simp [cfRefutationTarget_def, cfRefutationDiagram_overPair]
  rw [cfRefutationDiagram_overPair, ht] at ho; exact absurd ho (by decide)

private theorem cf_forbiddenMovePerm_eq (y : Fin 8) :
    Unoriented.forbiddenMovePerm cfRefutationDiagram.toPDCode (Function.Embedding.refl _) y =
      ((Equiv.swap (1 : Fin 8) 5 * Equiv.swap 3 7 : Perm (Fin 8)) y) := by
  set D := cfRefutationDiagram.toPDCode
  set c : Fin 2 ↪ Fin 2 := Function.Embedding.refl _
  obtain ⟨⟨i, s⟩, rfl⟩ := ((PDCode.crossingSlotEquiv 2).trans D.halfEdge).surjective y
  simp only [Equiv.trans_apply, ← PDCode.crossing_apply]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
    [rw [show (0 : Fin 2) = c 0 from rfl]; rw [show (1 : Fin 2) = c 1 from rfl]] <;>
    rcases fin4_cases s with rfl | rfl | rfl | rfl <;>
    (first
    | rw [Unoriented.forbiddenMovePerm_apply_c0_zero D c]
    | rw [Unoriented.forbiddenMovePerm_apply_c0_one D c]
    | rw [Unoriented.forbiddenMovePerm_apply_c0_two D c]
    | rw [Unoriented.forbiddenMovePerm_apply_c0_three D c]
    | rw [Unoriented.forbiddenMovePerm_apply_c1_zero D c]
    | rw [Unoriented.forbiddenMovePerm_apply_c1_one D c]
    | rw [Unoriented.forbiddenMovePerm_apply_c1_two D c]
    | rw [Unoriented.forbiddenMovePerm_apply_c1_three D c]) <;>
    simp only [D, c, Function.Embedding.refl_apply, cfRefutationDiagram_crossing] <;> decide

private theorem cfRefutationTarget_toPDCode_edgePair :
    cfRefutationTarget.toPDCode.edgePair = cfRefutationDiagram.toPDCode.edgePair := by
  apply Subtype.ext; ext x
  let D := cfRefutationDiagram.toPDCode; let c : Fin 2 ↪ Fin 2 := Function.Embedding.refl _
  have hsymm : (Unoriented.forbiddenMovePerm D c).symm = Unoriented.forbiddenMovePerm D c :=
    inv_eq_iff_mul_eq_one.mpr (Unoriented.forbiddenMovePerm_mul_self D c)
  rw [cfRefutationTarget_def, toggleOverPair_edgePair, toggleOverPair_edgePair,
    toPDCode_forbiddenMove, Unoriented.forbiddenMove_edgePair, PerfectMatching.congr_val,
    Equiv.permCongr_apply, hsymm, cf_forbiddenMovePerm_eq, cf_forbiddenMovePerm_eq,
    cfRefutationDiagram_edgePair, cfRefutationDiagram_edgePair]
  fin_cases x <;> decide

private theorem sameCrossingComponent_cfRefutationTarget_iff (x y : Fin 8) :
    SameCrossingComponent cfRefutationTarget.toPDCode x y ↔
      SameCrossingComponent cfRefutationDiagram.toPDCode x y := by
  have hhalf : cfRefutationTarget.toPDCode.halfEdge = cfRefutationDiagram.toPDCode.halfEdge := by
    simp [cfRefutationTarget_def]
  have hedge := cfRefutationTarget_toPDCode_edgePair
  simp only [sameCrossingComponent_def, PDCode.componentPerm_def, PDCode.crossingTurn_def,
    hhalf, hedge]

/-- On `cfRefutationTarget`, component `{1, 3}` has over-mixed degree `1` (`overMixedDegree`
at `1` equals `1`), so `HasOddOverComponent cfRefutationTarget.toPDCode` holds. -/
theorem hasOddOverComponent_cfRefutationTarget :
    HasOddOverComponent cfRefutationTarget.toPDCode := by
  refine ⟨1, ?_⟩
  rw [overMixedDegree_def, Fin.sum_univ_two]
  have ho (i : Fin 2) : cfRefutationTarget.overPair i = true := by
    fin_cases i <;> simp [cfRefutationTarget_def, cfRefutationDiagram_overPair]
  have hhalf : cfRefutationTarget.toPDCode.halfEdge = 1 := by
    simp [cfRefutationTarget_def, cfRefutationDiagram_halfEdge]
  have hc (i : Fin 2) (s : Fin 4) :
      cfRefutationTarget.toPDCode.crossing i s = ⟨s.val + 4 * i.val, by omega⟩ :=
    Fin.ext (by
      rw [PDCode.crossing_apply, hhalf, Perm.one_apply, PDCode.crossingSlotEquiv_apply_val])
  simp only [ho, ↓reduceIte, sameCrossingComponent_cfRefutationTarget_iff,
    sameCrossingComponent_cfRefutationDiagram_iff, hc]
  decide

/-- **Refutation of Theorem 2.3 (`1_main.tex:229`) for $n = 2$ in `VirtualHmEquiv 2`**:
there exist 3-component 2-crossing diagrams `D ≠ D'` related by a single $CF$-move that are not
equivalent under generalized Reidemeister moves and component-count-preserving $H(2)$-moves. -/
theorem exists_isCFMove_not_virtualHmEquiv_two :
    ∃ D D' : OrientedPDCode 2,
      D.componentCount = 3 ∧ D ≠ D' ∧ IsCFMove D D' ∧ ¬ VirtualHmEquiv 2 D D' := by
  refine ⟨cfRefutationDiagram, cfRefutationTarget, cfRefutationDiagram_componentCount,
    cfRefutationDiagram_ne_cfRefutationTarget, isCFMove_cfRefutationDiagram_cfRefutationTarget,
    fun hrel ↦ not_hasOddOverComponent_cfRefutationDiagram
      ((VirtualHmEquiv.hasOddOverComponent_iff_of_two hrel).mpr
        hasOddOverComponent_cfRefutationTarget)⟩

/-- **Refutation of Theorem 2.3 (`1_main.tex:229`) for $n = 2$ in `WeldedHmEquiv 2`**:
there exist 3-component 2-crossing diagrams `D ≠ D'` related by a single $CF$-move that are not
equivalent even under welded Reidemeister moves (including $F_O$) and component-count-preserving
$H(2)$-moves. -/
theorem exists_isCFMove_not_weldedHmEquiv_two :
    ∃ D D' : OrientedPDCode 2,
      D.componentCount = 3 ∧ D ≠ D' ∧ IsCFMove D D' ∧ ¬ WeldedHmEquiv 2 D D' := by
  refine ⟨cfRefutationDiagram, cfRefutationTarget, cfRefutationDiagram_componentCount,
    cfRefutationDiagram_ne_cfRefutationTarget, isCFMove_cfRefutationDiagram_cfRefutationTarget,
    fun hrel ↦ not_hasOddOverComponent_cfRefutationDiagram
      ((WeldedHmEquiv.hasOddOverComponent_iff_of_two hrel).mpr
        hasOddOverComponent_cfRefutationTarget)⟩

end Oriented

end Papers.arxiv_2211_00459
