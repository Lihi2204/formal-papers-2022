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

public import Papers.arxiv_2211_00459.VirtualDiagram

/-!
# Crossing Changes, Forbidden Moves ($F_O$ and $F_U$), Welded Equivalence, and Oikawa's $CF$-Move

This module formalizes crossing changes, the two forbidden moves $F_O$ (forbidden over-move) and
$F_U$ (forbidden under-move) of virtual knot theory, welded Reidemeister equivalence (generalized
Reidemeister moves together with $F_O$), and Oikawa's $CF$-move on oriented virtual link diagrams.

## Main declarations

* `Oriented.toggleOverPair`, `Oriented.IsCrossingChange`, `Oriented.isCrossingChange_mk_iff`,
  `Oriented.CrossingChangeEquiv`, `Oriented.IsCrossingChange.componentCount_eq`: crossing change
  at a classical crossing and component-count invariance.
* `Unoriented.forbiddenMovePerm`, `Unoriented.forbiddenMove`, `Oriented.forbiddenMove`:
  local arc rewiring sliding a strand across a virtual crossing between two other strands.
* `Oriented.IsForbiddenOverMove` ($F_O$), `Oriented.IsForbiddenUnderMove` ($F_U$),
  `Oriented.IsForbiddenUnderMove.toIsForbiddenOverMove`,
  `Oriented.IsForbiddenUnderMove.exists_crossingChange_forbiddenOverMove`: the two forbidden
  moves, component-count invariance, and conjugation of $F_U$ to $F_O$ via crossing changes.
* `Oriented.IsWeldedReidemeisterMove`, `Oriented.WeldedReidemeisterEquiv`,
  `Oriented.VirtualReidemeisterEquiv.toWeldedReidemeisterEquiv`,
  `Oriented.WeldedReidemeisterEquiv.componentCount_eq`: welded Reidemeister equivalence.
* `Oriented.IsCFMove`, `Oriented.CFEquiv`, `Oriented.IsCFMove.componentCount_eq`,
  `Oriented.IsCFMove.exists_crossingChange_forbiddenOverMove`: Oikawa's $CF$-move, its
  decomposition into crossing changes and $F_O$, and component-count invariance.

## Source correspondence

* `arXiv:2211.00459v2`, Section 1 (p. 2): crossing change on virtual link diagrams
  (`Oriented.toggleOverPair`, `Oriented.IsCrossingChange`).
* `arXiv:2211.00459v2`, Section 2 (pp. 4–5): forbidden moves $F_O$ and $F_U$ and
  welded Reidemeister moves (`Oriented.IsForbiddenOverMove`, `Oriented.IsForbiddenUnderMove`,
  `Oriented.WeldedReidemeisterEquiv`).
* `arXiv:2211.00459v2`, Section 2 (pp. 5–6):
  conjugation of $F_U$ by crossing changes and Oikawa's $CF$-move
  (`Oriented.IsForbiddenUnderMove.exists_crossingChange_forbiddenOverMove`, `Oriented.IsCFMove`).
-/

public section

namespace Papers.arxiv_2211_00459

open TauCeti Equiv Equiv.Perm

namespace Unoriented

open TauCeti.PDCode

/-! ### Forbidden-move arc permutation on unoriented PD-codes -/

section ForbiddenUnoriented

variable {n : ℕ} (D : PDCode n) (c : Fin 2 ↪ Fin n)

/-- Local half-edge involution exchanging the two non-internal strands `(1, 3)` at crossings
`c 0` and `c 1` when a third strand `(0, 2)` slides across their virtual crossing. -/
def forbiddenMovePerm : Perm (Fin (4 * n)) :=
  Equiv.swap (D.crossing (c 0) 1) (D.crossing (c 1) 1) *
    Equiv.swap (D.crossing (c 0) 3) (D.crossing (c 1) 3)

private theorem crossing_ne_of_ne_idx {i j : Fin n} (hij : i ≠ j) (s t : Fin 4) :
    D.crossing i s ≠ D.crossing j t := by
  intro h
  rw [crossing_apply, crossing_apply] at h
  have h1 := (crossingSlotEquiv n).injective (D.halfEdge.injective h)
  exact hij (congrArg Prod.fst h1)

private theorem crossing_ne_of_ne_slot (i : Fin n) {s t : Fin 4} (hst : s ≠ t) :
    D.crossing i s ≠ D.crossing i t := by
  intro h
  rw [crossing_apply, crossing_apply] at h
  have h1 := (crossingSlotEquiv n).injective (D.halfEdge.injective h)
  exact hst (congrArg Prod.snd h1)

theorem forbiddenMovePerm_mul_self :
    forbiddenMovePerm D c * forbiddenMovePerm D c = 1 := by
  have hc01 : c 0 ≠ c 1 := c.injective.ne (by decide)
  have hdisj : Equiv.Perm.Disjoint
      (Equiv.swap (D.crossing (c 0) 1) (D.crossing (c 1) 1))
      (Equiv.swap (D.crossing (c 0) 3) (D.crossing (c 1) 3)) := by
    intro x
    by_cases h1 : x = D.crossing (c 0) 1
    · right; subst h1
      exact Equiv.swap_apply_of_ne_of_ne
        (crossing_ne_of_ne_slot D (c 0) (by decide))
        (crossing_ne_of_ne_idx D hc01 1 3)
    by_cases h2 : x = D.crossing (c 1) 1
    · right; subst h2
      exact Equiv.swap_apply_of_ne_of_ne
        (crossing_ne_of_ne_idx D hc01.symm 1 3)
        (crossing_ne_of_ne_slot D (c 1) (by decide))
    · left
      exact Equiv.swap_apply_of_ne_of_ne h1 h2
  rw [forbiddenMovePerm, mul_assoc,
    ← mul_assoc (Equiv.swap (D.crossing (c 0) 3) _) (Equiv.swap (D.crossing (c 0) 1) _),
    hdisj.commute.symm.eq, mul_assoc, Equiv.swap_mul_self, mul_one, Equiv.swap_mul_self]

theorem forbiddenMovePerm_apply_of_ne_idx {i : Fin n} (hi₀ : i ≠ c 0) (hi₁ : i ≠ c 1)
    (s : Fin 4) : forbiddenMovePerm D c (D.crossing i s) = D.crossing i s := by
  rw [forbiddenMovePerm, Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne_idx D hi₀ s 3)
      (crossing_ne_of_ne_idx D hi₁ s 3),
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne_idx D hi₀ s 1)
      (crossing_ne_of_ne_idx D hi₁ s 1)]

theorem forbiddenMovePerm_apply_c0_zero :
    forbiddenMovePerm D c (D.crossing (c 0) 0) = D.crossing (c 0) 0 := by
  have hc01 : c 0 ≠ c 1 := c.injective.ne (by decide)
  rw [forbiddenMovePerm, Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne_slot D (c 0) (by decide))
      (crossing_ne_of_ne_idx D hc01 0 3),
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne_slot D (c 0) (by decide))
      (crossing_ne_of_ne_idx D hc01 0 1)]

theorem forbiddenMovePerm_apply_c0_one :
    forbiddenMovePerm D c (D.crossing (c 0) 1) = D.crossing (c 1) 1 := by
  have hc01 : c 0 ≠ c 1 := c.injective.ne (by decide)
  rw [forbiddenMovePerm, Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne_slot D (c 0) (by decide))
      (crossing_ne_of_ne_idx D hc01 1 3),
    Equiv.swap_apply_left]

theorem forbiddenMovePerm_apply_c0_two :
    forbiddenMovePerm D c (D.crossing (c 0) 2) = D.crossing (c 0) 2 := by
  have hc01 : c 0 ≠ c 1 := c.injective.ne (by decide)
  rw [forbiddenMovePerm, Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne_slot D (c 0) (by decide))
      (crossing_ne_of_ne_idx D hc01 2 3),
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne_slot D (c 0) (by decide))
      (crossing_ne_of_ne_idx D hc01 2 1)]

theorem forbiddenMovePerm_apply_c0_three :
    forbiddenMovePerm D c (D.crossing (c 0) 3) = D.crossing (c 1) 3 := by
  have hc01 : c 0 ≠ c 1 := c.injective.ne (by decide)
  rw [forbiddenMovePerm, Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne_idx D hc01.symm 3 1)
      (crossing_ne_of_ne_slot D (c 1) (by decide))]

theorem forbiddenMovePerm_apply_c1_zero :
    forbiddenMovePerm D c (D.crossing (c 1) 0) = D.crossing (c 1) 0 := by
  have hc10 : c 1 ≠ c 0 := c.injective.ne (by decide)
  rw [forbiddenMovePerm, Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne_idx D hc10 0 3)
      (crossing_ne_of_ne_slot D (c 1) (by decide)),
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne_idx D hc10 0 1)
      (crossing_ne_of_ne_slot D (c 1) (by decide))]

theorem forbiddenMovePerm_apply_c1_one :
    forbiddenMovePerm D c (D.crossing (c 1) 1) = D.crossing (c 0) 1 := by
  have hc10 : c 1 ≠ c 0 := c.injective.ne (by decide)
  rw [forbiddenMovePerm, Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne_idx D hc10 1 3)
      (crossing_ne_of_ne_slot D (c 1) (by decide)),
    Equiv.swap_apply_right]

theorem forbiddenMovePerm_apply_c1_two :
    forbiddenMovePerm D c (D.crossing (c 1) 2) = D.crossing (c 1) 2 := by
  have hc10 : c 1 ≠ c 0 := c.injective.ne (by decide)
  rw [forbiddenMovePerm, Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne_idx D hc10 2 3)
      (crossing_ne_of_ne_slot D (c 1) (by decide)),
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne_idx D hc10 2 1)
      (crossing_ne_of_ne_slot D (c 1) (by decide))]

theorem forbiddenMovePerm_apply_c1_three :
    forbiddenMovePerm D c (D.crossing (c 1) 3) = D.crossing (c 0) 3 := by
  have hc10 : c 1 ≠ c 0 := c.injective.ne (by decide)
  rw [forbiddenMovePerm, Perm.mul_apply, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne_slot D (c 0) (by decide))
      (crossing_ne_of_ne_idx D hc10.symm 3 1)]

theorem permCongr_crossingTurn_forbiddenMovePerm :
    (forbiddenMovePerm D c).permCongr D.crossingTurn = D.crossingTurn := by
  have hsymm : (forbiddenMovePerm D c).symm = forbiddenMovePerm D c :=
    inv_eq_iff_mul_eq_one.mpr (forbiddenMovePerm_mul_self D c)
  ext x : 1
  obtain ⟨⟨i, s⟩, hxs⟩ := (crossingSlotEquiv n).surjective (D.halfEdge.symm x)
  have hx : x = D.crossing i s := by
    rw [crossing_apply, hxs, Equiv.apply_symm_apply]
  subst hx
  rw [permCongr_apply, hsymm]
  have hturn (j : Fin n) (t : Fin 4) :
      D.crossingTurn (D.crossing j t) = D.crossing j (oppositeCrossingSlot t) := by
    rw [crossing_apply, crossingTurn_crossing, crossing_apply]
  by_cases hi₀ : i = c 0
  · subst i
    rcases s with ⟨_ | _ | _ | _ | s, hs⟩
    · rw [show (⟨0, hs⟩ : Fin 4) = 0 from rfl, forbiddenMovePerm_apply_c0_zero, hturn,
        show oppositeCrossingSlot 0 = 2 from by simp [oppositeCrossingSlot_apply],
        forbiddenMovePerm_apply_c0_two]
    · rw [show (⟨0 + 1, hs⟩ : Fin 4) = 1 from rfl, forbiddenMovePerm_apply_c0_one, hturn,
        show oppositeCrossingSlot 1 = 3 from by simp [oppositeCrossingSlot_apply],
        forbiddenMovePerm_apply_c1_three, hturn,
        show oppositeCrossingSlot 1 = 3 from by simp [oppositeCrossingSlot_apply]]
    · rw [show (⟨0 + 1 + 1, hs⟩ : Fin 4) = 2 from rfl, forbiddenMovePerm_apply_c0_two, hturn,
        show oppositeCrossingSlot 2 = 0 from by simp [oppositeCrossingSlot_apply],
        forbiddenMovePerm_apply_c0_zero]
    · rw [show (⟨0 + 1 + 1 + 1, hs⟩ : Fin 4) = 3 from rfl, forbiddenMovePerm_apply_c0_three, hturn,
        show oppositeCrossingSlot 3 = 1 from by simp [oppositeCrossingSlot_apply],
        forbiddenMovePerm_apply_c1_one, hturn,
        show oppositeCrossingSlot 3 = 1 from by simp [oppositeCrossingSlot_apply]]
    · omega
  by_cases hi₁ : i = c 1
  · subst i
    rcases s with ⟨_ | _ | _ | _ | s, hs⟩
    · rw [show (⟨0, hs⟩ : Fin 4) = 0 from rfl, forbiddenMovePerm_apply_c1_zero, hturn,
        show oppositeCrossingSlot 0 = 2 from by simp [oppositeCrossingSlot_apply],
        forbiddenMovePerm_apply_c1_two]
    · rw [show (⟨0 + 1, hs⟩ : Fin 4) = 1 from rfl, forbiddenMovePerm_apply_c1_one, hturn,
        show oppositeCrossingSlot 1 = 3 from by simp [oppositeCrossingSlot_apply],
        forbiddenMovePerm_apply_c0_three, hturn,
        show oppositeCrossingSlot 1 = 3 from by simp [oppositeCrossingSlot_apply]]
    · rw [show (⟨0 + 1 + 1, hs⟩ : Fin 4) = 2 from rfl, forbiddenMovePerm_apply_c1_two, hturn,
        show oppositeCrossingSlot 2 = 0 from by simp [oppositeCrossingSlot_apply],
        forbiddenMovePerm_apply_c1_zero]
    · rw [show (⟨0 + 1 + 1 + 1, hs⟩ : Fin 4) = 3 from rfl, forbiddenMovePerm_apply_c1_three, hturn,
        show oppositeCrossingSlot 3 = 1 from by simp [oppositeCrossingSlot_apply],
        forbiddenMovePerm_apply_c0_one, hturn,
        show oppositeCrossingSlot 3 = 1 from by simp [oppositeCrossingSlot_apply]]
    · omega
  · rw [forbiddenMovePerm_apply_of_ne_idx D c hi₀ hi₁, hturn,
      forbiddenMovePerm_apply_of_ne_idx D c hi₀ hi₁]

/-- Unoriented PD-code obtained by applying a forbidden move along `c : Fin 2 ↪ Fin n`. -/
def forbiddenMove : PDCode n where
  halfEdge := D.halfEdge
  edgePair := PerfectMatching.congr (forbiddenMovePerm D c) D.edgePair
  crossinglessComponentCount := D.crossinglessComponentCount
  overPair := D.overPair

@[simp, grind =] theorem forbiddenMove_halfEdge : (forbiddenMove D c).halfEdge = D.halfEdge := (rfl)

@[simp, grind =] theorem forbiddenMove_edgePair :
    (forbiddenMove D c).edgePair = PerfectMatching.congr (forbiddenMovePerm D c) D.edgePair := (rfl)

@[simp, grind =] theorem forbiddenMove_crossinglessComponentCount :
    (forbiddenMove D c).crossinglessComponentCount = D.crossinglessComponentCount := (rfl)

@[simp, grind =] theorem forbiddenMove_overPair : (forbiddenMove D c).overPair = D.overPair := (rfl)

/-- Applying `forbiddenMove` twice along the same crossing pair recovers `D`. -/
@[simp] theorem forbiddenMove_forbiddenMove :
    forbiddenMove (forbiddenMove D c) c = D := by
  have hperm : forbiddenMovePerm (forbiddenMove D c) c = forbiddenMovePerm D c := by
    simp [forbiddenMovePerm, crossing_apply]
  have hsymm : (forbiddenMovePerm D c).symm = forbiddenMovePerm D c :=
    inv_eq_iff_mul_eq_one.mpr (forbiddenMovePerm_mul_self D c)
  refine PDCode.ext rfl ?_ rfl rfl
  apply Subtype.ext; ext x
  rw [forbiddenMove_edgePair, forbiddenMove_edgePair, hperm, PerfectMatching.congr_val,
    PerfectMatching.congr_val, Equiv.permCongr_apply, Equiv.permCongr_apply, hsymm,
    ← Perm.mul_apply, ← Perm.mul_apply (forbiddenMovePerm D c), forbiddenMovePerm_mul_self,
    Perm.one_apply, Perm.one_apply]

/-- Conjugating `D.componentPerm` by `forbiddenMovePerm D c` yields
`(forbiddenMove D c).componentPerm`. -/
theorem componentPerm_forbiddenMove :
    (forbiddenMove D c).componentPerm = (forbiddenMovePerm D c).permCongr D.componentPerm := by
  have hturn : (forbiddenMove D c).crossingTurn = D.crossingTurn := by
    rw [crossingTurn_def, crossingTurn_def, forbiddenMove_halfEdge]
  rw [PDCode.componentPerm_def, PDCode.componentPerm_def, Equiv.permCongr_mul,
    permCongr_crossingTurn_forbiddenMovePerm, hturn, forbiddenMove_edgePair,
    PerfectMatching.congr_val]

/-- The forbidden-move rewiring preserves `componentCount`. -/
@[simp] theorem componentCount_forbiddenMove :
    (forbiddenMove D c).componentCount = D.componentCount := by
  rw [PDCode.componentCount_eq, PDCode.componentCount_eq,
    PDCode.crossingComponentCount_def, PDCode.crossingComponentCount_def,
    componentPerm_forbiddenMove, Equiv.orbitCount_permCongr,
    forbiddenMove_crossinglessComponentCount]

end ForbiddenUnoriented

end Unoriented

/-! ### Crossing changes, forbidden moves $F_O$ and $F_U$, welded equivalence, and $CF$-moves -/

namespace Oriented

open TauCeti.OrientedPDCode Unoriented

/-- Flip the over/under strand choice at classical crossing `i : Fin n` (a **crossing change**). -/
def toggleOverPair {n : ℕ} (D : OrientedPDCode n) (i : Fin n) : OrientedPDCode n where
  toPDCode := ⟨D.halfEdge, D.edgePair, D.crossinglessComponentCount,
    Function.update D.overPair i (!D.overPair i)⟩
  orientation := D.orientation
  orientation_edgePair := D.orientation_edgePair
  orientation_oppositeCrossingSlot := D.orientation_oppositeCrossingSlot
  crossinglessComponents := D.crossinglessComponents
  card_crossinglessComponents := D.card_crossinglessComponents

@[simp, grind =] theorem toggleOverPair_halfEdge {n : ℕ} (D : OrientedPDCode n) (i : Fin n) :
    (toggleOverPair D i).halfEdge = D.halfEdge := (rfl)

@[simp, grind =] theorem toggleOverPair_edgePair {n : ℕ} (D : OrientedPDCode n) (i : Fin n) :
    (toggleOverPair D i).edgePair = D.edgePair := (rfl)

@[simp, grind =] theorem toggleOverPair_crossinglessComponentCount {n : ℕ}
    (D : OrientedPDCode n) (i : Fin n) :
    (toggleOverPair D i).crossinglessComponentCount = D.crossinglessComponentCount := (rfl)

@[simp, grind =] theorem toggleOverPair_overPair {n : ℕ} (D : OrientedPDCode n) (i : Fin n) :
    (toggleOverPair D i).overPair = Function.update D.overPair i (!D.overPair i) := (rfl)

@[simp, grind =] theorem toggleOverPair_orientation {n : ℕ} (D : OrientedPDCode n) (i : Fin n) :
    (toggleOverPair D i).orientation = D.orientation := (rfl)

@[simp, grind =] theorem toggleOverPair_crossinglessComponents {n : ℕ}
    (D : OrientedPDCode n) (i : Fin n) :
    (toggleOverPair D i).crossinglessComponents = D.crossinglessComponents := (rfl)

/-- A crossing change is an involution on oriented diagram codes. -/
@[simp] theorem toggleOverPair_toggleOverPair {n : ℕ} (D : OrientedPDCode n) (i : Fin n) :
    toggleOverPair (toggleOverPair D i) i = D := by
  apply OrientedPDCode.ext
  · refine PDCode.ext rfl rfl rfl (funext fun j ↦ ?_)
    by_cases hji : j = i
    · subst j; simp
    · simp [hji]
  · rfl
  · rfl

/-- Crossing changes commute at distinct crossings. -/
theorem toggleOverPair_comm {n : ℕ} (D : OrientedPDCode n) {i j : Fin n} (hij : i ≠ j) :
    toggleOverPair (toggleOverPair D i) j = toggleOverPair (toggleOverPair D j) i := by
  apply OrientedPDCode.ext
  · refine PDCode.ext rfl rfl rfl (funext fun k ↦ ?_)
    by_cases hki : k = i
    · subst k; simp [hij]
    · by_cases hkj : k = j
      · subst k; simp [Ne.symm hij]
      · simp [hki, hkj]
  · rfl
  · rfl

/-- A crossing change preserves `componentCount`. -/
@[simp] theorem componentCount_toggleOverPair {n : ℕ} (D : OrientedPDCode n) (i : Fin n) :
    (toggleOverPair D i).toPDCode.componentCount = D.toPDCode.componentCount := by
  rw [PDCode.componentCount_eq, PDCode.componentCount_eq,
    PDCode.crossingComponentCount_def, PDCode.crossingComponentCount_def,
    PDCode.componentPerm_def, PDCode.componentPerm_def,
    PDCode.crossingTurn_def, PDCode.crossingTurn_def]
  rfl

/-- Single crossing-change step between oriented virtual link diagrams. -/
def IsCrossingChange (x y : Σ n, OrientedPDCode n) : Prop :=
  ∃ (n : ℕ) (D : OrientedPDCode n) (i : Fin n),
    x = ⟨n, D⟩ ∧ y = ⟨n, toggleOverPair D i⟩

theorem isCrossingChange_def (x y : Σ n, OrientedPDCode n) :
    IsCrossingChange x y ↔
      ∃ (n : ℕ) (D : OrientedPDCode n) (i : Fin n),
        x = ⟨n, D⟩ ∧ y = ⟨n, toggleOverPair D i⟩ :=
  Iff.rfl

theorem isCrossingChange_mk_iff {n : ℕ} {D D' : OrientedPDCode n} :
    IsCrossingChange ⟨n, D⟩ ⟨n, D'⟩ ↔ ∃ i : Fin n, D' = toggleOverPair D i :=
  ⟨by rintro ⟨_, _, i, ⟨⟩, ⟨⟩⟩; exact ⟨i, rfl⟩,
    by rintro ⟨i, rfl⟩; exact ⟨n, D, i, rfl, rfl⟩⟩

@[symm] theorem IsCrossingChange.symm {x y : Σ n, OrientedPDCode n}
    (h : IsCrossingChange x y) : IsCrossingChange y x := by
  rcases h with ⟨n, D, i, rfl, rfl⟩
  exact ⟨n, toggleOverPair D i, i, rfl,
    congrArg (Sigma.mk n) (toggleOverPair_toggleOverPair D i).symm⟩

/-- Equivalence relation generated by generalized Reidemeister moves and crossing changes. -/
def CrossingChangeEquiv {n m : ℕ} (D : OrientedPDCode n) (D' : OrientedPDCode m) : Prop :=
  Relation.EqvGen (fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsCrossingChange x y) ⟨n, D⟩ ⟨m, D'⟩

theorem crossingChangeEquiv_def {n m : ℕ} (D : OrientedPDCode n) (D' : OrientedPDCode m) :
    CrossingChangeEquiv D D' ↔
      Relation.EqvGen (fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsCrossingChange x y)
        ⟨n, D⟩ ⟨m, D'⟩ :=
  Iff.rfl

/-- Every crossing change preserves `componentCount`. -/
theorem IsCrossingChange.componentCount_eq {x y : Σ n, OrientedPDCode n}
    (h : IsCrossingChange x y) :
    x.2.toPDCode.componentCount = y.2.toPDCode.componentCount := by
  rcases h with ⟨n, D, i, rfl, rfl⟩
  exact (componentCount_toggleOverPair D i).symm

namespace CrossingChangeEquiv

@[refl] theorem refl {n : ℕ} (D : OrientedPDCode n) : CrossingChangeEquiv D D :=
  Relation.EqvGen.refl _

@[symm] theorem symm {n m : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : CrossingChangeEquiv D D') : CrossingChangeEquiv D' D :=
  Relation.EqvGen.symm _ _ h

@[trans] theorem trans {n m k : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    {D'' : OrientedPDCode k} (h₁ : CrossingChangeEquiv D D')
    (h₂ : CrossingChangeEquiv D' D'') : CrossingChangeEquiv D D'' :=
  @Relation.EqvGen.trans _
    (fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsCrossingChange x y) _ _ _ h₁ h₂

theorem of_isCrossingChange {n : ℕ} {D D' : OrientedPDCode n}
    (h : IsCrossingChange ⟨n, D⟩ ⟨n, D'⟩) : CrossingChangeEquiv D D' :=
  Relation.EqvGen.rel _ _ (Or.inr h)

/-- Crossing-change equivalence preserves `componentCount`. -/
theorem componentCount_eq {n m : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : CrossingChangeEquiv D D') :
    D.toPDCode.componentCount = D'.toPDCode.componentCount := by
  suffices ∀ a b : Σ k, OrientedPDCode k,
      Relation.EqvGen (fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsCrossingChange x y) a b →
      a.2.toPDCode.componentCount = b.2.toPDCode.componentCount from this _ _ h
  intro a b hab
  induction hab with
  | rel _ _ hm =>
    rcases hm with hvr | hcc
    · exact hvr.componentCount_eq
    · exact hcc.componentCount_eq
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end CrossingChangeEquiv

theorem VirtualReidemeisterEquiv.toCrossingChangeEquiv {n m : ℕ} {D : OrientedPDCode n}
    {D' : OrientedPDCode m} (h : VirtualReidemeisterEquiv D D') : CrossingChangeEquiv D D' := by
  rw [virtualReidemeisterEquiv_def] at h
  suffices ∀ a b : Σ k, OrientedPDCode k, Relation.EqvGen IsVirtualReidemeisterMove a b →
      Relation.EqvGen (fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsCrossingChange x y) a b
    from this _ _ h
  intro a b hab
  induction hab with
  | rel _ _ hm => exact Relation.EqvGen.rel _ _ (Or.inl hm)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ =>
    exact @Relation.EqvGen.trans _
      (fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsCrossingChange x y) _ _ _ ih₁ ih₂

/-- Oriented PD-code obtained by applying the forbidden-move arc rewiring along `c : Fin 2 ↪ Fin n`,
transporting the orientation of each half-edge along the involutive local arc permutation
`forbiddenMovePerm D.toPDCode c`. -/
def forbiddenMove {n : ℕ} (D : OrientedPDCode n) (c : Fin 2 ↪ Fin n) :
    OrientedPDCode n where
  toPDCode := Unoriented.forbiddenMove D.toPDCode c
  orientation x := D.orientation (forbiddenMovePerm D.toPDCode c x)
  orientation_edgePair x := by
    have hsymm : (forbiddenMovePerm D.toPDCode c).symm = forbiddenMovePerm D.toPDCode c :=
      inv_eq_iff_mul_eq_one.mpr (forbiddenMovePerm_mul_self D.toPDCode c)
    simp only [Unoriented.forbiddenMove_edgePair, PerfectMatching.congr_val,
      Equiv.permCongr_apply, hsymm]
    rw [← Perm.mul_apply, forbiddenMovePerm_mul_self, Perm.one_apply, D.orientation_edgePair]
  orientation_oppositeCrossingSlot i slot := by
    have hsymm : (forbiddenMovePerm D.toPDCode c).symm = forbiddenMovePerm D.toPDCode c :=
      inv_eq_iff_mul_eq_one.mpr (forbiddenMovePerm_mul_self D.toPDCode c)
    have hturn (x : Fin (4 * n)) :
        forbiddenMovePerm D.toPDCode c (D.crossingTurn x) =
          D.crossingTurn (forbiddenMovePerm D.toPDCode c x) := by
      have h := permCongr_crossingTurn_forbiddenMovePerm D.toPDCode c
      calc forbiddenMovePerm D.toPDCode c (D.crossingTurn x)
          = (forbiddenMovePerm D.toPDCode c)
              ((forbiddenMovePerm D.toPDCode c).permCongr D.crossingTurn x) := by rw [h]
        _ = D.crossingTurn ((forbiddenMovePerm D.toPDCode c).symm x) := by
              rw [Equiv.permCongr_apply, ← Perm.mul_apply, forbiddenMovePerm_mul_self,
                Perm.one_apply]
        _ = D.crossingTurn (forbiddenMovePerm D.toPDCode c x) := by rw [hsymm]
    simp only [Unoriented.forbiddenMove_halfEdge, ← PDCode.crossing_apply]
    rw [← PDCode.crossingTurn_crossing, hturn, D.orientation_crossingTurn, PDCode.crossing_apply]
  crossinglessComponents := D.crossinglessComponents
  card_crossinglessComponents := D.card_crossinglessComponents

@[simp, grind =] theorem toPDCode_forbiddenMove {n : ℕ} (D : OrientedPDCode n) (c : Fin 2 ↪ Fin n) :
    (forbiddenMove D c).toPDCode = Unoriented.forbiddenMove D.toPDCode c := (rfl)

@[grind =] theorem forbiddenMove_halfEdge {n : ℕ} (D : OrientedPDCode n)
    (c : Fin 2 ↪ Fin n) : (forbiddenMove D c).halfEdge = D.halfEdge := (rfl)

@[grind =] theorem forbiddenMove_edgePair {n : ℕ} (D : OrientedPDCode n)
    (c : Fin 2 ↪ Fin n) :
    (forbiddenMove D c).edgePair =
      PerfectMatching.congr (forbiddenMovePerm D.toPDCode c) D.edgePair := (rfl)

@[grind =] theorem forbiddenMove_overPair {n : ℕ} (D : OrientedPDCode n)
    (c : Fin 2 ↪ Fin n) : (forbiddenMove D c).overPair = D.overPair := (rfl)

@[simp, grind =] theorem forbiddenMove_orientation {n : ℕ} (D : OrientedPDCode n)
    (c : Fin 2 ↪ Fin n) (x : Fin (4 * n)) :
    (forbiddenMove D c).orientation x = D.orientation (forbiddenMovePerm D.toPDCode c x) := (rfl)

@[simp, grind =] theorem forbiddenMove_crossinglessComponents {n : ℕ} (D : OrientedPDCode n)
    (c : Fin 2 ↪ Fin n) :
    (forbiddenMove D c).crossinglessComponents = D.crossinglessComponents := (rfl)

/-- Applying `Oriented.forbiddenMove` twice along the same crossing pair recovers `D`. -/
@[simp] theorem forbiddenMove_forbiddenMove {n : ℕ} (D : OrientedPDCode n) (c : Fin 2 ↪ Fin n) :
    forbiddenMove (forbiddenMove D c) c = D := by
  apply OrientedPDCode.ext
  · rw [toPDCode_forbiddenMove, toPDCode_forbiddenMove, Unoriented.forbiddenMove_forbiddenMove]
  · funext x
    have hperm :
        forbiddenMovePerm (forbiddenMove D c).toPDCode c = forbiddenMovePerm D.toPDCode c := by
      simp [forbiddenMovePerm, PDCode.crossing_apply]
    rw [forbiddenMove_orientation, forbiddenMove_orientation, hperm, ← Perm.mul_apply,
      forbiddenMovePerm_mul_self, Perm.one_apply]
  · rfl

theorem componentCount_forbiddenMove {n : ℕ} (D : OrientedPDCode n) (c : Fin 2 ↪ Fin n) :
    (forbiddenMove D c).toPDCode.componentCount = D.toPDCode.componentCount :=
  Unoriented.componentCount_forbiddenMove D.toPDCode c

/-- **Forbidden over-move ($F_O$)**: a strand traverses slots `(0, 2)` of `c 0` and `(0, 2)` of
`c 1` as the **over-strand** at both crossings (`overPair (c 0) = false` and
`overPair (c 1) = false`) and slides across the virtual crossing of the two under-strands. -/
def IsForbiddenOverMove {n : ℕ} (D D' : OrientedPDCode n) : Prop :=
  ∃ c : Fin 2 ↪ Fin n,
    D.edgePair.val (D.crossing (c 0) 2) = D.crossing (c 1) 0 ∧
    D.overPair (c 0) = false ∧ D.overPair (c 1) = false ∧
    D' = forbiddenMove D c

theorem isForbiddenOverMove_def {n : ℕ} (D D' : OrientedPDCode n) :
    IsForbiddenOverMove D D' ↔
      ∃ c : Fin 2 ↪ Fin n,
        D.edgePair.val (D.crossing (c 0) 2) = D.crossing (c 1) 0 ∧
        D.overPair (c 0) = false ∧ D.overPair (c 1) = false ∧
        D' = forbiddenMove D c :=
  Iff.rfl

/-- **Forbidden under-move ($F_U$)**: a strand traverses slots `(0, 2)` of `c 0` and `(0, 2)` of
`c 1` as the **under-strand** at both crossings (`overPair (c 0) = true` and
`overPair (c 1) = true`) and slides across the virtual crossing of the two over-strands. -/
def IsForbiddenUnderMove {n : ℕ} (D D' : OrientedPDCode n) : Prop :=
  ∃ c : Fin 2 ↪ Fin n,
    D.edgePair.val (D.crossing (c 0) 2) = D.crossing (c 1) 0 ∧
    D.overPair (c 0) = true ∧ D.overPair (c 1) = true ∧
    D' = forbiddenMove D c

theorem isForbiddenUnderMove_def {n : ℕ} (D D' : OrientedPDCode n) :
    IsForbiddenUnderMove D D' ↔
      ∃ c : Fin 2 ↪ Fin n,
        D.edgePair.val (D.crossing (c 0) 2) = D.crossing (c 1) 0 ∧
        D.overPair (c 0) = true ∧ D.overPair (c 1) = true ∧
        D' = forbiddenMove D c :=
  Iff.rfl

@[symm] theorem IsForbiddenOverMove.symm {n : ℕ} {D D' : OrientedPDCode n}
    (h : IsForbiddenOverMove D D') : IsForbiddenOverMove D' D := by
  rcases h with ⟨c, harc, ho₀, ho₁, rfl⟩
  have hsymm : (forbiddenMovePerm D.toPDCode c).symm = forbiddenMovePerm D.toPDCode c :=
    inv_eq_iff_mul_eq_one.mpr (forbiddenMovePerm_mul_self D.toPDCode c)
  refine ⟨c, ?_, ho₀, ho₁, (forbiddenMove_forbiddenMove D c).symm⟩
  simp only [forbiddenMove_edgePair, PerfectMatching.congr_val, Equiv.permCongr_apply, hsymm,
    PDCode.crossing_apply, forbiddenMove_halfEdge]
  rw [← PDCode.crossing_apply, ← PDCode.crossing_apply, forbiddenMovePerm_apply_c0_two, harc,
    forbiddenMovePerm_apply_c1_zero]

@[symm] theorem IsForbiddenUnderMove.symm {n : ℕ} {D D' : OrientedPDCode n}
    (h : IsForbiddenUnderMove D D') : IsForbiddenUnderMove D' D := by
  rcases h with ⟨c, harc, ho₀, ho₁, rfl⟩
  have hsymm : (forbiddenMovePerm D.toPDCode c).symm = forbiddenMovePerm D.toPDCode c :=
    inv_eq_iff_mul_eq_one.mpr (forbiddenMovePerm_mul_self D.toPDCode c)
  refine ⟨c, ?_, ho₀, ho₁, (forbiddenMove_forbiddenMove D c).symm⟩
  simp only [forbiddenMove_edgePair, PerfectMatching.congr_val, Equiv.permCongr_apply, hsymm,
    PDCode.crossing_apply, forbiddenMove_halfEdge]
  rw [← PDCode.crossing_apply, ← PDCode.crossing_apply, forbiddenMovePerm_apply_c0_two, harc,
    forbiddenMovePerm_apply_c1_zero]

theorem IsForbiddenOverMove.componentCount_eq {n : ℕ} {D D' : OrientedPDCode n}
    (h : IsForbiddenOverMove D D') :
    D.toPDCode.componentCount = D'.toPDCode.componentCount := by
  rcases h with ⟨c, _, _, _, rfl⟩
  exact (componentCount_forbiddenMove D c).symm

theorem IsForbiddenUnderMove.componentCount_eq {n : ℕ} {D D' : OrientedPDCode n}
    (h : IsForbiddenUnderMove D D') :
    D.toPDCode.componentCount = D'.toPDCode.componentCount := by
  rcases h with ⟨c, _, _, _, rfl⟩
  exact (componentCount_forbiddenMove D c).symm

/-- **Conjugating $F_U$ by two crossing changes yields $F_O$**: changing both crossings `c 0` and
`c 1` converts a forbidden under-move $F_U$ into a forbidden over-move $F_O$. -/
theorem IsForbiddenUnderMove.toIsForbiddenOverMove {n : ℕ} {D D' : OrientedPDCode n}
    (h : IsForbiddenUnderMove D D') :
    ∃ c : Fin 2 ↪ Fin n,
      IsForbiddenOverMove
        (toggleOverPair (toggleOverPair D (c 0)) (c 1))
        (toggleOverPair (toggleOverPair D' (c 0)) (c 1)) := by
  rcases h with ⟨c, harc, ho₀, ho₁, rfl⟩
  have hc01 : c 0 ≠ c 1 := c.injective.ne (by decide)
  refine ⟨c, c, by simpa [PDCode.crossing_apply] using harc, ?_, ?_, ?_⟩
  · simp [hc01, ho₀]
  · simp [ho₁]
  · apply OrientedPDCode.ext
    · refine PDCode.ext rfl
        (by simp [forbiddenMove, Unoriented.forbiddenMove, forbiddenMovePerm,
          PDCode.crossing_apply])
        rfl (funext fun i ↦ ?_)
      by_cases hi₁ : i = c 1
      · subst i; simp [forbiddenMove, Unoriented.forbiddenMove, ho₁]
      · by_cases hi₀ : i = c 0
        · subst i; simp [forbiddenMove, Unoriented.forbiddenMove, hc01, ho₀]
        · simp [forbiddenMove, Unoriented.forbiddenMove, hi₀, hi₁]
    · funext x
      simp [forbiddenMove, forbiddenMovePerm, PDCode.crossing_apply]
    · rfl

/-- Every forbidden under-move $F_U$ decomposes into crossing changes and a forbidden over-move
$F_O$. -/
theorem IsForbiddenUnderMove.exists_crossingChange_forbiddenOverMove {n : ℕ}
    {D D' : OrientedPDCode n} (h : IsForbiddenUnderMove D D') :
    ∃ (D₁ D₂ : OrientedPDCode n),
      CrossingChangeEquiv D D₁ ∧ IsForbiddenOverMove D₁ D₂ ∧ CrossingChangeEquiv D₂ D' := by
  obtain ⟨c, hfo⟩ := h.toIsForbiddenOverMove
  refine ⟨toggleOverPair (toggleOverPair D (c 0)) (c 1),
    toggleOverPair (toggleOverPair D' (c 0)) (c 1), ?_, hfo, ?_⟩
  · exact (CrossingChangeEquiv.of_isCrossingChange ⟨n, D, c 0, rfl, rfl⟩).trans
      (CrossingChangeEquiv.of_isCrossingChange ⟨n, toggleOverPair D (c 0), c 1, rfl, rfl⟩)
  · exact ((CrossingChangeEquiv.of_isCrossingChange ⟨n, D', c 0, rfl, rfl⟩).trans
      (CrossingChangeEquiv.of_isCrossingChange ⟨n, toggleOverPair D' (c 0), c 1, rfl, rfl⟩)).symm

/-! ### Welded Reidemeister moves and welded equivalence -/

/-- Generating moves of **welded Reidemeister equivalence**: generalized Reidemeister moves
together with the forbidden over-move $F_O$ (`arXiv:2211.00459v2`, Section 2, p. 4). -/
def IsWeldedReidemeisterMove (x y : Σ n, OrientedPDCode n) : Prop :=
  IsVirtualReidemeisterMove x y ∨
    ∃ (n : ℕ) (D D' : OrientedPDCode n), x = ⟨n, D⟩ ∧ y = ⟨n, D'⟩ ∧ IsForbiddenOverMove D D'

theorem isWeldedReidemeisterMove_def (x y : Σ n, OrientedPDCode n) :
    IsWeldedReidemeisterMove x y ↔
      IsVirtualReidemeisterMove x y ∨
        ∃ (n : ℕ) (D D' : OrientedPDCode n),
          x = ⟨n, D⟩ ∧ y = ⟨n, D'⟩ ∧ IsForbiddenOverMove D D' :=
  Iff.rfl

/-- Welded Reidemeister equivalence of oriented virtual/welded link diagrams. -/
def WeldedReidemeisterEquiv {n m : ℕ} (D : OrientedPDCode n) (D' : OrientedPDCode m) : Prop :=
  Relation.EqvGen IsWeldedReidemeisterMove ⟨n, D⟩ ⟨m, D'⟩

theorem weldedReidemeisterEquiv_def {n m : ℕ} (D : OrientedPDCode n) (D' : OrientedPDCode m) :
    WeldedReidemeisterEquiv D D' ↔ Relation.EqvGen IsWeldedReidemeisterMove ⟨n, D⟩ ⟨m, D'⟩ :=
  Iff.rfl

/-- Every generalized Reidemeister move is a welded Reidemeister move. -/
theorem IsVirtualReidemeisterMove.toIsWeldedReidemeisterMove {x y : Σ n, OrientedPDCode n}
    (h : IsVirtualReidemeisterMove x y) : IsWeldedReidemeisterMove x y :=
  Or.inl h

/-- Every forbidden over-move $F_O$ is a welded Reidemeister move. -/
theorem IsForbiddenOverMove.toIsWeldedReidemeisterMove {n : ℕ} {D D' : OrientedPDCode n}
    (h : IsForbiddenOverMove D D') : IsWeldedReidemeisterMove ⟨n, D⟩ ⟨n, D'⟩ :=
  Or.inr ⟨n, D, D', rfl, rfl, h⟩

/-- Generalized Reidemeister equivalence implies welded Reidemeister equivalence. -/
theorem VirtualReidemeisterEquiv.toWeldedReidemeisterEquiv {n m : ℕ} {D : OrientedPDCode n}
    {D' : OrientedPDCode m} (h : VirtualReidemeisterEquiv D D') :
    WeldedReidemeisterEquiv D D' := by
  rw [virtualReidemeisterEquiv_def] at h
  suffices ∀ a b : Σ k, OrientedPDCode k, Relation.EqvGen IsVirtualReidemeisterMove a b →
      Relation.EqvGen IsWeldedReidemeisterMove a b from this _ _ h
  intro a b hab
  induction hab with
  | rel _ _ hm => exact Relation.EqvGen.rel _ _ (Or.inl hm)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ =>
    exact @Relation.EqvGen.trans _ IsWeldedReidemeisterMove _ _ _ ih₁ ih₂

/-- Every generating welded Reidemeister move preserves `componentCount`. -/
theorem IsWeldedReidemeisterMove.componentCount_eq {x y : Σ n, OrientedPDCode n}
    (h : IsWeldedReidemeisterMove x y) :
    x.2.toPDCode.componentCount = y.2.toPDCode.componentCount := by
  rcases h with hvr | ⟨n, D, D', rfl, rfl, hfo⟩
  · exact hvr.componentCount_eq
  · exact hfo.componentCount_eq

namespace WeldedReidemeisterEquiv

@[refl] theorem refl {n : ℕ} (D : OrientedPDCode n) : WeldedReidemeisterEquiv D D :=
  Relation.EqvGen.refl _

@[symm] theorem symm {n m : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : WeldedReidemeisterEquiv D D') : WeldedReidemeisterEquiv D' D :=
  Relation.EqvGen.symm _ _ h

@[trans] theorem trans {n m k : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    {D'' : OrientedPDCode k} (h₁ : WeldedReidemeisterEquiv D D')
    (h₂ : WeldedReidemeisterEquiv D' D'') : WeldedReidemeisterEquiv D D'' :=
  @Relation.EqvGen.trans _ IsWeldedReidemeisterMove _ _ _ h₁ h₂

theorem of_isForbiddenOverMove {n : ℕ} {D D' : OrientedPDCode n}
    (h : IsForbiddenOverMove D D') : WeldedReidemeisterEquiv D D' :=
  Relation.EqvGen.rel _ _ h.toIsWeldedReidemeisterMove

/-- Welded Reidemeister equivalence preserves `componentCount`. -/
theorem componentCount_eq {n m : ℕ} {D : OrientedPDCode n}
    {D' : OrientedPDCode m} (h : WeldedReidemeisterEquiv D D') :
    D.toPDCode.componentCount = D'.toPDCode.componentCount := by
  suffices ∀ a b : Σ k, OrientedPDCode k, Relation.EqvGen IsWeldedReidemeisterMove a b →
      a.2.toPDCode.componentCount = b.2.toPDCode.componentCount from this _ _ h
  intro a b hab
  induction hab with
  | rel _ _ hm => exact hm.componentCount_eq
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end WeldedReidemeisterEquiv

/-! ### Oikawa's $CF$-move -/

/-- **Oikawa's $CF$-move** (`arXiv:2211.00459v2`, Section 2, p. 5, Fig. `cfm`): in a two-crossing
forbidden-move configuration where the sliding strand passes over (respectively under) both
transverse strands (`D.overPair (c 0) = D.overPair (c 1)`), slide the strand across the virtual
crossing while flipping both crossings' over/under types. -/
def IsCFMove {n : ℕ} (D D' : OrientedPDCode n) : Prop :=
  ∃ c : Fin 2 ↪ Fin n,
    D.edgePair.val (D.crossing (c 0) 2) = D.crossing (c 1) 0 ∧
    D.overPair (c 0) = D.overPair (c 1) ∧
    D' = toggleOverPair (toggleOverPair (forbiddenMove D c) (c 0)) (c 1)

theorem isCFMove_def {n : ℕ} (D D' : OrientedPDCode n) :
    IsCFMove D D' ↔
      ∃ c : Fin 2 ↪ Fin n,
        D.edgePair.val (D.crossing (c 0) 2) = D.crossing (c 1) 0 ∧
        D.overPair (c 0) = D.overPair (c 1) ∧
        D' = toggleOverPair (toggleOverPair (forbiddenMove D c) (c 0)) (c 1) :=
  Iff.rfl

/-- Oikawa's $CF$-move is symmetric. -/
@[symm] theorem IsCFMove.symm {n : ℕ} {D D' : OrientedPDCode n} (h : IsCFMove D D') :
    IsCFMove D' D := by
  rcases h with ⟨c, harc, heq, rfl⟩
  have hc01 : c 0 ≠ c 1 := c.injective.ne (by decide)
  have hfix₀ : forbiddenMovePerm D.toPDCode c (D.crossing (c 0) 2) = D.crossing (c 0) 2 :=
    forbiddenMovePerm_apply_c0_two D.toPDCode c
  have hfix₁ : forbiddenMovePerm D.toPDCode c (D.crossing (c 1) 0) = D.crossing (c 1) 0 :=
    forbiddenMovePerm_apply_c1_zero D.toPDCode c
  have hsymm : (forbiddenMovePerm D.toPDCode c).symm = forbiddenMovePerm D.toPDCode c :=
    inv_eq_iff_mul_eq_one.mpr (forbiddenMovePerm_mul_self D.toPDCode c)
  set D₁ := toggleOverPair (toggleOverPair (forbiddenMove D c) (c 0)) (c 1)
  have hc : ∀ j s, D₁.crossing j s = D.crossing j s := fun _ _ ↦ by
    simp [D₁, PDCode.crossing_apply]
  refine ⟨c, ?_, ?_, ?_⟩
  · have he₁ : D₁.edgePair =
        PerfectMatching.congr (forbiddenMovePerm D.toPDCode c) D.edgePair := rfl
    rw [he₁, hc, hc, PerfectMatching.congr_val, Equiv.permCongr_apply, hsymm, hfix₀, harc, hfix₁]
  · simp [D₁, heq]
  · apply OrientedPDCode.ext
    · refine PDCode.ext rfl ?_ rfl (funext fun i ↦ ?_)
      · have hperm : forbiddenMovePerm D₁.toPDCode c = forbiddenMovePerm D.toPDCode c := by
          simp [forbiddenMovePerm, D₁]
        have he₁ : D₁.edgePair = (Unoriented.forbiddenMove D.toPDCode c).edgePair := rfl
        change D.edgePair = (forbiddenMove D₁ c).edgePair
        rw [forbiddenMove_edgePair, hperm, he₁, Unoriented.forbiddenMove_edgePair]
        apply Subtype.ext; ext x
        rw [PerfectMatching.congr_val, PerfectMatching.congr_val, Equiv.permCongr_apply,
          Equiv.permCongr_apply, hsymm, ← Perm.mul_apply,
          ← Perm.mul_apply (forbiddenMovePerm D.toPDCode c), forbiddenMovePerm_mul_self,
          Perm.one_apply, Perm.one_apply]
      · by_cases hi₁ : i = c 1
        · subst i; simp [D₁]
        · by_cases hi₀ : i = c 0
          · subst i; simp [D₁, hc01]
          · simp [D₁, hi₀, hi₁]
    · funext x
      have hperm : forbiddenMovePerm D₁.toPDCode c = forbiddenMovePerm D.toPDCode c := by
        simp [forbiddenMovePerm, D₁]
      change D.orientation x =
        D₁.orientation (forbiddenMovePerm D₁.toPDCode c x)
      rw [hperm]
      change D.orientation x = D.orientation (forbiddenMovePerm D.toPDCode c
        (forbiddenMovePerm D.toPDCode c x))
      rw [← Perm.mul_apply, forbiddenMovePerm_mul_self, Perm.one_apply]
    · rfl

/-- Oikawa's $CF$-move preserves `componentCount`. -/
theorem IsCFMove.componentCount_eq {n : ℕ} {D D' : OrientedPDCode n}
    (h : IsCFMove D D') :
    D.toPDCode.componentCount = D'.toPDCode.componentCount := by
  rcases h with ⟨c, _, _, rfl⟩
  rw [componentCount_toggleOverPair, componentCount_toggleOverPair, componentCount_forbiddenMove]

/-- Every $CF$-move decomposes into crossing changes and a forbidden over-move $F_O$. -/
theorem IsCFMove.exists_crossingChange_forbiddenOverMove {n : ℕ} {D D' : OrientedPDCode n}
    (h : IsCFMove D D') :
    ∃ (D₁ D₂ : OrientedPDCode n),
      CrossingChangeEquiv D D₁ ∧ IsForbiddenOverMove D₁ D₂ ∧ CrossingChangeEquiv D₂ D' := by
  rcases h with ⟨c, harc, heq, rfl⟩
  have hc01 : c 0 ≠ c 1 := c.injective.ne (by decide)
  cases ho₀ : D.overPair (c 0)
  · have ho₁ : D.overPair (c 1) = false := heq.symm.trans ho₀
    refine ⟨D, forbiddenMove D c, CrossingChangeEquiv.refl D, ⟨c, harc, ho₀, ho₁, rfl⟩, ?_⟩
    exact (CrossingChangeEquiv.of_isCrossingChange
        ⟨n, forbiddenMove D c, c 0, rfl, rfl⟩).trans
      (CrossingChangeEquiv.of_isCrossingChange
        ⟨n, toggleOverPair (forbiddenMove D c) (c 0), c 1, rfl, rfl⟩)
  · have ho₁ : D.overPair (c 1) = true := heq.symm.trans ho₀
    refine ⟨toggleOverPair (toggleOverPair D (c 0)) (c 1),
      toggleOverPair (toggleOverPair (forbiddenMove D c) (c 0)) (c 1), ?_, ?_,
      CrossingChangeEquiv.refl _⟩
    · exact (CrossingChangeEquiv.of_isCrossingChange ⟨n, D, c 0, rfl, rfl⟩).trans
        (CrossingChangeEquiv.of_isCrossingChange ⟨n, toggleOverPair D (c 0), c 1, rfl, rfl⟩)
    · refine ⟨c, by simpa [PDCode.crossing_apply] using harc, ?_, ?_, ?_⟩
      · simp [hc01, ho₀]
      · simp [ho₁]
      · apply OrientedPDCode.ext
        · refine PDCode.ext rfl
            (by simp [forbiddenMove, Unoriented.forbiddenMove, forbiddenMovePerm,
              PDCode.crossing_apply])
            rfl (funext fun i ↦ ?_)
          by_cases hi₁ : i = c 1
          · subst i; simp [forbiddenMove, Unoriented.forbiddenMove, ho₁]
          · by_cases hi₀ : i = c 0
            · subst i; simp [forbiddenMove, Unoriented.forbiddenMove, hc01, ho₀]
            · simp [forbiddenMove, Unoriented.forbiddenMove, hi₀, hi₁]
        · funext x
          simp [forbiddenMove, forbiddenMovePerm, PDCode.crossing_apply]
        · rfl

/-- Equivalence relation generated by generalized Reidemeister moves and Oikawa's $CF$-move. -/
def CFEquiv {n m : ℕ} (D : OrientedPDCode n) (D' : OrientedPDCode m) : Prop :=
  Relation.EqvGen
    (fun x y ↦ IsVirtualReidemeisterMove x y ∨
      ∃ (k : ℕ) (A B : OrientedPDCode k), x = ⟨k, A⟩ ∧ y = ⟨k, B⟩ ∧ IsCFMove A B)
    ⟨n, D⟩ ⟨m, D'⟩

theorem cfEquiv_def {n m : ℕ} (D : OrientedPDCode n) (D' : OrientedPDCode m) :
    CFEquiv D D' ↔ Relation.EqvGen
      (fun x y ↦ IsVirtualReidemeisterMove x y ∨
        ∃ (k : ℕ) (A B : OrientedPDCode k), x = ⟨k, A⟩ ∧ y = ⟨k, B⟩ ∧ IsCFMove A B)
      ⟨n, D⟩ ⟨m, D'⟩ :=
  Iff.rfl

namespace CFEquiv

@[refl] theorem refl {n : ℕ} (D : OrientedPDCode n) : CFEquiv D D :=
  Relation.EqvGen.refl _

@[symm] theorem symm {n m : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : CFEquiv D D') : CFEquiv D' D :=
  Relation.EqvGen.symm _ _ h

@[trans] theorem trans {n m k : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    {D'' : OrientedPDCode k} (h₁ : CFEquiv D D') (h₂ : CFEquiv D' D'') : CFEquiv D D'' :=
  @Relation.EqvGen.trans _
    (fun x y ↦ IsVirtualReidemeisterMove x y ∨
      ∃ (k : ℕ) (A B : OrientedPDCode k), x = ⟨k, A⟩ ∧ y = ⟨k, B⟩ ∧ IsCFMove A B)
    _ _ _ h₁ h₂

theorem of_isCFMove {n : ℕ} {D D' : OrientedPDCode n} (h : IsCFMove D D') : CFEquiv D D' :=
  Relation.EqvGen.rel _ _ (Or.inr ⟨n, D, D', rfl, rfl, h⟩)

/-- $CF$-equivalence preserves `componentCount`. -/
theorem componentCount_eq {n m : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : CFEquiv D D') : D.toPDCode.componentCount = D'.toPDCode.componentCount := by
  suffices ∀ a b : Σ k, OrientedPDCode k,
      Relation.EqvGen (fun x y ↦ IsVirtualReidemeisterMove x y ∨
        ∃ (k : ℕ) (A B : OrientedPDCode k), x = ⟨k, A⟩ ∧ y = ⟨k, B⟩ ∧ IsCFMove A B) a b →
      a.2.toPDCode.componentCount = b.2.toPDCode.componentCount from this _ _ h
  intro a b hab
  induction hab with
  | rel _ _ hm =>
    rcases hm with hvr | ⟨k, A, B, rfl, rfl, hcf⟩
    · exact hvr.componentCount_eq
    · exact hcf.componentCount_eq
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end CFEquiv

end Oriented

end Papers.arxiv_2211_00459
