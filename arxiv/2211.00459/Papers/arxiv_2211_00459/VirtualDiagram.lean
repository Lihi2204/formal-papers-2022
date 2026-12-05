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

public import Papers.arxiv_2211_00459.HnMove

/-!
# Virtual Link Diagrams, Generalized Reidemeister Moves, and Crossing Virtualization

This module formalizes virtual link diagrams as combinatorial diagram codes (`TauCeti.PDCode` and
`TauCeti.OrientedPDCode`) without planarity restrictions, models generalized Reidemeister moves
(`R1`–`R3` together with virtual detour moves `VR1`–`VR4`), defines crossing virtualization
(replacing a classical crossing by a virtual crossing), and proves that crossing virtualization
preserves component count, inverts first Reidemeister kink insertion, and unknots/unlinks every
virtual link diagram.

## Main declarations

* `Unoriented.IsVirtualReidemeisterMove`, `Unoriented.VirtualReidemeisterEquiv`,
  `Unoriented.VirtualReidemeisterEquiv.componentCount_eq`, `Unoriented.unlink`: generalized
  Reidemeister equivalence on unoriented virtual link diagrams and canonical unlinks.
* `Unoriented.virtualizeCrossing`, `Unoriented.componentCount_virtualizeCrossing`,
  `Unoriented.virtualizeCrossing_reidemeisterOne_last`: crossing virtualization on unoriented
  diagrams, component-count invariance, and left-inverse property on kinks.
* `Oriented.IsVirtualReidemeisterMove`, `Oriented.VirtualReidemeisterEquiv`,
  `Oriented.ReidemeisterEquiv.toVirtualReidemeisterEquiv`,
  `Oriented.VirtualReidemeisterEquiv.componentCount_eq`: generalized Reidemeister equivalence on
  oriented virtual link diagrams.
* `Oriented.virtualizeCrossing`, `Oriented.componentCount_virtualizeCrossing`,
  `Oriented.virtualizeCrossing_reidemeisterOne_last`, `Oriented.IsVirtualizationMove`,
  `Oriented.VirtualizationEquiv`, `Oriented.exists_unlink_virtualizationEquiv`: oriented crossing
  virtualization and unknotting/unlinking of virtual knots and links by crossing virtualization.

## Source correspondence

* `arXiv:2211.00459v2`, Section 1 (pp. 1–3,
  Figs. 1–3): classical crossings, virtual crossings, and generalized Reidemeister moves
  (`Unoriented.VirtualReidemeisterEquiv`, `Oriented.VirtualReidemeisterEquiv`).
* `arXiv:2211.00459v2`, Section 1 (p. 2, Fig. 4): crossing virtualization as an
  unknotting/unlinking operation for virtual knots and links (`Unoriented.virtualizeCrossing`,
  `Oriented.virtualizeCrossing`, `Oriented.exists_unlink_virtualizationEquiv`).
* `arXiv:2211.00459v2`, Section 2, opening paragraph (p. 3): zero-crossing virtual diagrams
  represent trivial unknots/unlinks (`Oriented.eq_unknot_of_zero_componentCount_one`).
-/

public section

namespace Papers.arxiv_2211_00459

open TauCeti Equiv Equiv.Perm

namespace Unoriented

open TauCeti.PDCode

/-! ### Generalized Reidemeister moves on unoriented virtual link diagrams -/

/-- Canonical unoriented zero-crossing diagram of the `c`-component trivial unlink. -/
def unlink (c : ℕ) : PDCode 0 where
  halfEdge := 1
  edgePair := PerfectMatching.ofInvolutive (f := fun x : Fin (4 * 0) ↦ x.elim0)
    (fun x ↦ x.elim0) (fun x ↦ x.elim0)
  crossinglessComponentCount := c
  overPair x := x.elim0

/-- The unoriented `c`-component unlink has `c` crossingless components. -/
@[simp, grind =] theorem unlink_crossinglessComponentCount (c : ℕ) :
    (unlink c).crossinglessComponentCount = c := by
  simp [unlink]

/-- The unoriented `c`-component unlink has `c` total components. -/
@[simp, grind =] theorem unlink_componentCount (c : ℕ) :
    (unlink c).componentCount = c := by
  simp [PDCode.componentCount_eq]

/-- Every unoriented zero-crossing diagram equals `unlink D.componentCount`. -/
theorem eq_unlink_of_zero (D : PDCode 0) : D = unlink D.componentCount := by
  have hcomp : D.componentCount = D.crossinglessComponentCount := by
    simp [PDCode.componentCount_eq]
  exact PDCode.ext (Equiv.ext (·.elim0)) (Subtype.ext (Equiv.ext (·.elim0)))
    (by simp [unlink]) (funext (·.elim0))

/-- Generating moves of generalized Reidemeister equivalence on unoriented virtual link diagrams.
Combinatorial PD-codes carry no planarity restriction, so virtual detour moves `VR1`–`VR4` are
captured by diagram isomorphisms together with unrestricted `insertClasp` and `reidemeisterThree`
moves. -/
inductive IsVirtualReidemeisterMove : (Σ n, PDCode n) → (Σ n, PDCode n) → Prop
  /-- Relabelling half-edges and crossings. -/
  | relabel {n m : ℕ} (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
      IsVirtualReidemeisterMove ⟨n, D⟩ ⟨m, D.relabel half cross⟩
  /-- Reading a crossing from its next slot. -/
  | rotateCrossing {n : ℕ} (D : PDCode n) (i : Fin n) :
      IsVirtualReidemeisterMove ⟨n, D⟩ ⟨n, D.rotateCrossing i⟩
  /-- First Reidemeister move: kink added to an arc. -/
  | reidemeisterOne {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) (b : Bool) :
      IsVirtualReidemeisterMove ⟨n, D⟩ ⟨n + 1, D.reidemeisterOne h b⟩
  /-- First Reidemeister move on a crossing-free circle. -/
  | adjoinKink {n : ℕ} (D : PDCode n) (b : Bool) :
      IsVirtualReidemeisterMove ⟨n, D.adjoinCircle⟩ ⟨n + 1, D.adjoinKink b⟩
  /-- Second Reidemeister move between two distinct arcs (after any virtual detours). -/
  | insertClasp {n : ℕ} (D : PDCode n) (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p)
      (hqe : q ≠ D.edgePair.val p) :
      IsVirtualReidemeisterMove ⟨n, D⟩ ⟨n + 2, D.insertClasp p q b hqp hqe⟩
  /-- Second Reidemeister move between an arc and a crossing-free circle. -/
  | insertCircleClasp {n : ℕ} (D : PDCode n) (p : Fin (4 * n)) (b : Bool) :
      IsVirtualReidemeisterMove ⟨n, D.adjoinCircle⟩ ⟨n + 2, D.insertCircleClasp p b⟩
  /-- Second Reidemeister move between two crossing-free circles. -/
  | adjoinTwoCircleClasp {n : ℕ} (D : PDCode n) (b : Bool) :
      IsVirtualReidemeisterMove ⟨n, D.adjoinCircle.adjoinCircle⟩
        ⟨n + 2, D.adjoinTwoCircleClasp b⟩
  /-- Third Reidemeister move across a triangle of three crossings. -/
  | reidemeisterThree {n : ℕ} (D : PDCode n) (c : Fin 3 ↪ Fin n)
      (h : D.HasReidemeisterThreeTriangle c) :
      IsVirtualReidemeisterMove ⟨n, D⟩ ⟨n, D.reidemeisterThree c⟩

/-- Generalized Reidemeister equivalence of unoriented virtual link diagrams. -/
def VirtualReidemeisterEquiv {n m : ℕ} (D : PDCode n) (D' : PDCode m) : Prop :=
  Relation.EqvGen IsVirtualReidemeisterMove ⟨n, D⟩ ⟨m, D'⟩

/-- Defining characterization of `Unoriented.VirtualReidemeisterEquiv`. -/
theorem virtualReidemeisterEquiv_def {n m : ℕ} (D : PDCode n) (D' : PDCode m) :
    VirtualReidemeisterEquiv D D' ↔ Relation.EqvGen IsVirtualReidemeisterMove ⟨n, D⟩ ⟨m, D'⟩ :=
  Iff.rfl

/-- Every generating unoriented generalized Reidemeister move preserves `componentCount`. -/
theorem IsVirtualReidemeisterMove.componentCount_eq {x y : Σ n, PDCode n}
    (h : IsVirtualReidemeisterMove x y) : x.2.componentCount = y.2.componentCount := by
  rcases h with ⟨D, half, cross⟩ | ⟨D, i⟩ | ⟨D, h, b⟩ | ⟨D, b⟩ | ⟨D, p, q, b, hqp, hqe⟩ |
    ⟨D, p, b⟩ | ⟨D, b⟩ | ⟨D, c, htri⟩ <;> dsimp only
  · exact (componentCount_relabel D half cross).symm
  · exact (componentCount_rotateCrossing D i).symm
  · rw [PDCode.componentCount_eq, PDCode.componentCount_eq,
      crossingComponentCount_reidemeisterOne, reidemeisterOne_crossinglessComponentCount]
  · simp [PDCode.componentCount_eq]; omega
  · rw [PDCode.componentCount_eq, PDCode.componentCount_eq,
      crossingComponentCount_insertClasp, insertClasp_crossinglessComponentCount]
  · simp [PDCode.componentCount_eq]; omega
  · rw [componentCount_adjoinTwoCircleClasp]; simp [PDCode.componentCount_eq]; omega
  · exact (componentCount_reidemeisterThree D c).symm

namespace VirtualReidemeisterEquiv

/-- Reflexivity of `Unoriented.VirtualReidemeisterEquiv`. -/
@[refl] theorem refl {n : ℕ} (D : PDCode n) : VirtualReidemeisterEquiv D D :=
  Relation.EqvGen.refl _

/-- Symmetry of `Unoriented.VirtualReidemeisterEquiv`. -/
@[symm] theorem symm {n m : ℕ} {D : PDCode n} {D' : PDCode m}
    (h : VirtualReidemeisterEquiv D D') : VirtualReidemeisterEquiv D' D :=
  Relation.EqvGen.symm _ _ h

/-- Transitivity of `Unoriented.VirtualReidemeisterEquiv`. -/
@[trans] theorem trans {n m k : ℕ} {D : PDCode n} {D' : PDCode m} {D'' : PDCode k}
    (h₁ : VirtualReidemeisterEquiv D D') (h₂ : VirtualReidemeisterEquiv D' D'') :
    VirtualReidemeisterEquiv D D'' :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- Unoriented generalized Reidemeister equivalence preserves `componentCount`. -/
theorem componentCount_eq {n m : ℕ} {D : PDCode n} {D' : PDCode m}
    (h : VirtualReidemeisterEquiv D D') : D.componentCount = D'.componentCount := by
  suffices ∀ a b : Σ k, PDCode k, Relation.EqvGen IsVirtualReidemeisterMove a b →
      a.2.componentCount = b.2.componentCount from this _ _ h
  intro a b hab
  induction hab with
  | rel _ _ hm => exact hm.componentCount_eq
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end VirtualReidemeisterEquiv

/-! ### Crossing virtualization on unoriented diagram codes -/

section VirtualizeUnoriented

variable {n : ℕ} (D : PDCode (n + 1)) (c : Fin (n + 1))

/-- Equivalence identifying the `4 * n` half-edges of the remaining crossings together with the
four local slots of `c` with the `4 * (n + 1)` half-edges of `D`. -/
def virtSlotEquiv : Fin (4 * n) ⊕ Fin 4 ≃ Fin (4 * (n + 1)) :=
  ((Equiv.sumCongr (crossingSlotEquiv n).symm (Equiv.punitProd (Fin 4)).symm).trans
    ((Equiv.sumProdDistrib (Fin n) PUnit.{1} (Fin 4)).symm.trans
      (Equiv.prodCongr ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv' c).symm)
        (Equiv.refl _)))).trans
    ((crossingSlotEquiv (n + 1)).trans D.halfEdge)

theorem virtSlotEquiv_inl (i : Fin n) (k : Fin 4) :
    virtSlotEquiv D c (.inl (crossingSlotEquiv n (i, k))) = D.crossing (c.succAbove i) k := by
  simp [virtSlotEquiv]

theorem virtSlotEquiv_inr (k : Fin 4) :
    virtSlotEquiv D c (.inr k) = D.crossing c k := by
  simp [virtSlotEquiv]

/-- Arc matching of `D` transported along `virtSlotEquiv D c`. -/
def virtSlotMatching : PerfectMatching (Fin (4 * n) ⊕ Fin 4) :=
  PerfectMatching.congr (virtSlotEquiv D c).symm D.edgePair

theorem virtSlotMatching_val :
    (virtSlotMatching D c).val = (virtSlotEquiv D c).symm.permCongr D.edgePair.val :=
  PerfectMatching.congr_val _ _

theorem virtSlotMatching_val_inl_eq_iff (i : Fin n) (k : Fin 4) {y : Fin (4 * n) ⊕ Fin 4} :
    (virtSlotMatching D c).val (.inl (crossingSlotEquiv n (i, k))) = y ↔
      D.edgePair.val (D.crossing (c.succAbove i) k) = virtSlotEquiv D c y := by
  rw [virtSlotMatching_val, permCongr_apply, symm_symm, virtSlotEquiv_inl, Equiv.symm_apply_eq]

theorem virtSlotMatching_val_inr_eq_iff (k : Fin 4) {y : Fin (4 * n) ⊕ Fin 4} :
    (virtSlotMatching D c).val (.inr k) = y ↔
      D.edgePair.val (D.crossing c k) = virtSlotEquiv D c y := by
  rw [virtSlotMatching_val, permCongr_apply, symm_symm, virtSlotEquiv_inr, Equiv.symm_apply_eq]

/-- Arc matching after splicing slots `0` and `2` of crossing `c` straight through. -/
def virtPinchedOnce : PerfectMatching (Fin (4 * n) ⊕ Fin 4) :=
  (virtSlotMatching D c).reconnect (.inr 0) (.inr 2)

theorem virtPinchedOnce_def :
    virtPinchedOnce D c = (virtSlotMatching D c).reconnect (.inr 0) (.inr 2) := (rfl)

/-- Arc matching after splicing both `(0, 2)` and `(1, 3)` at crossing `c` straight through. -/
def virtPinchedTwice : PerfectMatching (Fin (4 * n) ⊕ Fin 4) :=
  (virtPinchedOnce D c).reconnect (.inr 1) (.inr 3)

theorem virtPinchedTwice_def :
    virtPinchedTwice D c = (virtPinchedOnce D c).reconnect (.inr 1) (.inr 3) := (rfl)

private theorem inr_ne_inr_of_ne {a b : Fin 4} (h : a ≠ b) :
    (Sum.inr a : Fin (4 * n) ⊕ Fin 4) ≠ .inr b :=
  Sum.inr_injective.ne h

theorem virtPinchedTwice_inr (k : Fin 4) :
    (virtPinchedTwice D c).val (.inr k) = .inr (oppositeCrossingSlot k) := by
  have h02 : (Sum.inr 2 : Fin (4 * n) ⊕ Fin 4) ≠ .inr 0 := inr_ne_inr_of_ne (by decide)
  have h13 : (Sum.inr 3 : Fin (4 * n) ⊕ Fin 4) ≠ .inr 1 := inr_ne_inr_of_ne (by decide)
  have h₀ : (virtPinchedOnce D c).val (.inr 0) = .inr 2 :=
    PerfectMatching.reconnect_val_self h02
  have h₂ : (virtPinchedOnce D c).val (.inr 2) = .inr 0 :=
    PerfectMatching.reconnect_val_right h02
  rcases k with ⟨_ | _ | _ | _ | k, hk⟩
  · rw [show (⟨0, hk⟩ : Fin 4) = 0 from rfl,
      show oppositeCrossingSlot 0 = 2 from by simp [oppositeCrossingSlot_apply]]
    exact PerfectMatching.reconnect_val_of_val_eq h₀ (inr_ne_inr_of_ne (by decide))
      (inr_ne_inr_of_ne (by decide)) (inr_ne_inr_of_ne (by decide))
      (inr_ne_inr_of_ne (by decide))
  · rw [show (⟨0 + 1, hk⟩ : Fin 4) = 1 from rfl,
      show oppositeCrossingSlot 1 = 3 from by simp [oppositeCrossingSlot_apply]]
    exact PerfectMatching.reconnect_val_self h13
  · rw [show (⟨0 + 1 + 1, hk⟩ : Fin 4) = 2 from rfl,
      show oppositeCrossingSlot 2 = 0 from by simp [oppositeCrossingSlot_apply]]
    exact PerfectMatching.reconnect_val_of_val_eq h₂ (inr_ne_inr_of_ne (by decide))
      (inr_ne_inr_of_ne (by decide)) (inr_ne_inr_of_ne (by decide))
      (inr_ne_inr_of_ne (by decide))
  · rw [show (⟨0 + 1 + 1 + 1, hk⟩ : Fin 4) = 3 from rfl,
      show oppositeCrossingSlot 3 = 1 from by simp [oppositeCrossingSlot_apply]]
    exact PerfectMatching.reconnect_val_right h13
  · omega

theorem isRight_virtPinchedTwice (k : Fin 4) :
    ((virtPinchedTwice D c).val (.inr k)).isRight := by
  simp [virtPinchedTwice_inr]

/-- Number of crossingless circles (`0`, `1`, or `2`) detached when crossing `c` is replaced by a
virtual crossing: `1` if `(0, 2)` is already a closed loop before splicing, plus `1` if `(1, 3)`
becomes a closed loop after splicing `(0, 2)`. -/
def detachedVirtualCircleCount : ℕ :=
  (if (virtSlotMatching D c).val (.inr 0) = .inr 2 then 1 else 0) +
    if (virtPinchedOnce D c).val (.inr 1) = .inr 3 then 1 else 0

/-- Defining equation for `detachedVirtualCircleCount`. -/
theorem detachedVirtualCircleCount_def :
    detachedVirtualCircleCount D c =
      (if (virtSlotMatching D c).val (.inr 0) = .inr 2 then 1 else 0) +
        if (virtPinchedOnce D c).val (.inr 1) = .inr 3 then 1 else 0 := (rfl)

/-- **Crossing virtualization** on an unoriented diagram code: replace the classical crossing `c`
by a virtual crossing, splicing opposite slots `(0, 2)` and `(1, 3)` straight through and
recording any closed self-loops at `c` as crossing-free circles. -/
def virtualizeCrossing : PDCode n where
  halfEdge := 1
  edgePair := PerfectMatching.restrictInl (virtPinchedTwice D c) (isRight_virtPinchedTwice D c)
  crossinglessComponentCount := D.crossinglessComponentCount + detachedVirtualCircleCount D c
  overPair := D.overPair ∘ c.succAbove

/-- Defining characterization of `Unoriented.virtualizeCrossing`. -/
theorem virtualizeCrossing_def :
    virtualizeCrossing D c =
      ⟨1, PerfectMatching.restrictInl (virtPinchedTwice D c) (isRight_virtPinchedTwice D c),
        D.crossinglessComponentCount + detachedVirtualCircleCount D c,
        D.overPair ∘ c.succAbove⟩ := (rfl)

/-- Half-edges of `virtualizeCrossing D c` are labelled by their positions. -/
@[simp, grind =] theorem virtualizeCrossing_halfEdge : (virtualizeCrossing D c).halfEdge = 1 :=
  (rfl)

/-- Over-strands of the remaining crossings in `virtualizeCrossing D c`. -/
@[simp, grind =] theorem virtualizeCrossing_overPair (i : Fin n) :
    (virtualizeCrossing D c).overPair i = D.overPair (c.succAbove i) := (rfl)

/-- Crossingless component count of `virtualizeCrossing D c`. -/
@[simp, grind =] theorem virtualizeCrossing_crossinglessComponentCount :
    (virtualizeCrossing D c).crossinglessComponentCount =
      D.crossinglessComponentCount + detachedVirtualCircleCount D c := (rfl)

theorem virtPinchedTwice_val :
    (virtPinchedTwice D c).val =
      Perm.sumCongr (virtualizeCrossing D c).edgePair.val oppositeCrossingSlot := by
  ext x : 1
  rcases x with y | k
  · rw [Perm.sumCongr_apply, Sum.map_inl]
    exact (PerfectMatching.inl_restrictInl_val _ _ y).symm
  · rw [Perm.sumCongr_apply, Sum.map_inr, virtPinchedTwice_inr]

private theorem permCongr_crossingTurn_virtSlotEquiv :
    (virtSlotEquiv D c).symm.permCongr D.crossingTurn =
      Perm.sumCongr (virtualizeCrossing D c).crossingTurn oppositeCrossingSlot := by
  ext x : 1
  rcases x with y | k
  · obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
    rw [permCongr_apply, symm_symm, Equiv.symm_apply_eq, virtSlotEquiv_inl]
    have h1 : D.crossingTurn (D.crossing (c.succAbove i) k) =
        D.crossing (c.succAbove i) (oppositeCrossingSlot k) := by
      rw [crossing_apply, crossingTurn_crossing, crossing_apply]
    have h2 : (virtualizeCrossing D c).crossingTurn (crossingSlotEquiv n (i, k)) =
        crossingSlotEquiv n (i, oppositeCrossingSlot k) := by
      have hc := (virtualizeCrossing D c).crossingTurn_crossing i k
      simp only [crossing_apply, virtualizeCrossing_halfEdge, Perm.one_apply] at hc
      exact hc
    rw [h1, Perm.sumCongr_apply, Sum.map_inl, h2, virtSlotEquiv_inl]
  · rw [permCongr_apply, symm_symm, Equiv.symm_apply_eq, virtSlotEquiv_inr,
      Perm.sumCongr_apply, Sum.map_inr, virtSlotEquiv_inr, crossing_apply, crossingTurn_crossing,
      crossing_apply]

private theorem oppositeCrossingSlot_mul_self :
    oppositeCrossingSlot * oppositeCrossingSlot = (1 : Perm (Fin 4)) := by
  ext k : 1
  rcases k with ⟨_ | _ | _ | _ | k, hk⟩
  · rw [show (⟨0, hk⟩ : Fin 4) = 0 from rfl]; simp [oppositeCrossingSlot_apply]
  · rw [show (⟨0 + 1, hk⟩ : Fin 4) = 1 from rfl]; simp [oppositeCrossingSlot_apply]
  · rw [show (⟨0 + 1 + 1, hk⟩ : Fin 4) = 2 from rfl]; simp [oppositeCrossingSlot_apply]
  · rw [show (⟨0 + 1 + 1 + 1, hk⟩ : Fin 4) = 3 from rfl]; simp [oppositeCrossingSlot_apply]
  · omega

private theorem orbitCount_mul_reconnect_virt
    (M : PerfectMatching (Fin (4 * n) ⊕ Fin 4)) (k : Fin 4) :
    orbitCount (Perm.sumCongr (virtualizeCrossing D c).crossingTurn oppositeCrossingSlot *
        (M.reconnect (.inr k) (.inr (oppositeCrossingSlot k))).val) =
      orbitCount (Perm.sumCongr (virtualizeCrossing D c).crossingTurn oppositeCrossingSlot *
        M.val) +
        if M.val (.inr k) = .inr (oppositeCrossingSlot k) then 0 else 2 := by
  split_ifs with h
  · rw [← h, PerfectMatching.reconnect_partner, add_zero]
  · exact M.orbitCount_mul_reconnect (a := .inr k) (by simp) (by simp) h

/-- **Component-count invariance of crossing virtualization**: replacing any classical crossing `c`
by a virtual crossing preserves `componentCount`. -/
@[simp] theorem componentCount_virtualizeCrossing :
    (virtualizeCrossing D c).componentCount = D.componentCount := by
  set R := virtualizeCrossing D c
  set T := Perm.sumCongr R.crossingTurn oppositeCrossingSlot
  have horb : orbitCount D.componentPerm = orbitCount (T * (virtSlotMatching D c).val) := by
    rw [PDCode.componentPerm_def, ← Equiv.orbitCount_permCongr (virtSlotEquiv D c).symm,
      Equiv.permCongr_mul, permCongr_crossingTurn_virtSlotEquiv, virtSlotMatching_val]
  have h₁ : orbitCount (T * (virtPinchedOnce D c).val) =
      orbitCount D.componentPerm +
        if (virtSlotMatching D c).val (.inr 0) = .inr 2 then 0 else 2 := by
    rw [horb]
    simpa [virtPinchedOnce, oppositeCrossingSlot_apply] using
      orbitCount_mul_reconnect_virt D c (virtSlotMatching D c) 0
  have h₂ : orbitCount (T * (virtPinchedTwice D c).val) =
      orbitCount (T * (virtPinchedOnce D c).val) +
        if (virtPinchedOnce D c).val (.inr 1) = .inr 3 then 0 else 2 := by
    simpa [virtPinchedTwice, oppositeCrossingSlot_apply] using
      orbitCount_mul_reconnect_virt D c (virtPinchedOnce D c) 1
  have h₃ : orbitCount (T * (virtPinchedTwice D c).val) = orbitCount R.componentPerm + 4 := by
    rw [virtPinchedTwice_val, Perm.sumCongr_mul, oppositeCrossingSlot_mul_self,
      Perm.orbitCount_sumCongr, PDCode.componentPerm_def, orbitCount_one,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have h4 : orbitCount R.componentPerm + 4 =
      orbitCount D.componentPerm +
        (if (virtSlotMatching D c).val (.inr 0) = .inr 2 then 0 else 2) +
        (if (virtPinchedOnce D c).val (.inr 1) = .inr 3 then 0 else 2) := by
    omega
  obtain ⟨cR, hcR⟩ := R.even_orbitCount_componentPerm
  obtain ⟨cD, hcD⟩ := D.even_orbitCount_componentPerm
  rw [PDCode.componentCount_eq, PDCode.componentCount_eq,
    PDCode.crossingComponentCount_def, PDCode.crossingComponentCount_def,
    virtualizeCrossing_crossinglessComponentCount, detachedVirtualCircleCount]
  split_ifs at h4 ⊢ <;> omega

end VirtualizeUnoriented

/-- **Virtualizing a Reidemeister I kink recovers the original code**: when `D.halfEdge = 1`,
replacing the kink crossing `Fin.last n` of `D.reidemeisterOne h b` by a virtual crossing returns
`D` identically. -/
theorem virtualizeCrossing_reidemeisterOne_last {n : ℕ} (D : PDCode n) (hD : D.halfEdge = 1)
    (h : Fin (4 * n)) (b : Bool) :
    virtualizeCrossing (D.reidemeisterOne h b) (Fin.last n) = D := by
  set D₁ := D.reidemeisterOne h b
  have h02 : (Sum.inr 2 : Fin (4 * n) ⊕ Fin 4) ≠ .inr 0 := inr_ne_inr_of_ne (by decide)
  have h13 : (Sum.inr 3 : Fin (4 * n) ⊕ Fin 4) ≠ .inr 1 := inr_ne_inr_of_ne (by decide)
  have hslot : virtSlotEquiv D₁ (Fin.last n) = halfEdgeSuccEquiv n := by
    ext x; rcases x with y | k
    · obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
      rw [virtSlotEquiv_inl, Fin.succAbove_last]
      simp [D₁, crossing_apply, hD]
    · rw [virtSlotEquiv_inr]
      simp [D₁, crossing_apply]
  have hM_x : ∀ x : Fin (4 * n), (virtSlotMatching D₁ (Fin.last n)).val (.inl x) =
      (halfEdgeSuccEquiv n).symm (D₁.edgePair.val (halfEdgeSuccEquiv n (.inl x))) := fun x ↦ by
    rw [virtSlotMatching_val, permCongr_apply, symm_symm, hslot]
  have hM_0 : (virtSlotMatching D₁ (Fin.last n)).val (.inr 0) = .inl h := by
    rw [virtSlotMatching_val, permCongr_apply, symm_symm, hslot]
    dsimp only [D₁]
    rw [reidemeisterOne_edgePair_inr_zero, Equiv.symm_apply_apply]
  have hM_1 : (virtSlotMatching D₁ (Fin.last n)).val (.inr 1) = .inl (D.edgePair.val h) := by
    rw [virtSlotMatching_val, permCongr_apply, symm_symm, hslot]
    dsimp only [D₁]
    rw [reidemeisterOne_edgePair_inr_one, Equiv.symm_apply_apply]
  have hM_2 : (virtSlotMatching D₁ (Fin.last n)).val (.inr 2) = .inr 3 := by
    rw [virtSlotMatching_val, permCongr_apply, symm_symm, hslot]
    dsimp only [D₁]
    rw [reidemeisterOne_edgePair_inr_two, Equiv.symm_apply_apply]
  have hP1_1 : (virtPinchedOnce D₁ (Fin.last n)).val (.inr 1) = .inl (D.edgePair.val h) := by
    rw [virtPinchedOnce, PerfectMatching.reconnect_val_of_ne (inr_ne_inr_of_ne (by decide))
      (inr_ne_inr_of_ne (by decide)) (by rw [hM_0]; exact Sum.inr_ne_inl)
      (by rw [hM_2]; exact inr_ne_inr_of_ne (by decide)), hM_1]
  have hP1_3 : (virtPinchedOnce D₁ (Fin.last n)).val (.inr 3) = .inl h := by
    have h3eq : (Sum.inr 3 : Fin (4 * n) ⊕ Fin 4) =
        (virtSlotMatching D₁ (Fin.last n)).val (.inr 2) := hM_2.symm
    rw [virtPinchedOnce, h3eq, PerfectMatching.reconnect_val_val_right h02, hM_0]
  have hloop02 : (virtSlotMatching D₁ (Fin.last n)).val (.inr 0) ≠ .inr 2 := by
    rw [hM_0]; exact Sum.inl_ne_inr
  have hloop13 : (virtPinchedOnce D₁ (Fin.last n)).val (.inr 1) ≠ .inr 3 := by
    rw [hP1_1]; exact Sum.inl_ne_inr
  refine PDCode.ext hD.symm ?_ ?_ (funext fun i ↦ by
    rw [virtualizeCrossing_overPair, Fin.succAbove_last]
    exact reidemeisterOne_overPair_castSucc D h b i)
  · refine Subtype.ext (Equiv.ext fun x ↦ ?_)
    apply Sum.inl_injective (β := Fin 4)
    change Sum.inl ((virtualizeCrossing D₁ (Fin.last n)).edgePair.val x) =
      Sum.inl (D.edgePair.val x)
    rw [virtualizeCrossing, PerfectMatching.inl_restrictInl_val, virtPinchedTwice]
    by_cases hxh : x = h
    · subst x
      have hheq : (Sum.inl h : Fin (4 * n) ⊕ Fin 4) =
          (virtPinchedOnce D₁ (Fin.last n)).val (.inr 3) := hP1_3.symm
      rw [hheq, PerfectMatching.reconnect_val_val_right h13, hP1_1]
    · by_cases hxe : x = D.edgePair.val h
      · subst x
        have heheq : (Sum.inl (D.edgePair.val h) : Fin (4 * n) ⊕ Fin 4) =
            (virtPinchedOnce D₁ (Fin.last n)).val (.inr 1) := hP1_1.symm
        rw [heheq, PerfectMatching.reconnect_val_val_self h13, hP1_3, D.edgePair.apply_apply]
      · have hM_ne : (virtSlotMatching D₁ (Fin.last n)).val (.inl x) = .inl (D.edgePair.val x) := by
          rw [hM_x]
          dsimp only [D₁]
          rw [reidemeisterOne_edgePair_inl_of_ne D h b hxh hxe, Equiv.symm_apply_apply]
        have hP1_ne : (virtPinchedOnce D₁ (Fin.last n)).val (.inl x) = .inl (D.edgePair.val x) := by
          rw [virtPinchedOnce, PerfectMatching.reconnect_val_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
            (by rw [hM_0]; exact Sum.inl_injective.ne hxh) (by rw [hM_2]; exact Sum.inl_ne_inr),
            hM_ne]
        rw [PerfectMatching.reconnect_val_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
          (by rw [hP1_1]; exact Sum.inl_injective.ne hxe)
          (by rw [hP1_3]; exact Sum.inl_injective.ne hxh), hP1_ne]
  · rw [virtualizeCrossing_crossinglessComponentCount, detachedVirtualCircleCount,
      ite_eq_right hloop02, ite_eq_right hloop13, add_zero, add_zero]
    exact reidemeisterOne_crossinglessComponentCount D h b

/-- Relabelling half-edges to position order commutes with crossing virtualization. -/
theorem virtualizeCrossing_relabel_halfEdge {n : ℕ} (D : PDCode (n + 1)) (c : Fin (n + 1)) :
    virtualizeCrossing (D.relabel D.halfEdge.symm (Equiv.refl (Fin (n + 1)))) c =
      virtualizeCrossing D c := by
  set D' := D.relabel D.halfEdge.symm (Equiv.refl (Fin (n + 1)))
  have hslot : virtSlotEquiv D' c = (virtSlotEquiv D c).trans D.halfEdge.symm := by
    ext x; rcases x with y | k
    · obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective y
      rw [virtSlotEquiv_inl, Equiv.trans_apply, virtSlotEquiv_inl]
      simp [D', PDCode.crossing_apply]
    · rw [virtSlotEquiv_inr, Equiv.trans_apply, virtSlotEquiv_inr]
      simp [D', PDCode.crossing_apply]
  have hmatch : virtSlotMatching D' c = virtSlotMatching D c := by
    apply Subtype.ext; ext x
    rw [virtSlotMatching_val, virtSlotMatching_val, hslot]
    simp [D', Equiv.permCongr_apply]
  refine PDCode.ext rfl ?_ ?_ (funext fun i ↦ by simp [D', virtualizeCrossing_overPair])
  · simp only [virtualizeCrossing, virtPinchedTwice, virtPinchedOnce, hmatch]
  · simp only [virtualizeCrossing_crossinglessComponentCount, detachedVirtualCircleCount, D',
      relabel_crossinglessComponentCount, virtPinchedOnce, hmatch]
    rfl

end Unoriented

/-! ### Oriented virtual link diagrams, generalized Reidemeister moves, and virtualization -/

namespace Oriented

open TauCeti.OrientedPDCode Unoriented

/-- Generating moves of generalized Reidemeister equivalence on oriented virtual link diagrams.
Every classical Reidemeister move is included, and `insertClasp` is permitted between arbitrary
distinct arcs (capturing virtual detour moves `VR1`–`VR4`). -/
inductive IsVirtualReidemeisterMove : (Σ n, OrientedPDCode n) → (Σ n, OrientedPDCode n) → Prop
  /-- Relabelling half-edges and crossings. -/
  | relabel {n m : ℕ} (D : OrientedPDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
      (cross : Fin n ≃ Fin m) :
      IsVirtualReidemeisterMove ⟨n, D⟩ ⟨m, D.relabel half cross⟩
  /-- Reading a crossing from its next slot. -/
  | rotateCrossing {n : ℕ} (D : OrientedPDCode n) (i : Fin n) :
      IsVirtualReidemeisterMove ⟨n, D⟩ ⟨n, D.rotateCrossing i⟩
  /-- First Reidemeister move: kink added to an arc. -/
  | reidemeisterOne {n : ℕ} (D : OrientedPDCode n) (h : Fin (4 * n)) (b : Bool) :
      IsVirtualReidemeisterMove ⟨n, D⟩ ⟨n + 1, D.reidemeisterOne h b⟩
  /-- First Reidemeister move on a crossing-free circle. -/
  | adjoinKink {n : ℕ} (D : OrientedPDCode n) (o b : Bool) :
      IsVirtualReidemeisterMove ⟨n, D.adjoinCircle o⟩ ⟨n + 1, D.adjoinKink o b⟩
  /-- Second Reidemeister move between two distinct arcs (after any virtual detours). -/
  | insertClasp {n : ℕ} (D : OrientedPDCode n) (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p)
      (hqe : q ≠ D.edgePair.val p) :
      IsVirtualReidemeisterMove ⟨n, D⟩ ⟨n + 2, D.insertClasp p q b hqp hqe⟩
  /-- Second Reidemeister move between an arc and a crossing-free circle. -/
  | insertCircleClasp {n : ℕ} (D : OrientedPDCode n) (p : Fin (4 * n)) (o b : Bool) :
      IsVirtualReidemeisterMove ⟨n, D.adjoinCircle o⟩ ⟨n + 2, D.insertCircleClasp p o b⟩
  /-- Second Reidemeister move between two crossing-free circles. -/
  | adjoinTwoCircleClasp {n : ℕ} (D : OrientedPDCode n) (o₁ o₂ b : Bool) :
      IsVirtualReidemeisterMove ⟨n, (D.adjoinCircle o₁).adjoinCircle o₂⟩
        ⟨n + 2, D.adjoinTwoCircleClasp o₁ o₂ b⟩
  /-- Third Reidemeister move across a triangle of three crossings. -/
  | reidemeisterThree {n : ℕ} (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n)
      (h : D.HasReidemeisterThreeTriangle c) :
      IsVirtualReidemeisterMove ⟨n, D⟩ ⟨n, D.reidemeisterThree c⟩

/-- Generalized Reidemeister equivalence of oriented virtual link diagrams. -/
def VirtualReidemeisterEquiv {n m : ℕ} (D : OrientedPDCode n) (D' : OrientedPDCode m) : Prop :=
  Relation.EqvGen IsVirtualReidemeisterMove ⟨n, D⟩ ⟨m, D'⟩

/-- Defining characterization of `Oriented.VirtualReidemeisterEquiv`. -/
theorem virtualReidemeisterEquiv_def {n m : ℕ} (D : OrientedPDCode n) (D' : OrientedPDCode m) :
    VirtualReidemeisterEquiv D D' ↔ Relation.EqvGen IsVirtualReidemeisterMove ⟨n, D⟩ ⟨m, D'⟩ :=
  Iff.rfl

/-- Every classical generating Reidemeister move is a generalized Reidemeister move. -/
theorem IsReidemeisterMove.toIsVirtualReidemeisterMove {x y : Σ n, OrientedPDCode n}
    (h : IsReidemeisterMove x y) : IsVirtualReidemeisterMove x y := by
  rcases h with ⟨D, half, cross⟩ | ⟨D, i⟩ | ⟨D, h, b⟩ | ⟨D, o, b⟩ |
    ⟨D, p, q, b, hqp, hqe, _⟩ | ⟨D, p, o, b⟩ | ⟨D, o₁, o₂, b⟩ | ⟨D, c, htri⟩
  · exact .relabel D half cross
  · exact .rotateCrossing D i
  · exact .reidemeisterOne D h b
  · exact .adjoinKink D o b
  · exact .insertClasp D p q b hqp hqe
  · exact .insertCircleClasp D p o b
  · exact .adjoinTwoCircleClasp D o₁ o₂ b
  · exact .reidemeisterThree D c htri

/-- Classical Reidemeister equivalence implies generalized Reidemeister equivalence. -/
theorem ReidemeisterEquiv.toVirtualReidemeisterEquiv {n m : ℕ} {D : OrientedPDCode n}
    {D' : OrientedPDCode m} (h : ReidemeisterEquiv D D') : VirtualReidemeisterEquiv D D' := by
  rw [TauCeti.OrientedPDCode.reidemeisterEquiv_def] at h
  suffices ∀ a b : Σ k, OrientedPDCode k, Relation.EqvGen IsReidemeisterMove a b →
      Relation.EqvGen IsVirtualReidemeisterMove a b from this _ _ h
  intro a b hab
  induction hab with
  | rel _ _ hm => exact Relation.EqvGen.rel _ _ (IsReidemeisterMove.toIsVirtualReidemeisterMove hm)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Forgetting orientations sends an oriented generalized Reidemeister move to an unoriented one. -/
theorem IsVirtualReidemeisterMove.toPDCode {x y : Σ n, OrientedPDCode n}
    (h : IsVirtualReidemeisterMove x y) :
    Unoriented.IsVirtualReidemeisterMove ⟨x.1, x.2.toPDCode⟩ ⟨y.1, y.2.toPDCode⟩ := by
  rcases h with ⟨D, half, cross⟩ | ⟨D, i⟩ | ⟨D, h, b⟩ | ⟨D, o, b⟩ |
    ⟨D, p, q, b, hqp, hqe⟩ | ⟨D, p, o, b⟩ | ⟨D, o₁, o₂, b⟩ | ⟨D, c, htri⟩ <;> dsimp only
  · rw [relabel_toPDCode]; exact .relabel D.toPDCode half cross
  · rw [toPDCode_rotateCrossing]; exact .rotateCrossing D.toPDCode i
  · rw [toPDCode_reidemeisterOne]; exact .reidemeisterOne D.toPDCode h b
  · rw [toPDCode_adjoinCircle, toPDCode_adjoinKink]; exact .adjoinKink D.toPDCode b
  · rw [toPDCode_insertClasp]; exact .insertClasp D.toPDCode p q b hqp hqe
  · rw [toPDCode_adjoinCircle, toPDCode_insertCircleClasp]; exact .insertCircleClasp D.toPDCode p b
  · rw [toPDCode_adjoinCircle, toPDCode_adjoinCircle, toPDCode_adjoinTwoCircleClasp]
    exact .adjoinTwoCircleClasp D.toPDCode b
  · rw [toPDCode_reidemeisterThree]; exact .reidemeisterThree D.toPDCode c htri

/-- Every oriented generalized Reidemeister move preserves `componentCount`. -/
theorem IsVirtualReidemeisterMove.componentCount_eq {x y : Σ n, OrientedPDCode n}
    (h : IsVirtualReidemeisterMove x y) :
    x.2.toPDCode.componentCount = y.2.toPDCode.componentCount :=
  h.toPDCode.componentCount_eq

namespace VirtualReidemeisterEquiv

/-- Reflexivity of `Oriented.VirtualReidemeisterEquiv`. -/
@[refl] theorem refl {n : ℕ} (D : OrientedPDCode n) : VirtualReidemeisterEquiv D D :=
  Relation.EqvGen.refl _

/-- Symmetry of `Oriented.VirtualReidemeisterEquiv`. -/
@[symm] theorem symm {n m : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : VirtualReidemeisterEquiv D D') : VirtualReidemeisterEquiv D' D :=
  Relation.EqvGen.symm _ _ h

/-- Transitivity of `Oriented.VirtualReidemeisterEquiv`. -/
@[trans] theorem trans {n m k : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    {D'' : OrientedPDCode k} (h₁ : VirtualReidemeisterEquiv D D')
    (h₂ : VirtualReidemeisterEquiv D' D'') : VirtualReidemeisterEquiv D D'' :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- Forgetting orientations sends `Oriented.VirtualReidemeisterEquiv` to
`Unoriented.VirtualReidemeisterEquiv`. -/
theorem toPDCode {n m : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : VirtualReidemeisterEquiv D D') :
    Unoriented.VirtualReidemeisterEquiv D.toPDCode D'.toPDCode := by
  suffices ∀ a b : Σ k, OrientedPDCode k, Relation.EqvGen IsVirtualReidemeisterMove a b →
      Unoriented.VirtualReidemeisterEquiv a.2.toPDCode b.2.toPDCode from this _ _ h
  intro a b hab
  induction hab with
  | rel _ _ hm => exact Relation.EqvGen.rel _ _ hm.toPDCode
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Oriented generalized Reidemeister equivalence preserves `componentCount`. -/
theorem componentCount_eq {n m : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : VirtualReidemeisterEquiv D D') :
    D.toPDCode.componentCount = D'.toPDCode.componentCount :=
  h.toPDCode.componentCount_eq

end VirtualReidemeisterEquiv

/-- Any zero-crossing virtual knot diagram (`D.toPDCode.componentCount = 1`) is a crossing-free
oriented unknot `OrientedPDCode.unknot o`. -/
theorem eq_unknot_of_zero_componentCount_one (D : OrientedPDCode 0)
    (hc : D.toPDCode.componentCount = 1) : ∃ o : Bool, D = OrientedPDCode.unknot o := by
  have hcard : D.crossinglessComponents.card = 1 := by
    rw [D.card_crossinglessComponents]
    simpa [PDCode.componentCount_eq] using hc
  obtain ⟨o, ho⟩ := Multiset.card_eq_one.mp hcard
  have hu : (OrientedPDCode.unknot o).toPDCode.componentCount = 1 := by
    rw [PDCode.componentCount_eq, ← (OrientedPDCode.unknot o).card_crossinglessComponents,
      crossinglessComponents_unknot]
    simp
  refine ⟨o, OrientedPDCode.ext
    ((eq_unlink_of_zero D.toPDCode).trans (by rw [hc, ← hu]; exact (eq_unlink_of_zero _).symm))
    (funext (·.elim0)) ?_⟩
  simp [ho]

private theorem orientation_virtSlotEquiv_opposite {n : ℕ} (D : OrientedPDCode (n + 1))
    (c : Fin (n + 1)) (k : Fin 4) :
    D.orientation (virtSlotEquiv D.toPDCode c (.inr (PDCode.oppositeCrossingSlot k))) =
      !D.orientation (virtSlotEquiv D.toPDCode c (.inr k)) := by
  rw [virtSlotEquiv_inr, virtSlotEquiv_inr, PDCode.crossing_apply, PDCode.crossing_apply]
  exact D.orientation_oppositeCrossingSlot c k

private theorem orientation_reconnect_opposite {n : ℕ} (D : OrientedPDCode (n + 1))
    (c : Fin (n + 1)) (M : PerfectMatching (Fin (4 * n) ⊕ Fin 4))
    (hM : ∀ u, D.orientation (virtSlotEquiv D.toPDCode c (M.val u)) =
      !D.orientation (virtSlotEquiv D.toPDCode c u))
    (k : Fin 4) (u : Fin (4 * n) ⊕ Fin 4) :
    D.orientation (virtSlotEquiv D.toPDCode c
        ((M.reconnect (.inr k) (.inr (PDCode.oppositeCrossingSlot k))).val u)) =
      !D.orientation (virtSlotEquiv D.toPDCode c u) := by
  have hk : (Sum.inr (PDCode.oppositeCrossingSlot k) : Fin (4 * n) ⊕ Fin 4) ≠ .inr k :=
    Sum.inr_injective.ne (Fin.oppositeCrossingSlot_ne k)
  by_cases hu1 : u = .inr k
  · subst u
    rw [PerfectMatching.reconnect_val_self hk, orientation_virtSlotEquiv_opposite]
  by_cases hu2 : u = .inr (PDCode.oppositeCrossingSlot k)
  · subst u
    rw [PerfectMatching.reconnect_val_right hk, orientation_virtSlotEquiv_opposite, Bool.not_not]
  by_cases hm1 : M.val u = .inr k
  · have hu : u = M.val (.inr k) := (M.apply_eq_of_apply_eq hm1).symm
    rw [hu, PerfectMatching.reconnect_val_val_self hk, hM, orientation_virtSlotEquiv_opposite,
      hM, Bool.not_not]
  by_cases hm2 : M.val u = .inr (PDCode.oppositeCrossingSlot k)
  · have hu : u = M.val (.inr (PDCode.oppositeCrossingSlot k)) :=
      (M.apply_eq_of_apply_eq hm2).symm
    rw [hu, PerfectMatching.reconnect_val_val_right hk, hM, ← orientation_virtSlotEquiv_opposite,
      hM, Bool.not_not]
  · have hu1' : u ≠ M.val (.inr k) := fun h ↦ hm1 (by rw [h, M.apply_apply])
    have hu2' : u ≠ M.val (.inr (PDCode.oppositeCrossingSlot k)) :=
      fun h ↦ hm2 (by rw [h, M.apply_apply])
    rw [PerfectMatching.reconnect_val_of_ne hu1 hu2 hu1' hu2', hM]

private theorem virtualizeCrossing_orientation_edgePair {n : ℕ} (D : OrientedPDCode (n + 1))
    (c : Fin (n + 1)) (x : Fin (4 * n)) :
    D.orientation (virtSlotEquiv D.toPDCode c
        (.inl ((Unoriented.virtualizeCrossing D.toPDCode c).edgePair.val x))) =
      !D.orientation (virtSlotEquiv D.toPDCode c (.inl x)) := by
  have h0 : ∀ u, D.orientation (virtSlotEquiv D.toPDCode c
      ((virtSlotMatching D.toPDCode c).val u)) =
      !D.orientation (virtSlotEquiv D.toPDCode c u) := fun u ↦ by
    rw [virtSlotMatching_val, permCongr_apply, symm_symm, Equiv.apply_symm_apply,
      D.orientation_edgePair]
  have h1 : ∀ u, D.orientation (virtSlotEquiv D.toPDCode c
      ((virtPinchedOnce D.toPDCode c).val u)) =
      !D.orientation (virtSlotEquiv D.toPDCode c u) := fun u ↦ by
    simpa [virtPinchedOnce, PDCode.oppositeCrossingSlot_apply] using
      orientation_reconnect_opposite D c (virtSlotMatching D.toPDCode c) h0 0 u
  have h2 : ∀ u, D.orientation (virtSlotEquiv D.toPDCode c
      ((virtPinchedTwice D.toPDCode c).val u)) =
      !D.orientation (virtSlotEquiv D.toPDCode c u) := fun u ↦ by
    simpa [virtPinchedTwice, PDCode.oppositeCrossingSlot_apply] using
      orientation_reconnect_opposite D c (virtPinchedOnce D.toPDCode c) h1 1 u
  have hinl : Sum.inl ((Unoriented.virtualizeCrossing D.toPDCode c).edgePair.val x) =
      (virtPinchedTwice D.toPDCode c).val (.inl x) :=
    PerfectMatching.inl_restrictInl_val _ _ x
  rw [hinl]
  exact h2 (.inl x)

/-- **Crossing virtualization on oriented diagram codes**: replace the classical crossing `c` by a
virtual crossing, preserving all half-edge orientations on the remaining `n` crossings and
recording the orientations of any closed self-loops detached at `c`. -/
def virtualizeCrossing {n : ℕ} (D : OrientedPDCode (n + 1)) (c : Fin (n + 1)) :
    OrientedPDCode n where
  toPDCode := Unoriented.virtualizeCrossing D.toPDCode c
  orientation x := D.orientation (virtSlotEquiv D.toPDCode c (.inl x))
  orientation_edgePair := virtualizeCrossing_orientation_edgePair D c
  orientation_oppositeCrossingSlot i slot := by
    simp only [Unoriented.virtualizeCrossing_halfEdge, Perm.one_apply, virtSlotEquiv_inl]
    rw [PDCode.crossing_apply, PDCode.crossing_apply]
    exact D.orientation_oppositeCrossingSlot (c.succAbove i) slot
  crossinglessComponents :=
    (if (virtSlotMatching D.toPDCode c).val (.inr 0) = .inr 2 then
      {D.orientation (D.crossing c 0)} else 0) +
    (if (virtPinchedOnce D.toPDCode c).val (.inr 1) = .inr 3 then
      {D.orientation (D.crossing c 1)} else 0) +
    D.crossinglessComponents
  card_crossinglessComponents := by
    simp only [Unoriented.virtualizeCrossing_crossinglessComponentCount,
      detachedVirtualCircleCount, Multiset.card_add, D.card_crossinglessComponents]
    split_ifs <;> simp <;> omega

/-- Forgetting orientation on `Oriented.virtualizeCrossing` gives
`Unoriented.virtualizeCrossing`. -/
@[simp, grind =] theorem toPDCode_virtualizeCrossing {n : ℕ} (D : OrientedPDCode (n + 1))
    (c : Fin (n + 1)) :
    (virtualizeCrossing D c).toPDCode = Unoriented.virtualizeCrossing D.toPDCode c := (rfl)

/-- Half-edge orientations of `Oriented.virtualizeCrossing`. -/
@[simp] theorem orientation_virtualizeCrossing {n : ℕ} (D : OrientedPDCode (n + 1))
    (c : Fin (n + 1)) (x : Fin (4 * n)) :
    (virtualizeCrossing D c).orientation x =
      D.orientation (virtSlotEquiv D.toPDCode c (.inl x)) := (rfl)

/-- Crossingless component orientations of `Oriented.virtualizeCrossing`. -/
@[simp] theorem crossinglessComponents_virtualizeCrossing {n : ℕ} (D : OrientedPDCode (n + 1))
    (c : Fin (n + 1)) :
    (virtualizeCrossing D c).crossinglessComponents =
      (if (virtSlotMatching D.toPDCode c).val (.inr 0) = .inr 2 then
        {D.orientation (D.crossing c 0)} else 0) +
      (if (virtPinchedOnce D.toPDCode c).val (.inr 1) = .inr 3 then
        {D.orientation (D.crossing c 1)} else 0) +
      D.crossinglessComponents := (rfl)

/-- Oriented crossing virtualization preserves `componentCount`. -/
theorem componentCount_virtualizeCrossing {n : ℕ} (D : OrientedPDCode (n + 1))
    (c : Fin (n + 1)) :
    (virtualizeCrossing D c).toPDCode.componentCount = D.toPDCode.componentCount :=
  Unoriented.componentCount_virtualizeCrossing D.toPDCode c

/-- **Virtualizing an oriented Reidemeister I kink recovers the original code** when
`D.halfEdge = 1`. -/
theorem virtualizeCrossing_reidemeisterOne_last {n : ℕ} (D : OrientedPDCode n)
    (hD : D.halfEdge = 1) (h : Fin (4 * n)) (b : Bool) :
    virtualizeCrossing (D.reidemeisterOne h b) (Fin.last n) = D := by
  set D₁ := D.reidemeisterOne h b
  have hpd : (virtualizeCrossing D₁ (Fin.last n)).toPDCode = D.toPDCode := by
    rw [toPDCode_virtualizeCrossing, toPDCode_reidemeisterOne]
    exact Unoriented.virtualizeCrossing_reidemeisterOne_last D.toPDCode hD h b
  have hslot : virtSlotEquiv D₁.toPDCode (Fin.last n) = PDCode.halfEdgeSuccEquiv n := by
    ext x; rcases x with y | k
    · obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective y
      rw [virtSlotEquiv_inl, Fin.succAbove_last]
      simp [D₁, PDCode.crossing_apply, hD]
    · rw [virtSlotEquiv_inr]
      simp [D₁, PDCode.crossing_apply]
  have hM_0 : (virtSlotMatching D₁.toPDCode (Fin.last n)).val (.inr 0) = .inl h := by
    rw [virtSlotMatching_val, permCongr_apply, symm_symm, hslot]
    dsimp only [D₁]
    rw [toPDCode_reidemeisterOne, PDCode.reidemeisterOne_edgePair_inr_zero,
      Equiv.symm_apply_apply]
  have hM_1 : (virtSlotMatching D₁.toPDCode (Fin.last n)).val (.inr 1) =
      .inl (D.edgePair.val h) := by
    rw [virtSlotMatching_val, permCongr_apply, symm_symm, hslot]
    dsimp only [D₁]
    rw [toPDCode_reidemeisterOne, PDCode.reidemeisterOne_edgePair_inr_one,
      Equiv.symm_apply_apply]
  have hM_2 : (virtSlotMatching D₁.toPDCode (Fin.last n)).val (.inr 2) = .inr 3 := by
    rw [virtSlotMatching_val, permCongr_apply, symm_symm, hslot]
    dsimp only [D₁]
    rw [toPDCode_reidemeisterOne, PDCode.reidemeisterOne_edgePair_inr_two,
      Equiv.symm_apply_apply]
  have hP1_1 : (virtPinchedOnce D₁.toPDCode (Fin.last n)).val (.inr 1) =
      .inl (D.edgePair.val h) := by
    rw [virtPinchedOnce, PerfectMatching.reconnect_val_of_ne (inr_ne_inr_of_ne (by decide))
      (inr_ne_inr_of_ne (by decide)) (by rw [hM_0]; exact Sum.inr_ne_inl)
      (by rw [hM_2]; exact inr_ne_inr_of_ne (by decide)), hM_1]
  have hloop02 : (virtSlotMatching D₁.toPDCode (Fin.last n)).val (.inr 0) ≠ .inr 2 := by
    rw [hM_0]; exact Sum.inl_ne_inr
  have hloop13 : (virtPinchedOnce D₁.toPDCode (Fin.last n)).val (.inr 1) ≠ .inr 3 := by
    rw [hP1_1]; exact Sum.inl_ne_inr
  apply OrientedPDCode.ext hpd
  · funext x
    change D₁.orientation (virtSlotEquiv D₁.toPDCode (Fin.last n) (.inl x)) = D.orientation x
    rw [hslot]
    exact orientation_reidemeisterOne_inl D h b x
  · change (if (virtSlotMatching D₁.toPDCode (Fin.last n)).val (.inr 0) = .inr 2 then
      {D₁.orientation (D₁.crossing (Fin.last n) 0)} else 0) +
      (if (virtPinchedOnce D₁.toPDCode (Fin.last n)).val (.inr 1) = .inr 3 then
      {D₁.orientation (D₁.crossing (Fin.last n) 1)} else 0) +
      D₁.crossinglessComponents = D.crossinglessComponents
    rw [ite_eq_right hloop02, ite_eq_right hloop13]
    simp [D₁]

/-- Single step of crossing virtualization on oriented virtual link diagrams. -/
def IsVirtualizationMove (x y : Σ n, OrientedPDCode n) : Prop :=
  ∃ (n : ℕ) (D : OrientedPDCode (n + 1)) (c : Fin (n + 1)),
    x = ⟨n + 1, D⟩ ∧ y = ⟨n, virtualizeCrossing D c⟩

/-- Equivalence relation generated by generalized Reidemeister moves and crossing
virtualizations. -/
def VirtualizationEquiv {n m : ℕ} (D : OrientedPDCode n) (D' : OrientedPDCode m) : Prop :=
  Relation.EqvGen (fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsVirtualizationMove x y)
    ⟨n, D⟩ ⟨m, D'⟩

/-- Every crossing virtualization step preserves `componentCount`. -/
theorem IsVirtualizationMove.componentCount_eq {x y : Σ n, OrientedPDCode n}
    (h : IsVirtualizationMove x y) :
    x.2.toPDCode.componentCount = y.2.toPDCode.componentCount := by
  rcases h with ⟨n, D, c, rfl, rfl⟩
  exact (componentCount_virtualizeCrossing D c).symm

/-- **Unknotting and unlinking by crossing virtualization**: every oriented virtual link diagram
`D : OrientedPDCode n` can be transformed into a zero-crossing trivial unlink diagram by a finite
sequence of crossing virtualizations (and when `D` has `1` component, into `unknot o`). -/
theorem exists_unlink_virtualizationEquiv :
    ∀ {n : ℕ} (D : OrientedPDCode n),
      ∃ orientations : Multiset Bool,
        orientations.card = D.toPDCode.componentCount ∧
        VirtualizationEquiv D (OrientedPDCode.unlink orientations)
  | 0, D => by
    refine ⟨D.crossinglessComponents, ?_, ?_⟩
    · rw [D.card_crossinglessComponents]
      simp [PDCode.componentCount_eq]
    · rw [← eq_unlink D]
      exact Relation.EqvGen.refl _
  | n + 1, D => by
    let c : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    obtain ⟨orientations, hcard, heq⟩ := exists_unlink_virtualizationEquiv (virtualizeCrossing D c)
    rw [componentCount_virtualizeCrossing] at hcard
    refine ⟨orientations, hcard, Relation.EqvGen.trans _ _ _ ?_ heq⟩
    exact Relation.EqvGen.rel _ _ (Or.inr ⟨n, D, c, rfl, rfl⟩)

/-- If a perfect matching on `Fin (4 * n) ⊕ Fin 4` preserves the `Sum.inr` block, then reconnecting
two `Sum.inr` elements still preserves the `Sum.inr` block. -/
theorem reconnect_inr_closed {n : ℕ} (M : PerfectMatching (Fin (4 * n) ⊕ Fin 4)) (a b : Fin 4)
    (hM : ∀ q : Fin 4, ∃ r : Fin 4, M.val (.inr q) = .inr r) (q : Fin 4) :
    ∃ r : Fin 4, (M.reconnect (.inr a) (.inr b)).val (.inr q) = .inr r := by
  rcases eq_or_ne a b with rfl | hab
  · rw [PerfectMatching.reconnect_self]; exact hM q
  have hba : (Sum.inr b : Fin (4 * n) ⊕ Fin 4) ≠ .inr a := Sum.inr_injective.ne hab.symm
  rcases eq_or_ne q a with rfl | hqa
  · rw [PerfectMatching.reconnect_val_self hba]; exact ⟨b, rfl⟩
  rcases eq_or_ne q b with rfl | hqb
  · rw [PerfectMatching.reconnect_val_right hba]; exact ⟨a, rfl⟩
  by_cases hMa : M.val (.inr q) = .inr a
  · have hq_eq : M.val (.inr a) = .inr q :=
      (congrArg M.val hMa).symm.trans (PerfectMatching.apply_apply M (.inr q))
    rw [← hq_eq, PerfectMatching.reconnect_val_val_self hba]; exact hM b
  by_cases hMb : M.val (.inr q) = .inr b
  · have hq_eq : M.val (.inr b) = .inr q :=
      (congrArg M.val hMb).symm.trans (PerfectMatching.apply_apply M (.inr q))
    rw [← hq_eq, PerfectMatching.reconnect_val_val_right hba]; exact hM a
  have hqa' : (Sum.inr q : Fin (4 * n) ⊕ Fin 4) ≠ M.val (.inr a) :=
    fun h ↦ hMa ((congrArg M.val h).trans (PerfectMatching.apply_apply M (.inr a)))
  have hqb' : (Sum.inr q : Fin (4 * n) ⊕ Fin 4) ≠ M.val (.inr b) :=
    fun h ↦ hMb ((congrArg M.val h).trans (PerfectMatching.apply_apply M (.inr b)))
  rw [PerfectMatching.reconnect_val_of_ne (Sum.inr_injective.ne hqa)
    (Sum.inr_injective.ne hqb) hqa' hqb']
  exact hM q

/-- When all four slots of the last crossing pair among themselves (`Sum.inr` block closed),
virtualizing the last crossing leaves every `Sum.inl x` pairing unchanged. -/
theorem edgePair_inl_of_virtSlot_inr_closed {n : ℕ} (D : OrientedPDCode (n + 1))
    (hhalf : D.toPDCode.halfEdge = 1)
    (h_inr0 : ∀ q : Fin 4,
      ∃ r : Fin 4, (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr q) = .inr r)
    (x : Fin (4 * n)) :
    D.edgePair.val ((PDCode.halfEdgeSuccEquiv n) (.inl x)) =
      (PDCode.halfEdgeSuccEquiv n) (.inl ((virtualizeCrossing D (Fin.last n)).edgePair.val x)) := by
  let V := virtualizeCrossing D (Fin.last n)
  have h_inr1 : ∀ q : Fin 4,
      ∃ r : Fin 4, (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr q) = .inr r :=
    fun q ↦ by rw [virtPinchedOnce_def]; exact reconnect_inr_closed _ 0 2 h_inr0 q
  have hx0 : ∀ q : Fin 4, (Sum.inl x : Fin (4 * n) ⊕ Fin 4) ≠
      (virtSlotMatching D.toPDCode (Fin.last n)).val (.inr q) := fun q h ↦ by
    obtain ⟨r, hr⟩ := h_inr0 q; rw [hr] at h; cases h
  have hx1 : ∀ q : Fin 4, (Sum.inl x : Fin (4 * n) ⊕ Fin 4) ≠
      (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inr q) := fun q h ↦ by
    obtain ⟨r, hr⟩ := h_inr1 q; rw [hr] at h; cases h
  have h1 : (virtPinchedOnce D.toPDCode (Fin.last n)).val (.inl x) =
      (virtSlotMatching D.toPDCode (Fin.last n)).val (.inl x) := by
    rw [virtPinchedOnce_def,
      PerfectMatching.reconnect_val_of_ne Sum.inl_ne_inr Sum.inl_ne_inr (hx0 0) (hx0 2)]
  have h2 : (virtPinchedTwice D.toPDCode (Fin.last n)).val (.inl x) =
      (virtSlotMatching D.toPDCode (Fin.last n)).val (.inl x) := by
    rw [virtPinchedTwice_def,
      PerfectMatching.reconnect_val_of_ne Sum.inl_ne_inr Sum.inl_ne_inr (hx1 1) (hx1 3), h1]
  have hV_ep : (virtPinchedTwice D.toPDCode (Fin.last n)).val (.inl x) =
      .inl (V.toPDCode.edgePair.val x) := by
    rw [virtPinchedTwice_val, Perm.sumCongr_apply, Sum.map_inl]; simp [V]
  have hm : (virtSlotMatching D.toPDCode (Fin.last n)).val (.inl x) =
      .inl (V.edgePair.val x) := h2.symm.trans hV_ep
  obtain ⟨⟨i, k⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective x
  have hmatch := (virtSlotMatching_val_inl_eq_iff D.toPDCode (Fin.last n) i k).mp hm
  have hslot : virtSlotEquiv D.toPDCode (Fin.last n) = PDCode.halfEdgeSuccEquiv n := by
    ext1 u; rcases u with y | s
    · obtain ⟨⟨j, l⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective y
      rw [virtSlotEquiv_inl]; simp [hhalf]
    · rw [virtSlotEquiv_inr]; simp [hhalf]
  rw [hslot] at hmatch
  simpa [V, hhalf] using hmatch

end Oriented

end Papers.arxiv_2211_00459
