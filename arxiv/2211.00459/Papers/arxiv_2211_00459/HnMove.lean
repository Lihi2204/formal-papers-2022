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

public import PaperLib.KnotTheory.PDCode.LinkingNumber.Basic
public import PaperLib.KnotTheory.PDCode.RegularIsotopy
public import TauCeti.KnotTheory.PDCode.Oriented.Reconnect

import Mathlib.Logic.Equiv.Fintype
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# The Hoste–Nakanishi–Taniyama $H(m)$-Move and $SH(m)$-Move on Diagram Codes

This module formalizes the combinatorial $H(m)$-move and $SH(m)$-move of Hoste, Nakanishi, and
Taniyama on unoriented and oriented link diagram codes (`TauCeti.PDCode` and
`TauCeti.OrientedPDCode`), proves universal orientability of finite diagram codes, develops the
exact component-count and cycle calculus of two-arc reconnection (`TauCeti.PDCode.reconnect`), and
proves the algebraic realization of any $H(m)$-move (and $SH(m)$-move) for $m \ge 1$ by a single
$H(m + 2)$-move (respectively $SH(m + 2)$-move) conjugated by two first Reidemeister kink
insertions.

## Main declarations

* `Unoriented.HasDistinctArcs`, `Unoriented.hmMatching`, `Unoriented.hmRewire`,
  `Unoriented.hmRewire_two_eq_reconnect`: distinct-arc predicate, cyclic $H(m)$ matching,
  diagram rewiring, and the $m = 2$ specialization to `TauCeti.PDCode.reconnect`.
* `Unoriented.IsHmMove`, `Unoriented.IsHmMove.componentCount_eq`, `Unoriented.IsHmMove.symm`,
  `Unoriented.IsHmMove.relabel`: unoriented $H(m)$-moves, symmetry, and relabelling invariance.
* `Unoriented.exists_orientedPDCode`: every unoriented `PDCode n` admits a compatible
  `OrientedPDCode n` orientation.
* `Oriented.IsHmMove`, `Oriented.shmRewire`, `Oriented.IsSHmMove`,
  `Oriented.IsSHmMove.toIsHmMove`, `Oriented.IsHmMove.symm`,
  `Oriented.IsSHmMove.symm`: oriented $H(m)$-moves and orientation-preserving $SH(m)$-moves.
* `Unoriented.SameCrossingComponent`, `Unoriented.sameCrossingComponent_iff_componentOfHalfEdge_eq`,
  `Unoriented.componentCount_reconnect_of_sameCycle`,
  `Unoriented.sameCrossingComponent_reconnect_iff_of_sameCycle`,
  `Unoriented.componentCount_reconnect_of_sameCycle_edgePair`,
  `Unoriented.componentCount_reconnect_add_one_of_not_sameCrossingComponent`,
  `Unoriented.componentCount_reconnect_eq_or_edgePair_eq_of_sameCrossingComponent`,
  `Unoriented.IsHmMove.sameCrossingComponent_eq_of_two`: unoriented crossing-component equivalence,
  exact three-way reconnection trichotomy, and $H(2)$ component-partition invariance.
* `Unoriented.hmLiftTwoEmbedding`, `Unoriented.hmRewire_hmLiftTwoEmbedding`,
  `Unoriented.IsHmMove.exists_isHmMove_add_two`, `Oriented.IsHmMove.exists_isHmMove_add_two`,
  `Oriented.IsSHmMove.exists_isSHmMove_add_two`: realization of $H(m)$- and $SH(m)$-moves
  ($m \ge 1$) via an $H(m + 2)$- or $SH(m + 2)$-move and two first Reidemeister kink insertions.

## Source correspondence

* `arXiv:2211.00459v2`, Section 1 (p. 3, Fig. 5): Hoste–Nakanishi–Taniyama
  $H(n)$-move and $SH(n)$-move on unoriented and oriented diagrams (`Unoriented.hmRewire`,
  `Unoriented.IsHmMove`, `Oriented.IsHmMove`, `Oriented.IsSHmMove`,
  `Unoriented.exists_orientedPDCode`).
* `arXiv:2211.00459v2`, Section 2, Lemma 2.3 (`\label{lem3}`, Fig. 8): realization
  of an $H(n)$-move by an $H(n + 2)$-move together with two Reidemeister I kink moves
  (`Unoriented.hmRewire_hmLiftTwoEmbedding`, `Unoriented.IsHmMove.exists_isHmMove_add_two`,
  `Oriented.IsHmMove.exists_isHmMove_add_two`,
  `Oriented.IsSHmMove.exists_isSHmMove_add_two`).
-/

public section

namespace Papers.arxiv_2211_00459

open TauCeti Equiv Equiv.Perm

namespace Unoriented

open TauCeti.PDCode

/-! ### Distinct-arc embeddings and the cyclic $H(m)$ rewiring -/
section HmRewire
variable {n m : ℕ}
/-- An embedding `h : Fin m ↪ Fin (4 * n)` selects `m` pairwise distinct arcs of `D` when no
selected half-edge `h i` is the arc-partner `D.edgePair.val (h j)` of any selected half-edge. -/
def HasDistinctArcs (D : PDCode n) (h : Fin m ↪ Fin (4 * n)) : Prop :=
  ∀ i j : Fin m, h i ≠ D.edgePair.val (h j)
/-- Defining characterization of `Unoriented.HasDistinctArcs`. -/
theorem hasDistinctArcs_def (D : PDCode n) (h : Fin m ↪ Fin (4 * n)) :
    HasDistinctArcs D h ↔ ∀ i j : Fin m, h i ≠ D.edgePair.val (h j) := Iff.rfl
/-- Unfolding equivalence for `Unoriented.HasDistinctArcs`. -/
@[simp, grind =] theorem hasDistinctArcs_iff {D : PDCode n} {h : Fin m ↪ Fin (4 * n)} :
    HasDistinctArcs D h ↔ ∀ i j : Fin m, h i ≠ D.edgePair.val (h j) := Iff.rfl
/-- Finite decidability of `Unoriented.HasDistinctArcs`. -/
instance instDecidableHasDistinctArcs (D : PDCode n) (h : Fin m ↪ Fin (4 * n)) :
    Decidable (HasDistinctArcs D h) :=
  inferInstanceAs (Decidable (∀ i j : Fin m, h i ≠ D.edgePair.val (h j)))
/-- Under `HasDistinctArcs`, no arc-partner `D.edgePair.val (h j)` belongs to `Set.range h`. -/
theorem HasDistinctArcs.edgePair_notMem_range {D : PDCode n} {h : Fin m ↪ Fin (4 * n)}
    (hh : HasDistinctArcs D h) (j : Fin m) : D.edgePair.val (h j) ∉ Set.range h := by
  rintro ⟨i, hi⟩; exact hh i j hi
private def hmMatchingFun (D : PDCode n) (h : Fin m ↪ Fin (4 * n)) (x : Fin (4 * n)) :
    Fin (4 * n) :=
  match (List.finRange m).find? (fun r ↦ x == D.edgePair.val (h r)) with
  | some r => h (finRotate m r)
  | none =>
    match (List.finRange m).find? (fun s ↦ x == h s) with
    | some s => D.edgePair.val (h ((finRotate m).symm s))
    | none => D.edgePair.val x
private theorem viaFintypeEmbedding_symm_eq {α β : Type*} [Fintype α] [DecidableEq β]
    (e : Perm α) (f : α ↪ β) :
    (e.viaFintypeEmbedding f).symm = (e⁻¹ : Perm α).viaFintypeEmbedding f := by
  classical
  ext x; by_cases hx : x ∈ Set.range f
  · obtain ⟨a, rfl⟩ := hx; apply (e.viaFintypeEmbedding f).injective
    rw [Equiv.apply_symm_apply, (e⁻¹ : Perm α).viaFintypeEmbedding_apply_image,
      e.viaFintypeEmbedding_apply_image]; simp
  · rw [(e⁻¹ : Perm α).viaFintypeEmbedding_apply_notMem_range f hx, Equiv.symm_apply_eq,
      e.viaFintypeEmbedding_apply_notMem_range f hx]
private theorem hmMatchingFun_eq_permCongr (D : PDCode n) (h : Fin m ↪ Fin (4 * n))
    (hh : HasDistinctArcs D h) (x : Fin (4 * n)) :
    hmMatchingFun D h x = (((finRotate m).viaFintypeEmbedding h).permCongr D.edgePair.val) x := by
  dsimp only [hmMatchingFun]
  cases hfind₁ : (List.finRange m).find? (fun r ↦ x == D.edgePair.val (h r)) with
  | some r =>
    obtain rfl : x = D.edgePair.val (h r) := eq_of_beq (by simpa using List.find?_some hfind₁)
    rw [Equiv.permCongr_apply, viaFintypeEmbedding_symm_eq,
      ((finRotate m)⁻¹ : Perm (Fin m)).viaFintypeEmbedding_apply_notMem_range h
        (hh.edgePair_notMem_range r),
      D.edgePair.apply_apply, (finRotate m).viaFintypeEmbedding_apply_image]
  | none =>
    have hnot₁ : ∀ r : Fin m, x ≠ D.edgePair.val (h r) := fun r hr ↦
      (List.find?_eq_none.mp hfind₁) r (List.mem_finRange r) (beq_iff_eq.mpr hr)
    cases hfind₂ : (List.finRange m).find? (fun s ↦ x == h s) with
    | some s =>
      obtain rfl : x = h s := eq_of_beq (by simpa using List.find?_some hfind₂)
      rw [Equiv.permCongr_apply, viaFintypeEmbedding_symm_eq,
        ((finRotate m)⁻¹ : Perm (Fin m)).viaFintypeEmbedding_apply_image,
        (finRotate m).viaFintypeEmbedding_apply_notMem_range h (hh.edgePair_notMem_range _)]
      rfl
    | none =>
      have hnot₂ : x ∉ Set.range h := fun ⟨s, hs⟩ ↦
        (List.find?_eq_none.mp hfind₂) s (List.mem_finRange s) (beq_iff_eq.mpr hs.symm)
      have hnot₃ : D.edgePair.val x ∉ Set.range h := fun ⟨r, hr⟩ ↦
        hnot₁ r (D.edgePair.apply_eq_of_apply_eq hr.symm).symm
      rw [Equiv.permCongr_apply, viaFintypeEmbedding_symm_eq,
        ((finRotate m)⁻¹ : Perm (Fin m)).viaFintypeEmbedding_apply_notMem_range h hnot₂,
        (finRotate m).viaFintypeEmbedding_apply_notMem_range h hnot₃]
/-- The rewired perfect matching of an $H(m)$-move on `m` distinct arcs of `D`: for each
`r : Fin m`, `D.edgePair.val (h r)` is paired with `h (finRotate m r)`, while all half-edges
outside the `m` selected arcs keep their partners in `D.edgePair`. -/
def hmMatching (D : PDCode n) (h : Fin m ↪ Fin (4 * n)) (hh : HasDistinctArcs D h) :
    PerfectMatching (Fin (4 * n)) :=
  PerfectMatching.ofInvolutive (f := hmMatchingFun D h)
    (show Function.Involutive (hmMatchingFun D h) from fun x ↦ by
      simp only [hmMatchingFun_eq_permCongr D h hh, ← PerfectMatching.congr_val]
      exact (PerfectMatching.congr ((finRotate m).viaFintypeEmbedding h) D.edgePair).apply_apply x)
    (fun x ↦ by
      simp only [hmMatchingFun_eq_permCongr D h hh, ← PerfectMatching.congr_val]
      exact (PerfectMatching.congr ((finRotate m).viaFintypeEmbedding h) D.edgePair).apply_ne x)
/-- Expresses `Unoriented.hmMatching` as `PerfectMatching.congr` along the extension of
`finRotate m` through `h`. -/
theorem hmMatching_eq_congr (D : PDCode n) (h : Fin m ↪ Fin (4 * n)) (hh : HasDistinctArcs D h) :
    hmMatching D h hh = PerfectMatching.congr ((finRotate m).viaFintypeEmbedding h) D.edgePair :=
  Subtype.ext <| Equiv.ext fun x ↦ by
    rw [hmMatching, PerfectMatching.ofInvolutive_apply, hmMatchingFun_eq_permCongr D h hh,
      PerfectMatching.congr_val]
/-- Defining equation for the underlying permutation action of `Unoriented.hmMatching`. -/
theorem hmMatching_def (D : PDCode n) (h : Fin m ↪ Fin (4 * n)) (hh : HasDistinctArcs D h)
    (x : Fin (4 * n)) : (hmMatching D h hh).val x =
      (((finRotate m).viaFintypeEmbedding h).permCongr D.edgePair.val) x := by
  rw [hmMatching_eq_congr, PerfectMatching.congr_val]
/-- On `D.edgePair.val (h r)`, `hmMatching` pairs with `h (finRotate m r)`. -/
@[simp, grind =] theorem hmMatching_apply_edgePair_h (D : PDCode n) (h : Fin m ↪ Fin (4 * n))
    (hh : HasDistinctArcs D h) (r : Fin m) :
    (hmMatching D h hh).val (D.edgePair.val (h r)) = h (finRotate m r) := by
  rw [hmMatching_def, Equiv.permCongr_apply, viaFintypeEmbedding_symm_eq,
    ((finRotate m)⁻¹ : Perm (Fin m)).viaFintypeEmbedding_apply_notMem_range h
      (hh.edgePair_notMem_range r),
    D.edgePair.apply_apply, (finRotate m).viaFintypeEmbedding_apply_image]
/-- On `h r`, `hmMatching` pairs with `D.edgePair.val (h ((finRotate m).symm r))`. -/
@[simp, grind =] theorem hmMatching_apply_h (D : PDCode n) (h : Fin m ↪ Fin (4 * n))
    (hh : HasDistinctArcs D h) (r : Fin m) :
    (hmMatching D h hh).val (h r) = D.edgePair.val (h ((finRotate m).symm r)) := by
  rw [hmMatching_def, Equiv.permCongr_apply, viaFintypeEmbedding_symm_eq,
    ((finRotate m)⁻¹ : Perm (Fin m)).viaFintypeEmbedding_apply_image,
    (finRotate m).viaFintypeEmbedding_apply_notMem_range h (hh.edgePair_notMem_range _)]
  rfl
/-- Outside `Set.range h` and `Set.range (D.edgePair.val ∘ h)`, `hmMatching` agrees with
`D.edgePair.val`. -/
@[simp] theorem hmMatching_apply_of_notMem (D : PDCode n) (h : Fin m ↪ Fin (4 * n))
    (hh : HasDistinctArcs D h) {x : Fin (4 * n)} (hx₁ : x ∉ Set.range h)
    (hx₂ : x ∉ Set.range (D.edgePair.val ∘ h)) :
    (hmMatching D h hh).val x = D.edgePair.val x := by
  have hx₃ : D.edgePair.val x ∉ Set.range h := fun ⟨r, hr⟩ ↦
    hx₂ ⟨r, D.edgePair.apply_eq_of_apply_eq hr.symm⟩
  rw [hmMatching_def, Equiv.permCongr_apply, viaFintypeEmbedding_symm_eq,
    ((finRotate m)⁻¹ : Perm (Fin m)).viaFintypeEmbedding_apply_notMem_range h hx₁,
    (finRotate m).viaFintypeEmbedding_apply_notMem_range h hx₃]
/-- Pointwise inequality form of `hmMatching_apply_of_notMem` away from the `m` selected arcs. -/
theorem hmMatching_apply_of_ne (D : PDCode n) (h : Fin m ↪ Fin (4 * n))
    (hh : HasDistinctArcs D h) {x : Fin (4 * n)} (hx₁ : ∀ r, x ≠ h r)
    (hx₂ : ∀ r, x ≠ D.edgePair.val (h r)) : (hmMatching D h hh).val x = D.edgePair.val x :=
  hmMatching_apply_of_notMem D h hh (fun ⟨r, hr⟩ ↦ hx₁ r hr.symm) (fun ⟨r, hr⟩ ↦ hx₂ r hr.symm)
/-- For `m = 0`, `hmMatching` leaves `D.edgePair` unchanged. -/
@[simp] theorem hmMatching_zero (D : PDCode n) (h : Fin 0 ↪ Fin (4 * n))
    (hh : HasDistinctArcs D h) : hmMatching D h hh = D.edgePair :=
  Subtype.ext <| Equiv.ext fun x ↦ hmMatching_apply_of_ne D h hh (x := x) (·.elim0) (·.elim0)
/-- Rewire `m` distinct arcs of `D` by replacing `D.edgePair` with `hmMatching D h hh` while
keeping `halfEdge`, `crossinglessComponentCount`, and `overPair` unchanged. -/
def hmRewire (D : PDCode n) (h : Fin m ↪ Fin (4 * n)) (hh : HasDistinctArcs D h) : PDCode n :=
  ⟨D.halfEdge, hmMatching D h hh, D.crossinglessComponentCount, D.overPair⟩
/-- Defining equation for `Unoriented.hmRewire`. -/
theorem hmRewire_def (D : PDCode n) (h : Fin m ↪ Fin (4 * n)) (hh : HasDistinctArcs D h) :
    hmRewire D h hh = ⟨D.halfEdge, hmMatching D h hh, D.crossinglessComponentCount, D.overPair⟩ :=
  (rfl)
/-- Rewiring arcs preserves `halfEdge`. -/
@[simp, grind =] theorem hmRewire_halfEdge (D : PDCode n) (h : Fin m ↪ Fin (4 * n))
    (hh : HasDistinctArcs D h) : (hmRewire D h hh).halfEdge = D.halfEdge := (rfl)
/-- Rewiring arcs sets `edgePair` to `hmMatching D h hh`. -/
@[simp, grind =] theorem hmRewire_edgePair (D : PDCode n) (h : Fin m ↪ Fin (4 * n))
    (hh : HasDistinctArcs D h) : (hmRewire D h hh).edgePair = hmMatching D h hh := (rfl)
/-- Rewiring arcs preserves `crossinglessComponentCount`. -/
@[simp, grind =] theorem hmRewire_crossinglessComponentCount (D : PDCode n)
    (h : Fin m ↪ Fin (4 * n)) (hh : HasDistinctArcs D h) :
    (hmRewire D h hh).crossinglessComponentCount = D.crossinglessComponentCount := (rfl)
/-- Rewiring arcs preserves `overPair`. -/
@[simp, grind =] theorem hmRewire_overPair (D : PDCode n) (h : Fin m ↪ Fin (4 * n))
    (hh : HasDistinctArcs D h) : (hmRewire D h hh).overPair = D.overPair := (rfl)
/-- Rewiring arcs preserves `crossingTurn`. -/
@[simp] theorem crossingTurn_hmRewire (D : PDCode n) (h : Fin m ↪ Fin (4 * n))
    (hh : HasDistinctArcs D h) : (hmRewire D h hh).crossingTurn = D.crossingTurn := by
  rw [crossingTurn_def, crossingTurn_def, hmRewire_halfEdge]
/-- For `m = 0`, `hmRewire` leaves `D` unchanged. -/
@[simp] theorem hmRewire_zero (D : PDCode n) (h : Fin 0 ↪ Fin (4 * n))
    (hh : HasDistinctArcs D h) : hmRewire D h hh = D := by apply PDCode.ext <;> simp
/-- For `m = 1`, cyclic rotation of a single arc is the identity, so `hmRewire` returns `D`. -/
@[simp] theorem hmRewire_one (D : PDCode n) (h : Fin 1 ↪ Fin (4 * n))
    (hh : HasDistinctArcs D h) : hmRewire D h hh = D := by
  have hid : (finRotate 1).viaFintypeEmbedding h = Equiv.refl _ := by
    ext x; by_cases hx : x ∈ Set.range h
    · obtain ⟨r, rfl⟩ := hx
      rw [(finRotate 1).viaFintypeEmbedding_apply_image, Subsingleton.elim (finRotate 1 r) r,
        Equiv.refl_apply]
    · rw [(finRotate 1).viaFintypeEmbedding_apply_notMem_range h hx, Equiv.refl_apply]
  refine PDCode.ext rfl ?_ rfl rfl
  rw [hmRewire_edgePair, hmMatching_eq_congr, hid, PerfectMatching.congr_refl]
/-- **Exact $m = 2$ reconnection bridge**: rewiring two distinct arcs `h : Fin 2 ↪ Fin (4 * n)` via
`hmRewire` coincides with `D.reconnect (D.edgePair.val (h 0)) (h 1)`. -/
theorem hmRewire_two_eq_reconnect (D : PDCode n) (h : Fin 2 ↪ Fin (4 * n))
    (hh : HasDistinctArcs D h) :
    hmRewire D h hh = D.reconnect (D.edgePair.val (h 0)) (h 1) := by
  have hswap : (finRotate 2).viaFintypeEmbedding h = Equiv.swap (h 0) (h 1) := by
    apply Equiv.ext; intro x; by_cases hx : x ∈ Set.range h
    · obtain ⟨r, rfl⟩ := hx; rw [(finRotate 2).viaFintypeEmbedding_apply_image]
      fin_cases r <;> [simp [show finRotate 2 0 = 1 by decide];
        simp [show finRotate 2 1 = 0 by decide]]
    · rw [(finRotate 2).viaFintypeEmbedding_apply_notMem_range h hx,
        Equiv.swap_apply_of_ne_of_ne (fun h0 ↦ hx ⟨0, h0.symm⟩) (fun h1 ↦ hx ⟨1, h1.symm⟩)]
  refine PDCode.ext (by simp) (Subtype.ext ?_) (by simp) (by simp)
  rw [hmRewire_edgePair, hmMatching_eq_congr, hswap, reconnect_edgePair_val,
    D.edgePair.apply_apply, PerfectMatching.congr_val]
private theorem finRotate_rev_finRotate (r : Fin m) :
    finRotate m (Fin.rev (finRotate m r)) = Fin.rev r := by
  rcases m with _ | m; · exact r.elim0
  ext; simp only [coe_finRotate, Fin.val_rev, Fin.ext_iff, Fin.val_last]; split_ifs <;> omega
private theorem rev_finRotate_eq_symm_rev (r : Fin m) :
    Fin.rev (finRotate m r) = (finRotate m).symm (Fin.rev r) :=
  (finRotate m).injective (by rw [Equiv.apply_symm_apply, finRotate_rev_finRotate])
/-- Reversing the `Fin m` index order via `Fin.revPerm` preserves `HasDistinctArcs` on
`hmRewire D h hh`. -/
theorem HasDistinctArcs.rev_hmRewire {D : PDCode n} {h : Fin m ↪ Fin (4 * n)}
    (hh : HasDistinctArcs D h) :
    HasDistinctArcs (hmRewire D h hh) (Fin.revPerm.toEmbedding.trans h) := fun i j ↦ by
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Fin.revPerm_apply,
    hmRewire_edgePair, hmMatching_apply_h]
  exact hh (Fin.rev i) ((finRotate m).symm (Fin.rev j))
private theorem viaFintypeEmbedding_rev_hmRewire (h : Fin m ↪ Fin (4 * n)) :
    (finRotate m).viaFintypeEmbedding (Fin.revPerm.toEmbedding.trans h) =
      ((finRotate m).viaFintypeEmbedding h).symm := by
  rw [viaFintypeEmbedding_symm_eq]; apply Equiv.ext; intro x
  have hrange : Set.range (Fin.revPerm.toEmbedding.trans h) = Set.range h := by
    ext y; simp only [Set.mem_range, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Fin.revPerm_apply]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨Fin.rev r, hr⟩, fun ⟨r, hr⟩ ↦ ⟨Fin.rev r, by simpa using hr⟩⟩
  by_cases hx : x ∈ Set.range h
  · obtain ⟨r, rfl⟩ := hx
    have happ : h r = (Fin.revPerm.toEmbedding.trans h) (Fin.rev r) := by simp
    rw [((finRotate m)⁻¹ : Perm (Fin m)).viaFintypeEmbedding_apply_image, happ,
      (finRotate m).viaFintypeEmbedding_apply_image]
    change h (Fin.rev (finRotate m (Fin.rev r))) = h ((finRotate m).symm r)
    rw [rev_finRotate_eq_symm_rev, Fin.rev_rev]
  · have hx' : x ∉ Set.range (Fin.revPerm.toEmbedding.trans h) := by rwa [hrange]
    rw [((finRotate m)⁻¹ : Perm (Fin m)).viaFintypeEmbedding_apply_notMem_range h hx,
      (finRotate m).viaFintypeEmbedding_apply_notMem_range _ hx']
/-- Rewiring `hmRewire D h hh` along the reversed embedding `Fin.revPerm.toEmbedding.trans h`
recovers `D`. -/
@[simp] theorem hmRewire_rev (D : PDCode n) (h : Fin m ↪ Fin (4 * n))
    (hh : HasDistinctArcs D h) :
    hmRewire (hmRewire D h hh) (Fin.revPerm.toEmbedding.trans h) hh.rev_hmRewire = D := by
  refine PDCode.ext rfl ?_ rfl rfl
  rw [hmRewire_edgePair, hmMatching_eq_congr, hmRewire_edgePair, hmMatching_eq_congr,
    viaFintypeEmbedding_rev_hmRewire, PerfectMatching.congr_trans, Equiv.self_trans_symm,
    PerfectMatching.congr_refl]
/-- Mirroring preserves `HasDistinctArcs`. -/
theorem hasDistinctArcs_mirror {D : PDCode n} {h : Fin m ↪ Fin (4 * n)} :
    HasDistinctArcs D.mirror h ↔ HasDistinctArcs D h := by simp
/-- Mirroring commutes with `hmRewire`. -/
@[simp] theorem mirror_hmRewire (D : PDCode n) (h : Fin m ↪ Fin (4 * n))
    (hh : HasDistinctArcs D h) :
    (hmRewire D h hh).mirror = hmRewire D.mirror h (hasDistinctArcs_mirror.mpr hh) := by
  refine PDCode.ext (by simp) ?_ (by simp) (funext fun _ ↦ by simp)
  rw [mirror_edgePair, hmRewire_edgePair, hmRewire_edgePair, hmMatching_eq_congr,
    hmMatching_eq_congr, mirror_edgePair]
/-- Rotating a crossing preserves `HasDistinctArcs`. -/
theorem hasDistinctArcs_rotateCrossing {D : PDCode n} (i : Fin n)
    {h : Fin m ↪ Fin (4 * n)} : HasDistinctArcs (D.rotateCrossing i) h ↔ HasDistinctArcs D h := by
  simp
/-- Rotating a crossing commutes with `hmRewire`. -/
@[simp] theorem rotateCrossing_hmRewire (D : PDCode n) (i : Fin n) (h : Fin m ↪ Fin (4 * n))
    (hh : HasDistinctArcs D h) :
    (hmRewire D h hh).rotateCrossing i =
      hmRewire (D.rotateCrossing i) h ((hasDistinctArcs_rotateCrossing i).mpr hh) := by
  apply PDCode.ext
  · apply Equiv.ext; intro x
    obtain ⟨⟨j, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  · rw [rotateCrossing_edgePair, hmRewire_edgePair, hmRewire_edgePair, hmMatching_eq_congr,
      hmMatching_eq_congr, rotateCrossing_edgePair]
  · simp
  · funext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
/-- Relabelling half-edges and crossings transports `HasDistinctArcs`. -/
theorem HasDistinctArcs.relabel {k : ℕ} {D : PDCode n} {h : Fin m ↪ Fin (4 * n)}
    (hh : HasDistinctArcs D h) (half : Fin (4 * n) ≃ Fin (4 * k)) (cross : Fin n ≃ Fin k) :
    HasDistinctArcs (D.relabel half cross) (h.trans half.toEmbedding) := fun i j ↦ by
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, relabel_edgePair,
    PerfectMatching.congr_val_apply_apply]
  exact half.injective.ne (hh i j)
private theorem viaFintypeEmbedding_trans_equiv {α β γ : Type*} [Fintype α]
    [DecidableEq β] [DecidableEq γ] (e : Perm α) (f : α ↪ β) (g : β ≃ γ) :
    e.viaFintypeEmbedding (f.trans g.toEmbedding) = g.permCongr (e.viaFintypeEmbedding f) := by
  ext y; obtain ⟨x, rfl⟩ := g.surjective y
  by_cases hx : x ∈ Set.range f
  · obtain ⟨a, rfl⟩ := hx
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, e.viaFintypeEmbedding_apply_image]
    exact e.viaFintypeEmbedding_apply_image (f.trans g.toEmbedding) a
  · have hgx : g x ∉ Set.range (f.trans g.toEmbedding) := fun ⟨a, ha⟩ ↦ hx ⟨a, g.injective ha⟩
    rw [e.viaFintypeEmbedding_apply_notMem_range _ hgx, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, e.viaFintypeEmbedding_apply_notMem_range f hx]
/-- Relabelling commutes with `hmRewire`. -/
theorem relabel_hmRewire {k : ℕ} (D : PDCode n) (h : Fin m ↪ Fin (4 * n))
    (hh : HasDistinctArcs D h) (half : Fin (4 * n) ≃ Fin (4 * k)) (cross : Fin n ≃ Fin k) :
    (hmRewire D h hh).relabel half cross =
      hmRewire (D.relabel half cross) (h.trans half.toEmbedding) (hh.relabel half cross) := by
  refine PDCode.ext (by simp) ?_ (by simp) (funext fun _ ↦ by simp)
  rw [relabel_edgePair, hmRewire_edgePair, hmRewire_edgePair, hmMatching_eq_congr,
    hmMatching_eq_congr, relabel_edgePair, viaFintypeEmbedding_trans_equiv,
    PerfectMatching.congr_trans, PerfectMatching.congr_trans]
  exact congrArg (PerfectMatching.congr · D.edgePair)
    (Equiv.ext fun x ↦ by simp [Equiv.trans_apply, Equiv.permCongr_apply])
end HmRewire

/-! ### Unoriented $H(m)$-move relation and universal orientability -/

/-- An unoriented **$H(m)$-move** transforms `⟨n, D⟩` into `⟨n, hmRewire D h hh⟩` along `m`
distinct arcs `h : Fin m ↪ Fin (4 * n)` while preserving the total number of link components. -/
def IsHmMove (m : ℕ) (x y : Σ n, PDCode n) : Prop :=
  ∃ (n : ℕ) (D : PDCode n) (h : Fin m ↪ Fin (4 * n)) (hh : HasDistinctArcs D h),
    (hmRewire D h hh).componentCount = D.componentCount ∧ x = ⟨n, D⟩ ∧ y = ⟨n, hmRewire D h hh⟩
/-- Defining characterization of `Unoriented.IsHmMove`. -/
theorem isHmMove_def (m : ℕ) (x y : Σ n, PDCode n) :
    IsHmMove m x y ↔ ∃ (n : ℕ) (D : PDCode n) (h : Fin m ↪ Fin (4 * n)) (hh : HasDistinctArcs D h),
      (hmRewire D h hh).componentCount = D.componentCount ∧
        x = ⟨n, D⟩ ∧ y = ⟨n, hmRewire D h hh⟩ := Iff.rfl
/-- Unfolding equivalence for `Unoriented.IsHmMove`. -/
@[simp, grind =] theorem isHmMove_iff {m : ℕ} {x y : Σ n, PDCode n} :
    IsHmMove m x y ↔ ∃ (n : ℕ) (D : PDCode n) (h : Fin m ↪ Fin (4 * n)) (hh : HasDistinctArcs D h),
      (hmRewire D h hh).componentCount = D.componentCount ∧
        x = ⟨n, D⟩ ∧ y = ⟨n, hmRewire D h hh⟩ := Iff.rfl
/-- Characterization of `Unoriented.IsHmMove m ⟨n, D⟩ ⟨n, D'⟩` at fixed crossing count `n`. -/
theorem isHmMove_mk_iff {n m : ℕ} {D D' : PDCode n} :
    IsHmMove m ⟨n, D⟩ ⟨n, D'⟩ ↔ ∃ (h : Fin m ↪ Fin (4 * n)) (hh : HasDistinctArcs D h),
      (hmRewire D h hh).componentCount = D.componentCount ∧ D' = hmRewire D h hh :=
  ⟨by rintro ⟨_, _, h, hh, hc, ⟨⟩, ⟨⟩⟩; exact ⟨h, hh, hc, rfl⟩,
    by rintro ⟨h, hh, hc, rfl⟩; exact ⟨n, D, h, hh, hc, rfl, rfl⟩⟩

namespace IsHmMove
/-- Every unoriented $H(m)$-move preserves the crossing count. -/
theorem crossing_eq {m : ℕ} {x y : Σ n, PDCode n} (h : IsHmMove m x y) : x.1 = y.1 := by
  rcases h with ⟨n, D, _, _, _, rfl, rfl⟩; rfl
/-- Every unoriented $H(m)$-move preserves the total number of link components. -/
theorem componentCount_eq {m : ℕ} {x y : Σ n, PDCode n} (h : IsHmMove m x y) :
    x.2.componentCount = y.2.componentCount := by
  rcases h with ⟨n, D, emb, hh, hcomp, rfl, rfl⟩; exact hcomp.symm
/-- Every unoriented $H(m)$-move preserves `halfEdge`. -/
theorem halfEdge_eq {n m : ℕ} {D D' : PDCode n} (h : IsHmMove m ⟨n, D⟩ ⟨n, D'⟩) :
    D'.halfEdge = D.halfEdge := by obtain ⟨_, _, -, rfl⟩ := isHmMove_mk_iff.mp h; rfl
/-- Every unoriented $H(m)$-move preserves `overPair`. -/
theorem overPair_eq {n m : ℕ} {D D' : PDCode n} (h : IsHmMove m ⟨n, D⟩ ⟨n, D'⟩) :
    D'.overPair = D.overPair := by obtain ⟨_, _, -, rfl⟩ := isHmMove_mk_iff.mp h; rfl
/-- Every unoriented $H(m)$-move preserves `crossinglessComponentCount`. -/
theorem crossinglessComponentCount_eq {n m : ℕ} {D D' : PDCode n} (h : IsHmMove m ⟨n, D⟩ ⟨n, D'⟩) :
    D'.crossinglessComponentCount = D.crossinglessComponentCount := by
  obtain ⟨_, _, -, rfl⟩ := isHmMove_mk_iff.mp h; rfl
/-- Unoriented $H(m)$-moves are symmetric: reversing the `Fin m` sequence rewires back to `D`. -/
@[symm] theorem symm {m : ℕ} {x y : Σ n, PDCode n} (h : IsHmMove m x y) : IsHmMove m y x := by
  rcases h with ⟨n, D, emb, hh, hcomp, rfl, rfl⟩
  exact ⟨n, hmRewire D emb hh, Fin.revPerm.toEmbedding.trans emb, hh.rev_hmRewire,
    by rw [hmRewire_rev, hcomp], rfl, by rw [hmRewire_rev]⟩
/-- Unoriented $H(m)$-moves transport along half-edge and crossing relabellings. -/
theorem relabel {n k m : ℕ} {D D' : PDCode n} (h : IsHmMove m ⟨n, D⟩ ⟨n, D'⟩)
    (half : Fin (4 * n) ≃ Fin (4 * k)) (cross : Fin n ≃ Fin k) :
    IsHmMove m ⟨k, D.relabel half cross⟩ ⟨k, D'.relabel half cross⟩ := by
  obtain ⟨emb, hh, hcomp, rfl⟩ := isHmMove_mk_iff.mp h
  have hrel := relabel_hmRewire D emb hh half cross
  refine isHmMove_mk_iff.mpr ⟨emb.trans half.toEmbedding, hh.relabel half cross, ?_, hrel⟩
  rw [← hrel, componentCount_relabel, componentCount_relabel, hcomp]
/-- Unoriented $H(m)$-moves commute with reading a crossing from its next slot. -/
theorem rotateCrossing {n m : ℕ} {D D' : PDCode n} (h : IsHmMove m ⟨n, D⟩ ⟨n, D'⟩) (i : Fin n) :
    IsHmMove m ⟨n, D.rotateCrossing i⟩ ⟨n, D'.rotateCrossing i⟩ := by
  obtain ⟨emb, hh, hcomp, rfl⟩ := isHmMove_mk_iff.mp h
  have hrot := rotateCrossing_hmRewire D i emb hh
  refine isHmMove_mk_iff.mpr ⟨emb, (hasDistinctArcs_rotateCrossing i).mpr hh, ?_, hrot⟩
  rw [← hrot, componentCount_rotateCrossing, componentCount_rotateCrossing, hcomp]
/-- Unoriented $H(m)$-moves commute with diagram mirroring. -/
theorem mirror {n m : ℕ} {D D' : PDCode n} (h : IsHmMove m ⟨n, D⟩ ⟨n, D'⟩) :
    IsHmMove m ⟨n, D.mirror⟩ ⟨n, D'.mirror⟩ := by
  obtain ⟨emb, hh, hcomp, rfl⟩ := isHmMove_mk_iff.mp h
  have hmir := mirror_hmRewire D emb hh
  refine isHmMove_mk_iff.mpr ⟨emb, hasDistinctArcs_mirror.mpr hh, ?_, hmir⟩
  rw [← hmir, componentCount_mirror, componentCount_mirror, hcomp]
end IsHmMove

/-- **Universal orientability of diagram codes**: every unoriented `PDCode n` is the underlying
diagram code of some `OrientedPDCode n`. -/
theorem exists_orientedPDCode {n : ℕ} (D : PDCode n) :
    ∃ E : OrientedPDCode n, E.toPDCode = D := by
  classical
  let minOrb : Fin (4 * n) → Fin (4 * n) := fun x ↦
    (Finset.univ.filter (D.componentPerm.SameCycle x)).min'
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, SameCycle.refl _ x⟩⟩
  have hmin_eq {x y : Fin (4 * n)} (hxy : D.componentPerm.SameCycle x y) :
      minOrb x = minOrb y := by
    have hpred : D.componentPerm.SameCycle x = D.componentPerm.SameCycle y :=
      funext fun z ↦ propext ⟨hxy.symm.trans, hxy.trans⟩
    dsimp only [minOrb]; simp_rw [hpred]
  have hmin_same (x : Fin (4 * n)) : D.componentPerm.SameCycle x (minOrb x) :=
    (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
  have hmin_ne_edge (x : Fin (4 * n)) : minOrb x ≠ minOrb (D.edgePair.val x) := fun heq ↦ by
    have hsc : D.componentPerm.SameCycle x (D.edgePair.val x) :=
      (hmin_same x).trans (heq ▸ (hmin_same (D.edgePair.val x)).symm)
    rw [D.componentPerm_def] at hsc
    exact D.isPerfectMatching_crossingTurn.not_sameCycle_self_apply D.edgePair.prop x hsc
  let ori : Fin (4 * n) → Bool := fun x ↦ decide (minOrb x < minOrb (D.edgePair.val x))
  have hori_edge (x : Fin (4 * n)) : ori (D.edgePair.val x) = !ori x := by
    dsimp only [ori]; rw [D.edgePair.apply_apply]
    rcases lt_trichotomy (minOrb x) (minOrb (D.edgePair.val x)) with hlt | heq | hgt
    · rw [decide_eq_true hlt, decide_eq_false (not_lt_of_gt hlt)]; rfl
    · exact absurd heq (hmin_ne_edge x)
    · rw [decide_eq_false (not_lt_of_gt hgt), decide_eq_true hgt]; rfl
  refine ⟨{
    toPDCode := D, orientation := ori, orientation_edgePair := hori_edge,
    orientation_oppositeCrossingSlot := fun i slot ↦ by
      have hturn : D.halfEdge (crossingSlotEquiv n (i, oppositeCrossingSlot slot)) =
          D.crossingTurn (D.halfEdge (crossingSlotEquiv n (i, slot))) := by
        rw [D.crossingTurn_crossing, crossing_apply]
      set x := D.halfEdge (crossingSlotEquiv n (i, slot))
      rw [hturn]
      change decide (minOrb (D.crossingTurn x) < minOrb (D.edgePair.val (D.crossingTurn x))) =
        !ori x
      rw [hmin_eq (SameCycle.symm ⟨1, by simp⟩ :
          D.componentPerm.SameCycle (D.crossingTurn x) (D.edgePair.val x)),
        hmin_eq (⟨1, by simp⟩ : D.componentPerm.SameCycle (D.edgePair.val (D.crossingTurn x)) x)]
      have hedge := hori_edge x; dsimp only [ori] at hedge; rwa [D.edgePair.apply_apply] at hedge,
    crossinglessComponents := Multiset.replicate D.crossinglessComponentCount true,
    card_crossinglessComponents := Multiset.card_replicate _ _ }, rfl⟩

/-! ### Unoriented crossing-component relation and exact `reconnect` cycle calculus -/
section ReconnectCalculus
variable {n : ℕ}
/-- Two half-edges of `D : PDCode n` belong to the same unoriented crossing-bearing component when
`y` lies in either the forward `componentPerm`-cycle of `x` or the opposite cycle containing
`D.edgePair.val y`. -/
def SameCrossingComponent (D : PDCode n) (x y : Fin (4 * n)) : Prop :=
  D.componentPerm.SameCycle x y ∨ D.componentPerm.SameCycle x (D.edgePair.val y)
/-- Defining characterization of `Unoriented.SameCrossingComponent`. -/
theorem sameCrossingComponent_def (D : PDCode n) (x y : Fin (4 * n)) :
    SameCrossingComponent D x y ↔
      D.componentPerm.SameCycle x y ∨ D.componentPerm.SameCycle x (D.edgePair.val y) := Iff.rfl
/-- Unfolding equivalence for `Unoriented.SameCrossingComponent`. -/
@[simp, grind =] theorem sameCrossingComponent_iff {D : PDCode n} {x y : Fin (4 * n)} :
    SameCrossingComponent D x y ↔
      D.componentPerm.SameCycle x y ∨ D.componentPerm.SameCycle x (D.edgePair.val y) := Iff.rfl
/-- Decidability of `SameCrossingComponent` on finite half-edge sets. -/
noncomputable instance instDecidableSameCrossingComponent (D : PDCode n) (x y : Fin (4 * n)) :
    Decidable (SameCrossingComponent D x y) := by
  classical
  exact inferInstanceAs
    (Decidable (D.componentPerm.SameCycle x y ∨ D.componentPerm.SameCycle x (D.edgePair.val y)))
private theorem sameCycle_componentPerm_edgePair_iff (D : PDCode n) {x y : Fin (4 * n)} :
    D.componentPerm.SameCycle (D.edgePair.val x) (D.edgePair.val y) ↔
      D.componentPerm.SameCycle x y := by
  rw [D.componentPerm_def]
  exact D.isPerfectMatching_crossingTurn.involutive.sameCycle_apply_apply_iff
    D.edgePair.prop.involutive
private theorem sameCycle_componentPerm_edgePair_left_iff (D : PDCode n) {x y : Fin (4 * n)} :
    D.componentPerm.SameCycle (D.edgePair.val x) y ↔
      D.componentPerm.SameCycle x (D.edgePair.val y) := by
  rw [← sameCycle_componentPerm_edgePair_iff D, D.edgePair.apply_apply]
private theorem not_sameCycle_componentPerm_edgePair (D : PDCode n) (x : Fin (4 * n)) :
    ¬ D.componentPerm.SameCycle x (D.edgePair.val x) := by
  rw [D.componentPerm_def]
  exact D.isPerfectMatching_crossingTurn.not_sameCycle_self_apply D.edgePair.prop x
private theorem sameCrossingComponent_iff_eqvGen (D : PDCode n) {x y : Fin (4 * n)} :
    SameCrossingComponent D x y ↔
      Relation.EqvGen (fun a b ↦ b = D.edgePair.val a ∨ b = D.crossingTurn a) x y := by
  rw [sameCrossingComponent_def, ← sameCycle_componentPerm_edgePair_left_iff, D.componentPerm_def,
    ← D.isPerfectMatching_crossingTurn.involutive.eqvGen_iff_sameCycle D.edgePair.prop.involutive]
/-- Reflexivity of `Unoriented.SameCrossingComponent`. -/
@[refl] theorem SameCrossingComponent.refl (D : PDCode n) (x : Fin (4 * n)) :
    SameCrossingComponent D x x := Or.inl (SameCycle.refl _ x)
/-- Symmetry of `Unoriented.SameCrossingComponent`. -/
@[symm] theorem SameCrossingComponent.symm {D : PDCode n} {x y : Fin (4 * n)}
    (h : SameCrossingComponent D x y) : SameCrossingComponent D y x :=
  (sameCrossingComponent_iff_eqvGen D).mpr ((sameCrossingComponent_iff_eqvGen D).mp h).symm
/-- Transitivity of `Unoriented.SameCrossingComponent`. -/
@[trans] theorem SameCrossingComponent.trans {D : PDCode n} {x y z : Fin (4 * n)}
    (hxy : SameCrossingComponent D x y) (hyz : SameCrossingComponent D y z) :
    SameCrossingComponent D x z :=
  (sameCrossingComponent_iff_eqvGen D).mpr
    (Relation.EqvGen.trans _ _ _ ((sameCrossingComponent_iff_eqvGen D).mp hxy)
      ((sameCrossingComponent_iff_eqvGen D).mp hyz))
/-- `SameCrossingComponent` is an equivalence relation on `Fin (4 * n)`. -/
theorem equivalence_sameCrossingComponent (D : PDCode n) : Equivalence (SameCrossingComponent D) :=
  ⟨SameCrossingComponent.refl D, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- `SameCrossingComponent` is invariant under `edgePair` in its second argument. -/
theorem sameCrossingComponent_edgePair_right (D : PDCode n) (x y : Fin (4 * n)) :
    SameCrossingComponent D x (D.edgePair.val y) ↔ SameCrossingComponent D x y := by
  rw [sameCrossingComponent_def, sameCrossingComponent_def, D.edgePair.apply_apply, or_comm]
/-- `SameCrossingComponent` is invariant under `edgePair` in its first argument. -/
theorem sameCrossingComponent_edgePair_left (D : PDCode n) (x y : Fin (4 * n)) :
    SameCrossingComponent D (D.edgePair.val x) y ↔ SameCrossingComponent D x y :=
  ⟨fun h ↦ ((sameCrossingComponent_edgePair_right D y x).mp h.symm).symm,
    fun h ↦ ((sameCrossingComponent_edgePair_right D y x).mpr h.symm).symm⟩
/-- `SameCrossingComponent` is invariant under `crossingTurn` in its second argument. -/
theorem sameCrossingComponent_crossingTurn_right (D : PDCode n) (x y : Fin (4 * n)) :
    SameCrossingComponent D x (D.crossingTurn y) ↔ SameCrossingComponent D x y := by
  have hy : SameCrossingComponent D y (D.crossingTurn y) :=
    (sameCrossingComponent_iff_eqvGen D).mpr (.rel _ _ (Or.inr rfl))
  exact ⟨fun h ↦ h.trans hy.symm, fun h ↦ h.trans hy⟩
/-- `SameCrossingComponent` is invariant under `crossingTurn` in its first argument. -/
theorem sameCrossingComponent_crossingTurn_left (D : PDCode n) (x y : Fin (4 * n)) :
    SameCrossingComponent D (D.crossingTurn x) y ↔ SameCrossingComponent D x y :=
  ⟨fun h ↦ ((sameCrossingComponent_crossingTurn_right D y x).mp h.symm).symm,
    fun h ↦ ((sameCrossingComponent_crossingTurn_right D y x).mpr h.symm).symm⟩
/-- Mirroring preserves `SameCrossingComponent`. -/
theorem sameCrossingComponent_mirror (D : PDCode n) (x y : Fin (4 * n)) :
    SameCrossingComponent D.mirror x y ↔ SameCrossingComponent D x y := by simp
/-- Rotating a crossing preserves `SameCrossingComponent`. -/
theorem sameCrossingComponent_rotateCrossing (D : PDCode n) (i : Fin n) (x y : Fin (4 * n)) :
    SameCrossingComponent (D.rotateCrossing i) x y ↔ SameCrossingComponent D x y := by simp
/-- Relabelling transports `SameCrossingComponent` along the half-edge bijection. -/
theorem sameCrossingComponent_relabel {k : ℕ} (D : PDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * k)) (cross : Fin n ≃ Fin k) (x y : Fin (4 * n)) :
    SameCrossingComponent (D.relabel half cross) (half x) (half y) ↔
      SameCrossingComponent D x y := by simp
/-- On any `D_or : OrientedPDCode n` with `D_or.toPDCode = D`, `SameCrossingComponent D x y`
agrees with equality of oriented link components `D_or.componentOfHalfEdge x =
D_or.componentOfHalfEdge y`. -/
theorem sameCrossingComponent_iff_componentOfHalfEdge_eq {D : PDCode n}
    (D_or : OrientedPDCode n) (hD : D_or.toPDCode = D) (x y : Fin (4 * n)) :
    SameCrossingComponent D x y ↔ D_or.componentOfHalfEdge x = D_or.componentOfHalfEdge y := by
  subst hD; refine ⟨fun h ↦ ?_, fun hcomp ↦ ?_⟩
  · rw [sameCrossingComponent_iff_eqvGen] at h
    induction h with
    | rel a _ hab =>
      rcases hab with rfl | rfl
      · exact (D_or.componentOfHalfEdge_edgePair a).symm
      · exact (D_or.componentOfHalfEdge_crossingTurn a).symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · let out : Fin (4 * n) → {z : Fin (4 * n) // D_or.orientation z = true} := fun z ↦
      if hz : D_or.orientation z = true then ⟨z, hz⟩ else ⟨D_or.edgePair.val z, by simp [hz]⟩
    have hout_eq (z : Fin (4 * n)) :
        D_or.componentOfHalfEdge z = D_or.componentOfOutgoing (out z) := by
      dsimp only [out]; split_ifs with hz
      · exact D_or.componentOfHalfEdge_of_orientation_true hz
      · exact D_or.componentOfHalfEdge_of_orientation_false (Bool.eq_false_iff.mpr hz)
    have hout_same (z : Fin (4 * n)) : SameCrossingComponent D_or.toPDCode z (out z).val := by
      dsimp only [out]
      split_ifs with hz <;> [exact .refl _ _; rw [sameCrossingComponent_edgePair_right]]
    rw [hout_eq x, hout_eq y, D_or.componentOfOutgoing_eq_iff] at hcomp
    have hcyc : SameCrossingComponent D_or.toPDCode (out x).val (out y).val :=
      Or.inl (hcomp.map_of_forall_sameCycle_apply fun u ↦ ⟨1, by simp⟩)
    exact (hout_same x).trans (hcyc.trans (hout_same y).symm)
private theorem componentPerm_reconnect_eq (D : PDCode n) (p q : Fin (4 * n)) :
    (D.reconnect p q).componentPerm =
      D.componentPerm * Equiv.swap p (D.edgePair.val q) * Equiv.swap q (D.edgePair.val p) := by
  rw [componentPerm_def, crossingTurn_def, reconnect_halfEdge, ← crossingTurn_def,
    reconnect_edgePair, PerfectMatching.reconnect_val_eq_mul_swap_mul_swap,
    ← mul_assoc, ← mul_assoc, ← componentPerm_def]
private theorem sameCycle_or_of_mul_swap {α : Type*} [DecidableEq α] {σ : Perm α}
    {a b x y : α} (h : (σ * Equiv.swap a b).SameCycle x y) :
    σ.SameCycle x y ∨
      ((σ.SameCycle x a ∨ σ.SameCycle x b) ∧ (σ.SameCycle y a ∨ σ.SameCycle y b)) := by
  rw [Equiv.mul_swap_eq_swap_mul] at h
  exact h.sameCycle_or_of_swap_mul.imp id fun ⟨hx, hy⟩ ↦
    ⟨hx.imp sameCycle_apply_right.mp sameCycle_apply_right.mp,
      hy.imp sameCycle_apply_right.mp sameCycle_apply_right.mp⟩
private theorem sameCycle_mul_swap_of_not_sameCycle {α : Type*} [DecidableEq α] [Finite α]
    {σ : Perm α} {a b : α} (h : ¬ σ.SameCycle a b) :
    (σ * Equiv.swap a b).SameCycle a b ∧
      ∀ {x y : α}, σ.SameCycle x y → (σ * Equiv.swap a b).SameCycle x y := by
  rw [Equiv.mul_swap_eq_swap_mul]
  have hab : (Equiv.swap (σ a) (σ b) * σ).SameCycle (σ a) (σ b) :=
    sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle (σ.injective.mem_periodicPts (σ b))
      (by rwa [sameCycle_apply_left, sameCycle_apply_right])
  have hle : ∀ {x y : α}, σ.SameCycle x y → (Equiv.swap (σ a) (σ b) * σ).SameCycle x y :=
    fun hxy ↦ hab.swap_mul_of_sameCycle hxy
  exact ⟨(hle ⟨1, rfl⟩).trans (hab.trans (hle ⟨1, rfl⟩).symm), hle⟩
/-- **Segment-reversal crossing-component invariance**: when `D.componentPerm.SameCycle p q`,
reconnecting `p` with `q` reverses one segment of their component while preserving
`crossingComponentCount`. -/
theorem crossingComponentCount_reconnect_of_sameCycle (D : PDCode n) {p q : Fin (4 * n)}
    (hpq : D.componentPerm.SameCycle p q) :
    (D.reconnect p q).crossingComponentCount = D.crossingComponentCount := by
  rcases eq_or_ne q p with rfl | hqp; · rw [reconnect_self]
  have hqe : q ≠ D.edgePair.val p := fun h ↦ not_sameCycle_componentPerm_edgePair D p (h ▸ hpq)
  have hp'q' := (sameCycle_componentPerm_edgePair_iff D).mpr hpq
  have hnot₁ : ¬ D.componentPerm.SameCycle p (D.edgePair.val q) := fun h ↦
    not_sameCycle_componentPerm_edgePair D q (hpq.symm.trans h)
  obtain ⟨hm₁, hle₁⟩ := sameCycle_mul_swap_of_not_sameCycle hnot₁
  have hcyc₂ := (hle₁ hpq.symm).trans (hm₁.trans (hle₁ hp'q').symm)
  have horb₁ := orbitCount_mul_swap_add_one_of_not_sameCycle hnot₁
  have horb₂ := orbitCount_mul_swap_of_sameCycle hqe hcyc₂
  rw [crossingComponentCount_def, crossingComponentCount_def, componentPerm_reconnect_eq, horb₂]
  omega
/-- **Segment-reversal total-component invariance**: when `D.componentPerm.SameCycle p q`,
reconnecting `p` with `q` preserves `componentCount`. -/
theorem componentCount_reconnect_of_sameCycle (D : PDCode n) {p q : Fin (4 * n)}
    (hpq : D.componentPerm.SameCycle p q) :
    (D.reconnect p q).componentCount = D.componentCount := by
  rw [componentCount_eq, componentCount_eq, crossingComponentCount_reconnect_of_sameCycle D hpq,
    reconnect_crossinglessComponentCount]
private theorem sameCrossingComponent_of_reconnect {D : PDCode n} {p q x y : Fin (4 * n)}
    (hpq : SameCrossingComponent D p q) (h : SameCrossingComponent (D.reconnect p q) x y) :
    SameCrossingComponent D x y := by
  have hp'q : SameCrossingComponent D (D.edgePair.val p) q :=
    (sameCrossingComponent_edgePair_left D p q).mpr hpq
  have hswap (z : Fin (4 * n)) :
      SameCrossingComponent D z (Equiv.swap (D.edgePair.val p) q z) := by
    rcases eq_or_ne z (D.edgePair.val p) with rfl | h1; · simpa using hp'q
    rcases eq_or_ne z q with rfl | h2; · simpa using hp'q.symm
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hturn : (D.reconnect p q).crossingTurn = D.crossingTurn := by
    rw [crossingTurn_def, crossingTurn_def, reconnect_halfEdge]
  rw [sameCrossingComponent_iff_eqvGen] at h
  induction h with
  | rel a _ hab =>
    rcases hab with rfl | rfl
    · rw [reconnect_edgePair_val, Equiv.permCongr_apply, Equiv.symm_swap]
      exact (hswap a).trans (((sameCrossingComponent_edgePair_right D _ _).mpr (.refl _ _)).trans
        (hswap _))
    · rw [hturn, sameCrossingComponent_crossingTurn_right]
  | refl _ => exact .refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
/-- **Segment-reversal component-partition invariance**: when `D.componentPerm.SameCycle p q`,
`D.reconnect p q` induces the exact same `SameCrossingComponent` partition of `Fin (4 * n)`
as `D`. -/
theorem sameCrossingComponent_reconnect_iff_of_sameCycle (D : PDCode n) {p q : Fin (4 * n)}
    (hpq : D.componentPerm.SameCycle p q) (x y : Fin (4 * n)) :
    SameCrossingComponent (D.reconnect p q) x y ↔ SameCrossingComponent D x y := by
  rcases eq_or_ne q p with rfl | hqp; · rw [reconnect_self]
  classical
  set p' := D.edgePair.val p
  set q' := D.edgePair.val q
  have hex : ∃ k : ℕ, 0 < k ∧ (D.componentPerm ^ k) p = q :=
    hpq.exists_pos_pow_eq_of_mem_periodicPts (D.componentPerm.injective.mem_periodicPts p)
  let k := Nat.find hex
  have hkpos : 0 < k := (Nat.find_spec hex).1
  have hkq : (D.componentPerm ^ k) p = q := (Nat.find_spec hex).2
  have hkmin : ∀ i, 0 < i → i < k → (D.componentPerm ^ i) p ≠ q :=
    fun i hi hik hc ↦ Nat.find_min hex hik ⟨hi, hc⟩
  have hwalk_p : ∀ i, 0 < i → i < k → (D.componentPerm ^ i) p ≠ p := fun i hi hik hc ↦ by
    refine hkmin (k - i) (by omega) (by omega) ?_
    have hadd : (D.componentPerm ^ (k - i)) ((D.componentPerm ^ i) p) = q := by
      rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hik.le]; exact hkq
    rwa [hc] at hadd
  have hwalk_p' (i : ℕ) : (D.componentPerm ^ i) p ≠ p' := fun hc ↦
    not_sameCycle_componentPerm_edgePair D p ⟨(i : ℤ), by simpa using hc⟩
  have hwalk_q' (i : ℕ) : (D.componentPerm ^ i) p ≠ q' := fun hc ↦
    not_sameCycle_componentPerm_edgePair D q (hpq.symm.trans ⟨(i : ℤ), by simpa using hc⟩)
  set D' := D.reconnect p q
  have hstep₀ : D'.componentPerm q' = D.componentPerm p := by
    dsimp only [D']
    rw [componentPerm_reconnect_eq, Perm.mul_apply, Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (D.edgePair.apply_ne q) (D.edgePair.val.injective.ne hqp),
      Equiv.swap_apply_right]
  have hpow : ∀ j : ℕ, j + 1 ≤ k →
      (D'.componentPerm ^ (j + 1)) q' = (D.componentPerm ^ (j + 1)) p := by
    intro j; induction j with
    | zero => intro _; simpa using hstep₀
    | succ j ih =>
      intro hjk; have hij := ih (by omega)
      have hπz : D'.componentPerm ((D.componentPerm ^ (j + 1)) p) =
          D.componentPerm ((D.componentPerm ^ (j + 1)) p) := by
        dsimp only [D']; rw [componentPerm_reconnect_eq, Perm.mul_apply, Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne (hkmin _ (by omega) (by omega)) (hwalk_p' (j + 1)),
          Equiv.swap_apply_of_ne_of_ne (hwalk_p _ (by omega) (by omega)) (hwalk_q' (j + 1))]
      rw [pow_succ', Perm.mul_apply, hij, hπz, ← Perm.mul_apply, ← pow_succ']
  have hcyc_q'q : D'.componentPerm.SameCycle q' q := by
    have hk1 : k - 1 + 1 = k := by omega
    have h := hpow (k - 1) (by omega); rw [hk1, hkq] at h; exact ⟨(k : ℤ), by simpa using h⟩
  have hnew_pq : D'.edgePair.val p = q := by
    dsimp only [D']; rw [reconnect_edgePair, PerfectMatching.reconnect_val_self hqp]
  have hnew_p'q' : D'.edgePair.val p' = q' := by
    dsimp only [D']; rw [reconnect_edgePair, PerfectMatching.reconnect_val_val_self hqp]
  have hD'_q'p : SameCrossingComponent D' q' p := Or.inr (hnew_pq.symm ▸ hcyc_q'q)
  have hD'_pp' : SameCrossingComponent D' p p' := by
    have h := hD'_q'p.symm; rwa [← hnew_p'q', sameCrossingComponent_edgePair_right] at h
  have hinv_D : D'.reconnect p p' = D := by
    dsimp only [D', p']; apply PDCode.ext <;> simp
  exact ⟨sameCrossingComponent_of_reconnect (Or.inl hpq),
    fun h ↦ sameCrossingComponent_of_reconnect hD'_pp' (hinv_D.symm ▸ h)⟩
/-- **Same-direction split crossing-component formula**: when `q ≠ D.edgePair.val p` and
`D.componentPerm.SameCycle (D.edgePair.val p) q`, reconnecting `p` with `q` splits their
crossing-bearing component in two. -/
theorem crossingComponentCount_reconnect_of_sameCycle_edgePair (D : PDCode n) {p q : Fin (4 * n)}
    (hqe : q ≠ D.edgePair.val p) (hpq : D.componentPerm.SameCycle (D.edgePair.val p) q) :
    (D.reconnect p q).crossingComponentCount = D.crossingComponentCount + 1 := by
  have hpq' := (sameCycle_componentPerm_edgePair_left_iff D).mp hpq
  have hpq'_ne : p ≠ D.edgePair.val q := fun h ↦ hqe (D.edgePair.apply_eq_of_apply_eq h.symm).symm
  set π₁ := D.componentPerm * Equiv.swap p (D.edgePair.val q)
  have horb₁ := orbitCount_mul_swap_of_sameCycle hpq'_ne hpq'
  obtain ⟨k, -, hkq⟩ := hpq.exists_pos_pow_eq_of_mem_periodicPts
    (D.componentPerm.injective.mem_periodicPts (D.edgePair.val p))
  have hpow : ∀ i : ℕ, (π₁ ^ i) (D.edgePair.val p) = (D.componentPerm ^ i) (D.edgePair.val p) := by
    intro i; induction i with
    | zero => rfl
    | succ i ih =>
      set z := (D.componentPerm ^ i) (D.edgePair.val p)
      have hzp : z ≠ p := fun hc ↦
        not_sameCycle_componentPerm_edgePair D p (SameCycle.symm ⟨(i : ℤ), by simpa using hc⟩)
      have hzq' : z ≠ D.edgePair.val q := fun hc ↦
        not_sameCycle_componentPerm_edgePair D q (hpq.symm.trans ⟨(i : ℤ), by simpa using hc⟩)
      rw [pow_succ', Perm.mul_apply, ih, Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne hzp hzq', ← Perm.mul_apply, ← pow_succ']
  have hcyc₂ : π₁.SameCycle q (D.edgePair.val p) :=
    SameCycle.symm ⟨(k : ℤ), by simpa [hkq] using hpow k⟩
  have horb₂ := orbitCount_mul_swap_of_sameCycle hqe hcyc₂
  obtain ⟨c, hc⟩ := D.even_orbitCount_componentPerm
  rw [crossingComponentCount_def, crossingComponentCount_def, componentPerm_reconnect_eq,
    horb₂, horb₁, hc]; omega
/-- **Same-direction split total-component formula**: when `q ≠ D.edgePair.val p` and
`D.componentPerm.SameCycle (D.edgePair.val p) q`, `(D.reconnect p q).componentCount =
D.componentCount + 1`. -/
theorem componentCount_reconnect_of_sameCycle_edgePair (D : PDCode n) {p q : Fin (4 * n)}
    (hqe : q ≠ D.edgePair.val p) (hpq : D.componentPerm.SameCycle (D.edgePair.val p) q) :
    (D.reconnect p q).componentCount = D.componentCount + 1 := by
  rw [componentCount_eq, componentCount_eq,
    crossingComponentCount_reconnect_of_sameCycle_edgePair D hqe hpq,
    reconnect_crossinglessComponentCount]; omega
/-- **Distinct-component merge crossing-component formula**: when `¬ SameCrossingComponent D p q`,
reconnecting `p` with `q` merges their two crossing-bearing components into one. -/
theorem crossingComponentCount_reconnect_add_one_of_not_sameCrossingComponent (D : PDCode n)
    {p q : Fin (4 * n)} (hnot : ¬ SameCrossingComponent D p q) :
    (D.reconnect p q).crossingComponentCount + 1 = D.crossingComponentCount := by
  have hnot_pq : ¬ D.componentPerm.SameCycle p q := fun h ↦ hnot (Or.inl h)
  have hnot_pq' : ¬ D.componentPerm.SameCycle p (D.edgePair.val q) := fun h ↦ hnot (Or.inr h)
  have hnot_p'q : ¬ D.componentPerm.SameCycle (D.edgePair.val p) q :=
    fun h ↦ hnot_pq' ((sameCycle_componentPerm_edgePair_left_iff D).mp h)
  set π₁ := D.componentPerm * Equiv.swap p (D.edgePair.val q)
  have horb₁ := orbitCount_mul_swap_add_one_of_not_sameCycle hnot_pq'
  have hnot₂ : ¬ π₁.SameCycle q (D.edgePair.val p) := fun hc ↦ by
    rcases sameCycle_or_of_mul_swap hc with hqp' | ⟨hq, -⟩
    · exact hnot_p'q hqp'.symm
    · exact hq.elim (fun hqp ↦ hnot_pq hqp.symm) (not_sameCycle_componentPerm_edgePair D q)
  have horb₂ := orbitCount_mul_swap_add_one_of_not_sameCycle hnot₂
  obtain ⟨c, hc⟩ := D.even_orbitCount_componentPerm
  obtain ⟨c', hc'⟩ := (D.reconnect p q).even_orbitCount_componentPerm
  have hc2 : orbitCount D.componentPerm = 2 * c := by omega
  have hc2' : orbitCount (D.reconnect p q).componentPerm = 2 * c' := by omega
  rw [← componentPerm_reconnect_eq] at horb₂
  dsimp only [π₁] at horb₁ horb₂
  rw [crossingComponentCount_def, crossingComponentCount_def, hc2, hc2',
    Nat.mul_div_right c (by decide), Nat.mul_div_right c' (by decide)]
  rw [hc2] at horb₁; rw [hc2'] at horb₂; omega
/-- **Distinct-component merge total-component formula**: when `¬ SameCrossingComponent D p q`,
`(D.reconnect p q).componentCount + 1 = D.componentCount`. -/
theorem componentCount_reconnect_add_one_of_not_sameCrossingComponent (D : PDCode n)
    {p q : Fin (4 * n)} (hnot : ¬ SameCrossingComponent D p q) :
    (D.reconnect p q).componentCount + 1 = D.componentCount := by
  have h := crossingComponentCount_reconnect_add_one_of_not_sameCrossingComponent D hnot
  rw [componentCount_eq, componentCount_eq, reconnect_crossinglessComponentCount]; omega
/-- For `q ≠ D.edgePair.val p`, `D.reconnect p q` preserves `componentCount` if and only if
`D.componentPerm.SameCycle p q`. -/
theorem componentCount_reconnect_eq_iff (D : PDCode n) {p q : Fin (4 * n)}
    (hqe : q ≠ D.edgePair.val p) :
    (D.reconnect p q).componentCount = D.componentCount ↔ D.componentPerm.SameCycle p q := by
  refine ⟨fun heq ↦ ?_, componentCount_reconnect_of_sameCycle D⟩
  by_cases hsame : SameCrossingComponent D p q
  · refine hsame.elim id fun hpq' ↦ ?_
    have := componentCount_reconnect_of_sameCycle_edgePair D hqe
      ((sameCycle_componentPerm_edgePair_left_iff D).mpr hpq')
    omega
  · have := componentCount_reconnect_add_one_of_not_sameCrossingComponent D hsame; omega
/-- **Same-component reconnection dichotomy**: whenever `SameCrossingComponent D p q`, at least one
of `D.reconnect p q` and `D.reconnect p (D.edgePair.val q)` preserves `componentCount`. -/
theorem componentCount_reconnect_eq_or_edgePair_eq_of_sameCrossingComponent (D : PDCode n)
    {p q : Fin (4 * n)} (h : SameCrossingComponent D p q) :
    (D.reconnect p q).componentCount = D.componentCount ∨
      (D.reconnect p (D.edgePair.val q)).componentCount = D.componentCount :=
  h.imp (componentCount_reconnect_of_sameCycle D) (componentCount_reconnect_of_sameCycle D)
/-- **$H(2)$-move component-partition invariance**: every unoriented $H(2)$-move preserves the
crossing-component equivalence relation `SameCrossingComponent` (in addition to `halfEdge` and
`overPair`). -/
theorem IsHmMove.sameCrossingComponent_eq_of_two {D D' : PDCode n}
    (hmove : IsHmMove 2 ⟨n, D⟩ ⟨n, D'⟩) :
    SameCrossingComponent D' = SameCrossingComponent D := by
  obtain ⟨emb, hh, hcomp, rfl⟩ := isHmMove_mk_iff.mp hmove
  have hrew := hmRewire_two_eq_reconnect D emb hh
  have hqe : emb 1 ≠ D.edgePair.val (D.edgePair.val (emb 0)) := by
    rw [D.edgePair.apply_apply]; exact emb.injective.ne (by decide)
  rw [hrew] at hcomp ⊢; ext x y
  exact sameCrossingComponent_reconnect_iff_of_sameCycle D
    ((componentCount_reconnect_eq_iff D hqe).mp hcomp) x y
end ReconnectCalculus

/-! ### Realizing an $H(m)$-move by an $H(m + 2)$-move and two `reidemeisterOne` kinks -/
section HmLiftTwo
private abbrev liftHalf₂ (n : ℕ) (x : Fin (4 * n)) : Fin (4 * (n + 2)) :=
  halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inl x)))
private abbrev xSlotHalf₂ (n : ℕ) (s : Fin 4) : Fin (4 * (n + 2)) :=
  halfEdgeSuccEquiv (n + 1) (.inl (halfEdgeSuccEquiv n (.inr s)))
private abbrev ySlotHalf₂ (n : ℕ) (s : Fin 4) : Fin (4 * (n + 2)) :=
  halfEdgeSuccEquiv (n + 1) (.inr s)
/-- Embedding `Fin (m + 2) ↪ Fin (4 * (n + 2))` (`1 ≤ m`) selecting `m + 2` half-edges after
inserting two consecutive `reidemeisterOne` kinks on the first arc `h ⟨0, hm⟩` of `D`: index `0`
is the lifted `h ⟨0, hm⟩`, index `1` is slot `1` of the second kink, index `2` is slot `1` of the
first kink, and indices `3, …, m + 1` are the lifted `h 1, …, h (m - 1)`. -/
def hmLiftTwoEmbedding {n m : ℕ} (hm : 1 ≤ m) (h : Fin m ↪ Fin (4 * n)) :
    Fin (m + 2) ↪ Fin (4 * (n + 2)) where
  toFun k :=
    if k.val = 0 then liftHalf₂ n (h ⟨0, hm⟩)
    else if k.val = 1 then ySlotHalf₂ n 1
    else if k.val = 2 then xSlotHalf₂ n 1
    else liftHalf₂ n (h ⟨k.val - 2, by omega⟩)
  inj' k₁ k₂ heq := by
    dsimp only [liftHalf₂, xSlotHalf₂, ySlotHalf₂] at heq
    split_ifs at heq <;>
      simp only [EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, reduceCtorEq, Fin.ext_iff]
        at heq ⊢ <;> omega
private theorem hmLiftTwoEmbedding_apply {n m : ℕ} (hm : 1 ≤ m) (h : Fin m ↪ Fin (4 * n))
    (k : Fin (m + 2)) : hmLiftTwoEmbedding hm h k =
      if k.val = 0 then liftHalf₂ n (h ⟨0, hm⟩)
      else if k.val = 1 then ySlotHalf₂ n 1
      else if k.val = 2 then xSlotHalf₂ n 1
      else liftHalf₂ n (h ⟨k.val - 2, by omega⟩) := (rfl)
private theorem edgePair_two_r1_src {n m : ℕ} (D : PDCode n) (hm : 1 ≤ m)
    (h : Fin m ↪ Fin (4 * n)) (b₁ b₂ : Bool) :
    let a₀ := h ⟨0, hm⟩
    let e₀ := D.edgePair.val a₀
    let D₂ : PDCode (n + 2) :=
      (D.reidemeisterOne a₀ b₁).reidemeisterOne (halfEdgeSuccEquiv n (.inr 1)) b₂
    D₂.edgePair.val (liftHalf₂ n a₀) = xSlotHalf₂ n 0 ∧
      D₂.edgePair.val (ySlotHalf₂ n 1) = liftHalf₂ n e₀ ∧
      D₂.edgePair.val (xSlotHalf₂ n 1) = ySlotHalf₂ n 0 ∧
      D₂.edgePair.val (xSlotHalf₂ n 2) = xSlotHalf₂ n 3 ∧
      D₂.edgePair.val (xSlotHalf₂ n 3) = xSlotHalf₂ n 2 ∧
      D₂.edgePair.val (ySlotHalf₂ n 2) = ySlotHalf₂ n 3 ∧
      D₂.edgePair.val (ySlotHalf₂ n 3) = ySlotHalf₂ n 2 ∧
      (∀ x, x ≠ a₀ → x ≠ e₀ →
        D₂.edgePair.val (liftHalf₂ n x) = liftHalf₂ n (D.edgePair.val x)) := by
  intro a₀ e₀ D₂
  have hae : a₀ ≠ e₀ := (D.edgePair.apply_ne a₀).symm
  have hd₁ : (D.reidemeisterOne a₀ b₁).edgePair.val (halfEdgeSuccEquiv n (.inr 1)) =
      halfEdgeSuccEquiv n (.inl e₀) := reidemeisterOne_edgePair_inr_one D a₀ b₁
  refine ⟨?_, ?_, reidemeisterOne_edgePair_inl_self _ _ _, ?_, ?_,
    reidemeisterOne_edgePair_inr_two _ _ _, reidemeisterOne_edgePair_inr_three _ _ _, ?_⟩
  · dsimp only [D₂, liftHalf₂, xSlotHalf₂]
    rw [reidemeisterOne_edgePair_inl_of_ne _ _ _ (by simp) (by rw [hd₁]; simp [hae]),
      reidemeisterOne_edgePair_inl_self]
  · dsimp only [D₂, ySlotHalf₂, liftHalf₂]; rw [reidemeisterOne_edgePair_inr_one, hd₁]
  · dsimp only [D₂, xSlotHalf₂]
    rw [reidemeisterOne_edgePair_inl_of_ne _ _ _ (by simp) (by rw [hd₁]; simp),
      reidemeisterOne_edgePair_inr_two]
  · dsimp only [D₂, xSlotHalf₂]
    rw [reidemeisterOne_edgePair_inl_of_ne _ _ _ (by simp) (by rw [hd₁]; simp),
      reidemeisterOne_edgePair_inr_three]
  · intro x hx₁ hx₂; dsimp only [D₂, liftHalf₂]
    rw [reidemeisterOne_edgePair_inl_of_ne _ _ _ (by simp) (by rw [hd₁]; simp [hx₂]),
      reidemeisterOne_edgePair_inl_of_ne D a₀ b₁ hx₁ hx₂]
/-- Adding two consecutive `reidemeisterOne` kinks on `h ⟨0, hm⟩` preserves `HasDistinctArcs` along
`hmLiftTwoEmbedding hm h`. -/
theorem hasDistinctArcs_hmLiftTwoEmbedding {n m : ℕ} (D : PDCode n) (hm : 1 ≤ m)
    (h : Fin m ↪ Fin (4 * n)) (hh : HasDistinctArcs D h) (b₁ b₂ : Bool) :
    HasDistinctArcs ((D.reidemeisterOne (h ⟨0, hm⟩) b₁).reidemeisterOne
      (halfEdgeSuccEquiv n (.inr 1)) b₂)
        (hmLiftTwoEmbedding hm h) := by
  obtain ⟨he_a0, he_y1, he_x1, -, -, -, -, he_ne⟩ := edgePair_two_r1_src D hm h b₁ b₂
  intro i j
  have hj_edge :
      ((D.reidemeisterOne (h ⟨0, hm⟩) b₁).reidemeisterOne
        (halfEdgeSuccEquiv n (.inr 1)) b₂).edgePair.val
          (hmLiftTwoEmbedding hm h j) =
        if j.val = 0 then xSlotHalf₂ n 0
        else if j.val = 1 then liftHalf₂ n (D.edgePair.val (h ⟨0, hm⟩))
        else if j.val = 2 then ySlotHalf₂ n 0
        else liftHalf₂ n (D.edgePair.val (h ⟨j.val - 2, by omega⟩)) := by
    rw [hmLiftTwoEmbedding_apply]
    split_ifs <;> [exact he_a0; exact he_y1; exact he_x1;
      exact he_ne _ (h.injective.ne (fun heq ↦ by simp only [Fin.ext_iff] at heq; omega)) (hh _ _)]
  rw [hj_edge, hmLiftTwoEmbedding_apply]; dsimp only [liftHalf₂, xSlotHalf₂, ySlotHalf₂]
  split_ifs <;>
    simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, not_false_eq_true]
  all_goals first | decide | exact hh _ _
private theorem hmLiftTwoEmbedding_finRotate {n m : ℕ} (hm : 1 ≤ m) (h : Fin m ↪ Fin (4 * n))
    (k : Fin (m + 2)) : hmLiftTwoEmbedding hm h (finRotate (m + 2) k) =
      if k.val = 0 then ySlotHalf₂ n 1
      else if k.val = 1 then xSlotHalf₂ n 1
      else if k.val = 2 then liftHalf₂ n (h (finRotate m ⟨0, hm⟩))
      else liftHalf₂ n (h (finRotate m ⟨k.val - 2, by omega⟩)) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hrot_k : (finRotate (m' + 1 + 2) k).val = if k = Fin.last (m' + 2) then 0 else k.val + 1 :=
    coe_finRotate k
  by_cases hk0 : k.val = 0
  · have hrot1 : (finRotate (m' + 1 + 2) k).val = 1 := by
      rw [hrot_k, ite_eq_right]; · omega
      · simp [Fin.ext_iff, Fin.val_last, hk0]
    rw [hmLiftTwoEmbedding_apply, ite_eq_right (by omega), ite_eq_left hrot1, ite_eq_left hk0]
  by_cases hk1 : k.val = 1
  · have hrot2 : (finRotate (m' + 1 + 2) k).val = 2 := by
      rw [hrot_k, ite_eq_right]; · omega
      · simp [Fin.ext_iff, Fin.val_last, hk1]
    rw [hmLiftTwoEmbedding_apply, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left hrot2, ite_eq_right hk0, ite_eq_left hk1]
  by_cases hk2 : k.val = 2
  · rw [ite_eq_right hk0, ite_eq_right hk1, ite_eq_left hk2]
    rcases m' with _ | m'
    · have hrot0 : (finRotate 3 k).val = 0 := by
        rw [hrot_k, ite_eq_left]; simp [Fin.ext_iff, hk2]
      rw [hmLiftTwoEmbedding_apply, ite_eq_left hrot0]
      exact congrArg (liftHalf₂ n ∘ h) (Fin.ext (by omega))
    · have hrot3 : (finRotate (m' + 1 + 1 + 2) k).val = 3 := by
        rw [hrot_k, ite_eq_right]; · omega
        · simp [Fin.ext_iff, Fin.val_last, hk2]
      rw [hmLiftTwoEmbedding_apply, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      refine congrArg (liftHalf₂ n ∘ h) (Fin.ext ?_)
      dsimp only; rw [hrot3, coe_finRotate]; simp [Fin.ext_iff, Fin.val_last]
  · rw [ite_eq_right hk0, ite_eq_right hk1, ite_eq_right hk2]
    by_cases hlast : k = Fin.last (m' + 2)
    · have hrot0 : (finRotate (m' + 1 + 2) k).val = 0 := by rw [hrot_k, ite_eq_left hlast]
      rw [hmLiftTwoEmbedding_apply, ite_eq_left hrot0]
      refine congrArg (liftHalf₂ n ∘ h) (Fin.ext ?_)
      dsimp only; rw [coe_finRotate, ite_eq_left]
      · simp [Fin.ext_iff, Fin.val_last, hlast]
    · have hlt : k.val < m' + 2 := by
        have := k.isLt; simp only [Fin.ext_iff, Fin.val_last] at hlast; omega
      have hrot_succ : (finRotate (m' + 1 + 2) k).val = k.val + 1 := by
        rw [hrot_k, ite_eq_right hlast]
      rw [hmLiftTwoEmbedding_apply, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      refine congrArg (liftHalf₂ n ∘ h) (Fin.ext ?_)
      dsimp only; rw [hrot_succ, coe_finRotate, ite_eq_right]
      · dsimp; omega
      · simp only [Fin.ext_iff, Fin.val_last]; omega
private theorem componentCount_two_r1 {n : ℕ} (P : PDCode n) (u : Fin (4 * n))
    (v : Fin (4 * (n + 1))) (b₁ b₂ : Bool) :
    ((P.reidemeisterOne u b₁).reidemeisterOne v b₂).componentCount = P.componentCount := by
  rw [PDCode.componentCount_eq, crossingComponentCount_reidemeisterOne,
    crossingComponentCount_reidemeisterOne, reidemeisterOne_crossinglessComponentCount,
    reidemeisterOne_crossinglessComponentCount, ← PDCode.componentCount_eq]
private theorem hmMatching_hmLiftTwo_notMem {n m : ℕ} (D : PDCode n) (hm : 1 ≤ m)
    (h : Fin m ↪ Fin (4 * n)) (hh : HasDistinctArcs D h) (b₁ b₂ : Bool) (z : Fin (4 * (n + 2)))
    (hnh : ∀ r : Fin m, z ≠ liftHalf₂ n (h r))
    (hneh : ∀ r : Fin m, z ≠ liftHalf₂ n (D.edgePair.val (h r)))
    (hx0 : z ≠ xSlotHalf₂ n 0) (hx1 : z ≠ xSlotHalf₂ n 1)
    (hy0 : z ≠ ySlotHalf₂ n 0) (hy1 : z ≠ ySlotHalf₂ n 1) :
    (hmMatching ((D.reidemeisterOne (h ⟨0, hm⟩) b₁).reidemeisterOne
      (halfEdgeSuccEquiv n (.inr 1)) b₂) (hmLiftTwoEmbedding hm h)
        (hasDistinctArcs_hmLiftTwoEmbedding D hm h hh b₁ b₂)).val z =
      ((D.reidemeisterOne (h ⟨0, hm⟩) b₁).reidemeisterOne
        (halfEdgeSuccEquiv n (.inr 1)) b₂).edgePair.val z := by
  set D₂ : PDCode (n + 2) :=
    (D.reidemeisterOne (h ⟨0, hm⟩) b₁).reidemeisterOne (halfEdgeSuccEquiv n (.inr 1)) b₂
  obtain ⟨he_a0, he_y1, he_x1, -, -, -, -, he_ne⟩ := edgePair_two_r1_src D hm h b₁ b₂
  refine hmMatching_apply_of_notMem D₂ _ _ ?_ ?_
  · rintro ⟨k, hk⟩; rw [hmLiftTwoEmbedding_apply] at hk
    split_ifs at hk <;> [exact hnh ⟨0, hm⟩ hk.symm; exact hy1 hk.symm; exact hx1 hk.symm;
      exact hnh ⟨k.val - 2, _⟩ hk.symm]
  · rintro ⟨k, hk⟩
    change D₂.edgePair.val (hmLiftTwoEmbedding hm h k) = z at hk
    rw [hmLiftTwoEmbedding_apply] at hk
    split_ifs at hk
    · exact hx0 (hk.symm.trans he_a0)
    · exact hneh ⟨0, hm⟩ (hk.symm.trans he_y1)
    · exact hy0 (hk.symm.trans he_x1)
    · exact hneh ⟨k.val - 2, _⟩ (hk.symm.trans
        (he_ne _ (h.injective.ne (fun heq ↦ by simp only [Fin.ext_iff] at heq; omega)) (hh _ _)))

/-- **Exact algebraic realization of `hmRewire` ($m \to m + 2$)**: inserting two consecutive
`reidemeisterOne` kinks on arc `0` of `D` and rewiring along `hmLiftTwoEmbedding hm h` produces
the exact `PDCode (n + 2)` obtained by first applying `hmRewire D h hh` and then inserting two
consecutive `reidemeisterOne` kinks on `h (finRotate m ⟨0, hm⟩)`. -/
theorem hmRewire_hmLiftTwoEmbedding {n m : ℕ} (D : PDCode n) (hm : 1 ≤ m)
    (h : Fin m ↪ Fin (4 * n)) (hh : HasDistinctArcs D h) (b₁ b₂ : Bool) :
    hmRewire ((D.reidemeisterOne (h ⟨0, hm⟩) b₁).reidemeisterOne
      (halfEdgeSuccEquiv n (.inr 1)) b₂)
        (hmLiftTwoEmbedding hm h) (hasDistinctArcs_hmLiftTwoEmbedding D hm h hh b₁ b₂) =
      ((hmRewire D h hh).reidemeisterOne (h (finRotate m ⟨0, hm⟩)) b₁).reidemeisterOne
        (halfEdgeSuccEquiv n (.inl (h (finRotate m ⟨0, hm⟩)))) b₂ := by
  set a₀ := h ⟨0, hm⟩; set e₀ := D.edgePair.val a₀; set a₁ := h (finRotate m ⟨0, hm⟩)
  set D₂ : PDCode (n + 2) :=
    (D.reidemeisterOne a₀ b₁).reidemeisterOne (halfEdgeSuccEquiv n (.inr 1)) b₂
  set h' := hmLiftTwoEmbedding hm h
  set hh' : HasDistinctArcs D₂ h' := hasDistinctArcs_hmLiftTwoEmbedding D hm h hh b₁ b₂
  set D_rew := hmRewire D h hh
  set T₂ : PDCode (n + 2) :=
    (D_rew.reidemeisterOne a₁ b₁).reidemeisterOne (halfEdgeSuccEquiv n (.inl a₁)) b₂
  obtain ⟨he_a0, he_y1, he_x1, he_x2, he_x3, he_y2, he_y3, he_ne⟩ :=
    edgePair_two_r1_src D hm h b₁ b₂
  have hrew_a1 : D_rew.edgePair.val a₁ = e₀ :=
    D_rew.edgePair.apply_eq_of_apply_eq (hmMatching_apply_edgePair_h D h hh ⟨0, hm⟩)
  have ht₁_a1 : (D_rew.reidemeisterOne a₁ b₁).edgePair.val (halfEdgeSuccEquiv n (.inl a₁)) =
      halfEdgeSuccEquiv n (.inr 0) := reidemeisterOne_edgePair_inl_self D_rew a₁ b₁
  have hnot_mem := hmMatching_hmLiftTwo_notMem D hm h hh b₁ b₂
  have hlhs_x0 : (hmMatching D₂ h' hh').val (xSlotHalf₂ n 0) = ySlotHalf₂ n 1 := by
    have hk0 : D₂.edgePair.val (h' ⟨0, by omega⟩) = xSlotHalf₂ n 0 := he_a0
    rw [← hk0, hmMatching_apply_edgePair_h D₂ h' hh', hmLiftTwoEmbedding_finRotate]; simp
  have hrhs_x0 : T₂.edgePair.val (xSlotHalf₂ n 0) = ySlotHalf₂ n 1 := by
    have := reidemeisterOne_edgePair_inl_edgePair (D_rew.reidemeisterOne a₁ b₁)
      (halfEdgeSuccEquiv n (.inl a₁)) b₂; rwa [ht₁_a1] at this
  have hlhs_y0 : (hmMatching D₂ h' hh').val (ySlotHalf₂ n 0) = liftHalf₂ n a₁ := by
    have hk2 : D₂.edgePair.val (h' ⟨2, by omega⟩) = ySlotHalf₂ n 0 := he_x1
    rw [← hk2, hmMatching_apply_edgePair_h D₂ h' hh', hmLiftTwoEmbedding_finRotate]
    dsimp only; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  have hrhs_y0 : T₂.edgePair.val (ySlotHalf₂ n 0) = liftHalf₂ n a₁ :=
    reidemeisterOne_edgePair_inr_zero _ _ _
  have hlhs_e0 : (hmMatching D₂ h' hh').val (liftHalf₂ n e₀) = xSlotHalf₂ n 1 := by
    have hk1 : D₂.edgePair.val (h' ⟨1, by omega⟩) = liftHalf₂ n e₀ := he_y1
    rw [← hk1, hmMatching_apply_edgePair_h D₂ h' hh', hmLiftTwoEmbedding_finRotate]; simp
  have hrhs_e0 : T₂.edgePair.val (liftHalf₂ n e₀) = xSlotHalf₂ n 1 := by
    have ha1_ne_e0 : a₁ ≠ e₀ := hh (finRotate m ⟨0, hm⟩) ⟨0, hm⟩
    dsimp only [T₂, liftHalf₂, xSlotHalf₂]
    rw [reidemeisterOne_edgePair_inl_of_ne _ _ _ (by simp [ha1_ne_e0.symm]) (by rw [ht₁_a1]; simp),
      ← hrew_a1, reidemeisterOne_edgePair_inl_edgePair]
  have hlhs_ehs : ∀ s : Fin m, s ≠ ⟨0, hm⟩ →
      (hmMatching D₂ h' hh').val (liftHalf₂ n (D.edgePair.val (h s))) =
        liftHalf₂ n (h (finRotate m s)) := fun s hs ↦ by
    have hs_pos : 1 ≤ s.val := Nat.pos_of_ne_zero fun h0 ↦ hs (Fin.ext h0)
    have hk_eq : hmLiftTwoEmbedding hm h ⟨s.val + 2, by omega⟩ = liftHalf₂ n (h s) := by
      rw [hmLiftTwoEmbedding_apply]; dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact congrArg (liftHalf₂ n ∘ h) (Fin.ext (by dsimp; omega))
    have hk_edge : D₂.edgePair.val (h' ⟨s.val + 2, by omega⟩) =
        liftHalf₂ n (D.edgePair.val (h s)) :=
      hk_eq ▸ he_ne (h s) (h.injective.ne hs) (hh s ⟨0, hm⟩)
    rw [← hk_edge, hmMatching_apply_edgePair_h D₂ h' hh', hmLiftTwoEmbedding_finRotate]
    dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact congrArg (fun u ↦ liftHalf₂ n (h (finRotate m u))) (Fin.ext (by dsimp; omega))
  apply PDCode.ext
  · dsimp only [D₂, T₂, D_rew]
    rw [hmRewire_halfEdge, reidemeisterOne_halfEdge, reidemeisterOne_halfEdge,
      reidemeisterOne_halfEdge, reidemeisterOne_halfEdge, hmRewire_halfEdge]
  · refine Subtype.ext (Equiv.ext fun z ↦ ?_); rw [hmRewire_edgePair]
    obtain ⟨w, rfl⟩ := (halfEdgeSuccEquiv (n + 1)).surjective z
    rcases w with w | sy
    · obtain ⟨u, rfl⟩ := (halfEdgeSuccEquiv n).surjective w
      rcases u with x | sx
      · change (hmMatching D₂ h' hh').val (liftHalf₂ n x) = T₂.edgePair.val (liftHalf₂ n x)
        by_cases hx_a1 : x = a₁
        · subst hx_a1
          exact ((hmMatching D₂ h' hh').apply_eq_of_apply_eq hlhs_y0).trans
            (T₂.edgePair.apply_eq_of_apply_eq hrhs_y0).symm
        by_cases hx_e0 : x = e₀; · subst hx_e0; exact hlhs_e0.trans hrhs_e0.symm
        have hrhs_x : T₂.edgePair.val (liftHalf₂ n x) = liftHalf₂ n (D_rew.edgePair.val x) := by
          dsimp only [T₂, liftHalf₂]
          rw [reidemeisterOne_edgePair_inl_of_ne _ _ _ (by simp [hx_a1]) (by rw [ht₁_a1]; simp),
            reidemeisterOne_edgePair_inl_of_ne D_rew a₁ b₁ hx_a1 (hrew_a1.symm ▸ hx_e0)]
        rw [hrhs_x, hmRewire_edgePair]
        by_cases hmem_eh : ∃ s : Fin m, x = D.edgePair.val (h s)
        · obtain ⟨s, rfl⟩ := hmem_eh
          rw [hlhs_ehs s (fun hs0 ↦ hx_e0 (hs0 ▸ rfl)), hmMatching_apply_edgePair_h D h hh s]
        by_cases hmem_h : ∃ r : Fin m, x = h r
        · obtain ⟨r, rfl⟩ := hmem_h
          let s := (finRotate m).symm r
          have hrot_s : finRotate m s = r := (finRotate m).apply_symm_apply r
          have hs0 : s ≠ ⟨0, hm⟩ := fun hs0 ↦
            hx_a1 (by rw [← hrot_s]; exact congrArg (fun t ↦ h (finRotate m t)) hs0)
          have hlhs_s := hlhs_ehs s hs0; rw [hrot_s] at hlhs_s
          rw [(hmMatching D₂ h' hh').apply_eq_of_apply_eq hlhs_s, hmMatching_apply_h D h hh r]
        · push Not at hmem_eh hmem_h
          rw [hnot_mem _ (fun r ↦ by simp [liftHalf₂, hmem_h r])
              (fun r ↦ by simp [liftHalf₂, hmem_eh r]) (by simp [liftHalf₂, xSlotHalf₂])
              (by simp [liftHalf₂, xSlotHalf₂]) (by simp [liftHalf₂, ySlotHalf₂])
              (by simp [liftHalf₂, ySlotHalf₂]),
            he_ne x (hmem_h ⟨0, hm⟩) hx_e0, hmMatching_apply_of_ne D h hh hmem_h hmem_eh]
      · have hx_not (s : Fin 4) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
            (hmMatching D₂ h' hh').val (xSlotHalf₂ n s) = D₂.edgePair.val (xSlotHalf₂ n s) :=
          hnot_mem _ (by simp [xSlotHalf₂, liftHalf₂]) (by simp [xSlotHalf₂, liftHalf₂])
            (by simp [xSlotHalf₂, hs0]) (by simp [xSlotHalf₂, hs1])
            (by simp [xSlotHalf₂, ySlotHalf₂]) (by simp [xSlotHalf₂, ySlotHalf₂])
        change (hmMatching D₂ h' hh').val (xSlotHalf₂ n sx) = T₂.edgePair.val (xSlotHalf₂ n sx)
        fin_cases sx
        · exact hlhs_x0.trans hrhs_x0.symm
        · exact ((hmMatching D₂ h' hh').apply_eq_of_apply_eq hlhs_e0).trans
            (T₂.edgePair.apply_eq_of_apply_eq hrhs_e0).symm
        · change (hmMatching D₂ h' hh').val (xSlotHalf₂ n 2) = T₂.edgePair.val (xSlotHalf₂ n 2)
          rw [hx_not 2 (by decide) (by decide), he_x2]; dsimp only [T₂, xSlotHalf₂]
          rw [reidemeisterOne_edgePair_inl_of_ne _ _ _ (by simp) (by rw [ht₁_a1]; simp),
            reidemeisterOne_edgePair_inr_two]
        · change (hmMatching D₂ h' hh').val (xSlotHalf₂ n 3) = T₂.edgePair.val (xSlotHalf₂ n 3)
          rw [hx_not 3 (by decide) (by decide), he_x3]; dsimp only [T₂, xSlotHalf₂]
          rw [reidemeisterOne_edgePair_inl_of_ne _ _ _ (by simp) (by rw [ht₁_a1]; simp),
            reidemeisterOne_edgePair_inr_three]
    · have hy_not (s : Fin 4) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
          (hmMatching D₂ h' hh').val (ySlotHalf₂ n s) = D₂.edgePair.val (ySlotHalf₂ n s) :=
        hnot_mem _ (by simp [ySlotHalf₂, liftHalf₂]) (by simp [ySlotHalf₂, liftHalf₂])
          (by simp [ySlotHalf₂, xSlotHalf₂]) (by simp [ySlotHalf₂, xSlotHalf₂])
          (by simp [ySlotHalf₂, hs0]) (by simp [ySlotHalf₂, hs1])
      change (hmMatching D₂ h' hh').val (ySlotHalf₂ n sy) = T₂.edgePair.val (ySlotHalf₂ n sy)
      fin_cases sy
      · exact hlhs_y0.trans hrhs_y0.symm
      · exact ((hmMatching D₂ h' hh').apply_eq_of_apply_eq hlhs_x0).trans
          (T₂.edgePair.apply_eq_of_apply_eq hrhs_x0).symm
      · change (hmMatching D₂ h' hh').val (ySlotHalf₂ n 2) = T₂.edgePair.val (ySlotHalf₂ n 2)
        rw [hy_not 2 (by decide) (by decide), he_y2, reidemeisterOne_edgePair_inr_two]
      · change (hmMatching D₂ h' hh').val (ySlotHalf₂ n 3) = T₂.edgePair.val (ySlotHalf₂ n 3)
        rw [hy_not 3 (by decide) (by decide), he_y3, reidemeisterOne_edgePair_inr_three]
  · dsimp only [D₂, T₂, D_rew]; simp
  · funext i; dsimp only [D₂, T₂, D_rew]; rw [hmRewire_overPair]
    induction i using Fin.lastCases with
    | last => simp
    | cast i => induction i using Fin.lastCases <;> simp
/-- Component count of the lifted $H(m + 2)$ rewiring equals `(hmRewire D h hh).componentCount`. -/
theorem componentCount_hmRewire_hmLiftTwoEmbedding {n m : ℕ} (D : PDCode n) (hm : 1 ≤ m)
    (h : Fin m ↪ Fin (4 * n)) (hh : HasDistinctArcs D h) (b₁ b₂ : Bool) :
    (hmRewire ((D.reidemeisterOne (h ⟨0, hm⟩) b₁).reidemeisterOne
      (halfEdgeSuccEquiv n (.inr 1)) b₂) (hmLiftTwoEmbedding hm h)
        (hasDistinctArcs_hmLiftTwoEmbedding D hm h hh b₁ b₂)).componentCount =
      (hmRewire D h hh).componentCount := by
  rw [hmRewire_hmLiftTwoEmbedding, componentCount_two_r1]
/-- **Realization of an unoriented $H(m)$-move by an $H(m + 2)$-move ($m \ge 1$)**: any unoriented
$H(m)$-move `IsHmMove m ⟨n, D⟩ ⟨n, D'⟩` factors through two `reidemeisterOne` kink insertions from
`D` to `D₂`, one `IsHmMove (m + 2) ⟨n + 2, D₂⟩ ⟨n + 2, D₂'⟩`, and the inverse of two
`reidemeisterOne` kink insertions from `D'` to `D₂'`. -/
theorem IsHmMove.exists_isHmMove_add_two {n m : ℕ} {D D' : PDCode n} (hm : 1 ≤ m)
    (hmove : IsHmMove m ⟨n, D⟩ ⟨n, D'⟩) :
    ∃ (D₁ T₁ : PDCode (n + 1)) (D₂ D₂' : PDCode (n + 2)),
      IsReidemeisterMove ⟨n, D⟩ ⟨n + 1, D₁⟩ ∧
      IsReidemeisterMove ⟨n + 1, D₁⟩ ⟨n + 2, D₂⟩ ∧
      IsHmMove (m + 2) ⟨n + 2, D₂⟩ ⟨n + 2, D₂'⟩ ∧
      IsReidemeisterMove ⟨n, D'⟩ ⟨n + 1, T₁⟩ ∧
      IsReidemeisterMove ⟨n + 1, T₁⟩ ⟨n + 2, D₂'⟩ := by
  obtain ⟨h, hh, hcomp, rfl⟩ := isHmMove_mk_iff.mp hmove
  let a₁ := h (finRotate m ⟨0, hm⟩)
  let D₁ : PDCode (n + 1) := D.reidemeisterOne (h ⟨0, hm⟩) true
  let D₂ : PDCode (n + 2) := D₁.reidemeisterOne (halfEdgeSuccEquiv n (.inr 1)) true
  let T₁ : PDCode (n + 1) := (hmRewire D h hh).reidemeisterOne a₁ true
  let D₂' : PDCode (n + 2) := T₁.reidemeisterOne (halfEdgeSuccEquiv n (.inl a₁)) true
  refine ⟨D₁, T₁, D₂, D₂', .reidemeisterOne D _ true, .reidemeisterOne D₁ _ true, ?_,
    .reidemeisterOne _ _ true, .reidemeisterOne T₁ _ true⟩
  refine isHmMove_mk_iff.mpr ⟨hmLiftTwoEmbedding hm h,
    hasDistinctArcs_hmLiftTwoEmbedding D hm h hh true true, ?_,
    (hmRewire_hmLiftTwoEmbedding D hm h hh true true).symm⟩
  dsimp only [D₂, D₁]
  rw [componentCount_hmRewire_hmLiftTwoEmbedding D hm h hh true true, hcomp, componentCount_two_r1]
private theorem hmRewire_congr_pd {n m : ℕ} {P₁ P₂ : PDCode n} (hP : P₁ = P₂)
    (emb : Fin m ↪ Fin (4 * n)) (hh₁ : HasDistinctArcs P₁ emb) (hh₂ : HasDistinctArcs P₂ emb) :
    hmRewire P₁ emb hh₁ = hmRewire P₂ emb hh₂ := by subst hP; rfl
end HmLiftTwo
end Unoriented

namespace Oriented

open TauCeti.OrientedPDCode Unoriented

/-! ### Oriented $H(m)$-moves and orientation-preserving $SH(m)$-moves -/
/-- An **$H(m)$-move on oriented diagram codes** acts as an unoriented $H(m)$-move on the
underlying `PDCode`s, allowing arbitrary compatible orientations before and after the move. -/
def IsHmMove (m : ℕ) (x y : Σ n, OrientedPDCode n) : Prop :=
  Unoriented.IsHmMove m ⟨x.1, x.2.toPDCode⟩ ⟨y.1, y.2.toPDCode⟩
/-- Defining characterization of `Oriented.IsHmMove`. -/
theorem isHmMove_def (m : ℕ) (x y : Σ n, OrientedPDCode n) :
    IsHmMove m x y ↔ Unoriented.IsHmMove m ⟨x.1, x.2.toPDCode⟩ ⟨y.1, y.2.toPDCode⟩ := Iff.rfl
/-- Unfolding equivalence for `Oriented.IsHmMove`. -/
@[simp, grind =] theorem isHmMove_iff {m : ℕ} {x y : Σ n, OrientedPDCode n} :
    IsHmMove m x y ↔ Unoriented.IsHmMove m ⟨x.1, x.2.toPDCode⟩ ⟨y.1, y.2.toPDCode⟩ := Iff.rfl

namespace IsHmMove
/-- Forgetting orientations carries an oriented $H(m)$-move to an unoriented $H(m)$-move. -/
theorem toPDCode {m : ℕ} {x y : Σ n, OrientedPDCode n} (h : IsHmMove m x y) :
    Unoriented.IsHmMove m ⟨x.1, x.2.toPDCode⟩ ⟨y.1, y.2.toPDCode⟩ := h
/-- Every oriented $H(m)$-move preserves the crossing count. -/
theorem crossing_eq {m : ℕ} {x y : Σ n, OrientedPDCode n} (h : IsHmMove m x y) : x.1 = y.1 :=
  Unoriented.IsHmMove.crossing_eq h
/-- Every oriented $H(m)$-move preserves the total number of link components. -/
theorem componentCount_eq {m : ℕ} {x y : Σ n, OrientedPDCode n} (h : IsHmMove m x y) :
    x.2.toPDCode.componentCount = y.2.toPDCode.componentCount :=
  Unoriented.IsHmMove.componentCount_eq h
/-- Oriented $H(m)$-moves are symmetric. -/
@[symm] theorem symm {m : ℕ} {x y : Σ n, OrientedPDCode n} (h : IsHmMove m x y) : IsHmMove m y x :=
  Unoriented.IsHmMove.symm h
/-- Oriented $H(m)$-moves transport along relabellings. -/
theorem relabel {n k m : ℕ} {D D' : OrientedPDCode n} (h : IsHmMove m ⟨n, D⟩ ⟨n, D'⟩)
    (half : Fin (4 * n) ≃ Fin (4 * k)) (cross : Fin n ≃ Fin k) :
    IsHmMove m ⟨k, D.relabel half cross⟩ ⟨k, D'.relabel half cross⟩ := by
  rw [isHmMove_iff, relabel_toPDCode, relabel_toPDCode]
  exact Unoriented.IsHmMove.relabel h half cross
/-- Oriented $H(m)$-moves commute with crossing slot rotation. -/
theorem rotateCrossing {n m : ℕ} {D D' : OrientedPDCode n} (h : IsHmMove m ⟨n, D⟩ ⟨n, D'⟩)
    (i : Fin n) : IsHmMove m ⟨n, D.rotateCrossing i⟩ ⟨n, D'.rotateCrossing i⟩ := by
  rw [isHmMove_iff, toPDCode_rotateCrossing, toPDCode_rotateCrossing]
  exact Unoriented.IsHmMove.rotateCrossing h i
/-- Oriented $H(m)$-moves commute with mirroring. -/
theorem mirror {n m : ℕ} {D D' : OrientedPDCode n} (h : IsHmMove m ⟨n, D⟩ ⟨n, D'⟩) :
    IsHmMove m ⟨n, D.mirror⟩ ⟨n, D'.mirror⟩ := by
  rw [isHmMove_iff, mirror_toPDCode, mirror_toPDCode]; exact Unoriented.IsHmMove.mirror h
/-- Oriented $H(m)$-moves commute with global orientation reversal. -/
theorem reverse {n m : ℕ} {D D' : OrientedPDCode n} (h : IsHmMove m ⟨n, D⟩ ⟨n, D'⟩) :
    IsHmMove m ⟨n, D.reverse⟩ ⟨n, D'.reverse⟩ := by
  rw [isHmMove_iff, reverse_toPDCode, reverse_toPDCode]; exact h
/-- **Realization of an oriented $H(m)$-move by an oriented $H(m + 2)$-move ($m \ge 1$)** up to
two oriented `reidemeisterOne` kink insertions on each side. -/
theorem exists_isHmMove_add_two {n m : ℕ} {D D' : OrientedPDCode n} (hm : 1 ≤ m)
    (hmove : IsHmMove m ⟨n, D⟩ ⟨n, D'⟩) :
    ∃ (D₁ T₁ : OrientedPDCode (n + 1)) (D₂ D₂' : OrientedPDCode (n + 2)),
      IsReidemeisterMove ⟨n, D⟩ ⟨n + 1, D₁⟩ ∧
      IsReidemeisterMove ⟨n + 1, D₁⟩ ⟨n + 2, D₂⟩ ∧
      IsHmMove (m + 2) ⟨n + 2, D₂⟩ ⟨n + 2, D₂'⟩ ∧
      IsReidemeisterMove ⟨n, D'⟩ ⟨n + 1, T₁⟩ ∧
      IsReidemeisterMove ⟨n + 1, T₁⟩ ⟨n + 2, D₂'⟩ := by
  obtain ⟨h, hh, hcomp, hpd⟩ := Unoriented.isHmMove_mk_iff.mp hmove
  let a₁ := h (finRotate m ⟨0, hm⟩)
  let D₁ : OrientedPDCode (n + 1) := D.reidemeisterOne (h ⟨0, hm⟩) true
  let D₂ : OrientedPDCode (n + 2) := D₁.reidemeisterOne (PDCode.halfEdgeSuccEquiv n (.inr 1)) true
  let T₁ : OrientedPDCode (n + 1) := D'.reidemeisterOne a₁ true
  let D₂' : OrientedPDCode (n + 2) := T₁.reidemeisterOne (PDCode.halfEdgeSuccEquiv n (.inl a₁)) true
  have hD₂_pd : D₂.toPDCode =
      (D.toPDCode.reidemeisterOne (h ⟨0, hm⟩) true).reidemeisterOne
        (PDCode.halfEdgeSuccEquiv n (.inr 1)) true := by dsimp only [D₂, D₁]; simp
  have hD₂'_pd : D₂'.toPDCode =
      ((hmRewire D.toPDCode h hh).reidemeisterOne a₁ true).reidemeisterOne
        (PDCode.halfEdgeSuccEquiv n (.inl a₁)) true := by
    dsimp only [D₂', T₁]; rw [toPDCode_reidemeisterOne, toPDCode_reidemeisterOne, hpd]
  have hh₂ : HasDistinctArcs D₂.toPDCode (Unoriented.hmLiftTwoEmbedding hm h) :=
    hD₂_pd ▸ Unoriented.hasDistinctArcs_hmLiftTwoEmbedding D.toPDCode hm h hh true true
  have hrew_eq : hmRewire D₂.toPDCode (Unoriented.hmLiftTwoEmbedding hm h) hh₂ = D₂'.toPDCode := by
    rw [Unoriented.hmRewire_congr_pd hD₂_pd _ hh₂
      (Unoriented.hasDistinctArcs_hmLiftTwoEmbedding D.toPDCode hm h hh true true),
      Unoriented.hmRewire_hmLiftTwoEmbedding, hD₂'_pd]
  refine ⟨D₁, T₁, D₂, D₂', .reidemeisterOne D _ true, .reidemeisterOne D₁ _ true, ?_,
    .reidemeisterOne D' _ true, .reidemeisterOne T₁ _ true⟩
  rw [isHmMove_iff]
  refine Unoriented.isHmMove_mk_iff.mpr ⟨Unoriented.hmLiftTwoEmbedding hm h, hh₂, ?_, hrew_eq.symm⟩
  rw [hrew_eq, hD₂'_pd, hD₂_pd, Unoriented.componentCount_two_r1,
    Unoriented.componentCount_two_r1, hcomp]
end IsHmMove

/-- Rewire `m` coherently oriented distinct arcs of `D : OrientedPDCode n`, preserving the
orientation of every half-edge and every crossing-free circle. -/
def shmRewire {n m : ℕ} (D : OrientedPDCode n) (h : Fin m ↪ Fin (4 * n))
    (hh : HasDistinctArcs D.toPDCode h)
    (hori : ∀ r : Fin m,
      D.orientation (D.edgePair.val (h r)) = !D.orientation (h (finRotate m r))) :
    OrientedPDCode n where
  toPDCode := hmRewire D.toPDCode h hh
  orientation := D.orientation
  orientation_edgePair x := by
    by_cases hx₁ : x ∈ Set.range h
    · obtain ⟨r, rfl⟩ := hx₁
      rw [Unoriented.hmRewire_edgePair, Unoriented.hmMatching_apply_h,
        hori ((finRotate m).symm r), Equiv.apply_symm_apply]
    · by_cases hx₂ : x ∈ Set.range (D.edgePair.val ∘ h)
      · obtain ⟨r, rfl⟩ := hx₂
        change D.orientation ((hmMatching D.toPDCode h hh).val (D.edgePair.val (h r))) =
          !D.orientation (D.edgePair.val (h r))
        rw [Unoriented.hmMatching_apply_edgePair_h, hori r, Bool.not_not]
      · rw [Unoriented.hmRewire_edgePair, hmMatching_apply_of_notMem D.toPDCode h hh hx₁ hx₂,
          D.orientation_edgePair]
  orientation_oppositeCrossingSlot := D.orientation_oppositeCrossingSlot
  crossinglessComponents := D.crossinglessComponents
  card_crossinglessComponents := D.card_crossinglessComponents
section ShmRewireAPI
variable {n m : ℕ} (D : OrientedPDCode n) (h : Fin m ↪ Fin (4 * n))
  (hh : HasDistinctArcs D.toPDCode h)
  (hori : ∀ r : Fin m, D.orientation (D.edgePair.val (h r)) = !D.orientation (h (finRotate m r)))
/-- Defining equation for `Oriented.shmRewire`. -/
theorem shmRewire_def :
    (shmRewire D h hh hori).toPDCode = hmRewire D.toPDCode h hh ∧
      (shmRewire D h hh hori).orientation = D.orientation ∧
      (shmRewire D h hh hori).crossinglessComponents = D.crossinglessComponents := ⟨rfl, rfl, rfl⟩
/-- Forgetting orientation on `Oriented.shmRewire` yields `Unoriented.hmRewire`. -/
@[simp, grind =] theorem toPDCode_shmRewire :
    (shmRewire D h hh hori).toPDCode = hmRewire D.toPDCode h hh := (rfl)
/-- `shmRewire` preserves `orientation`. -/
@[simp, grind =] theorem orientation_shmRewire :
    (shmRewire D h hh hori).orientation = D.orientation := (rfl)
/-- `shmRewire` preserves `crossinglessComponents`. -/
@[simp, grind =] theorem crossinglessComponents_shmRewire :
    (shmRewire D h hh hori).crossinglessComponents = D.crossinglessComponents := (rfl)
/-- `shmRewire` preserves every crossing sign. -/
@[simp] theorem crossingSign_shmRewire (i : Fin n) :
    (shmRewire D h hh hori).crossingSign i = D.crossingSign i := by simp [crossingSign_def]
/-- `shmRewire` preserves the diagram writhe. -/
@[simp] theorem writhe_shmRewire : (shmRewire D h hh hori).writhe = D.writhe := by simp [writhe_def]
end ShmRewireAPI
/-- For `m = 2`, `shmRewire` agrees with `TauCeti.OrientedPDCode.reconnect`. -/
theorem shmRewire_two_eq_reconnect {n : ℕ} (D : OrientedPDCode n) (h : Fin 2 ↪ Fin (4 * n))
    (hh : HasDistinctArcs D.toPDCode h)
    (hori : ∀ r : Fin 2,
      D.orientation (D.edgePair.val (h r)) = !D.orientation (h (finRotate 2 r))) :
    shmRewire D h hh hori =
      OrientedPDCode.reconnect D (D.edgePair.val (h 0)) (h 1) (hori 0) := by
  apply OrientedPDCode.ext
  · rw [toPDCode_shmRewire, D.toPDCode_reconnect (D.edgePair.val (h 0)) (h 1) (hori 0)]
    exact hmRewire_two_eq_reconnect D.toPDCode h hh
  · funext x; exact (D.orientation_reconnect (D.edgePair.val (h 0)) (h 1) (hori 0) x).symm
  · exact (D.crossinglessComponents_reconnect (D.edgePair.val (h 0)) (h 1) (hori 0)).symm
/-- An **$SH(m)$-move** on oriented diagram codes is an $H(m)$-move that preserves the orientation
of every half-edge outside the trivial tangle and every crossing-free circle. -/
def IsSHmMove (m : ℕ) (x y : Σ n, OrientedPDCode n) : Prop :=
  ∃ (n : ℕ) (D D' : OrientedPDCode n) (h : Fin m ↪ Fin (4 * n))
    (hh : HasDistinctArcs D.toPDCode h),
    (∀ r : Fin m, D.orientation (D.edgePair.val (h r)) = !D.orientation (h (finRotate m r))) ∧
      (hmRewire D.toPDCode h hh).componentCount = D.toPDCode.componentCount ∧
      D'.toPDCode = hmRewire D.toPDCode h hh ∧ D'.orientation = D.orientation ∧
      D'.crossinglessComponents = D.crossinglessComponents ∧ x = ⟨n, D⟩ ∧ y = ⟨n, D'⟩
/-- Defining characterization of `Oriented.IsSHmMove`. -/
theorem isSHmMove_def (m : ℕ) (x y : Σ n, OrientedPDCode n) :
    IsSHmMove m x y ↔ ∃ (n : ℕ) (D D' : OrientedPDCode n) (h : Fin m ↪ Fin (4 * n))
      (hh : HasDistinctArcs D.toPDCode h),
      (∀ r : Fin m, D.orientation (D.edgePair.val (h r)) = !D.orientation (h (finRotate m r))) ∧
        (hmRewire D.toPDCode h hh).componentCount = D.toPDCode.componentCount ∧
        D'.toPDCode = hmRewire D.toPDCode h hh ∧ D'.orientation = D.orientation ∧
        D'.crossinglessComponents = D.crossinglessComponents ∧ x = ⟨n, D⟩ ∧ y = ⟨n, D'⟩ := Iff.rfl
/-- Characterization of `Oriented.IsSHmMove` via `shmRewire`. -/
@[simp, grind =] theorem isSHmMove_iff {m : ℕ} {x y : Σ n, OrientedPDCode n} :
    IsSHmMove m x y ↔ ∃ (n : ℕ) (D : OrientedPDCode n) (h : Fin m ↪ Fin (4 * n))
      (hh : HasDistinctArcs D.toPDCode h)
      (hori : ∀ r : Fin m,
        D.orientation (D.edgePair.val (h r)) = !D.orientation (h (finRotate m r))),
      (hmRewire D.toPDCode h hh).componentCount = D.toPDCode.componentCount ∧
        x = ⟨n, D⟩ ∧ y = ⟨n, shmRewire D h hh hori⟩ :=
  ⟨fun ⟨n, D, _, h, hh, hori, hc, hpd, ho, hcc, hx, hy⟩ ↦
    ⟨n, D, h, hh, hori, hc, hx, hy.trans (congrArg (Sigma.mk n) (OrientedPDCode.ext hpd ho hcc))⟩,
   fun ⟨n, D, h, hh, hori, hc, hx, hy⟩ ↦
    ⟨n, D, shmRewire D h hh hori, h, hh, hori, hc, rfl, rfl, rfl, hx, hy⟩⟩
/-- Characterization of `OrientedPDCode.IsSHmMove m ⟨n, D⟩ ⟨n, D'⟩` at fixed crossing count `n`. -/
theorem isSHmMove_mk_iff {n m : ℕ} {D D' : OrientedPDCode n} :
    IsSHmMove m ⟨n, D⟩ ⟨n, D'⟩ ↔ ∃ (h : Fin m ↪ Fin (4 * n)) (hh : HasDistinctArcs D.toPDCode h)
      (hori : ∀ r : Fin m,
        D.orientation (D.edgePair.val (h r)) = !D.orientation (h (finRotate m r))),
      (hmRewire D.toPDCode h hh).componentCount = D.toPDCode.componentCount ∧
        D' = shmRewire D h hh hori := by
  rw [isSHmMove_iff]
  exact ⟨by rintro ⟨_, _, h, hh, hori, hc, ⟨⟩, ⟨⟩⟩; exact ⟨h, hh, hori, hc, rfl⟩,
    by rintro ⟨h, hh, hori, hc, rfl⟩; exact ⟨n, D, h, hh, hori, hc, rfl, rfl⟩⟩

namespace IsSHmMove
/-- Every $SH(m)$-move is an oriented $H(m)$-move. -/
theorem toIsHmMove {m : ℕ} {x y : Σ n, OrientedPDCode n} (h : IsSHmMove m x y) :
    IsHmMove m x y := by
  rcases h with ⟨n, D, _, emb, hh, -, hcomp, hpd, -, -, rfl, rfl⟩
  exact ⟨n, D.toPDCode, emb, hh, hcomp, rfl, congrArg (Sigma.mk n) hpd⟩
/-- Every $SH(m)$-move preserves the crossing count. -/
theorem crossing_eq {m : ℕ} {x y : Σ n, OrientedPDCode n} (h : IsSHmMove m x y) : x.1 = y.1 :=
  h.toIsHmMove.crossing_eq
/-- Every $SH(m)$-move preserves the total number of link components. -/
theorem componentCount_eq {m : ℕ} {x y : Σ n, OrientedPDCode n} (h : IsSHmMove m x y) :
    x.2.toPDCode.componentCount = y.2.toPDCode.componentCount :=
  h.toIsHmMove.componentCount_eq
/-- Every $SH(m)$-move preserves the diagram writhe. -/
theorem writhe_eq {m : ℕ} {x y : Σ n, OrientedPDCode n} (h : IsSHmMove m x y) :
    x.2.writhe = y.2.writhe := by
  obtain ⟨n, D, emb, hh, hori, -, rfl, rfl⟩ := isSHmMove_iff.mp h
  exact (writhe_shmRewire D emb hh hori).symm
/-- $SH(m)$-moves are symmetric: reversing the `Fin m` sequence restores `D` with identical
half-edge and circle orientations. -/
@[symm] theorem symm {m : ℕ} {x y : Σ n, OrientedPDCode n} (h : IsSHmMove m x y) :
    IsSHmMove m y x := by
  obtain ⟨n, D, emb, hh, hori, hcomp, rfl, rfl⟩ := isSHmMove_iff.mp h
  let D' := shmRewire D emb hh hori
  let hh_rev : HasDistinctArcs D'.toPDCode (Fin.revPerm.toEmbedding.trans emb) := hh.rev_hmRewire
  have hori' : ∀ s : Fin m,
      D'.orientation (D'.edgePair.val ((Fin.revPerm.toEmbedding.trans emb) s)) =
        !D'.orientation ((Fin.revPerm.toEmbedding.trans emb) (finRotate m s)) := fun s ↦ by
    have hrev := (Unoriented.rev_finRotate_eq_symm_rev s).symm
    simp only [D', Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Fin.revPerm_apply,
      orientation_shmRewire]
    change D.orientation ((hmMatching D.toPDCode emb hh).val (emb (Fin.rev s))) =
      !D.orientation (emb (Fin.rev (finRotate m s)))
    rw [Unoriented.hmMatching_apply_h, hrev, D.orientation_edgePair]
  refine isSHmMove_iff.mpr ⟨n, D', Fin.revPerm.toEmbedding.trans emb, hh_rev, hori', ?_, rfl, ?_⟩
  · change (hmRewire (hmRewire D.toPDCode emb hh) (Fin.revPerm.toEmbedding.trans emb)
        hh.rev_hmRewire).componentCount = (hmRewire D.toPDCode emb hh).componentCount
    rw [Unoriented.hmRewire_rev, hcomp]
  · exact congrArg (Sigma.mk n)
      (OrientedPDCode.ext (Unoriented.hmRewire_rev D.toPDCode emb hh).symm rfl rfl)
/-- **Realization of an $SH(m)$-move by an $SH(m + 2)$-move ($m \ge 1$)**: any $SH(m)$-move
`IsSHmMove m ⟨n, D⟩ ⟨n, D'⟩` factors through two oriented `reidemeisterOne` kink insertions from
`D` to `D₂`, one `IsSHmMove (m + 2) ⟨n + 2, D₂⟩ ⟨n + 2, D₂'⟩`, and the inverse of two oriented
`reidemeisterOne` kink insertions from `D'` to `D₂'`. -/
theorem exists_isSHmMove_add_two {n m : ℕ} {D D' : OrientedPDCode n} (hm : 1 ≤ m)
    (hmove : IsSHmMove m ⟨n, D⟩ ⟨n, D'⟩) :
    ∃ (D₁ T₁ : OrientedPDCode (n + 1)) (D₂ D₂' : OrientedPDCode (n + 2)),
      IsReidemeisterMove ⟨n, D⟩ ⟨n + 1, D₁⟩ ∧
      IsReidemeisterMove ⟨n + 1, D₁⟩ ⟨n + 2, D₂⟩ ∧
      IsSHmMove (m + 2) ⟨n + 2, D₂⟩ ⟨n + 2, D₂'⟩ ∧
      IsReidemeisterMove ⟨n, D'⟩ ⟨n + 1, T₁⟩ ∧
      IsReidemeisterMove ⟨n + 1, T₁⟩ ⟨n + 2, D₂'⟩ := by
  obtain ⟨h, hh, hori, hcomp, rfl⟩ := isSHmMove_mk_iff.mp hmove
  let a₀ := h ⟨0, hm⟩
  let a₁ := h (finRotate m ⟨0, hm⟩)
  let D₁ : OrientedPDCode (n + 1) := D.reidemeisterOne a₀ true
  let D₂ : OrientedPDCode (n + 2) := D₁.reidemeisterOne (PDCode.halfEdgeSuccEquiv n (.inr 1)) true
  let T₁ : OrientedPDCode (n + 1) := (shmRewire D h hh hori).reidemeisterOne a₁ true
  let D₂' : OrientedPDCode (n + 2) := T₁.reidemeisterOne (PDCode.halfEdgeSuccEquiv n (.inl a₁)) true
  have ho_eq (r : Fin m) : D.orientation (h (finRotate m r)) = D.orientation (h r) := by
    have h1 := hori r; rw [D.orientation_edgePair] at h1; exact Bool.not_inj h1.symm
  have ho_a1 : D.orientation a₁ = D.orientation a₀ := ho_eq ⟨0, hm⟩
  have hD₂_pd : D₂.toPDCode =
      (D.toPDCode.reidemeisterOne a₀ true).reidemeisterOne
        (PDCode.halfEdgeSuccEquiv n (.inr 1)) true := by dsimp only [D₂, D₁]; simp
  have hD₂'_pd : D₂'.toPDCode =
      ((hmRewire D.toPDCode h hh).reidemeisterOne a₁ true).reidemeisterOne
        (PDCode.halfEdgeSuccEquiv n (.inl a₁)) true := by dsimp only [D₂', T₁]; simp
  have hh₂ : HasDistinctArcs D₂.toPDCode (Unoriented.hmLiftTwoEmbedding hm h) :=
    hD₂_pd ▸ Unoriented.hasDistinctArcs_hmLiftTwoEmbedding D.toPDCode hm h hh true true
  have hori' : ∀ r : Fin (m + 2),
      D₂.orientation (D₂.edgePair.val (Unoriented.hmLiftTwoEmbedding hm h r)) =
        !D₂.orientation (Unoriented.hmLiftTwoEmbedding hm h (finRotate (m + 2) r)) := fun r ↦ by
    rw [D₂.orientation_edgePair]
    refine congrArg Bool.not ?_
    rw [Unoriented.hmLiftTwoEmbedding_finRotate, Unoriented.hmLiftTwoEmbedding_apply]
    split_ifs with hr0 hr1 hr2
    · dsimp only [D₂, D₁, Unoriented.liftHalf₂, Unoriented.ySlotHalf₂]
      simp only [orientation_reidemeisterOne_inl, orientation_reidemeisterOne_one]; rfl
    · dsimp only [D₂, D₁, Unoriented.ySlotHalf₂, Unoriented.xSlotHalf₂]; simp
    · dsimp only [D₂, D₁, Unoriented.xSlotHalf₂, Unoriented.liftHalf₂]
      simp only [orientation_reidemeisterOne_inl, orientation_reidemeisterOne_one]
      exact ho_a1.symm
    · dsimp only [D₂, D₁, Unoriented.liftHalf₂]
      simp only [orientation_reidemeisterOne_inl]
      exact (ho_eq ⟨r.val - 2, by omega⟩).symm
  have hrew_pd : hmRewire D₂.toPDCode (Unoriented.hmLiftTwoEmbedding hm h) hh₂ = D₂'.toPDCode := by
    rw [Unoriented.hmRewire_congr_pd hD₂_pd _ hh₂
      (Unoriented.hasDistinctArcs_hmLiftTwoEmbedding D.toPDCode hm h hh true true),
      Unoriented.hmRewire_hmLiftTwoEmbedding, hD₂'_pd]
  refine ⟨D₁, T₁, D₂, D₂', .reidemeisterOne D _ true, .reidemeisterOne D₁ _ true, ?_,
    .reidemeisterOne _ _ true, .reidemeisterOne T₁ _ true⟩
  refine isSHmMove_mk_iff.mpr ⟨Unoriented.hmLiftTwoEmbedding hm h, hh₂, hori', ?_, ?_⟩
  · rw [hrew_pd, hD₂'_pd, hD₂_pd, Unoriented.componentCount_two_r1,
      Unoriented.componentCount_two_r1, hcomp]
  · apply OrientedPDCode.ext
    · exact hrew_pd.symm
    · funext z
      obtain ⟨w, rfl⟩ := (PDCode.halfEdgeSuccEquiv (n + 1)).surjective z
      rcases w with w | sy
      · obtain ⟨u, rfl⟩ := (PDCode.halfEdgeSuccEquiv n).surjective w
        rcases u with x | sx
        · dsimp only [D₂', T₁, D₂, D₁]; simp
        · fin_cases sx <;> simp [D₂', T₁, D₂, D₁, ho_a1]
      · fin_cases sy <;> simp [D₂', T₁, D₂, D₁, ho_a1]
    · dsimp only [D₂', T₁, D₂, D₁]; simp
end IsSHmMove

end Oriented

end Papers.arxiv_2211_00459
