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

public import Papers.arxiv_2211_00459.KnotVirtualization
public import Papers.arxiv_2211_00459.LinkVirtualization
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Main Theorems of Ali–Yang–Hussain–Sheikh (`arXiv:2211.00459v2`)

This module establishes the main results of Section 2 of *The $H(n)$-move is an unknotting
operation for virtual and welded links*:

1. **Theorem 2.1 — Unknotting and unlinking of virtual knots and links**:
   * For every $m \ge 3$ (and for every odd $m \ge 3$ under orientation-preserving $SH(m)$-moves),
     every virtual link diagram `D` (oriented or unoriented, with arbitrarily many components) is
     $H(m)$-equivalent (and for odd $m \ge 3$, $SH(m)$-equivalent) to a trivial unlink diagram
     with `D.componentCount` components; consequently, two virtual link diagrams are
     $H(m)$-equivalent for $m \ge 3$ (or $SH(m)$-equivalent for odd $m \ge 3$) if and only if they
     have the same component count (`Oriented.virtualSHmEquiv_iff_componentCount_eq`,
     `Oriented.virtualHmEquiv_iff_componentCount_eq`,
     `Unoriented.virtualHmEquiv_iff_componentCount_eq`).
   * At $m = 2$, every 1-component virtual knot diagram (`D.componentCount = 1`) is
     $H(2)$-equivalent to the trivial unknot diagram (`Oriented.virtualHmEquiv_two_unknot`,
     `Unoriented.virtualHmEquiv_two_unknot`).
2. **Welded knot and link unknotting/unlinking corollaries**: since generalized Reidemeister
   moves are welded Reidemeister moves, the $H(m)$-move ($m \ge 3$) and $SH(m)$-move
   (odd $m \ge 3$) are also unknotting and unlinking operations for welded knots and links
   (`Oriented.weldedSHmEquiv_unlink`, `Oriented.weldedHmEquiv_unlink`,
   `Oriented.weldedHmEquiv_two_unknot`).
3. **Theorem 2.2 (`1_main.tex:197`; Fig. 10 `\label{fur}`) — Crossing changes & $F_U$**:
   for every $m \ge 3$ (and odd $m \ge 3$ for $SH(m)$), every crossing change is realized in
   `Oriented.VirtualHmEquiv m` and every under-crossing forbidden move $F_U$ is realized by
   welded Reidemeister moves and $H(m)$-moves (or $SH(m)$-moves for odd $m \ge 3$)
   (`Oriented.IsForbiddenUnderMove.weldedSHmEquiv`,
   `Oriented.IsForbiddenUnderMove.weldedHmEquiv`).
4. **Theorem 2.3 (`1_main.tex:229`; Fig. 12 `\label{cfr}`) — $F_O$, $F_U$, and $CF$-moves**:
   for every $m \ge 3$ (and odd $m \ge 3$ for $SH(m)$), every forbidden move ($F_O$ or $F_U$) and
   every $CF$-move (and `CFEquiv`) is realized by generalized Reidemeister moves and $H(m)$-moves
   (or $SH(m)$-moves for odd $m \ge 3$) (`Oriented.IsForbiddenOverMove.virtualSHmEquiv`,
   `Oriented.IsCFMove.virtualSHmEquiv`, `Oriented.CFEquiv.toVirtualSHmEquiv`,
   `Oriented.CFEquiv.toVirtualHmEquiv`).
   For 1-component virtual knots (`D.componentCount = 1`), all of crossing changes, $F_O$, $F_U$,
   and $CF$-moves are already realized in `Oriented.VirtualHmEquiv 2`.
5. **Non-vacuity witnesses**: explicit evaluations on the canonical right-handed trefoil diagram
   `TauCeti.rightHandedTrefoilPDCode` (`1` component), the virtual Hopf link
   `Oriented.virtualHopfLink` (`2` components, non-trivial under classical Reidemeister
   equivalence), and non-degenerate 2-crossing 1-component virtual diagrams exhibiting
   `IsForbiddenOverMove`, `IsForbiddenUnderMove`, and `IsCFMove` with `D ≠ D'`.

## Main declarations

* `Oriented.virtualSHmEquiv_unlink`, `Oriented.virtualSHmEquiv_unknot`,
  `Oriented.virtualSHmEquiv_iff_componentCount_eq`, `Oriented.virtualHmEquiv_unlink`,
  `Oriented.virtualHmEquiv_iff_componentCount_eq`,
  `Unoriented.virtualHmEquiv_unlink`, `Unoriented.virtualHmEquiv_iff_componentCount_eq`
  (Theorem 2.1, for $m \ge 3$).
* `Oriented.virtualHmEquiv_two_unknot`, `Unoriented.virtualHmEquiv_two_unknot` (Theorem 2.1 /
  Lemma 2.1 for 1-component virtual knots at $m = 2$).
* `Oriented.weldedSHmEquiv_unlink`, `Oriented.weldedHmEquiv_unlink`,
  `Oriented.weldedHmEquiv_two_unknot` (welded unknotting and unlinking).
* `Oriented.IsCrossingChange.virtualSHmEquiv`, `Oriented.IsCrossingChange.virtualHmEquiv`,
  `Oriented.CrossingChangeEquiv.toVirtualSHmEquiv`,
  `Oriented.CrossingChangeEquiv.toVirtualHmEquiv`,
  `Oriented.IsForbiddenUnderMove.weldedSHmEquiv`,
  `Oriented.IsForbiddenUnderMove.weldedHmEquiv` (Theorem 2.2, `1_main.tex:197`; Fig. 10).
* `Oriented.IsForbiddenOverMove.virtualSHmEquiv`, `Oriented.IsForbiddenOverMove.virtualHmEquiv`,
  `Oriented.IsCFMove.virtualSHmEquiv`, `Oriented.IsCFMove.virtualHmEquiv`,
  `Oriented.CFEquiv.toVirtualSHmEquiv`, `Oriented.CFEquiv.toVirtualHmEquiv`
  (Theorem 2.3, `1_main.tex:229`; Fig. 12 `\label{cfr}`).
* `m = 2` 1-component knot corollaries:
  `Oriented.IsCrossingChange.virtualHmEquiv_two_of_componentCount_one`,
  `Oriented.CrossingChangeEquiv.virtualHmEquiv_two_of_componentCount_one`,
  `Oriented.IsForbiddenOverMove.virtualHmEquiv_two_of_componentCount_one`,
  `Oriented.IsForbiddenUnderMove.virtualHmEquiv_two_of_componentCount_one`,
  `Oriented.IsForbiddenUnderMove.weldedHmEquiv_two_of_componentCount_one`,
  `Oriented.IsCFMove.virtualHmEquiv_two_of_componentCount_one`,
  `Oriented.CFEquiv.virtualHmEquiv_two_of_componentCount_one`.
* Non-vacuity witnesses: `Oriented.rightHandedTrefoil_unknotted`,
  `Oriented.virtualHopfLink`, `Oriented.virtualHopfLink_unlinked`,
  `Oriented.exists_isForbiddenOverMove_ne`,
  `Oriented.exists_isForbiddenUnderMove_ne`, `Oriented.exists_isCFMove_ne`.
-/

public section

namespace Papers.arxiv_2211_00459

open TauCeti Equiv Equiv.Perm

/-! ### Theorem 2.1: Virtual knot & link unknotting and unlinking -/

namespace Oriented

open TauCeti.OrientedPDCode Unoriented

/-- Repeatedly virtualizing all `n` crossings of an oriented virtual link diagram reduces it
in `VirtualSHmEquiv m` (`m ≥ 3` odd) to a crossingless diagram with the same component count. -/
theorem virtualSHmEquiv_unlink {m n : ℕ} (hm : 3 ≤ m) (hm_odd : m % 2 = 1)
    (D : OrientedPDCode n) :
    ∃ U : OrientedPDCode 0, U.componentCount = D.componentCount ∧ VirtualSHmEquiv m D U := by
  induction n with
  | zero => exact ⟨D, rfl, VirtualSHmEquiv.refl m D⟩
  | succ n ih =>
    let V : OrientedPDCode n := virtualizeCrossing D 0
    obtain ⟨U, hccU, hVU⟩ := ih V
    refine ⟨U, ?_, (virtualSHmEquiv_virtualizeCrossing hm hm_odd D 0).trans hVU⟩
    rw [hccU]
    exact componentCount_virtualizeCrossing D 0

private theorem unknot_eq_empty_adjoinCircle (o : Bool) :
    OrientedPDCode.unknot o = OrientedPDCode.empty.adjoinCircle o := by
  apply OrientedPDCode.ext
  · refine PDCode.ext ?_ ?_ (by simp) (funext fun i ↦ Fin.elim0 i)
    · ext x; exact Fin.elim0 x
    · apply Subtype.ext; ext x; exact Fin.elim0 x
  · funext x; exact Fin.elim0 x
  · simp

/-- **Theorem 2.1 (`\label{th1}`, oriented virtual knot case, odd $m \ge 3$)**: every 1-component
oriented virtual knot diagram (`D.componentCount = 1`) is $SH(m)$-equivalent to the standard
0-crossing unknot diagram `OrientedPDCode.unknot true` for every odd $m \ge 3$. -/
theorem virtualSHmEquiv_unknot {m n : ℕ} (hm : 3 ≤ m) (hm_odd : m % 2 = 1)
    (D : OrientedPDCode n) (h1 : D.componentCount = 1) :
    VirtualSHmEquiv m D (OrientedPDCode.unknot true) := by
  obtain ⟨U, hccU, hDU⟩ := virtualSHmEquiv_unlink hm hm_odd D
  rw [h1] at hccU
  obtain ⟨o, rfl⟩ := eq_unknot_of_zero_componentCount_one U hccU
  have hvr : VirtualReidemeisterEquiv (OrientedPDCode.unknot o) (OrientedPDCode.unknot true) := by
    rw [unknot_eq_empty_adjoinCircle o, unknot_eq_empty_adjoinCircle true]
    exact virtualReidemeisterEquiv_adjoinCircle_true OrientedPDCode.empty o
  exact hDU.trans (VirtualReidemeisterEquiv.toVirtualSHmEquiv m hvr)

/-- **Theorem 2.1 (`\label{th1}`, complete oriented link classification, odd $m \ge 3$)**: for
every odd $m \ge 3$, two oriented virtual link diagrams are $SH(m)$-equivalent if and only if they
have the same number of link components. -/
theorem virtualSHmEquiv_iff_componentCount_eq {m n n' : ℕ} (hm : 3 ≤ m) (hm_odd : m % 2 = 1)
    (D : OrientedPDCode n) (D' : OrientedPDCode n') :
    VirtualSHmEquiv m D D' ↔ D.componentCount = D'.componentCount := by
  refine ⟨VirtualSHmEquiv.componentCount_eq, fun hcc ↦ ?_⟩
  obtain ⟨U, hccU, hDU⟩ := virtualSHmEquiv_unlink hm hm_odd D
  obtain ⟨U', hccU', hD'U'⟩ := virtualSHmEquiv_unlink hm hm_odd D'
  have hU_pd : U.toPDCode = U'.toPDCode := by
    rw [Unoriented.eq_unlink_of_zero U.toPDCode, Unoriented.eq_unlink_of_zero U'.toPDCode,
      hccU, hccU', hcc]
  have hU_ori : U.orientation = U'.orientation := by
    funext x; exact Fin.elim0 x
  have hvr : VirtualReidemeisterEquiv U U' :=
    virtualReidemeisterEquiv_of_toPDCode_eq_orientation_eq hU_pd hU_ori
  exact hDU.trans ((VirtualReidemeisterEquiv.toVirtualSHmEquiv m hvr).trans hD'U'.symm)

/-- Repeatedly virtualizing all `n` crossings of an oriented virtual link diagram reduces it
in `VirtualHmEquiv m` (`m ≥ 3`) to a crossingless diagram with the same component count. -/
theorem virtualHmEquiv_unlink {m n : ℕ} (hm : 3 ≤ m) (D : OrientedPDCode n) :
    ∃ U : OrientedPDCode 0, U.componentCount = D.componentCount ∧ VirtualHmEquiv m D U := by
  induction n with
  | zero => exact ⟨D, rfl, VirtualHmEquiv.refl m D⟩
  | succ n ih =>
    let V : OrientedPDCode n := virtualizeCrossing D 0
    obtain ⟨U, hccU, hVU⟩ := ih V
    refine ⟨U, ?_, (virtualHmEquiv_virtualizeCrossing hm D 0).trans hVU⟩
    rw [hccU]
    exact componentCount_virtualizeCrossing D 0

/-- **Theorem 2.1 (`\label{th1}`, complete oriented $H(m)$ link classification, $m \ge 3$)**: for
every $m \ge 3$, two oriented virtual link diagrams are $H(m)$-equivalent if and only if they have
the same number of link components. -/
theorem virtualHmEquiv_iff_componentCount_eq {m n n' : ℕ} (hm : 3 ≤ m)
    (D : OrientedPDCode n) (D' : OrientedPDCode n') :
    VirtualHmEquiv m D D' ↔ D.componentCount = D'.componentCount := by
  refine ⟨VirtualHmEquiv.componentCount_eq, fun hcc ↦ ?_⟩
  obtain ⟨U, hccU, hDU⟩ := virtualHmEquiv_unlink hm D
  obtain ⟨U', hccU', hD'U'⟩ := virtualHmEquiv_unlink hm D'
  have hU_pd : U.toPDCode = U'.toPDCode := by
    rw [Unoriented.eq_unlink_of_zero U.toPDCode, Unoriented.eq_unlink_of_zero U'.toPDCode,
      hccU, hccU', hcc]
  have hU_ori : U.orientation = U'.orientation := by
    funext x; exact Fin.elim0 x
  have hvr : VirtualReidemeisterEquiv U U' :=
    virtualReidemeisterEquiv_of_toPDCode_eq_orientation_eq hU_pd hU_ori
  exact hDU.trans (((VirtualReidemeisterEquiv.toVirtualSHmEquiv m hvr).toVirtualHmEquiv).trans
    hD'U'.symm)

/-- **Theorem 2.1 / Lemma 2.1 (oriented virtual knot case, $m = 2$)**: every 1-component
oriented virtual knot diagram (`D.componentCount = 1`) is $H(2)$-equivalent to the standard
0-crossing unknot diagram `OrientedPDCode.unknot true`. -/
theorem virtualHmEquiv_two_unknot {n : ℕ} (D : OrientedPDCode n) (h1 : D.componentCount = 1) :
    VirtualHmEquiv 2 D (OrientedPDCode.unknot true) := by
  induction n with
  | zero =>
    obtain ⟨o, rfl⟩ := eq_unknot_of_zero_componentCount_one D h1
    have hvr : VirtualReidemeisterEquiv (OrientedPDCode.unknot o) (OrientedPDCode.unknot true) := by
      rw [unknot_eq_empty_adjoinCircle o, unknot_eq_empty_adjoinCircle true]
      exact virtualReidemeisterEquiv_adjoinCircle_true OrientedPDCode.empty o
    exact (VirtualReidemeisterEquiv.toVirtualSHmEquiv 2 hvr).toVirtualHmEquiv
  | succ n ih =>
    let V : OrientedPDCode n := virtualizeCrossing D 0
    have hV1 : V.componentCount = 1 := by
      dsimp only [V]
      rw [componentCount_virtualizeCrossing]
      exact h1
    exact (virtualHmEquiv_two_virtualizeCrossing D h1 0).trans (ih V hV1)

end Oriented

namespace Unoriented

open TauCeti.PDCode

/-- **Theorem 2.1 (`\label{th1}`, unoriented virtual link unlinking, $m \ge 3$)**: for every
$m \ge 3$, every unoriented virtual link diagram `D` is $H(m)$-equivalent to the canonical
0-crossing unlink diagram `Unoriented.unlink D.componentCount`. -/
theorem virtualHmEquiv_unlink {m n : ℕ} (hm : 3 ≤ m) (D : PDCode n) :
    VirtualHmEquiv m D (unlink D.componentCount) := by
  obtain ⟨D₀, hD₀⟩ := Unoriented.exists_orientedPDCode D
  subst hD₀
  obtain ⟨U, hccU, hDU⟩ := Oriented.virtualHmEquiv_unlink hm D₀
  have hU : U.toPDCode = unlink D₀.toPDCode.componentCount := by
    rw [eq_unlink_of_zero U.toPDCode, hccU]
  rw [← hU]
  exact hDU.toPDCode

/-- **Theorem 2.1 (`\label{th1}`, complete unoriented link classification, $m \ge 3$)**: for
every $m \ge 3$, two unoriented virtual link diagrams are $H(m)$-equivalent if and only if they
have the same number of link components. -/
theorem virtualHmEquiv_iff_componentCount_eq {m n n' : ℕ} (hm : 3 ≤ m)
    (D : PDCode n) (D' : PDCode n') :
    VirtualHmEquiv m D D' ↔ D.componentCount = D'.componentCount := by
  refine ⟨VirtualHmEquiv.componentCount_eq, fun hcc ↦ ?_⟩
  have h1 := virtualHmEquiv_unlink hm D
  have h2 := virtualHmEquiv_unlink hm D'
  rw [hcc] at h1
  exact h1.trans h2.symm

/-- **Theorem 2.1 / Lemma 2.1 (unoriented virtual knot case, $m = 2$)**: every 1-component
unoriented virtual knot diagram (`D.componentCount = 1`) is $H(2)$-equivalent to the canonical
0-crossing unknot diagram `Unoriented.unlink 1`. -/
theorem virtualHmEquiv_two_unknot {n : ℕ} (D : PDCode n) (h1 : D.componentCount = 1) :
    VirtualHmEquiv 2 D (unlink 1) := by
  obtain ⟨D₀, hD₀⟩ := Unoriented.exists_orientedPDCode D
  subst hD₀
  have h := (Oriented.virtualHmEquiv_two_unknot D₀ h1).toPDCode
  have hcc : (OrientedPDCode.unknot true).toPDCode.componentCount = 1 := by
    rw [PDCode.componentCount_eq, ← (OrientedPDCode.unknot true).card_crossinglessComponents,
      OrientedPDCode.crossinglessComponents_unknot]
    simp
  have hunk : (OrientedPDCode.unknot true).toPDCode = unlink 1 := by
    rw [eq_unlink_of_zero (OrientedPDCode.unknot true).toPDCode, hcc]
  rwa [hunk] at h

end Unoriented

/-! ### Welded knot and link unknotting/unlinking corollaries -/

namespace Oriented

open TauCeti.OrientedPDCode Unoriented

/-- **Welded link unlinking (odd $m \ge 3$)**: every oriented welded link diagram `D` is
$SH(m)$-equivalent to a 0-crossing unlink diagram for every odd $m \ge 3$. -/
theorem weldedSHmEquiv_unlink {m n : ℕ} (hm : 3 ≤ m) (hm_odd : m % 2 = 1)
    (D : OrientedPDCode n) :
    ∃ U : OrientedPDCode 0, U.componentCount = D.componentCount ∧ WeldedSHmEquiv m D U := by
  obtain ⟨U, hccU, hDU⟩ := virtualSHmEquiv_unlink hm hm_odd D
  exact ⟨U, hccU, hDU.toWeldedSHmEquiv⟩

/-- **Welded link unlinking via $H(m)$-moves ($m \ge 3$)**: every oriented welded link diagram `D`
is $H(m)$-equivalent to a 0-crossing unlink diagram for every $m \ge 3$. -/
theorem weldedHmEquiv_unlink {m n : ℕ} (hm : 3 ≤ m) (D : OrientedPDCode n) :
    ∃ U : OrientedPDCode 0, U.componentCount = D.componentCount ∧ WeldedHmEquiv m D U := by
  obtain ⟨U, hccU, hDU⟩ := virtualHmEquiv_unlink hm D
  exact ⟨U, hccU, hDU.toWeldedHmEquiv⟩

/-- **Welded knot unknotting at $m = 2$**: every 1-component oriented welded knot diagram
(`D.componentCount = 1`) is $H(2)$-equivalent to `OrientedPDCode.unknot true`. -/
theorem weldedHmEquiv_two_unknot {n : ℕ} (D : OrientedPDCode n) (h1 : D.componentCount = 1) :
    WeldedHmEquiv 2 D (OrientedPDCode.unknot true) :=
  (virtualHmEquiv_two_unknot D h1).toWeldedHmEquiv

/-! ### Theorem 2.2 (`1_main.tex:197`; Fig. 10 `\label{fur}`): Crossing changes and $F_U$ -/

private theorem virtualizeCrossing_toggleOverPair_self {n : ℕ} (D : OrientedPDCode (n + 1))
    (c : Fin (n + 1)) :
    virtualizeCrossing (toggleOverPair D c) c = virtualizeCrossing D c := by
  have hslot : virtSlotEquiv (toggleOverPair D c).toPDCode c = virtSlotEquiv D.toPDCode c := by
    ext u
    rcases u with y | k
    · obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective y
      rw [virtSlotEquiv_inl, virtSlotEquiv_inl, PDCode.crossing_apply, PDCode.crossing_apply,
        toggleOverPair_halfEdge]
    · rw [virtSlotEquiv_inr, virtSlotEquiv_inr, PDCode.crossing_apply, PDCode.crossing_apply,
        toggleOverPair_halfEdge]
  have hmatch :
      virtSlotMatching (toggleOverPair D c).toPDCode c = virtSlotMatching D.toPDCode c := by
    apply Subtype.ext; ext u
    have hep : (toggleOverPair D c).toPDCode.edgePair = D.toPDCode.edgePair :=
      toggleOverPair_edgePair D c
    rw [virtSlotMatching_val, virtSlotMatching_val, hslot, hep]
  have hp1 : virtPinchedOnce (toggleOverPair D c).toPDCode c = virtPinchedOnce D.toPDCode c := by
    rw [virtPinchedOnce_def, virtPinchedOnce_def, hmatch]
  have hp2 :
      virtPinchedTwice (toggleOverPair D c).toPDCode c = virtPinchedTwice D.toPDCode c := by
    rw [virtPinchedTwice_def, virtPinchedTwice_def, hp1]
  have hdet : detachedVirtualCircleCount (toggleOverPair D c).toPDCode c =
      detachedVirtualCircleCount D.toPDCode c := by
    rw [detachedVirtualCircleCount_def, detachedVirtualCircleCount_def, hmatch, hp1]
  have hcr (k : Fin 4) : (toggleOverPair D c).crossing c k = D.crossing c k := by
    simp [PDCode.crossing_apply]
  apply OrientedPDCode.ext
  · rw [toPDCode_virtualizeCrossing, toPDCode_virtualizeCrossing,
      Unoriented.virtualizeCrossing_def, Unoriented.virtualizeCrossing_def]
    refine PDCode.ext rfl ?_ ?_ (funext fun i ↦ ?_)
    · refine Subtype.ext (Equiv.ext fun x ↦ Sum.inl_injective (β := Fin 4) ?_)
      dsimp only
      rw [PerfectMatching.inl_restrictInl_val, PerfectMatching.inl_restrictInl_val, hp2]
    · rw [hdet]
      exact congrArg (· + _) (toggleOverPair_crossinglessComponentCount D c)
    · dsimp only [Function.comp_apply]
      rw [toggleOverPair_overPair, Function.update_of_ne (c.succAbove_ne i)]
  · funext x
    rw [orientation_virtualizeCrossing, orientation_virtualizeCrossing, hslot,
      toggleOverPair_orientation]
  · rw [crossinglessComponents_virtualizeCrossing, crossinglessComponents_virtualizeCrossing,
      hmatch, hp1, hcr 0, hcr 1, toggleOverPair_orientation, toggleOverPair_crossinglessComponents]

/-- **Crossing change realization (odd $m \ge 3$)**: changing the over/under sign of a classical
crossing is realized by generalized Reidemeister moves and $SH(m)$-moves for every odd $m \ge 3$
(since both sides virtualize at `c` to the exact same virtual diagram). -/
theorem IsCrossingChange.virtualSHmEquiv {m n : ℕ} (hm : 3 ≤ m) (hm_odd : m % 2 = 1)
    {D D' : OrientedPDCode n} (hcc : IsCrossingChange ⟨n, D⟩ ⟨n, D'⟩) :
    VirtualSHmEquiv m D D' := by
  obtain ⟨c, rfl⟩ := isCrossingChange_mk_iff.mp hcc
  cases n with
  | zero => exact Fin.elim0 c
  | succ n =>
    have s1 := virtualSHmEquiv_virtualizeCrossing hm hm_odd D c
    have s2 := virtualSHmEquiv_virtualizeCrossing hm hm_odd (toggleOverPair D c) c
    rw [virtualizeCrossing_toggleOverPair_self D c] at s2
    exact s1.trans s2.symm

/-- **Crossing change realization ($m \ge 3$)**: changing the over/under sign of a classical
crossing is realized by generalized Reidemeister moves and $H(m)$-moves for every $m \ge 3$. -/
theorem IsCrossingChange.virtualHmEquiv {m n : ℕ} (hm : 3 ≤ m)
    {D D' : OrientedPDCode n} (hcc : IsCrossingChange ⟨n, D⟩ ⟨n, D'⟩) :
    VirtualHmEquiv m D D' := by
  obtain ⟨c, rfl⟩ := isCrossingChange_mk_iff.mp hcc
  cases n with
  | zero => exact Fin.elim0 c
  | succ n =>
    have s1 := virtualHmEquiv_virtualizeCrossing hm D c
    have s2 := virtualHmEquiv_virtualizeCrossing hm (toggleOverPair D c) c
    rw [virtualizeCrossing_toggleOverPair_self D c] at s2
    exact s1.trans s2.symm

/-- Every `CrossingChangeEquiv` relation is realized in `VirtualSHmEquiv m` for every odd
$m \ge 3$. -/
theorem CrossingChangeEquiv.toVirtualSHmEquiv {m n n' : ℕ} (hm : 3 ≤ m) (hm_odd : m % 2 = 1)
    {D : OrientedPDCode n} {D' : OrientedPDCode n'} (h : CrossingChangeEquiv D D') :
    VirtualSHmEquiv m D D' := by
  rw [crossingChangeEquiv_def] at h
  suffices ∀ a b : Σ k, OrientedPDCode k,
      Relation.EqvGen (fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsCrossingChange x y) a b →
      VirtualSHmEquiv m a.2 b.2 from this _ _ h
  intro a b hab
  induction hab with
  | rel _ _ hm' =>
    rcases hm' with hvr | hcc
    · exact VirtualReidemeisterEquiv.toVirtualSHmEquiv m
        ((virtualReidemeisterEquiv_def _ _).mpr (Relation.EqvGen.rel _ _ hvr))
    · rw [isCrossingChange_def] at hcc
      rcases hcc with ⟨k, A, i, rfl, rfl⟩
      exact IsCrossingChange.virtualSHmEquiv hm hm_odd (isCrossingChange_mk_iff.mpr ⟨i, rfl⟩)
  | refl _ => exact VirtualSHmEquiv.refl m _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every `CrossingChangeEquiv` relation is realized in `VirtualHmEquiv m` for every $m \ge 3$. -/
theorem CrossingChangeEquiv.toVirtualHmEquiv {m n n' : ℕ} (hm : 3 ≤ m)
    {D : OrientedPDCode n} {D' : OrientedPDCode n'} (h : CrossingChangeEquiv D D') :
    VirtualHmEquiv m D D' := by
  rw [crossingChangeEquiv_def] at h
  suffices ∀ a b : Σ k, OrientedPDCode k,
      Relation.EqvGen (fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsCrossingChange x y) a b →
      VirtualHmEquiv m a.2 b.2 from this _ _ h
  intro a b hab
  induction hab with
  | rel _ _ hm' =>
    rcases hm' with hvr | hcc
    · exact (VirtualReidemeisterEquiv.toVirtualSHmEquiv m
        ((virtualReidemeisterEquiv_def _ _).mpr (Relation.EqvGen.rel _ _ hvr))).toVirtualHmEquiv
    · rw [isCrossingChange_def] at hcc
      rcases hcc with ⟨k, A, i, rfl, rfl⟩
      exact IsCrossingChange.virtualHmEquiv hm (isCrossingChange_mk_iff.mpr ⟨i, rfl⟩)
  | refl _ => exact VirtualHmEquiv.refl m _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Theorem 2.2 (`1_main.tex:197`; Fig. 10 `\label{fur}`, $SH(m)$, odd $m \ge 3$)**: the
under-crossing forbidden move $F_U$ is realized by welded Reidemeister moves and $SH(m)$-moves
for every odd $m \ge 3$. -/
theorem IsForbiddenUnderMove.weldedSHmEquiv {m n : ℕ} (hm : 3 ≤ m) (hm_odd : m % 2 = 1)
    {D D' : OrientedPDCode n} (hfu : IsForbiddenUnderMove D D') :
    WeldedSHmEquiv m D D' := by
  obtain ⟨D₁, D₂, hcc1, hfo, hcc2⟩ := hfu.exists_crossingChange_forbiddenOverMove
  have s1 : WeldedSHmEquiv m D D₁ := (hcc1.toVirtualSHmEquiv hm hm_odd).toWeldedSHmEquiv
  have s2 : WeldedSHmEquiv m D₁ D₂ :=
    (WeldedReidemeisterEquiv.of_isForbiddenOverMove hfo).toWeldedSHmEquiv m
  have s3 : WeldedSHmEquiv m D₂ D' := (hcc2.toVirtualSHmEquiv hm hm_odd).toWeldedSHmEquiv
  exact s1.trans (s2.trans s3)

/-- **Theorem 2.2 (`1_main.tex:197`; Fig. 10 `\label{fur}`, $H(m)$, $m \ge 3$)**: the
under-crossing forbidden move $F_U$ is realized by welded Reidemeister moves and $H(m)$-moves
for every $m \ge 3$. -/
theorem IsForbiddenUnderMove.weldedHmEquiv {m n : ℕ} (hm : 3 ≤ m)
    {D D' : OrientedPDCode n} (hfu : IsForbiddenUnderMove D D') :
    WeldedHmEquiv m D D' := by
  obtain ⟨D₁, D₂, hcc1, hfo, hcc2⟩ := hfu.exists_crossingChange_forbiddenOverMove
  have s1 : WeldedHmEquiv m D D₁ := (hcc1.toVirtualHmEquiv hm).toWeldedHmEquiv
  have s2 : WeldedHmEquiv m D₁ D₂ :=
    ((WeldedReidemeisterEquiv.of_isForbiddenOverMove hfo).toWeldedSHmEquiv m).toWeldedHmEquiv
  have s3 : WeldedHmEquiv m D₂ D' := (hcc2.toVirtualHmEquiv hm).toWeldedHmEquiv
  exact s1.trans (s2.trans s3)

/-! ### Theorem 2.3 (`1_main.tex:229`; Fig. 12 `\label{cfr}`): $F_O$, $F_U$, and $CF$-moves -/

/-- For every odd $m \ge 3$, an over-crossing forbidden move $F_O$ is realized by generalized
Reidemeister moves and $SH(m)$-moves. -/
theorem IsForbiddenOverMove.virtualSHmEquiv {m n : ℕ} (hm : 3 ≤ m) (hm_odd : m % 2 = 1)
    {D D' : OrientedPDCode n} (hfo : IsForbiddenOverMove D D') :
    VirtualSHmEquiv m D D' :=
  (virtualSHmEquiv_iff_componentCount_eq hm hm_odd D D').mpr hfo.componentCount_eq

/-- For every $m \ge 3$, an over-crossing forbidden move $F_O$ is realized by generalized
Reidemeister moves and $H(m)$-moves. -/
theorem IsForbiddenOverMove.virtualHmEquiv {m n : ℕ} (hm : 3 ≤ m)
    {D D' : OrientedPDCode n} (hfo : IsForbiddenOverMove D D') :
    VirtualHmEquiv m D D' :=
  (virtualHmEquiv_iff_componentCount_eq hm D D').mpr hfo.componentCount_eq

/-- For every odd $m \ge 3$, an under-crossing forbidden move $F_U$ is realized by generalized
Reidemeister moves and $SH(m)$-moves. -/
theorem IsForbiddenUnderMove.virtualSHmEquiv {m n : ℕ} (hm : 3 ≤ m) (hm_odd : m % 2 = 1)
    {D D' : OrientedPDCode n} (hfu : IsForbiddenUnderMove D D') :
    VirtualSHmEquiv m D D' := by
  obtain ⟨D₁, D₂, hcc1, hfo, hcc2⟩ := hfu.exists_crossingChange_forbiddenOverMove
  exact (hcc1.toVirtualSHmEquiv hm hm_odd).trans
    ((hfo.virtualSHmEquiv hm hm_odd).trans (hcc2.toVirtualSHmEquiv hm hm_odd))

/-- For every $m \ge 3$, an under-crossing forbidden move $F_U$ is realized by generalized
Reidemeister moves and $H(m)$-moves. -/
theorem IsForbiddenUnderMove.virtualHmEquiv {m n : ℕ} (hm : 3 ≤ m)
    {D D' : OrientedPDCode n} (hfu : IsForbiddenUnderMove D D') :
    VirtualHmEquiv m D D' := by
  obtain ⟨D₁, D₂, hcc1, hfo, hcc2⟩ := hfu.exists_crossingChange_forbiddenOverMove
  exact (hcc1.toVirtualHmEquiv hm).trans
    ((hfo.virtualHmEquiv hm).trans (hcc2.toVirtualHmEquiv hm))

/-- **Theorem 2.3 (`1_main.tex:229`; Fig. 12 `\label{cfr}`, $SH(m)$, odd $m \ge 3$)**: a
$CF$-move is realized by generalized Reidemeister moves and $SH(m)$-moves for odd $m \ge 3$. -/
theorem IsCFMove.virtualSHmEquiv {m n : ℕ} (hm : 3 ≤ m) (hm_odd : m % 2 = 1)
    {D D' : OrientedPDCode n} (hcf : IsCFMove D D') :
    VirtualSHmEquiv m D D' := by
  obtain ⟨D₁, D₂, hcc1, hfo, hcc2⟩ := hcf.exists_crossingChange_forbiddenOverMove
  exact (hcc1.toVirtualSHmEquiv hm hm_odd).trans
    ((hfo.virtualSHmEquiv hm hm_odd).trans (hcc2.toVirtualSHmEquiv hm hm_odd))

/-- **Theorem 2.3 (`1_main.tex:229`; Fig. 12 `\label{cfr}`, $H(m)$, $m \ge 3$)**: a $CF$-move
is realized by generalized Reidemeister moves and $H(m)$-moves for every $m \ge 3$. -/
theorem IsCFMove.virtualHmEquiv {m n : ℕ} (hm : 3 ≤ m)
    {D D' : OrientedPDCode n} (hcf : IsCFMove D D') :
    VirtualHmEquiv m D D' := by
  obtain ⟨D₁, D₂, hcc1, hfo, hcc2⟩ := hcf.exists_crossingChange_forbiddenOverMove
  exact (hcc1.toVirtualHmEquiv hm).trans
    ((hfo.virtualHmEquiv hm).trans (hcc2.toVirtualHmEquiv hm))

/-- Every `CFEquiv` relation is realized in `VirtualSHmEquiv m` for every odd $m \ge 3$. -/
theorem CFEquiv.toVirtualSHmEquiv {m n n' : ℕ} (hm : 3 ≤ m) (hm_odd : m % 2 = 1)
    {D : OrientedPDCode n} {D' : OrientedPDCode n'} (h : CFEquiv D D') :
    VirtualSHmEquiv m D D' := by
  rw [cfEquiv_def] at h
  suffices ∀ a b : Σ k, OrientedPDCode k,
      Relation.EqvGen
        (fun x y ↦ IsVirtualReidemeisterMove x y ∨
          ∃ (k : ℕ) (A B : OrientedPDCode k), x = ⟨k, A⟩ ∧ y = ⟨k, B⟩ ∧ IsCFMove A B) a b →
      VirtualSHmEquiv m a.2 b.2 from this _ _ h
  intro a b hab
  induction hab with
  | rel _ _ hm' =>
    rcases hm' with hvr | ⟨k, A, B, rfl, rfl, hcf⟩
    · exact VirtualReidemeisterEquiv.toVirtualSHmEquiv m
        ((virtualReidemeisterEquiv_def _ _).mpr (Relation.EqvGen.rel _ _ hvr))
    · exact hcf.virtualSHmEquiv hm hm_odd
  | refl _ => exact VirtualSHmEquiv.refl m _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every `CFEquiv` relation is realized in `VirtualHmEquiv m` for every $m \ge 3$. -/
theorem CFEquiv.toVirtualHmEquiv {m n n' : ℕ} (hm : 3 ≤ m)
    {D : OrientedPDCode n} {D' : OrientedPDCode n'} (h : CFEquiv D D') :
    VirtualHmEquiv m D D' := by
  rw [cfEquiv_def] at h
  suffices ∀ a b : Σ k, OrientedPDCode k,
      Relation.EqvGen
        (fun x y ↦ IsVirtualReidemeisterMove x y ∨
          ∃ (k : ℕ) (A B : OrientedPDCode k), x = ⟨k, A⟩ ∧ y = ⟨k, B⟩ ∧ IsCFMove A B) a b →
      VirtualHmEquiv m a.2 b.2 from this _ _ h
  intro a b hab
  induction hab with
  | rel _ _ hm' =>
    rcases hm' with hvr | ⟨k, A, B, rfl, rfl, hcf⟩
    · exact (VirtualReidemeisterEquiv.toVirtualSHmEquiv m
        ((virtualReidemeisterEquiv_def _ _).mpr (Relation.EqvGen.rel _ _ hvr))).toVirtualHmEquiv
    · exact hcf.virtualHmEquiv hm
  | refl _ => exact VirtualHmEquiv.refl m _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### Knot case ($m = 2$, 1-component virtual/welded knots) for Theorems 2.2 and 2.3 -/

private theorem virtualHmEquiv_two_of_componentCount_eq_one {n n' : ℕ}
    {D : OrientedPDCode n} {D' : OrientedPDCode n'}
    (h1 : D.componentCount = 1) (hcc : D.toPDCode.componentCount = D'.toPDCode.componentCount) :
    VirtualHmEquiv 2 D D' :=
  (virtualHmEquiv_two_unknot D h1).trans (virtualHmEquiv_two_unknot D' (hcc.symm.trans h1)).symm

/-- On 1-component virtual knots (`D.componentCount = 1`), any crossing change is realized in
`VirtualHmEquiv 2`. -/
theorem IsCrossingChange.virtualHmEquiv_two_of_componentCount_one {n : ℕ}
    {D D' : OrientedPDCode n} (h1 : D.componentCount = 1)
    (hcc : IsCrossingChange ⟨n, D⟩ ⟨n, D'⟩) : VirtualHmEquiv 2 D D' :=
  virtualHmEquiv_two_of_componentCount_eq_one h1 hcc.componentCount_eq

/-- On 1-component virtual knots (`D.componentCount = 1`), `CrossingChangeEquiv` implies
`VirtualHmEquiv 2`. -/
theorem CrossingChangeEquiv.virtualHmEquiv_two_of_componentCount_one {n n' : ℕ}
    {D : OrientedPDCode n} {D' : OrientedPDCode n'} (h1 : D.componentCount = 1)
    (h : CrossingChangeEquiv D D') : VirtualHmEquiv 2 D D' :=
  virtualHmEquiv_two_of_componentCount_eq_one h1 h.componentCount_eq

/-- On 1-component virtual knots (`D.componentCount = 1`), an $F_O$-move is realized in
`VirtualHmEquiv 2`. -/
theorem IsForbiddenOverMove.virtualHmEquiv_two_of_componentCount_one {n : ℕ}
    {D D' : OrientedPDCode n} (h1 : D.componentCount = 1) (hfo : IsForbiddenOverMove D D') :
    VirtualHmEquiv 2 D D' :=
  virtualHmEquiv_two_of_componentCount_eq_one h1 hfo.componentCount_eq

/-- On 1-component virtual knots (`D.componentCount = 1`), an $F_U$-move is realized in
`VirtualHmEquiv 2`. -/
theorem IsForbiddenUnderMove.virtualHmEquiv_two_of_componentCount_one {n : ℕ}
    {D D' : OrientedPDCode n} (h1 : D.componentCount = 1) (hfu : IsForbiddenUnderMove D D') :
    VirtualHmEquiv 2 D D' :=
  virtualHmEquiv_two_of_componentCount_eq_one h1 hfu.componentCount_eq

/-- On 1-component welded knots (`D.componentCount = 1`), an $F_U$-move is realized in
`WeldedHmEquiv 2`. -/
theorem IsForbiddenUnderMove.weldedHmEquiv_two_of_componentCount_one {n : ℕ}
    {D D' : OrientedPDCode n} (h1 : D.componentCount = 1) (hfu : IsForbiddenUnderMove D D') :
    WeldedHmEquiv 2 D D' :=
  (hfu.virtualHmEquiv_two_of_componentCount_one h1).toWeldedHmEquiv

/-- On 1-component virtual knots (`D.componentCount = 1`), a $CF$-move is realized in
`VirtualHmEquiv 2`. -/
theorem IsCFMove.virtualHmEquiv_two_of_componentCount_one {n : ℕ}
    {D D' : OrientedPDCode n} (h1 : D.componentCount = 1) (hcf : IsCFMove D D') :
    VirtualHmEquiv 2 D D' :=
  virtualHmEquiv_two_of_componentCount_eq_one h1 hcf.componentCount_eq

/-- On 1-component virtual knots (`D.componentCount = 1`), `CFEquiv` implies `VirtualHmEquiv 2`. -/
theorem CFEquiv.virtualHmEquiv_two_of_componentCount_one {n n' : ℕ}
    {D : OrientedPDCode n} {D' : OrientedPDCode n'} (h1 : D.componentCount = 1)
    (h : CFEquiv D D') : VirtualHmEquiv 2 D D' :=
  virtualHmEquiv_two_of_componentCount_eq_one h1 h.componentCount_eq

/-! ### Non-vacuity witnesses on canonical knot and virtual link diagrams -/

/-- Non-vacuity witness (classical knot): the right-handed trefoil diagram (`3` crossings,
`1` component) is unknotted in `VirtualSHmEquiv 3` and `VirtualHmEquiv 2`. -/
theorem rightHandedTrefoil_unknotted :
    rightHandedTrefoilPDCode.componentCount = 1 ∧
      VirtualSHmEquiv 3 rightHandedTrefoilPDCode (OrientedPDCode.unknot true) ∧
      VirtualHmEquiv 2 rightHandedTrefoilPDCode (OrientedPDCode.unknot true) :=
  ⟨rightHandedTrefoilPDCode_componentCount,
    virtualSHmEquiv_unknot (le_refl 3) (by decide) rightHandedTrefoilPDCode
      rightHandedTrefoilPDCode_componentCount,
    virtualHmEquiv_two_unknot rightHandedTrefoilPDCode rightHandedTrefoilPDCode_componentCount⟩

/-- The canonical 1-crossing 2-component virtual Hopf link diagram (`halfEdge = 1`, opposite
crossing slots paired by `swap 0 2 * swap 1 3`, outgoing half-edges at slots `1` and `2`, and
`overPair` constantly `true`). -/
def virtualHopfLink : OrientedPDCode 1 where
  toPDCode :=
    { halfEdge := 1
      edgePair :=
        PerfectMatching.congr (PDCode.crossingSlotEquiv 1)
          (PerfectMatching.mk (prodCongrRight fun _ ↦ swap 0 2 * swap 1 3)
            (by decide) (by decide))
      crossinglessComponentCount := 0
      overPair := fun _ ↦ true }
  orientation h :=
    decide (((PDCode.crossingSlotEquiv 1).symm h).2 = 1 ∨
      ((PDCode.crossingSlotEquiv 1).symm h).2 = 2)
  orientation_edgePair h := by
    obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 1).surjective h
    cases Subsingleton.elim i 0
    simp only [PerfectMatching.congr_val, PerfectMatching.val_mk, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, prodCongrRight_apply]
    fin_cases s <;> decide
  orientation_oppositeCrossingSlot i s := by
    cases Subsingleton.elim i 0
    simp only [Perm.one_apply, Equiv.symm_apply_apply, PDCode.oppositeCrossingSlot_apply]
    fin_cases s <;> decide
  crossinglessComponents := 0
  card_crossinglessComponents := rfl

/-- `virtualHopfLink` has identity half-edge relabeling. -/
@[simp] theorem halfEdge_virtualHopfLink : virtualHopfLink.halfEdge = 1 := by rfl

/-- `virtualHopfLink` has no crossingless components. -/
@[simp] theorem crossinglessComponentCount_virtualHopfLink :
    virtualHopfLink.crossinglessComponentCount = 0 := by rfl

/-- The unique crossing of `virtualHopfLink` has `overPair = true`. -/
@[simp] theorem overPair_virtualHopfLink (i : Fin 1) : virtualHopfLink.overPair i = true := by rfl

/-- `virtualHopfLink` has no crossingless oriented components. -/
@[simp] theorem crossinglessComponents_virtualHopfLink :
    virtualHopfLink.crossinglessComponents = 0 := by rfl

/-- Orientation of `virtualHopfLink` on crossing slots: outgoing at slots `1` and `2`. -/
@[simp] theorem orientation_virtualHopfLink (s : Fin 4) :
    virtualHopfLink.orientation (PDCode.crossingSlotEquiv 1 (0, s)) =
      decide (s = 1 ∨ s = 2) := by
  change decide (((PDCode.crossingSlotEquiv 1).symm (PDCode.crossingSlotEquiv 1 (0, s))).2 = 1 ∨
    ((PDCode.crossingSlotEquiv 1).symm (PDCode.crossingSlotEquiv 1 (0, s))).2 = 2) = _
  rw [Equiv.symm_apply_apply]

/-- Edge pairing of `virtualHopfLink` pairs opposite crossing slots (`0 ↔ 2`, `1 ↔ 3`). -/
@[simp] theorem edgePair_virtualHopfLink (s : Fin 4) :
    virtualHopfLink.edgePair.val (PDCode.crossingSlotEquiv 1 (0, s)) =
      PDCode.crossingSlotEquiv 1 (0, (swap 0 2 * swap 1 3 : Perm (Fin 4)) s) := by
  change (PerfectMatching.congr (PDCode.crossingSlotEquiv 1)
    (PerfectMatching.mk (prodCongrRight fun _ ↦ swap 0 2 * swap 1 3)
      (by decide) (by decide))).val (PDCode.crossingSlotEquiv 1 (0, s)) = _
  simp only [PerfectMatching.congr_val, PerfectMatching.val_mk, Equiv.permCongr_apply,
    Equiv.symm_apply_apply, prodCongrRight_apply]

private theorem componentPermOutgoing_virtualHopfLink :
    virtualHopfLink.componentPermOutgoing = 1 := by
  apply Equiv.ext; intro x; apply Subtype.ext
  obtain ⟨⟨i, s⟩, hs⟩ := (PDCode.crossingSlotEquiv 1).surjective x.val
  cases Subsingleton.elim i 0
  have hx := x.property
  rw [← hs, orientation_virtualHopfLink] at hx
  have hval : (virtualHopfLink.componentPermOutgoing x).val =
      virtualHopfLink.toPDCode.componentPerm x.val :=
    congrArg Subtype.val (virtualHopfLink.componentPermOutgoing_apply x)
  rw [hval, PDCode.componentPerm_apply, ← hs, edgePair_virtualHopfLink]
  have hturn := virtualHopfLink.toPDCode.crossingTurn_crossing 0
    ((swap 0 2 * swap 1 3 : Perm (Fin 4)) s)
  rw [halfEdge_virtualHopfLink, Perm.one_apply, PDCode.crossing_apply,
    halfEdge_virtualHopfLink, Perm.one_apply] at hturn
  rw [hturn, Perm.one_apply, ← hs]; congr 2
  rcases of_decide_eq_true hx with rfl | rfl <;>
    rw [PDCode.oppositeCrossingSlot_apply, Perm.mul_apply] <;> decide

/-- `virtualHopfLink` has `2` link components. -/
theorem virtualHopfLink_componentCount : virtualHopfLink.componentCount = 2 := by
  let e : Bool ≃ {x : Fin 4 // virtualHopfLink.orientation x = true} :=
    { toFun := fun b ↦ ⟨PDCode.crossingSlotEquiv 1 (0, if b then 1 else 2), by
        cases b <;> rw [orientation_virtualHopfLink] <;> decide⟩
      invFun := fun x ↦ decide (x.val = PDCode.crossingSlotEquiv 1 (0, 1))
      left_inv := fun b ↦ by cases b <;> simp [(PDCode.crossingSlotEquiv 1).apply_eq_iff_eq]
      right_inv := fun ⟨x, hx⟩ ↦ by
        obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 1).surjective x
        cases Subsingleton.elim i 0
        rw [orientation_virtualHopfLink] at hx
        rcases of_decide_eq_true hx with rfl | rfl <;> apply Subtype.ext <;>
          simp [(PDCode.crossingSlotEquiv 1).apply_eq_iff_eq] }
  rw [PDCode.componentCount_eq, ← virtualHopfLink.orbitCount_componentPermOutgoing,
    componentPermOutgoing_virtualHopfLink, orbitCount_one, ← Nat.card_congr e,
    Nat.card_eq_fintype_card, Fintype.card_bool,
    crossinglessComponentCount_virtualHopfLink, add_zero]

/-- At the unique crossing of `virtualHopfLink`, the over-strand and under-strand belong to
distinct link components. -/
theorem virtualHopfLink_overComponent_ne_underComponent :
    virtualHopfLink.overComponent 0 ≠ virtualHopfLink.underComponent 0 := by
  have hc1 : virtualHopfLink.crossing 0 1 = PDCode.crossingSlotEquiv 1 (0, 1) := by
    rw [PDCode.crossing_apply, halfEdge_virtualHopfLink, Perm.one_apply]
  have hc0 : virtualHopfLink.crossing 0 0 = PDCode.crossingSlotEquiv 1 (0, 0) := by
    rw [PDCode.crossing_apply, halfEdge_virtualHopfLink, Perm.one_apply]
  have ho1 : virtualHopfLink.orientation (PDCode.crossingSlotEquiv 1 (0, 1)) = true := by
    rw [orientation_virtualHopfLink]; decide
  have ho0 : virtualHopfLink.orientation (PDCode.crossingSlotEquiv 1 (0, 0)) = false := by
    rw [orientation_virtualHopfLink]; decide
  have ho2 : virtualHopfLink.orientation (PDCode.crossingSlotEquiv 1 (0, 2)) = true := by
    rw [orientation_virtualHopfLink]; decide
  have hedge0 : virtualHopfLink.edgePair.val (PDCode.crossingSlotEquiv 1 (0, 0)) =
      PDCode.crossingSlotEquiv 1 (0, 2) := by
    rw [edgePair_virtualHopfLink]
    congr 2
  have hover : virtualHopfLink.overComponent 0 =
      virtualHopfLink.componentOfOutgoing ⟨PDCode.crossingSlotEquiv 1 (0, 1), ho1⟩ := by
    rw [overComponent_eq_crossing, overPair_virtualHopfLink]
    simp only [ite_true]
    rw [hc1, virtualHopfLink.componentOfHalfEdge_of_orientation_true ho1]
  have hunder : virtualHopfLink.underComponent 0 =
      virtualHopfLink.componentOfOutgoing ⟨PDCode.crossingSlotEquiv 1 (0, 2), ho2⟩ := by
    rw [underComponent_eq_crossing, overPair_virtualHopfLink]
    simp only [ite_true]
    rw [hc0, virtualHopfLink.componentOfHalfEdge_of_orientation_false ho0]
    congr 1
    exact Subtype.ext hedge0
  rw [hover, hunder]
  intro h
  rw [componentOfOutgoing_eq_iff, componentPermOutgoing_virtualHopfLink] at h
  obtain ⟨k, hk⟩ := h
  rw [one_zpow, Perm.one_apply] at hk
  have hval := congrArg Subtype.val hk
  have hpair := (PDCode.crossingSlotEquiv 1).injective hval
  exact absurd (congrArg Prod.snd hpair) (by decide)

/-- The underlying diagram of `virtualHopfLink` is non-planar (`faceCount = 1 ≠ 1 + 2`). -/
theorem not_isPlanar_virtualHopfLink : ¬ virtualHopfLink.toPDCode.IsPlanar := by
  let e : Fin 4 ≃ Fin (4 * 1) :=
    (Equiv.neg (Fin 4)).trans
      ((Equiv.uniqueProd (Fin 4) (Fin 1)).symm.trans (PDCode.crossingSlotEquiv 1))
  have he (s : Fin 4) : e s = PDCode.crossingSlotEquiv 1 (0, -s) := rfl
  have hfacePerm : virtualHopfLink.toPDCode.facePerm = e.permCongr (finRotate 4) := by
    apply Equiv.ext
    intro h
    obtain ⟨s, rfl⟩ := e.surjective h
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, he, he, PDCode.facePerm_apply]
    have hrot := virtualHopfLink.toPDCode.crossingRotation_crossing 0 (-s)
    rw [halfEdge_virtualHopfLink, Perm.one_apply, PDCode.crossing_apply,
      halfEdge_virtualHopfLink, Perm.one_apply] at hrot
    rw [hrot, edgePair_virtualHopfLink]
    congr 2
    fin_cases s <;> decide
  have hfc : virtualHopfLink.toPDCode.faceCount = 1 := by
    rw [PDCode.faceCount_def, hfacePerm, orbitCount_permCongr, orbitCount_finRotate]
    decide
  rw [PDCode.isPlanar_iff_faceCount_eq_of_isConnected
    (PDCode.isConnected_toPermutationTriple_of_one_crossing virtualHopfLink.toPDCode), hfc]
  decide

/-- `virtualHopfLink` is not classically Reidemeister equivalent to any 0-crossing unlink. -/
theorem not_reidemeisterEquiv_virtualHopfLink_unlink (U : OrientedPDCode 0) :
    ¬ ReidemeisterEquiv virtualHopfLink U := fun h ↦
  not_isPlanar_virtualHopfLink
    (h.toPDCode.isPlanar_iff.mpr (PDCode.isPlanar_of_zero U.toPDCode))

/-- Non-vacuity witness (non-classical virtual link): `virtualHopfLink` (`1` crossing,
`2` components, non-equivalent to any 0-crossing unlink under classical Reidemeister moves) is
unlinked in `VirtualSHmEquiv 3`. -/
theorem virtualHopfLink_unlinked :
    virtualHopfLink.componentCount = 2 ∧
      (∀ U : OrientedPDCode 0, ¬ ReidemeisterEquiv virtualHopfLink U) ∧
      ∃ U : OrientedPDCode 0, U.componentCount = 2 ∧
        VirtualSHmEquiv 3 virtualHopfLink U := by
  refine ⟨virtualHopfLink_componentCount, not_reidemeisterEquiv_virtualHopfLink_unlink, ?_⟩
  obtain ⟨U, hcc, hrel⟩ := virtualSHmEquiv_unlink (le_refl 3) (by decide) virtualHopfLink
  rw [virtualHopfLink_componentCount] at hcc
  exact ⟨U, hcc, hrel⟩

private def witnessEdgeFun : Fin 8 → Fin 8
  | 0 => 7
  | 1 => 6
  | 2 => 4
  | 3 => 5
  | 4 => 2
  | 5 => 3
  | 6 => 1
  | 7 => 0

private def witnessOriFun : Fin 8 → Bool
  | 0 | 1 | 4 | 5 => false
  | 2 | 3 | 6 | 7 => true

private theorem witnessDiagram_oppositeOri (i : Fin 2) (s : Fin 4) :
    witnessOriFun ((PDCode.crossingSlotEquiv 2) (i, PDCode.oppositeCrossingSlot s)) =
      !witnessOriFun ((PDCode.crossingSlotEquiv 2) (i, s)) := by
  have hval (j : Fin 2) (t : Fin 4) :
      PDCode.crossingSlotEquiv 2 (j, t) = ⟨t.val + 4 * j.val, by omega⟩ :=
    Fin.ext (PDCode.crossingSlotEquiv_apply_val j t)
  rw [hval i (PDCode.oppositeCrossingSlot s), hval i s, PDCode.oppositeCrossingSlot_apply]
  fin_cases i <;> fin_cases s <;> decide

private def witnessEdgeMatching : PerfectMatching (Fin (4 * 2)) :=
  PerfectMatching.ofInvolutive (f := witnessEdgeFun)
    (fun x ↦ by fin_cases x <;> decide) (fun x ↦ by fin_cases x <;> decide)

private theorem witnessEdgeMatching_val (x : Fin (4 * 2)) :
    witnessEdgeMatching.val x = witnessEdgeFun x :=
  PerfectMatching.ofInvolutive_apply _ _ x

private def witnessDiagram (b : Bool) : OrientedPDCode 2 where
  toPDCode :=
    { halfEdge := 1
      edgePair := witnessEdgeMatching
      crossinglessComponentCount := 0
      overPair := fun _ ↦ b }
  orientation := witnessOriFun
  orientation_edgePair x := by
    rw [witnessEdgeMatching_val]
    fin_cases x <;> decide
  orientation_oppositeCrossingSlot i s := by
    simp only [Perm.one_apply]
    exact witnessDiagram_oppositeOri i s
  crossinglessComponents := 0
  card_crossinglessComponents := rfl

private theorem witnessDiagram_halfEdge (b : Bool) : (witnessDiagram b).halfEdge = 1 := rfl

private theorem witnessDiagram_orientation (b : Bool) :
    (witnessDiagram b).orientation = witnessOriFun := rfl

private theorem witnessDiagram_edgePair (b : Bool) :
    (witnessDiagram b).edgePair.val = witnessEdgeFun := by
  funext x
  exact witnessEdgeMatching_val x

private theorem witnessDiagram_crossing (b : Bool) (i : Fin 2) (s : Fin 4) :
    (witnessDiagram b).crossing i s = ⟨s.val + 4 * i.val, by omega⟩ :=
  Fin.ext (by
    rw [PDCode.crossing_apply, witnessDiagram_halfEdge, Perm.one_apply,
      PDCode.crossingSlotEquiv_apply_val])

private theorem witnessDiagram_componentCount (b : Bool) :
    (witnessDiagram b).componentCount = 1 := by
  let D := witnessDiagram b
  rw [PDCode.componentCount_eq, ← D.orbitCount_componentPermOutgoing, orbitCount_def]
  have hcl : D.toPDCode.crossinglessComponentCount = 0 := rfl
  rw [hcl, add_zero]
  have hori_val (x : Fin 8) : D.orientation x = witnessOriFun x := rfl
  have hori2 : D.orientation 2 = true := by rw [hori_val]; decide
  have hori6 : D.orientation 6 = true := by rw [hori_val]; decide
  have hori3 : D.orientation 3 = true := by rw [hori_val]; decide
  have hori7 : D.orientation 7 = true := by rw [hori_val]; decide
  let x₂ : {x : Fin 8 // D.orientation x = true} := ⟨2, hori2⟩
  have hstep (u : {x : Fin 8 // D.orientation x = true}) :
      (D.componentPermOutgoing u).val =
        D.toPDCode.crossingTurn (D.edgePair.val u.val) :=
    (congrArg Subtype.val (D.componentPermOutgoing_apply u)).trans
      (PDCode.componentPerm_apply D.toPDCode u.val)
  have hturn (i : Fin 2) (s : Fin 4) :
      D.toPDCode.crossingTurn (D.crossing i s) = D.crossing i (s + 2) := by
    rw [PDCode.crossing_apply, D.toPDCode.crossingTurn_crossing,
      PDCode.oppositeCrossingSlot_apply]
  have h4_val : (4 : Fin 8) = D.crossing 1 0 :=
    Fin.ext (by rw [witnessDiagram_crossing]; decide)
  have h1_val : (1 : Fin 8) = D.crossing 0 1 :=
    Fin.ext (by rw [witnessDiagram_crossing]; decide)
  have h5_val : (5 : Fin 8) = D.crossing 1 1 :=
    Fin.ext (by rw [witnessDiagram_crossing]; decide)
  have h2_6 : D.componentPermOutgoing x₂ = ⟨6, hori6⟩ := by
    apply Subtype.ext
    change (D.componentPermOutgoing x₂).val = 6
    rw [hstep, show x₂.val = 2 from rfl, witnessDiagram_edgePair,
      show witnessEdgeFun 2 = 4 from rfl, h4_val, hturn,
      show (0 + 2 : Fin 4) = 2 by decide, witnessDiagram_crossing]
    decide
  have h6_3 : D.componentPermOutgoing ⟨6, hori6⟩ = ⟨3, hori3⟩ := by
    apply Subtype.ext
    change (D.componentPermOutgoing ⟨6, hori6⟩).val = 3
    rw [hstep, show (⟨6, hori6⟩ : {x : Fin 8 // D.orientation x = true}).val = 6 from rfl,
      witnessDiagram_edgePair, show witnessEdgeFun 6 = 1 from rfl, h1_val, hturn,
      show (1 + 2 : Fin 4) = 3 by decide, witnessDiagram_crossing]
    decide
  have h3_7 : D.componentPermOutgoing ⟨3, hori3⟩ = ⟨7, hori7⟩ := by
    apply Subtype.ext
    change (D.componentPermOutgoing ⟨3, hori3⟩).val = 7
    rw [hstep, show (⟨3, hori3⟩ : {x : Fin 8 // D.orientation x = true}).val = 3 from rfl,
      witnessDiagram_edgePair, show witnessEdgeFun 3 = 5 from rfl, h5_val, hturn,
      show (1 + 2 : Fin 4) = 3 by decide, witnessDiagram_crossing]
    decide
  have h_all : ∀ y : {x : Fin 8 // D.orientation x = true},
      D.componentPermOutgoing.SameCycle x₂ y := by
    rintro ⟨y, hy⟩
    rw [hori_val] at hy
    fin_cases y
    · exact absurd hy (by decide)
    · exact absurd hy (by decide)
    · exact ⟨0, rfl⟩
    · exact ⟨2, Subtype.ext <| by
        rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, pow_two, Perm.mul_apply, h2_6, h6_3]
        rfl⟩
    · exact absurd hy (by decide)
    · exact absurd hy (by decide)
    · exact ⟨1, Subtype.ext <| by rw [zpow_one, h2_6]; rfl⟩
    · exact ⟨3, Subtype.ext <| by
        rw [show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast, pow_succ, Perm.mul_apply, pow_two,
          Perm.mul_apply, h2_6, h6_3, h3_7]
        rfl⟩
  have : Unique (Quotient (Equiv.Perm.SameCycle.setoid D.componentPermOutgoing)) :=
    { default := Quotient.mk _ x₂
      uniq := fun q ↦ Quotient.inductionOn q fun y ↦ Quotient.sound (h_all y).symm }
  exact Nat.card_unique

private theorem forbiddenMove_witness_edgePair_one (b : Bool) :
    (forbiddenMove (witnessDiagram b) (Function.Embedding.refl _)).edgePair.val 1 = 7 := by
  let D := witnessDiagram b
  let c : Fin 2 ↪ Fin 2 := Function.Embedding.refl _
  have hsymm : (forbiddenMovePerm D.toPDCode c).symm = forbiddenMovePerm D.toPDCode c :=
    inv_eq_iff_mul_eq_one.mpr (forbiddenMovePerm_mul_self D.toPDCode c)
  have h1c : (1 : Fin 8) = D.crossing (c 0) 1 :=
    Fin.ext (by dsimp only [c]; rw [witnessDiagram_crossing]; decide)
  have hc11 : D.crossing (c 1) 1 = 5 :=
    Fin.ext (by dsimp only [c]; rw [witnessDiagram_crossing]; decide)
  have he5 : D.edgePair.val 5 = D.crossing (c 0) 3 := by
    dsimp only [c]
    rw [witnessDiagram_edgePair, witnessDiagram_crossing]
    decide
  rw [forbiddenMove_edgePair, PerfectMatching.congr_val, Equiv.permCongr_apply, hsymm, h1c,
    forbiddenMovePerm_apply_c0_one, hc11, he5, forbiddenMovePerm_apply_c0_three,
    witnessDiagram_crossing]
  decide

/-- Non-vacuity witness for $F_O$ (`IsForbiddenOverMove`): explicit 2-crossing 1-component virtual
knot diagrams `D ≠ D'` related by `IsForbiddenOverMove D D'` (and hence by `VirtualSHmEquiv m`
for odd $m \ge 3$ and `VirtualHmEquiv 2`). -/
theorem exists_isForbiddenOverMove_ne :
    ∃ D D' : OrientedPDCode 2,
      D.componentCount = 1 ∧ D ≠ D' ∧ IsForbiddenOverMove D D' := by
  let D := witnessDiagram false
  let c : Fin 2 ↪ Fin 2 := Function.Embedding.refl _
  let D' := forbiddenMove D c
  have harc : D.edgePair.val (D.crossing (c 0) 2) = D.crossing (c 1) 0 := by
    rw [witnessDiagram_edgePair, witnessDiagram_crossing, witnessDiagram_crossing]
    decide
  refine ⟨D, D', witnessDiagram_componentCount false, ?_,
    (isForbiddenOverMove_def D D').mpr ⟨c, harc, rfl, rfl, rfl⟩⟩
  intro heq
  have h1 : D'.edgePair.val 1 = D.edgePair.val 1 :=
    (congrArg (fun E ↦ E.edgePair.val 1) heq).symm
  have hval : D'.edgePair.val 1 = 7 := forbiddenMove_witness_edgePair_one false
  have hdval : D.edgePair.val 1 = 6 := by rw [witnessDiagram_edgePair]; decide
  rw [hval, hdval] at h1
  exact absurd h1 (by decide)

/-- Non-vacuity witness for $F_U$ (`IsForbiddenUnderMove`): explicit 2-crossing 1-component
virtual knot diagrams `D ≠ D'` related by `IsForbiddenUnderMove D D'` (and hence by
`WeldedSHmEquiv m` for odd $m \ge 3$ and `WeldedHmEquiv 2`). -/
theorem exists_isForbiddenUnderMove_ne :
    ∃ D D' : OrientedPDCode 2,
      D.componentCount = 1 ∧ D ≠ D' ∧ IsForbiddenUnderMove D D' := by
  let D := witnessDiagram true
  let c : Fin 2 ↪ Fin 2 := Function.Embedding.refl _
  let D' := forbiddenMove D c
  have harc : D.edgePair.val (D.crossing (c 0) 2) = D.crossing (c 1) 0 := by
    rw [witnessDiagram_edgePair, witnessDiagram_crossing, witnessDiagram_crossing]
    decide
  refine ⟨D, D', witnessDiagram_componentCount true, ?_,
    (isForbiddenUnderMove_def D D').mpr ⟨c, harc, rfl, rfl, rfl⟩⟩
  intro heq
  have h1 : D'.edgePair.val 1 = D.edgePair.val 1 :=
    (congrArg (fun E ↦ E.edgePair.val 1) heq).symm
  have hval : D'.edgePair.val 1 = 7 := forbiddenMove_witness_edgePair_one true
  have hdval : D.edgePair.val 1 = 6 := by rw [witnessDiagram_edgePair]; decide
  rw [hval, hdval] at h1
  exact absurd h1 (by decide)

/-- Non-vacuity witness for Oikawa's $CF$-move (`IsCFMove`): explicit 2-crossing 1-component
virtual knot diagrams `D ≠ D'` related by `IsCFMove D D'`. -/
theorem exists_isCFMove_ne :
    ∃ D D' : OrientedPDCode 2,
      D.componentCount = 1 ∧ D ≠ D' ∧ IsCFMove D D' := by
  let D := witnessDiagram false
  let c : Fin 2 ↪ Fin 2 := Function.Embedding.refl _
  let D' := toggleOverPair (toggleOverPair (forbiddenMove D c) (c 0)) (c 1)
  have harc : D.edgePair.val (D.crossing (c 0) 2) = D.crossing (c 1) 0 := by
    rw [witnessDiagram_edgePair, witnessDiagram_crossing, witnessDiagram_crossing]
    decide
  refine ⟨D, D', witnessDiagram_componentCount false, ?_,
    (isCFMove_def D D').mpr ⟨c, harc, rfl, rfl⟩⟩
  intro heq
  have h1 : D'.edgePair.val 1 = D.edgePair.val 1 :=
    (congrArg (fun E ↦ E.edgePair.val 1) heq).symm
  have hval : D'.edgePair.val 1 = 7 := by
    dsimp only [D']
    rw [toggleOverPair_edgePair, toggleOverPair_edgePair]
    exact forbiddenMove_witness_edgePair_one false
  have hdval : D.edgePair.val 1 = 6 := by rw [witnessDiagram_edgePair]; decide
  rw [hval, hdval] at h1
  exact absurd h1 (by decide)

end Oriented

end Papers.arxiv_2211_00459
