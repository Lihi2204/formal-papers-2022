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
# Realization of Forbidden Moves $F_O$ and $F_U$ by $H(2)$-Moves (`m ≥ 2`)

This module establishes the optimal $m = 2$ (and hence general $m \ge 2$) realization of both
forbidden moves $F_O$ (`Oriented.IsForbiddenOverMove`) and $F_U$ (`Oriented.IsForbiddenUnderMove`)
in `Oriented.VirtualHmEquiv` and `Oriented.WeldedHmEquiv` for arbitrary virtual and welded links
with any number of components.

In particular, this sharpens Theorem 2.2 (`\label{fur}`, Fig. 10 of `arXiv:2211.00459v2`) to all
`m ≥ 2` and proves that for every `m ≥ 2`, `WeldedHmEquiv m` coincides with `VirtualHmEquiv m` and
captures `WeldedReidemeisterEquiv`.

## Main declarations

* `Oriented.forbiddenMove_virtualHmEquiv_two_of_overPair_eq`: any forbidden-move rewiring along a
  two-crossing segment with equal `overPair` types is realized in `VirtualHmEquiv 2`.
* `Oriented.IsForbiddenOverMove.virtualHmEquiv_two`,
  `Oriented.IsForbiddenOverMove.virtualHmEquiv_of_two_le`: realization of $F_O$ in
  `VirtualHmEquiv m` for all `m ≥ 2`.
* `Oriented.IsForbiddenUnderMove.virtualHmEquiv_two`,
  `Oriented.IsForbiddenUnderMove.virtualHmEquiv_of_two_le`,
  `Oriented.IsForbiddenUnderMove.weldedHmEquiv_two`,
  `Oriented.IsForbiddenUnderMove.weldedHmEquiv_of_two_le`: realization of $F_U$ in
  `VirtualHmEquiv m` and `WeldedHmEquiv m` for all `m ≥ 2` (Theorem 2.2, `1_main.tex:197`;
  Fig. 10 `\label{fur}`).
* `Oriented.WeldedReidemeisterEquiv.toVirtualHmEquiv_of_two_le`,
  `Oriented.weldedHmEquiv_iff_virtualHmEquiv_of_two_le`: equivalence of `WeldedHmEquiv m` and
  `VirtualHmEquiv m` and embedding of `WeldedReidemeisterEquiv` for all `m ≥ 2`.

## Source correspondence

* `arXiv:2211.00459v2`, Section 2, Theorem 2.2 (`1_main.tex:197`; Fig. 10 `\label{fur}`, p. 5):
  realization of the forbidden under-move $F_U$ by $H(n)$-moves and welded Reidemeister moves,
  established here for all `m ≥ 2` and all link component counts without even invoking $F_O$.
-/

public section

namespace Papers.arxiv_2211_00459

open TauCeti Equiv Equiv.Perm

namespace Oriented

open TauCeti.OrientedPDCode Unoriented

/-! ### Two-arc `IsHmMove 2` realization of same-cycle `PDCode.reconnect` -/

private def embedTwo {k : ℕ} (a b : Fin (4 * k)) (hab : a ≠ b) : Fin 2 ↪ Fin (4 * k) where
  toFun i := if i.val = 0 then a else b
  inj' i j hij := by
    dsimp only at hij
    split_ifs at hij with hi hj hj'
    · ext; omega
    · exact absurd hij hab
    · exact absurd hij.symm hab
    · ext; omega

private theorem hasDistinctArcs_embedTwo {k : ℕ} (P : PDCode k) {a b : Fin (4 * k)}
    (hab : a ≠ b) (haeb : a ≠ P.edgePair.val b) :
    HasDistinctArcs P (embedTwo a b hab) := by
  rw [Unoriented.hasDistinctArcs_iff]
  intro i j
  change (if i.val = 0 then a else b) ≠ P.edgePair.val (if j.val = 0 then a else b)
  split_ifs with hi hj hj'
  · exact (P.edgePair.apply_ne a).symm
  · exact haeb
  · exact fun hc ↦ haeb (P.edgePair.apply_eq_of_apply_eq hc.symm).symm
  · exact (P.edgePair.apply_ne b).symm

private theorem unoriented_isHmMove_two_reconnect_of_sameCycle {n : ℕ} (P : PDCode n)
    {a b : Fin (4 * n)} (hab : a ≠ b) (hcyc : P.componentPerm.SameCycle a b) :
    Unoriented.IsHmMove 2 ⟨n, P⟩ ⟨n, P.reconnect a b⟩ := by
  have ha'b : P.edgePair.val a ≠ b := fun h ↦
    P.isPerfectMatching_crossingTurn.not_sameCycle_self_apply P.edgePair.prop a
      (P.componentPerm_def ▸ h ▸ hcyc)
  have ha'eb : P.edgePair.val a ≠ P.edgePair.val b := P.edgePair.val.injective.ne hab
  let emb := embedTwo (P.edgePair.val a) b ha'b
  have hh := hasDistinctArcs_embedTwo P ha'b ha'eb
  refine Unoriented.isHmMove_mk_iff.mpr ⟨emb, hh, ?_, ?_⟩
  · rw [hmRewire_two_eq_reconnect]
    have he0 : emb 0 = P.edgePair.val a := rfl
    have he1 : emb 1 = b := rfl
    change (P.reconnect (P.edgePair.val (emb 0)) (emb 1)).componentCount = P.componentCount
    rw [he0, he1, P.edgePair.apply_apply]
    exact componentCount_reconnect_of_sameCycle P hcyc
  · rw [hmRewire_two_eq_reconnect]
    have he0 : emb 0 = P.edgePair.val a := rfl
    have he1 : emb 1 = b := rfl
    rw [he0, he1, P.edgePair.apply_apply]

private theorem virtualHmEquiv_two_of_reconnect {n : ℕ} (A B : OrientedPDCode n)
    {a b : Fin (4 * n)} (hab : a ≠ b) (hcyc : A.toPDCode.componentPerm.SameCycle a b)
    (hpd : B.toPDCode = A.toPDCode.reconnect a b) :
    VirtualHmEquiv 2 A B := by
  have hmove : IsHmMove 2 ⟨n, A⟩ ⟨n, B⟩ := by
    rw [isHmMove_def, hpd]
    exact unoriented_isHmMove_two_reconnect_of_sameCycle A.toPDCode hab hcyc
  rw [virtualHmEquiv_def]
  exact Relation.EqvGen.rel _ _ (Or.inr hmove)

/-! ### Conjugation permutation and relabelling for `forbiddenMove` -/

private def forbiddenFlipPerm {n : ℕ} (D : PDCode n) (c : Fin 2 ↪ Fin n) : Perm (Fin (4 * n)) :=
  Equiv.swap (D.crossing (c 0) 0) (D.crossing (c 1) 0) *
    Equiv.swap (D.crossing (c 0) 2) (D.crossing (c 1) 2)

private theorem crossing_ne_of_ne {n : ℕ} (D : PDCode n) {i j : Fin n} {s t : Fin 4}
    (h : i ≠ j ∨ s ≠ t) : D.crossing i s ≠ D.crossing j t := by
  intro heq
  rw [PDCode.crossing_eq_crossing_iff] at heq
  rcases h with hij | hst
  · exact hij heq.1
  · exact hst heq.2

private theorem forbiddenFlipPerm_apply_of_ne_idx {n : ℕ} (D : PDCode n) (c : Fin 2 ↪ Fin n)
    {i : Fin n} (hi₀ : i ≠ c 0) (hi₁ : i ≠ c 1) (s : Fin 4) :
    forbiddenFlipPerm D c (D.crossing i s) = D.crossing i s := by
  rw [forbiddenFlipPerm, Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne D (Or.inl hi₀))
      (crossing_ne_of_ne D (Or.inl hi₁)),
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne D (Or.inl hi₀))
      (crossing_ne_of_ne D (Or.inl hi₁))]

private theorem forbiddenFlipPerm_apply_c0_zero {n : ℕ} (D : PDCode n) (c : Fin 2 ↪ Fin n) :
    forbiddenFlipPerm D c (D.crossing (c 0) 0) = D.crossing (c 1) 0 := by
  have hc01 : c 0 ≠ c 1 := c.injective.ne (by decide)
  rw [forbiddenFlipPerm, Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne D (Or.inr (by decide)))
      (crossing_ne_of_ne D (Or.inl hc01)),
    Equiv.swap_apply_left]

private theorem forbiddenFlipPerm_apply_c0_one {n : ℕ} (D : PDCode n) (c : Fin 2 ↪ Fin n) :
    forbiddenFlipPerm D c (D.crossing (c 0) 1) = D.crossing (c 0) 1 := by
  have hc01 : c 0 ≠ c 1 := c.injective.ne (by decide)
  rw [forbiddenFlipPerm, Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne D (Or.inr (by decide)))
      (crossing_ne_of_ne D (Or.inl hc01)),
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne D (Or.inr (by decide)))
      (crossing_ne_of_ne D (Or.inl hc01))]

private theorem forbiddenFlipPerm_apply_c0_two {n : ℕ} (D : PDCode n) (c : Fin 2 ↪ Fin n) :
    forbiddenFlipPerm D c (D.crossing (c 0) 2) = D.crossing (c 1) 2 := by
  have hc01 : c 0 ≠ c 1 := c.injective.ne (by decide)
  rw [forbiddenFlipPerm, Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne D (Or.inl hc01.symm))
      (crossing_ne_of_ne D (Or.inr (by decide)))]

private theorem forbiddenFlipPerm_apply_c0_three {n : ℕ} (D : PDCode n) (c : Fin 2 ↪ Fin n) :
    forbiddenFlipPerm D c (D.crossing (c 0) 3) = D.crossing (c 0) 3 := by
  have hc01 : c 0 ≠ c 1 := c.injective.ne (by decide)
  rw [forbiddenFlipPerm, Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne D (Or.inr (by decide)))
      (crossing_ne_of_ne D (Or.inl hc01)),
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne D (Or.inr (by decide)))
      (crossing_ne_of_ne D (Or.inl hc01))]

private theorem forbiddenFlipPerm_apply_c1_zero {n : ℕ} (D : PDCode n) (c : Fin 2 ↪ Fin n) :
    forbiddenFlipPerm D c (D.crossing (c 1) 0) = D.crossing (c 0) 0 := by
  have hc10 : c 1 ≠ c 0 := c.injective.ne (by decide)
  rw [forbiddenFlipPerm, Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne D (Or.inl hc10))
      (crossing_ne_of_ne D (Or.inr (by decide))),
    Equiv.swap_apply_right]

private theorem forbiddenFlipPerm_apply_c1_one {n : ℕ} (D : PDCode n) (c : Fin 2 ↪ Fin n) :
    forbiddenFlipPerm D c (D.crossing (c 1) 1) = D.crossing (c 1) 1 := by
  have hc10 : c 1 ≠ c 0 := c.injective.ne (by decide)
  rw [forbiddenFlipPerm, Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne D (Or.inl hc10))
      (crossing_ne_of_ne D (Or.inr (by decide))),
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne D (Or.inl hc10))
      (crossing_ne_of_ne D (Or.inr (by decide)))]

private theorem forbiddenFlipPerm_apply_c1_two {n : ℕ} (D : PDCode n) (c : Fin 2 ↪ Fin n) :
    forbiddenFlipPerm D c (D.crossing (c 1) 2) = D.crossing (c 0) 2 := by
  have hc10 : c 1 ≠ c 0 := c.injective.ne (by decide)
  rw [forbiddenFlipPerm, Perm.mul_apply, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne D (Or.inr (by decide)))
      (crossing_ne_of_ne D (Or.inl hc10.symm))]

private theorem forbiddenFlipPerm_apply_c1_three {n : ℕ} (D : PDCode n) (c : Fin 2 ↪ Fin n) :
    forbiddenFlipPerm D c (D.crossing (c 1) 3) = D.crossing (c 1) 3 := by
  have hc10 : c 1 ≠ c 0 := c.injective.ne (by decide)
  rw [forbiddenFlipPerm, Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne D (Or.inl hc10))
      (crossing_ne_of_ne D (Or.inr (by decide))),
    Equiv.swap_apply_of_ne_of_ne (crossing_ne_of_ne D (Or.inl hc10))
      (crossing_ne_of_ne D (Or.inr (by decide)))]

private theorem forbiddenFlipPerm_mul_self {n : ℕ} (D : PDCode n) (c : Fin 2 ↪ Fin n) :
    forbiddenFlipPerm D c * forbiddenFlipPerm D c = 1 := by
  refine Equiv.ext fun z ↦ ?_
  obtain ⟨⟨i, s⟩, hzs⟩ := (PDCode.crossingSlotEquiv n).surjective (D.halfEdge.symm z)
  have hz : z = D.crossing i s := by
    rw [PDCode.crossing_apply, hzs, Equiv.apply_symm_apply]
  subst hz
  rw [Perm.mul_apply, Perm.one_apply]
  by_cases hi₀ : i = c 0
  · subst i
    rcases s with ⟨_ | _ | _ | _ | s, hs⟩
    · rw [show (⟨0, hs⟩ : Fin 4) = 0 from rfl,
        forbiddenFlipPerm_apply_c0_zero, forbiddenFlipPerm_apply_c1_zero]
    · rw [show (⟨0 + 1, hs⟩ : Fin 4) = 1 from rfl,
        forbiddenFlipPerm_apply_c0_one, forbiddenFlipPerm_apply_c0_one]
    · rw [show (⟨0 + 1 + 1, hs⟩ : Fin 4) = 2 from rfl,
        forbiddenFlipPerm_apply_c0_two, forbiddenFlipPerm_apply_c1_two]
    · rw [show (⟨0 + 1 + 1 + 1, hs⟩ : Fin 4) = 3 from rfl,
        forbiddenFlipPerm_apply_c0_three, forbiddenFlipPerm_apply_c0_three]
    · omega
  · by_cases hi₁ : i = c 1
    · subst i
      rcases s with ⟨_ | _ | _ | _ | s, hs⟩
      · rw [show (⟨0, hs⟩ : Fin 4) = 0 from rfl,
          forbiddenFlipPerm_apply_c1_zero, forbiddenFlipPerm_apply_c0_zero]
      · rw [show (⟨0 + 1, hs⟩ : Fin 4) = 1 from rfl,
          forbiddenFlipPerm_apply_c1_one, forbiddenFlipPerm_apply_c1_one]
      · rw [show (⟨0 + 1 + 1, hs⟩ : Fin 4) = 2 from rfl,
          forbiddenFlipPerm_apply_c1_two, forbiddenFlipPerm_apply_c0_two]
      · rw [show (⟨0 + 1 + 1 + 1, hs⟩ : Fin 4) = 3 from rfl,
          forbiddenFlipPerm_apply_c1_three, forbiddenFlipPerm_apply_c1_three]
      · omega
    · rw [forbiddenFlipPerm_apply_of_ne_idx D c hi₀ hi₁,
        forbiddenFlipPerm_apply_of_ne_idx D c hi₀ hi₁]

private theorem forbiddenMovePerm_mul_forbiddenFlipPerm_crossing {n : ℕ} (D : PDCode n)
    (c : Fin 2 ↪ Fin n) (i : Fin n) (s : Fin 4) :
    (forbiddenMovePerm D c * forbiddenFlipPerm D c)
        (D.crossing (Equiv.swap (c 0) (c 1) i) s) =
      D.crossing i s := by
  rw [Perm.mul_apply]
  by_cases hi₀ : i = c 0
  · subst i
    rw [Equiv.swap_apply_left]
    rcases s with ⟨_ | _ | _ | _ | s, hs⟩
    · rw [show (⟨0, hs⟩ : Fin 4) = 0 from rfl,
        forbiddenFlipPerm_apply_c1_zero, forbiddenMovePerm_apply_c0_zero]
    · rw [show (⟨0 + 1, hs⟩ : Fin 4) = 1 from rfl,
        forbiddenFlipPerm_apply_c1_one, forbiddenMovePerm_apply_c1_one]
    · rw [show (⟨0 + 1 + 1, hs⟩ : Fin 4) = 2 from rfl,
        forbiddenFlipPerm_apply_c1_two, forbiddenMovePerm_apply_c0_two]
    · rw [show (⟨0 + 1 + 1 + 1, hs⟩ : Fin 4) = 3 from rfl,
        forbiddenFlipPerm_apply_c1_three, forbiddenMovePerm_apply_c1_three]
    · omega
  · by_cases hi₁ : i = c 1
    · subst i
      rw [Equiv.swap_apply_right]
      rcases s with ⟨_ | _ | _ | _ | s, hs⟩
      · rw [show (⟨0, hs⟩ : Fin 4) = 0 from rfl,
          forbiddenFlipPerm_apply_c0_zero, forbiddenMovePerm_apply_c1_zero]
      · rw [show (⟨0 + 1, hs⟩ : Fin 4) = 1 from rfl,
          forbiddenFlipPerm_apply_c0_one, forbiddenMovePerm_apply_c0_one]
      · rw [show (⟨0 + 1 + 1, hs⟩ : Fin 4) = 2 from rfl,
          forbiddenFlipPerm_apply_c0_two, forbiddenMovePerm_apply_c1_two]
      · rw [show (⟨0 + 1 + 1 + 1, hs⟩ : Fin 4) = 3 from rfl,
          forbiddenFlipPerm_apply_c0_three, forbiddenMovePerm_apply_c0_three]
      · omega
    · rw [Equiv.swap_apply_of_ne_of_ne hi₀ hi₁,
        forbiddenFlipPerm_apply_of_ne_idx D c hi₀ hi₁,
        forbiddenMovePerm_apply_of_ne_idx D c hi₀ hi₁]

private theorem forbiddenFlipPerm_mul_forbiddenMovePerm_crossing {n : ℕ} (D : PDCode n)
    (c : Fin 2 ↪ Fin n) (i : Fin n) (s : Fin 4) :
    (forbiddenFlipPerm D c * forbiddenMovePerm D c)
        (D.crossing (Equiv.swap (c 0) (c 1) i) s) =
      D.crossing i s := by
  rw [Perm.mul_apply]
  by_cases hi₀ : i = c 0
  · subst i
    rw [Equiv.swap_apply_left]
    rcases s with ⟨_ | _ | _ | _ | s, hs⟩
    · rw [show (⟨0, hs⟩ : Fin 4) = 0 from rfl,
        forbiddenMovePerm_apply_c1_zero, forbiddenFlipPerm_apply_c1_zero]
    · rw [show (⟨0 + 1, hs⟩ : Fin 4) = 1 from rfl,
        forbiddenMovePerm_apply_c1_one, forbiddenFlipPerm_apply_c0_one]
    · rw [show (⟨0 + 1 + 1, hs⟩ : Fin 4) = 2 from rfl,
        forbiddenMovePerm_apply_c1_two, forbiddenFlipPerm_apply_c1_two]
    · rw [show (⟨0 + 1 + 1 + 1, hs⟩ : Fin 4) = 3 from rfl,
        forbiddenMovePerm_apply_c1_three, forbiddenFlipPerm_apply_c0_three]
    · omega
  · by_cases hi₁ : i = c 1
    · subst i
      rw [Equiv.swap_apply_right]
      rcases s with ⟨_ | _ | _ | _ | s, hs⟩
      · rw [show (⟨0, hs⟩ : Fin 4) = 0 from rfl,
          forbiddenMovePerm_apply_c0_zero, forbiddenFlipPerm_apply_c0_zero]
      · rw [show (⟨0 + 1, hs⟩ : Fin 4) = 1 from rfl,
          forbiddenMovePerm_apply_c0_one, forbiddenFlipPerm_apply_c1_one]
      · rw [show (⟨0 + 1 + 1, hs⟩ : Fin 4) = 2 from rfl,
          forbiddenMovePerm_apply_c0_two, forbiddenFlipPerm_apply_c0_two]
      · rw [show (⟨0 + 1 + 1 + 1, hs⟩ : Fin 4) = 3 from rfl,
          forbiddenMovePerm_apply_c0_three, forbiddenFlipPerm_apply_c1_three]
      · omega
    · rw [Equiv.swap_apply_of_ne_of_ne hi₀ hi₁,
        forbiddenMovePerm_apply_of_ne_idx D c hi₀ hi₁,
        forbiddenFlipPerm_apply_of_ne_idx D c hi₀ hi₁]

private theorem forbiddenMovePerm_comm_forbiddenFlipPerm {n : ℕ} (D : PDCode n)
    (c : Fin 2 ↪ Fin n) :
    forbiddenMovePerm D c * forbiddenFlipPerm D c =
      forbiddenFlipPerm D c * forbiddenMovePerm D c := by
  refine Equiv.ext fun z ↦ ?_
  obtain ⟨⟨i, s⟩, hzs⟩ := (PDCode.crossingSlotEquiv n).surjective (D.halfEdge.symm z)
  have hz : z = D.crossing (Equiv.swap (c 0) (c 1) (Equiv.swap (c 0) (c 1) i)) s := by
    rw [Equiv.swap_apply_self, PDCode.crossing_apply, hzs, Equiv.apply_symm_apply]
  rw [hz, forbiddenMovePerm_mul_forbiddenFlipPerm_crossing,
    forbiddenFlipPerm_mul_forbiddenMovePerm_crossing]

private theorem crossingTurn_crossing_zero {n : ℕ} (P : PDCode n) (i : Fin n) :
    P.crossingTurn (P.crossing i 0) = P.crossing i 2 := by
  rw [PDCode.crossing_apply, PDCode.crossingTurn_crossing,
    show PDCode.oppositeCrossingSlot 0 = 2 by simp [PDCode.oppositeCrossingSlot_apply]]

private theorem crossingTurn_crossing_two {n : ℕ} (P : PDCode n) (i : Fin n) :
    P.crossingTurn (P.crossing i 2) = P.crossing i 0 := by
  rw [PDCode.crossing_apply, PDCode.crossingTurn_crossing,
    show PDCode.oppositeCrossingSlot 2 = 0 by simp [PDCode.oppositeCrossingSlot_apply]]

/-! ### Realization of `forbiddenMove` with `overPair (c 0) = overPair (c 1)` at `m = 2` -/

/-- Any forbidden-move rewiring along a two-crossing segment whose two crossings have equal
`overPair` values (`D.overPair (c 0) = D.overPair (c 1)`) is realized in `VirtualHmEquiv 2`.
This covers both $F_O$ (`overPair = false`) and $F_U$ (`overPair = true`) simultaneously for
arbitrary virtual link diagrams. -/
theorem forbiddenMove_virtualHmEquiv_two_of_overPair_eq {n : ℕ}
    (D : OrientedPDCode n) (c : Fin 2 ↪ Fin n)
    (harc : D.edgePair.val (D.crossing (c 0) 2) = D.crossing (c 1) 0)
    (ho_eq : D.overPair (c 0) = D.overPair (c 1)) :
    VirtualHmEquiv 2 D (Oriented.forbiddenMove D c) := by
  let D' := Oriented.forbiddenMove D c
  let π := forbiddenMovePerm D.toPDCode c
  let τ := forbiddenFlipPerm D.toPDCode c
  let cross := Equiv.swap (c 0) (c 1)
  let E := D'.relabel (π * τ) cross
  have hcomm : π * τ = τ * π := forbiddenMovePerm_comm_forbiddenFlipPerm D.toPDCode c
  have hπ2 : π * π = 1 := forbiddenMovePerm_mul_self D.toPDCode c
  have hτ2 : τ * τ = 1 := forbiddenFlipPerm_mul_self D.toPDCode c
  have hπτ2 : (π * τ) * (π * τ) = 1 := by
    calc (π * τ) * (π * τ) = π * (τ * π) * τ := by simp [mul_assoc]
      _ = π * (π * τ) * τ := by rw [← hcomm]
      _ = (π * π) * (τ * τ) := by simp [mul_assoc]
      _ = 1 := by rw [hπ2, hτ2, mul_one]
  have hπτ_symm : (π * τ : Equiv.Perm (Fin (4 * n))).symm = π * τ :=
    inv_eq_iff_mul_eq_one.mpr hπτ2
  have htrans : (π : Fin (4 * n) ≃ Fin (4 * n)).trans (π * τ) = τ := by
    refine Equiv.ext fun z ↦ ?_
    rw [Equiv.trans_apply]
    change (π * τ) (π z) = τ z
    rw [← Perm.mul_apply, hcomm, mul_assoc, hπ2, mul_one]
  have hstep_ED' : VirtualHmEquiv 2 E D' := by
    rw [virtualHmEquiv_def]
    exact Relation.EqvGen.symm _ _
      (Relation.EqvGen.rel _ _ (Or.inl (.relabel D' (π * τ) cross)))
  have hE_half : E.toPDCode.halfEdge = D.halfEdge := by
    refine Equiv.ext fun z ↦ ?_
    obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective z
    rw [← E.toPDCode.crossing_apply, ← D.toPDCode.crossing_apply,
      OrientedPDCode.relabel_toPDCode, PDCode.crossing_relabel]
    change (π * τ) (D'.toPDCode.crossing (cross.symm i) s) = D.toPDCode.crossing i s
    have hcross_symm : cross.symm = cross := Equiv.symm_swap (c 0) (c 1)
    have hDc : D'.toPDCode.crossing (cross.symm i) s = D.toPDCode.crossing (cross i) s := by
      rw [hcross_symm]
      simp [D', PDCode.crossing_apply]
    rw [hDc]
    exact forbiddenMovePerm_mul_forbiddenFlipPerm_crossing D.toPDCode c i s
  have hE_edge : E.toPDCode.edgePair = PerfectMatching.congr τ D.edgePair := by
    rw [OrientedPDCode.relabel_toPDCode, PDCode.relabel_edgePair, toPDCode_forbiddenMove,
      Unoriented.forbiddenMove_edgePair, PerfectMatching.congr_trans, htrans]
  have hE_cc : E.toPDCode.crossinglessComponentCount = D.crossinglessComponentCount := by
    rw [OrientedPDCode.relabel_toPDCode, PDCode.relabel_crossinglessComponentCount,
      toPDCode_forbiddenMove, Unoriented.forbiddenMove_crossinglessComponentCount]
  have hE_over : E.toPDCode.overPair = D.overPair := by
    funext i
    rw [OrientedPDCode.relabel_toPDCode, PDCode.relabel_overPair, toPDCode_forbiddenMove,
      Unoriented.forbiddenMove_overPair]
    change D.overPair (Equiv.swap (c 0) (c 1) i) = D.overPair i
    by_cases hi₀ : i = c 0
    · subst i; rw [Equiv.swap_apply_left]; exact ho_eq.symm
    · by_cases hi₁ : i = c 1
      · subst i; rw [Equiv.swap_apply_right]; exact ho_eq
      · rw [Equiv.swap_apply_of_ne_of_ne hi₀ hi₁]
  have hE_pd : E.toPDCode =
      ⟨D.halfEdge, PerfectMatching.congr τ D.edgePair,
        D.crossinglessComponentCount, D.overPair⟩ :=
    PDCode.ext hE_half hE_edge hE_cc hE_over
  let x₀ := D.crossing (c 0) 0
  let y₀ := D.crossing (c 0) 2
  let x₁ := D.crossing (c 1) 0
  let y₁ := D.crossing (c 1) 2
  let u := D.edgePair.val x₀
  let v := D.edgePair.val y₁
  have hc01 : c 0 ≠ c 1 := c.injective.ne (by decide)
  have hx₀y₀ : x₀ ≠ y₀ := crossing_ne_of_ne D.toPDCode (Or.inr (by decide))
  have hx₀x₁ : x₀ ≠ x₁ := crossing_ne_of_ne D.toPDCode (Or.inl hc01)
  have hx₀y₁ : x₀ ≠ y₁ := crossing_ne_of_ne D.toPDCode (Or.inl hc01)
  have hy₀x₁ : y₀ ≠ x₁ := crossing_ne_of_ne D.toPDCode (Or.inl hc01)
  have hy₀y₁ : y₀ ≠ y₁ := crossing_ne_of_ne D.toPDCode (Or.inl hc01)
  have hx₁y₁ : x₁ ≠ y₁ := crossing_ne_of_ne D.toPDCode (Or.inr (by decide))
  have harc0 : D.edgePair.val y₀ = x₁ := harc
  have harc' : D.edgePair.val x₁ = y₀ := D.edgePair.apply_eq_of_apply_eq harc0
  have hτ_symm : τ.symm = τ := inv_eq_iff_mul_eq_one.mpr hτ2
  have hτ_x0 : τ x₀ = x₁ := forbiddenFlipPerm_apply_c0_zero D.toPDCode c
  have hτ_y0 : τ y₀ = y₁ := forbiddenFlipPerm_apply_c0_two D.toPDCode c
  have hτ_x1 : τ x₁ = x₀ := forbiddenFlipPerm_apply_c1_zero D.toPDCode c
  have hτ_y1 : τ y₁ = y₀ := forbiddenFlipPerm_apply_c1_two D.toPDCode c
  have hτ_of_ne : ∀ z, z ≠ x₀ → z ≠ y₀ → z ≠ x₁ → z ≠ y₁ → τ z = z := by
    intro z h1 h2 h3 h4
    dsimp only [τ, forbiddenFlipPerm]
    rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h2 h4,
      Equiv.swap_apply_of_ne_of_ne h1 h3]
  by_cases huy₁ : u = y₁
  · have huy₁' : D.edgePair.val x₀ = y₁ := huy₁
    have hvu : D.edgePair.val y₁ = x₀ := D.edgePair.apply_eq_of_apply_eq huy₁'
    have hτ_edge : PerfectMatching.congr τ D.edgePair = D.edgePair := by
      refine Subtype.ext (Equiv.ext fun z ↦ ?_)
      change (PerfectMatching.congr τ D.edgePair).val z = D.edgePair.val z
      rw [PerfectMatching.congr_val_apply, hτ_symm]
      by_cases hz_x0 : z = x₀
      · subst z; rw [hτ_x0, harc', hτ_y0, huy₁']
      by_cases hz_y0 : z = y₀
      · subst z; rw [hτ_y0, hvu, hτ_x0, harc0]
      by_cases hz_x1 : z = x₁
      · subst z; rw [hτ_x1, huy₁', hτ_y1, harc']
      by_cases hz_y1 : z = y₁
      · subst z; rw [hτ_y1, harc0, hτ_x1, hvu]
      have hdz_x0 : D.edgePair.val z ≠ x₀ := fun h ↦
        hz_y1 ((D.edgePair.apply_eq_of_apply_eq h).symm.trans huy₁')
      have hdz_y0 : D.edgePair.val z ≠ y₀ := fun h ↦
        hz_x1 ((D.edgePair.apply_eq_of_apply_eq h).symm.trans harc0)
      have hdz_x1 : D.edgePair.val z ≠ x₁ := fun h ↦
        hz_y0 ((D.edgePair.apply_eq_of_apply_eq h).symm.trans harc')
      have hdz_y1 : D.edgePair.val z ≠ y₁ := fun h ↦
        hz_x0 ((D.edgePair.apply_eq_of_apply_eq h).symm.trans hvu)
      rw [hτ_of_ne z hz_x0 hz_y0 hz_x1 hz_y1,
        hτ_of_ne (D.edgePair.val z) hdz_x0 hdz_y0 hdz_x1 hdz_y1]
    have hE_pd' : E.toPDCode = D.toPDCode := by
      rw [hE_pd, hτ_edge]
    have hori_x01 : D.orientation x₁ = D.orientation x₀ := by
      have h02 : D.orientation y₀ = !D.orientation x₀ := by
        simpa [x₀, y₀, PDCode.crossing_apply, PDCode.oppositeCrossingSlot_apply] using
          D.orientation_oppositeCrossingSlot (c 0) 0
      rw [← harc0, D.orientation_edgePair, h02, Bool.not_not]
    have hori_y01 : D.orientation y₁ = D.orientation y₀ := by
      have h12 : D.orientation y₁ = !D.orientation x₁ := by
        simpa [x₁, y₁, PDCode.crossing_apply, PDCode.oppositeCrossingSlot_apply] using
          D.orientation_oppositeCrossingSlot (c 1) 0
      have h02 : D.orientation y₀ = !D.orientation x₀ := by
        simpa [x₀, y₀, PDCode.crossing_apply, PDCode.oppositeCrossingSlot_apply] using
          D.orientation_oppositeCrossingSlot (c 0) 0
      rw [h12, hori_x01, h02]
    have hE_ori : E.orientation = D.orientation := by
      funext z
      rw [OrientedPDCode.relabel_orientation, hπτ_symm, forbiddenMove_orientation]
      change D.orientation ((π * (π * τ)) z) = D.orientation z
      have hππτ : π * (π * τ) = τ := by rw [← mul_assoc, hπ2, one_mul]
      rw [hππτ]
      by_cases hz_x0 : z = x₀
      · subst z; rw [hτ_x0, hori_x01]
      by_cases hz_y0 : z = y₀
      · subst z; rw [hτ_y0, hori_y01]
      by_cases hz_x1 : z = x₁
      · subst z; rw [hτ_x1, hori_x01]
      by_cases hz_y1 : z = y₁
      · subst z; rw [hτ_y1, hori_y01]
      rw [hτ_of_ne z hz_x0 hz_y0 hz_x1 hz_y1]
    have hE_cc_set : E.crossinglessComponents = D.crossinglessComponents := by
      rw [OrientedPDCode.relabel_crossinglessComponents, forbiddenMove_crossinglessComponents]
    have hED : E = D := OrientedPDCode.ext hE_pd' hE_ori hE_cc_set
    exact (congrArg (fun X ↦ VirtualHmEquiv 2 X D') hED).mp hstep_ED'
  · have huy₁ : u ≠ y₁ := huy₁
    have hux₀ : u ≠ x₀ := D.edgePair.apply_ne x₀
    have huy₀ : u ≠ y₀ := fun h ↦ hx₀x₁ ((D.edgePair.apply_eq_of_apply_eq h).symm.trans harc0)
    have hux₁ : u ≠ x₁ := fun h ↦ hx₀y₀ ((D.edgePair.apply_eq_of_apply_eq h).symm.trans harc')
    have hvx₀ : v ≠ x₀ := fun h ↦ huy₁ (D.edgePair.apply_eq_of_apply_eq h)
    have hvy₀ : v ≠ y₀ := fun h ↦
      hx₁y₁ ((D.edgePair.apply_eq_of_apply_eq h).symm.trans harc0).symm
    have hvx₁ : v ≠ x₁ := fun h ↦
      hy₀y₁ ((D.edgePair.apply_eq_of_apply_eq h).symm.trans harc').symm
    have hvy₁ : v ≠ y₁ := D.edgePair.apply_ne y₁
    have huv : u ≠ v := fun h ↦ hx₀y₁ (D.edgePair.val.injective h)
    have hDu : D.edgePair.val u = x₀ := D.edgePair.apply_apply x₀
    have hDv : D.edgePair.val v = y₁ := D.edgePair.apply_apply y₁
    let P₀ := D.toPDCode
    let P₁ := P₀.reconnect u y₁
    let P₂ := P₁.reconnect u x₁
    let P₃ := P₂.reconnect x₀ y₁
    have hP₀_cyc : P₀.componentPerm.SameCycle u y₁ := by
      have h1 : P₀.componentPerm u = y₀ := by
        rw [PDCode.componentPerm_apply]
        change P₀.crossingTurn (D.edgePair.val u) = y₀
        rw [hDu]
        exact crossingTurn_crossing_zero P₀ (c 0)
      have h2 : P₀.componentPerm y₀ = y₁ := by
        rw [PDCode.componentPerm_apply]
        change P₀.crossingTurn (D.edgePair.val y₀) = y₁
        rw [harc0]
        exact crossingTurn_crossing_zero P₀ (c 1)
      exact (show P₀.componentPerm.SameCycle u y₀ from ⟨(1 : ℤ), by simpa using h1⟩).trans
        ⟨(1 : ℤ), by simpa using h2⟩
    have hP₁_u : P₁.edgePair.val u = y₁ := by
      rw [PDCode.reconnect_edgePair]
      exact PerfectMatching.reconnect_val_self huy₁.symm
    have hP₁_y1 : P₁.edgePair.val y₁ = u := by
      rw [PDCode.reconnect_edgePair]
      exact PerfectMatching.reconnect_val_right huy₁.symm
    have hP₁_x0 : P₁.edgePair.val x₀ = v := by
      have h := PerfectMatching.reconnect_val_val_self (D := P₀.edgePair) huy₁.symm
      rw [← PDCode.reconnect_edgePair] at h
      change P₁.edgePair.val (D.edgePair.val u) = v at h
      rwa [hDu] at h
    have hP₁_v : P₁.edgePair.val v = x₀ := by
      have h := PerfectMatching.reconnect_val_val_right (D := P₀.edgePair) huy₁.symm
      rw [← PDCode.reconnect_edgePair] at h
      change P₁.edgePair.val v = D.edgePair.val u at h
      rwa [hDu] at h
    have hP₁_y0 : P₁.edgePair.val y₀ = x₁ := by
      rw [PDCode.reconnect_edgePair, PerfectMatching.reconnect_val_of_ne huy₀.symm hy₀y₁
        (by rw [hDu]; exact hx₀y₀.symm)
        hvy₀.symm]
      exact harc0
    have hP₁_x1 : P₁.edgePair.val x₁ = y₀ := P₁.edgePair.apply_eq_of_apply_eq hP₁_y0
    have hP₁_of_ne : ∀ z, z ≠ u → z ≠ x₀ → z ≠ y₀ → z ≠ x₁ → z ≠ y₁ → z ≠ v →
        P₁.edgePair.val z = D.edgePair.val z := by
      intro z hzu hzx0 _ _ hzy1 hzv
      rw [PDCode.reconnect_edgePair, PerfectMatching.reconnect_val_of_ne hzu hzy1
        (by rw [hDu]; exact hzx0) hzv]
    have hP₁_cyc : P₁.componentPerm.SameCycle u x₁ := by
      have hturn : P₁.crossingTurn = P₀.crossingTurn := by
        rw [PDCode.crossingTurn_def, PDCode.crossingTurn_def, PDCode.reconnect_halfEdge]
      have h1 : P₁.componentPerm u = x₁ := by
        rw [PDCode.componentPerm_apply, hturn, hP₁_u]
        exact crossingTurn_crossing_two P₀ (c 1)
      exact ⟨(1 : ℤ), by simpa using h1⟩
    have hP₂_u : P₂.edgePair.val u = x₁ := by
      rw [PDCode.reconnect_edgePair]
      exact PerfectMatching.reconnect_val_self hux₁.symm
    have hP₂_x1 : P₂.edgePair.val x₁ = u := by
      rw [PDCode.reconnect_edgePair]
      exact PerfectMatching.reconnect_val_right hux₁.symm
    have hP₂_y1 : P₂.edgePair.val y₁ = y₀ := by
      have h := PerfectMatching.reconnect_val_val_self (D := P₁.edgePair) hux₁.symm
      rw [← PDCode.reconnect_edgePair] at h
      change P₂.edgePair.val (P₁.edgePair.val u) = P₁.edgePair.val x₁ at h
      rwa [hP₁_u, hP₁_x1] at h
    have hP₂_y0 : P₂.edgePair.val y₀ = y₁ := P₂.edgePair.apply_eq_of_apply_eq hP₂_y1
    have hP₂_x0 : P₂.edgePair.val x₀ = v := by
      rw [PDCode.reconnect_edgePair, PerfectMatching.reconnect_val_of_ne hux₀.symm hx₀x₁
        (fun h ↦ hx₀y₁ (h.trans hP₁_u)) (fun h ↦ hx₀y₀ (h.trans hP₁_x1))]
      exact hP₁_x0
    have hP₂_v : P₂.edgePair.val v = x₀ := P₂.edgePair.apply_eq_of_apply_eq hP₂_x0
    have hP₂_of_ne : ∀ z, z ≠ u → z ≠ x₀ → z ≠ y₀ → z ≠ x₁ → z ≠ y₁ → z ≠ v →
        P₂.edgePair.val z = D.edgePair.val z := by
      intro z hzu hzx0 hzy0 hzx1 hzy1 hzv
      rw [PDCode.reconnect_edgePair, PerfectMatching.reconnect_val_of_ne hzu hzx1
        (fun h ↦ hzy1 (h.trans hP₁_u)) (fun h ↦ hzy0 (h.trans hP₁_x1))]
      exact hP₁_of_ne z hzu hzx0 hzy0 hzx1 hzy1 hzv
    have hP₂_cyc : P₂.componentPerm.SameCycle x₀ y₁ := by
      have hturn : P₂.crossingTurn = P₀.crossingTurn := by
        rw [PDCode.crossingTurn_def, PDCode.crossingTurn_def, PDCode.reconnect_halfEdge,
          PDCode.reconnect_halfEdge]
      have h1 : P₂.componentPerm y₁ = x₀ := by
        rw [PDCode.componentPerm_apply, hturn, hP₂_y1]
        exact crossingTurn_crossing_two P₀ (c 0)
      exact SameCycle.symm ⟨(1 : ℤ), by simpa using h1⟩
    have hP₃_x0 : P₃.edgePair.val x₀ = y₁ := by
      rw [PDCode.reconnect_edgePair]
      exact PerfectMatching.reconnect_val_self hx₀y₁.symm
    have hP₃_y1 : P₃.edgePair.val y₁ = x₀ := by
      rw [PDCode.reconnect_edgePair]
      exact PerfectMatching.reconnect_val_right hx₀y₁.symm
    have hP₃_v : P₃.edgePair.val v = y₀ := by
      have h := PerfectMatching.reconnect_val_val_self (D := P₂.edgePair) hx₀y₁.symm
      rw [← PDCode.reconnect_edgePair] at h
      change P₃.edgePair.val (P₂.edgePair.val x₀) = P₂.edgePair.val y₁ at h
      rwa [hP₂_x0, hP₂_y1] at h
    have hP₃_y0 : P₃.edgePair.val y₀ = v := P₃.edgePair.apply_eq_of_apply_eq hP₃_v
    have hP₃_u : P₃.edgePair.val u = x₁ := by
      rw [PDCode.reconnect_edgePair, PerfectMatching.reconnect_val_of_ne hux₀ huy₁
        (fun h ↦ huv (h.trans hP₂_x0)) (fun h ↦ huy₀ (h.trans hP₂_y1))]
      exact hP₂_u
    have hP₃_x1 : P₃.edgePair.val x₁ = u := P₃.edgePair.apply_eq_of_apply_eq hP₃_u
    have hP₃_of_ne : ∀ z, z ≠ u → z ≠ x₀ → z ≠ y₀ → z ≠ x₁ → z ≠ y₁ → z ≠ v →
        P₃.edgePair.val z = D.edgePair.val z := by
      intro z hzu hzx0 hzy0 hzx1 hzy1 hzv
      rw [PDCode.reconnect_edgePair, PerfectMatching.reconnect_val_of_ne hzx0 hzy1
        (fun h ↦ hzv (h.trans hP₂_x0)) (fun h ↦ hzy0 (h.trans hP₂_y1))]
      exact hP₂_of_ne z hzu hzx0 hzy0 hzx1 hzy1 hzv
    have hP₃_edge : P₃.edgePair = PerfectMatching.congr τ D.edgePair := by
      refine Subtype.ext (Equiv.ext fun z ↦ ?_)
      change P₃.edgePair.val z = (PerfectMatching.congr τ D.edgePair).val z
      rw [PerfectMatching.congr_val_apply, hτ_symm]
      by_cases hz_u : z = u
      · subst z
        rw [hP₃_u, hτ_of_ne u hux₀ huy₀ hux₁ huy₁, hDu, hτ_x0]
      by_cases hz_x0 : z = x₀
      · subst z
        rw [hP₃_x0, hτ_x0, harc', hτ_y0]
      by_cases hz_y0 : z = y₀
      · subst z
        rw [hP₃_y0, hτ_y0]
        change v = τ v
        exact (hτ_of_ne v hvx₀ hvy₀ hvx₁ hvy₁).symm
      by_cases hz_x1 : z = x₁
      · subst z
        rw [hP₃_x1, hτ_x1]
        change u = τ u
        exact (hτ_of_ne u hux₀ huy₀ hux₁ huy₁).symm
      by_cases hz_y1 : z = y₁
      · subst z
        rw [hP₃_y1, hτ_y1, harc0, hτ_x1]
      by_cases hz_v : z = v
      · subst z
        rw [hP₃_v, hτ_of_ne v hvx₀ hvy₀ hvx₁ hvy₁, hDv, hτ_y1]
      have hdz_x0 : D.edgePair.val z ≠ x₀ := fun h ↦
        hz_u (D.edgePair.apply_eq_of_apply_eq h).symm
      have hdz_y0 : D.edgePair.val z ≠ y₀ := fun h ↦
        hz_x1 ((D.edgePair.apply_eq_of_apply_eq h).symm.trans harc0)
      have hdz_x1 : D.edgePair.val z ≠ x₁ := fun h ↦
        hz_y0 ((D.edgePair.apply_eq_of_apply_eq h).symm.trans harc')
      have hdz_y1 : D.edgePair.val z ≠ y₁ := fun h ↦
        hz_v (D.edgePair.apply_eq_of_apply_eq h).symm
      rw [hP₃_of_ne z hz_u hz_x0 hz_y0 hz_x1 hz_y1 hz_v,
        hτ_of_ne z hz_x0 hz_y0 hz_x1 hz_y1,
        hτ_of_ne (D.edgePair.val z) hdz_x0 hdz_y0 hdz_x1 hdz_y1]
    have hP₃_E : E.toPDCode = P₃ := by
      rw [hE_pd]
      refine PDCode.ext ?_ hP₃_edge.symm ?_ ?_ <;> simp [P₃, P₂, P₁, P₀]
    obtain ⟨D₁, hD₁⟩ := exists_orientedPDCode P₁
    obtain ⟨D₂, hD₂⟩ := exists_orientedPDCode P₂
    have hstep₁ : VirtualHmEquiv 2 D D₁ :=
      virtualHmEquiv_two_of_reconnect D D₁ huy₁ hP₀_cyc hD₁
    have hstep₂ : VirtualHmEquiv 2 D₁ D₂ :=
      virtualHmEquiv_two_of_reconnect D₁ D₂ hux₁ (by rwa [hD₁]) (by rw [hD₂, hD₁])
    have hstep₃ : VirtualHmEquiv 2 D₂ E :=
      virtualHmEquiv_two_of_reconnect D₂ E hx₀y₁ (by rwa [hD₂]) (by rw [hP₃_E, hD₂])
    exact hstep₁.trans (hstep₂.trans (hstep₃.trans hstep_ED'))

/-! ### Realization of $F_O$, $F_U$, and welded equivalence at `m ≥ 2` -/

/-- Every forbidden over-move $F_O$ is realized in `VirtualHmEquiv 2`. -/
theorem IsForbiddenOverMove.virtualHmEquiv_two {n : ℕ} {D D' : OrientedPDCode n}
    (hfo : IsForbiddenOverMove D D') : VirtualHmEquiv 2 D D' := by
  obtain ⟨c, harc, ho₀, ho₁, rfl⟩ := isForbiddenOverMove_def D D' |>.mp hfo
  exact forbiddenMove_virtualHmEquiv_two_of_overPair_eq D c harc (ho₀.trans ho₁.symm)

/-- Every forbidden over-move $F_O$ is realized in `VirtualHmEquiv m` for all `m ≥ 2`. -/
theorem IsForbiddenOverMove.virtualHmEquiv_of_two_le {m n : ℕ} (hm : 2 ≤ m)
    {D D' : OrientedPDCode n} (hfo : IsForbiddenOverMove D D') : VirtualHmEquiv m D D' :=
  VirtualHmEquiv.of_le (by omega) hm hfo.virtualHmEquiv_two

/-- Every forbidden under-move $F_U$ is realized in `VirtualHmEquiv 2`. -/
theorem IsForbiddenUnderMove.virtualHmEquiv_two {n : ℕ} {D D' : OrientedPDCode n}
    (hfu : IsForbiddenUnderMove D D') : VirtualHmEquiv 2 D D' := by
  obtain ⟨c, harc, ho₀, ho₁, rfl⟩ := isForbiddenUnderMove_def D D' |>.mp hfu
  exact forbiddenMove_virtualHmEquiv_two_of_overPair_eq D c harc (ho₀.trans ho₁.symm)

/-- Every forbidden under-move $F_U$ is realized in `VirtualHmEquiv m` for all `m ≥ 2`. -/
theorem IsForbiddenUnderMove.virtualHmEquiv_of_two_le {m n : ℕ} (hm : 2 ≤ m)
    {D D' : OrientedPDCode n} (hfu : IsForbiddenUnderMove D D') : VirtualHmEquiv m D D' :=
  VirtualHmEquiv.of_le (by omega) hm hfu.virtualHmEquiv_two

/-- Every forbidden under-move $F_U$ is realized in `WeldedHmEquiv 2`. -/
theorem IsForbiddenUnderMove.weldedHmEquiv_two {n : ℕ} {D D' : OrientedPDCode n}
    (hfu : IsForbiddenUnderMove D D') : WeldedHmEquiv 2 D D' :=
  hfu.virtualHmEquiv_two.toWeldedHmEquiv

/-- Every forbidden under-move $F_U$ is realized in `WeldedHmEquiv m` for all `m ≥ 2`. -/
theorem IsForbiddenUnderMove.weldedHmEquiv_of_two_le {m n : ℕ} (hm : 2 ≤ m)
    {D D' : OrientedPDCode n} (hfu : IsForbiddenUnderMove D D') : WeldedHmEquiv m D D' :=
  hfu.virtualHmEquiv_of_two_le hm |>.toWeldedHmEquiv

/-- For every `m ≥ 2`, `WeldedHmEquiv m` coincides with `VirtualHmEquiv m` on all oriented virtual
and welded link diagrams. -/
theorem weldedHmEquiv_iff_virtualHmEquiv_of_two_le {m n n' : ℕ} (hm : 2 ≤ m)
    (D : OrientedPDCode n) (D' : OrientedPDCode n') :
    WeldedHmEquiv m D D' ↔ VirtualHmEquiv m D D' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.toWeldedHmEquiv⟩
  rw [weldedHmEquiv_def] at h
  rw [virtualHmEquiv_def]
  suffices ∀ a b : Σ k, OrientedPDCode k,
      Relation.EqvGen (fun x y ↦ IsWeldedReidemeisterMove x y ∨ IsHmMove m x y) a b →
      Relation.EqvGen (fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsHmMove m x y) a b
    from this _ _ h
  intro a b hab
  induction hab with
  | rel _ _ hm' =>
    rcases hm' with hw | hhm
    · rcases (isWeldedReidemeisterMove_def _ _).mp hw with hvr | ⟨k, A, B, rfl, rfl, hfo⟩
      · exact Relation.EqvGen.rel _ _ (Or.inl hvr)
      · exact (virtualHmEquiv_def _ _ _).mp (hfo.virtualHmEquiv_of_two_le hm)
    · exact Relation.EqvGen.rel _ _ (Or.inr hhm)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ =>
    exact @Relation.EqvGen.trans _
      (fun x y ↦ IsVirtualReidemeisterMove x y ∨ IsHmMove m x y) _ _ _ ih₁ ih₂

/-- Every welded Reidemeister equivalence embeds into `VirtualHmEquiv m` for all `m ≥ 2`. -/
theorem WeldedReidemeisterEquiv.toVirtualHmEquiv_of_two_le {m n n' : ℕ} (hm : 2 ≤ m)
    {D : OrientedPDCode n} {D' : OrientedPDCode n'} (h : WeldedReidemeisterEquiv D D') :
    VirtualHmEquiv m D D' :=
  (weldedHmEquiv_iff_virtualHmEquiv_of_two_le hm D D').mp (h.toWeldedHmEquiv m)

end Oriented

end Papers.arxiv_2211_00459
