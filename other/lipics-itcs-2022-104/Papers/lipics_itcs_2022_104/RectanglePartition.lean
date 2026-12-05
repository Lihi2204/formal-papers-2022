module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shachar Lovett, Raghu Meka, Ian Mertz,
   Toniann Pitassi, Jiapeng Zhang, "Lifting with Sunflowers", lipics-itcs-2022-104, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.104. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Lifting.Partition
public import Papers.lipics_itcs_2022_104.Defs

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rectangle Partition and Real Triangle Half-Rectangle Lemma

This module formalizes Algorithm 1 (density-restoring rectangle partition), Claims 14, 15, and 16,
the bad-`Y` union bound used in Lemma 17, and the real-triangle half-rectangle lemma (Theorem 22
proof sketch) together with the 6×6 counterexample to choosing the larger triangle side, from
Lovett–Meka–Mertz–Pitassi–Zhang, *Lifting with Sunflowers* (ITCS 2022).

## Main definitions

* `Papers.«lipics-itcs-2022-104».phaseIIPart`: Phase II subset `Y^{j,β}` of Bob's inputs.
* `Papers.«lipics-itcs-2022-104».pieceRestriction`: extended restriction `ρ^{j,β}`.

## Main results

* `Papers.«lipics-itcs-2022-104».exists_pieces_nonempty`: Phase I density-restoring partition
  with nonempty pieces and `HasBlockwiseMinEntropy`.
* `Papers.«lipics-itcs-2022-104».claim14_rectPartition_fixed`: Claim 14 (fixing properties of
  each piece and its Phase II rectangle).
* `Papers.«lipics-itcs-2022-104».claim15_rectPartition_minEntropy`: Claim 15 (restored blockwise
  min-entropy on `freeCoords (pieceRestriction ρ q β)`).
* `Papers.«lipics-itcs-2022-104».claim16_rectPartition_deficiency`: Claim 16 (deficiency drop).
* `Papers.«lipics-itcs-2022-104».card_badY_lt_half`: Bad-`Y` union bound for Lemma 17.
* `Papers.«lipics-itcs-2022-104».exists_half_rect_of_isTriangle`: Real triangle half-rectangle
  lemma via median splitting.
* `Papers.«lipics-itcs-2022-104».triangle_max_side_counterexample`: 6×6 counterexample showing
  that the larger side of a triangle partition need not contain a half-by-half rectangle.
-/

public section

namespace Papers.lipics_itcs_2022_104

open Finset

/-! ### Helper identities for base-2 logarithms and powers -/

private theorem two_rpow_mul_logb {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    (2 : ℝ) ^ (c * Real.logb 2 (m : ℝ)) = (m : ℝ) ^ c := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hm0]

theorem isPartition_rpow_of_two_rpow {n m : ℕ} {δ : ℝ} {F : Finset (Fin n)}
    {X : Finset (Fin n → Fin m)} {L : List (Cslib.Communication.Lifting.Piece n m)}
    (hm : 1 ≤ m)
    (hL : Cslib.Communication.Lifting.IsPartition
      ((2 : ℝ) ^ ((1 - δ) * Real.logb 2 (m : ℝ))) F X L) :
    Cslib.Communication.Lifting.IsPartition ((m : ℝ) ^ (1 - δ)) F X L := by
  rwa [← two_rpow_mul_logb hm (1 - δ)]

/-! ### Phase I & II Definitions and Algorithm 1 Wrapper -/

/-- Each piece `q` in a density-restoring partition of a nonempty set `X` is nonempty. -/
theorem piece_nonempty_of_isPartition {n m : ℕ} {τ : ℝ} {F : Finset (Fin n)}
    {X : Finset (Fin n → Fin m)} {L : List (Cslib.Communication.Lifting.Piece n m)}
    (hL : Cslib.Communication.Lifting.IsPartition τ F X L) (hX : X.Nonempty)
    {q : Cslib.Communication.Lifting.Piece n m} (hq : q ∈ L) :
    q.P.Nonempty := by
  refine nonempty_iff_ne_empty.2 fun h => ?_
  have hle := hL.card_le q hq
  rw [h, card_empty, Nat.cast_zero, mul_zero, zero_mul] at hle
  exact not_le.2 (Nat.cast_pos.2 (card_pos.2 hX)) hle

/-- Wrapper around `Cslib.Communication.Lifting.exists_pieces` for threshold
`(2 : ℝ) ^ ((1 - δ) * Real.logb 2 m)`, exposing piece nonemptiness and `HasBlockwiseMinEntropy`
directly (Algorithm 1, Phase I). -/
theorem exists_pieces_nonempty {n m : ℕ} (δ : ℝ) (ρ : Restriction n)
    {X : Finset (Fin n → Fin m)} (hX : X.Nonempty) :
    ∃ L : List (Cslib.Communication.Lifting.Piece n m),
      Cslib.Communication.Lifting.IsPartition
        ((2 : ℝ) ^ ((1 - δ) * Real.logb 2 (m : ℝ))) (freeCoords ρ) X L ∧
      (∀ q ∈ L, q.P.Nonempty) ∧
      (∀ q ∈ L, HasBlockwiseMinEntropy ((1 - δ) * Real.logb 2 (m : ℝ))
        (freeCoords ρ \ q.I) q.P) := by
  have hτ : 0 < (2 : ℝ) ^ ((1 - δ) * Real.logb 2 (m : ℝ)) := by positivity
  obtain ⟨L, hL⟩ := Cslib.Communication.Lifting.exists_pieces hτ (freeCoords ρ) X
  exact ⟨L, hL, fun q hq => piece_nonempty_of_isPartition hL hX hq, fun q hq => hL.dense q hq⟩

/-- Phase II subset `Y^{j,β} = {y ∈ Y | ∀ i ∈ q.I, y i (q.α i) = β i}` (Algorithm 1). -/
@[expose] def phaseIIPart {n m : ℕ} (Y : Finset (Fin n → Fin m → Bool))
    (q : Cslib.Communication.Lifting.Piece n m) (β : Fin n → Bool) :
    Finset (Fin n → Fin m → Bool) :=
  Y.filter fun y => ∀ i ∈ q.I, y i (q.α i) = β i

@[simp] theorem mem_phaseIIPart {n m : ℕ} {Y : Finset (Fin n → Fin m → Bool)}
    {q : Cslib.Communication.Lifting.Piece n m} {β : Fin n → Bool}
    {y : Fin n → Fin m → Bool} :
    y ∈ phaseIIPart Y q β ↔ y ∈ Y ∧ ∀ i ∈ q.I, y i (q.α i) = β i := by
  simp [phaseIIPart]

theorem phaseIIPart_subset {n m : ℕ} (Y : Finset (Fin n → Fin m → Bool))
    (q : Cslib.Communication.Lifting.Piece n m) (β : Fin n → Bool) :
    phaseIIPart Y q β ⊆ Y :=
  filter_subset _ _

/-- Extended restriction `ρ^{j,β}` extending `ρ` by `β` on `q.I` (Algorithm 1 / Claim 14). -/
@[expose] def pieceRestriction {n m : ℕ} (ρ : Restriction n)
    (q : Cslib.Communication.Lifting.Piece n m) (β : Fin n → Bool) : Restriction n :=
  extendRestriction ρ q.I β

private theorem pieceRestriction_apply_of_mem {n m : ℕ} (ρ : Restriction n)
    (q : Cslib.Communication.Lifting.Piece n m) (β : Fin n → Bool) {i : Fin n}
    (hi : i ∈ q.I) : pieceRestriction ρ q β i = some (β i) := by
  change (if i ∈ q.I then some (β i) else ρ i) = some (β i)
  split_ifs
  rfl

private theorem pieceRestriction_apply_of_notMem {n m : ℕ} (ρ : Restriction n)
    (q : Cslib.Communication.Lifting.Piece n m) (β : Fin n → Bool) {i : Fin n}
    (hi : i ∉ q.I) : pieceRestriction ρ q β i = ρ i := by
  change (if i ∈ q.I then some (β i) else ρ i) = ρ i
  split_ifs
  rfl

theorem fixCoords_pieceRestriction {n m : ℕ} (ρ : Restriction n)
    (q : Cslib.Communication.Lifting.Piece n m) (β : Fin n → Bool) :
    fixCoords (pieceRestriction ρ q β) = fixCoords ρ ∪ q.I :=
  fixCoords_extendRestriction ρ q.I β

theorem freeCoords_pieceRestriction {n m : ℕ} (ρ : Restriction n)
    (q : Cslib.Communication.Lifting.Piece n m) (β : Fin n → Bool) :
    freeCoords (pieceRestriction ρ q β) = freeCoords ρ \ q.I := by
  change (fixCoords (pieceRestriction ρ q β))ᶜ = (fixCoords ρ)ᶜ \ q.I
  rw [fixCoords_pieceRestriction]
  ext i
  simp only [mem_compl, mem_union, mem_sdiff, not_or]

theorem restrictionExtends_pieceRestriction {n m : ℕ} {τ : ℝ} {ρ : Restriction n}
    {X : Finset (Fin n → Fin m)} {L : List (Cslib.Communication.Lifting.Piece n m)}
    (hL : Cslib.Communication.Lifting.IsPartition τ (freeCoords ρ) X L)
    {q : Cslib.Communication.Lifting.Piece n m} (hq : q ∈ L) (β : Fin n → Bool) :
    RestrictionExtends ρ (pieceRestriction ρ q β) := by
  refine restrictionExtends_extendRestriction ?_ β
  rw [disjoint_left]
  intro i hi hiI
  have hfree := hL.I_subset q hq hiI
  change i ∈ (fixCoords ρ)ᶜ at hfree
  exact (mem_compl.1 hfree) hi

/-! ### Claims 14, 15, and 16 -/

/-- **Claim 14** (`paper.md:304`): Each piece `q.P` is fixed on `q.I` to `q.α`; if `X` is fixed
on `fixCoords ρ`, then `q.P` is fixed on `fixCoords (pieceRestriction ρ q β)`; and if
`IND(X, Y)` agrees with `ρ`, then `IND(q.P, phaseIIPart Y q β)` agrees with
`pieceRestriction ρ q β`. -/
theorem claim14_rectPartition_fixed {n m : ℕ} {τ : ℝ} {ρ : Restriction n}
    {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)}
    {L : List (Cslib.Communication.Lifting.Piece n m)}
    (hL : Cslib.Communication.Lifting.IsPartition τ (freeCoords ρ) X L)
    {q : Cslib.Communication.Lifting.Piece n m} (hq : q ∈ L) (β : Fin n → Bool) :
    (∀ x ∈ q.P, ∀ i ∈ q.I, x i = q.α i) ∧
    ((∀ x ∈ X, ∀ x' ∈ X, ∀ i ∈ fixCoords ρ, x i = x' i) →
      ∀ x ∈ q.P, ∀ x' ∈ q.P, ∀ i ∈ fixCoords (pieceRestriction ρ q β), x i = x' i) ∧
    ((∀ x ∈ X, ∀ y ∈ Y, ∀ i b, ρ i = some b → y i (x i) = b) →
      ∀ x ∈ q.P, ∀ y ∈ phaseIIPart Y q β,
        ∀ i b, pieceRestriction ρ q β i = some b → y i (x i) = b) := by
  refine ⟨hL.fixed q hq, ?_, ?_⟩
  · intro hXfix x hx x' hx' i hi
    rw [fixCoords_pieceRestriction, mem_union] at hi
    rcases hi with hi | hi
    · exact hXfix x (hL.subset q hq hx) x' (hL.subset q hq hx') i hi
    · rw [hL.fixed q hq x hx i hi, hL.fixed q hq x' hx' i hi]
  · intro hind x hx y hy i b hρi
    rw [mem_phaseIIPart] at hy
    by_cases hi : i ∈ q.I
    · rw [pieceRestriction_apply_of_mem ρ q β hi, Option.some.injEq] at hρi
      rw [hL.fixed q hq x hx i hi, hy.2 i hi, hρi]
    · rw [pieceRestriction_apply_of_notMem ρ q β hi] at hρi
      exact hind x (hL.subset q hq hx) y hy.1 i b hρi

/-- **Claim 15** (`paper.md:324`): Each piece `q.P` has blockwise min-entropy at least
`(1 - δ) * log₂ m` on `freeCoords (pieceRestriction ρ q β)`. -/
theorem claim15_rectPartition_minEntropy {n m : ℕ} {δ : ℝ} {ρ : Restriction n}
    {X : Finset (Fin n → Fin m)} {L : List (Cslib.Communication.Lifting.Piece n m)}
    (hL : Cslib.Communication.Lifting.IsPartition
      ((2 : ℝ) ^ ((1 - δ) * Real.logb 2 (m : ℝ))) (freeCoords ρ) X L)
    {q : Cslib.Communication.Lifting.Piece n m} (hq : q ∈ L) (β : Fin n → Bool) :
    HasBlockwiseMinEntropy ((1 - δ) * Real.logb 2 (m : ℝ))
      (freeCoords (pieceRestriction ρ q β)) q.P := by
  rw [freeCoords_pieceRestriction]
  exact hL.dense q hq

/-- **Claim 16** (`paper.md:338`): For every piece `q ∈ L`, the set deficiency drops by
`δ * #q.I * log₂ m - 1`. -/
theorem claim16_rectPartition_deficiency {n m : ℕ} {δ : ℝ} {ρ : Restriction n}
    {X : Finset (Fin n → Fin m)} {L : List (Cslib.Communication.Lifting.Piece n m)}
    (hL : Cslib.Communication.Lifting.IsPartition
      ((2 : ℝ) ^ ((1 - δ) * Real.logb 2 (m : ℝ))) (freeCoords ρ) X L)
    (hX : X.Nonempty) {q : Cslib.Communication.Lifting.Piece n m} (hq : q ∈ L)
    (β : Fin n → Bool) :
    setDeficiency m (freeCoords (pieceRestriction ρ q β)) q.P ≤
      setDeficiency m (freeCoords ρ) X - δ * (#q.I : ℝ) * Real.logb 2 (m : ℝ) + 1 := by
  have hPne : q.P.Nonempty := piece_nonempty_of_isPartition hL hX hq
  have hXpos : (0 : ℝ) < #X := by exact_mod_cast card_pos.2 hX
  have hPpos : (0 : ℝ) < #q.P := by exact_mod_cast card_pos.2 hPne
  have hcard : (#X : ℝ) ≤
      2 * (#q.P : ℝ) * ((2 : ℝ) ^ ((1 - δ) * Real.logb 2 (m : ℝ))) ^ #q.I :=
    hL.card_le q hq
  have hlog_le : Real.logb 2 (#X : ℝ) ≤
      Real.logb 2 (2 * (#q.P : ℝ) *
        ((2 : ℝ) ^ ((1 - δ) * Real.logb 2 (m : ℝ))) ^ #q.I) :=
    Real.logb_le_logb_of_le (by norm_num) hXpos hcard
  have hpow_eq : ((2 : ℝ) ^ ((1 - δ) * Real.logb 2 (m : ℝ))) ^ #q.I =
      (2 : ℝ) ^ ((#q.I : ℝ) * ((1 - δ) * Real.logb 2 (m : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
  have hlog_rhs :
      Real.logb 2 (2 * (#q.P : ℝ) *
        ((2 : ℝ) ^ ((1 - δ) * Real.logb 2 (m : ℝ))) ^ #q.I) =
      1 + Real.logb 2 (#q.P : ℝ) + (#q.I : ℝ) * ((1 - δ) * Real.logb 2 (m : ℝ)) := by
    rw [hpow_eq, Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by norm_num) hPpos.ne', Real.logb_self_eq_one (by norm_num),
      Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hlog_rhs] at hlog_le
  have hfree_card : (#(freeCoords (pieceRestriction ρ q β)) : ℝ) =
      (#(freeCoords ρ) : ℝ) - (#q.I : ℝ) := by
    rw [freeCoords_pieceRestriction, card_sdiff_of_subset (hL.I_subset q hq),
      Nat.cast_sub (card_le_card (hL.I_subset q hq))]
  change (#(freeCoords (pieceRestriction ρ q β)) : ℝ) * Real.logb 2 (m : ℝ) -
      Real.logb 2 (#q.P : ℝ) ≤
    (#(freeCoords ρ) : ℝ) * Real.logb 2 (m : ℝ) - Real.logb 2 (#X : ℝ) -
      δ * (#q.I : ℝ) * Real.logb 2 (m : ℝ) + 1
  rw [hfree_card]
  linarith

/-- **Claim 16** (`paper.md:338`), stated for threshold `(m : ℝ) ^ (1 - δ)` when `1 ≤ m`. -/
theorem claim16_rectPartition_deficiency_rpow {n m : ℕ} {δ : ℝ} {ρ : Restriction n}
    {X : Finset (Fin n → Fin m)} {L : List (Cslib.Communication.Lifting.Piece n m)}
    (hm : 1 ≤ m)
    (hL : Cslib.Communication.Lifting.IsPartition ((m : ℝ) ^ (1 - δ)) (freeCoords ρ) X L)
    (hX : X.Nonempty) {q : Cslib.Communication.Lifting.Piece n m} (hq : q ∈ L)
    (β : Fin n → Bool) :
    setDeficiency m (freeCoords (pieceRestriction ρ q β)) q.P ≤
      setDeficiency m (freeCoords ρ) X - δ * (#q.I : ℝ) * Real.logb 2 (m : ℝ) + 1 := by
  rw [← two_rpow_mul_logb hm (1 - δ)] at hL
  exact claim16_rectPartition_deficiency hL hX hq β

/-! ### Bad-`Y` Union Bound (Lemma 17, `paper.md:368–383`) -/

/-- Any piece `q` with a bad `β` satisfying `#(phaseIIPart Y q β) < #Y / m ^ #q.I` must have
nonempty `q.I`, since `q.I = ∅` gives `phaseIIPart Y q β = Y`. -/
theorem piece_I_nonempty_of_badY {n m : ℕ} {Y : Finset (Fin n → Fin m → Bool)}
    {q : Cslib.Communication.Lifting.Piece n m} {β : Fin n → Bool}
    (hbad : (#(phaseIIPart Y q β) : ℝ) < (#Y : ℝ) / (m : ℝ) ^ #q.I) :
    q.I.Nonempty := by
  refine nonempty_iff_ne_empty.2 fun h => ?_
  have hpart : phaseIIPart Y q β = Y := by
    ext y
    simp [phaseIIPart, h]
  rw [hpart, h, card_empty, pow_zero, div_one] at hbad
  exact lt_irrefl _ hbad

private theorem card_biUnion_toFinset_le' {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → Finset β) : ∀ L : List α,
      (#(L.toFinset.biUnion f) : ℝ) ≤ (L.map fun a => (#(f a) : ℝ)).sum
  | [] => by simp
  | a :: L => by
    have h := card_biUnion_toFinset_le' f L
    have h' : (#(f a ∪ L.toFinset.biUnion f) : ℝ) ≤ #(f a) + #(L.toFinset.biUnion f) :=
      by exact_mod_cast card_union_le (f a) (L.toFinset.biUnion f)
    simpa only [List.toFinset_cons, biUnion_insert, List.map_cons, List.sum_cons] using
      h'.trans (add_le_add le_rfl h)

private theorem list_sum_lt_of_forall_lt {α : Type*} (f g : α → ℝ) :
    ∀ {L : List α}, L ≠ [] → (∀ a ∈ L, f a < g a) →
      (L.map f).sum < (L.map g).sum
  | [], hne, _ => absurd rfl hne
  | [a], _, h => by simpa using h a List.mem_cons_self
  | a :: b :: L, _, h => by
    have ha : f a < g a := h a List.mem_cons_self
    have htail : ((b :: L).map f).sum < ((b :: L).map g).sum :=
      list_sum_lt_of_forall_lt f g (List.cons_ne_nil b L) fun x hx =>
        h x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, List.sum_cons] at htail ⊢
    linarith

private theorem card_phaseIIPart_lt_of_bad {n m : ℕ} {δ : ℝ} {ρ : Restriction n}
    {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)}
    {L : List (Cslib.Communication.Lifting.Piece n m)}
    (hm : 1 ≤ m) (hδm : 4 < (m : ℝ) ^ δ)
    (hL : Cslib.Communication.Lifting.IsPartition ((m : ℝ) ^ (1 - δ)) (freeCoords ρ) X L)
    (hX : X.Nonempty) (hY : Y.Nonempty)
    {q : Cslib.Communication.Lifting.Piece n m} (hq : q ∈ L) {β : Fin n → Bool}
    (hbad : (#(phaseIIPart Y q β) : ℝ) < (#Y : ℝ) / (m : ℝ) ^ #q.I) :
    (#(phaseIIPart Y q β) : ℝ) < (#Y : ℝ) * (#q.P : ℝ) / (2 * (#X : ℝ)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hXpos : (0 : ℝ) < #X := by exact_mod_cast card_pos.2 hX
  have hYpos : (0 : ℝ) < #Y := by exact_mod_cast card_pos.2 hY
  have hPpos : (0 : ℝ) < #q.P := by
    exact_mod_cast card_pos.2 (piece_nonempty_of_isPartition hL hX hq)
  have hIne : q.I.Nonempty := piece_I_nonempty_of_badY hbad
  have hmIpos : (0 : ℝ) < (m : ℝ) ^ #q.I := by positivity
  rw [lt_div_iff₀ hmIpos] at hbad
  rw [lt_div_iff₀ (by positivity)]
  by_cases hA0 : #(phaseIIPart Y q β) = 0
  · rw [hA0, Nat.cast_zero, zero_mul]
    positivity
  · have hApos : (0 : ℝ) < #(phaseIIPart Y q β) := by
      exact_mod_cast Nat.pos_of_ne_zero hA0
    have h4lt : (4 : ℝ) < ((m : ℝ) ^ δ) ^ #q.I :=
      lt_of_lt_of_le hδm (le_self_pow₀ (by linarith) (card_ne_zero.2 hIne))
    have hpow_prod :
        ((m : ℝ) ^ (1 - δ)) ^ #q.I * ((m : ℝ) ^ δ) ^ #q.I = (m : ℝ) ^ #q.I := by
      rw [← mul_pow, ← Real.rpow_add hm0]
      norm_num
    have hcard := hL.card_le q hq
    have h1 : (#(phaseIIPart Y q β) : ℝ) * (2 * (#X : ℝ)) * 2 ≤
        2 * (#q.P : ℝ) * ((#(phaseIIPart Y q β) : ℝ) *
          (4 * ((m : ℝ) ^ (1 - δ)) ^ #q.I)) := by
      nlinarith [mul_le_mul_of_nonneg_left hcard hApos.le]
    have h2 : (#(phaseIIPart Y q β) : ℝ) * (4 * ((m : ℝ) ^ (1 - δ)) ^ #q.I) <
        (#(phaseIIPart Y q β) : ℝ) *
          (((m : ℝ) ^ δ) ^ #q.I * ((m : ℝ) ^ (1 - δ)) ^ #q.I) := by
      gcongr
    have h3 : (#(phaseIIPart Y q β) : ℝ) *
        (((m : ℝ) ^ δ) ^ #q.I * ((m : ℝ) ^ (1 - δ)) ^ #q.I) < (#Y : ℝ) := by
      rw [mul_comm (((m : ℝ) ^ δ) ^ #q.I) (((m : ℝ) ^ (1 - δ)) ^ #q.I), hpow_prod]
      exact hbad
    nlinarith

/-- **Bad-`Y` Union Bound** (`paper.md:368–383`): if every piece `q ∈ L` has a bad value `β_q`
such that `phaseIIPart Y q (β_q)` has fewer than `#Y / m ^ #q.I` elements, and `4 < m ^ δ`,
then the union of the bad parts has size strictly less than `#Y / 2`. -/
theorem card_badY_lt_half {n m : ℕ} {δ : ℝ} {ρ : Restriction n}
    {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)}
    {L : List (Cslib.Communication.Lifting.Piece n m)}
    (hm : 2 ≤ m) (hδm : 4 < (m : ℝ) ^ δ)
    (hL : Cslib.Communication.Lifting.IsPartition ((m : ℝ) ^ (1 - δ)) (freeCoords ρ) X L)
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (βq : Cslib.Communication.Lifting.Piece n m → Fin n → Bool)
    (hbad : ∀ q ∈ L, (#(phaseIIPart Y q (βq q)) : ℝ) < (#Y : ℝ) / (m : ℝ) ^ #q.I) :
    (#(Y.filter fun y => ∃ q ∈ L, y ∈ phaseIIPart Y q (βq q)) : ℝ) < (#Y : ℝ) / 2 := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hYpos : (0 : ℝ) < #Y := by exact_mod_cast card_pos.2 hY
  have hfilt_eq :
      (Y.filter fun y => ∃ q ∈ L, y ∈ phaseIIPart Y q (βq q)) =
        L.toFinset.biUnion fun q => phaseIIPart Y q (βq q) := by
    ext y
    simp only [mem_filter, mem_biUnion, List.mem_toFinset]
    constructor
    · rintro ⟨_, q, hq, hy⟩
      exact ⟨q, hq, hy⟩
    · rintro ⟨q, hq, hy⟩
      exact ⟨phaseIIPart_subset Y q (βq q) hy, q, hq, hy⟩
  rw [hfilt_eq]
  by_cases hLnil : L = []
  · subst hLnil
    simp only [List.toFinset_nil, biUnion_empty, card_empty, Nat.cast_zero]
    linarith
  · have hle : (#(L.toFinset.biUnion fun q => phaseIIPart Y q (βq q)) : ℝ) ≤
        (L.map fun q => (#(phaseIIPart Y q (βq q)) : ℝ)).sum :=
      card_biUnion_toFinset_le' _ L
    have hlt : (L.map fun q => (#(phaseIIPart Y q (βq q)) : ℝ)).sum <
        (L.map fun q => (#Y : ℝ) * (#q.P : ℝ) / (2 * (#X : ℝ))).sum :=
      list_sum_lt_of_forall_lt _ _ hLnil fun q hq =>
        card_phaseIIPart_lt_of_bad hm1 hδm hL hX hY hq (hbad q hq)
    have hsum : (L.map fun q => (#Y : ℝ) * (#q.P : ℝ) / (2 * (#X : ℝ))).sum =
        (#Y : ℝ) / (2 * (#X : ℝ)) * (L.map fun q => (#q.P : ℝ)).sum := by
      rw [← List.sum_map_mul_left]
      congr 1
      exact List.map_congr_left fun q _ => by ring
    have hPsum : (L.map fun q => (#q.P : ℝ)).sum ≤ (#X : ℝ) :=
      Cslib.Communication.Lifting.sum_card_le_of_pairwise hL.subset hL.pairwise
    have hfinal : (#Y : ℝ) / (2 * (#X : ℝ)) * (L.map fun q => (#q.P : ℝ)).sum ≤
        (#Y : ℝ) / 2 := by
      calc (#Y : ℝ) / (2 * (#X : ℝ)) * (L.map fun q => (#q.P : ℝ)).sum
          ≤ (#Y : ℝ) / (2 * (#X : ℝ)) * (#X : ℝ) := by gcongr
        _ = (#Y : ℝ) / 2 := by field_simp
    linarith

/-- Version of `card_badY_lt_half` assuming `3 ≤ δ * log₂ m` (hence `8 ≤ m ^ δ` and `4 < m ^ δ`). -/
theorem card_badY_lt_half_of_logb {n m : ℕ} {δ : ℝ} {ρ : Restriction n}
    {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)}
    {L : List (Cslib.Communication.Lifting.Piece n m)}
    (hm : 2 ≤ m) (hδm : 3 ≤ δ * Real.logb 2 (m : ℝ))
    (hL : Cslib.Communication.Lifting.IsPartition ((m : ℝ) ^ (1 - δ)) (freeCoords ρ) X L)
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (βq : Cslib.Communication.Lifting.Piece n m → Fin n → Bool)
    (hbad : ∀ q ∈ L, (#(phaseIIPart Y q (βq q)) : ℝ) < (#Y : ℝ) / (m : ℝ) ^ #q.I) :
    (#(Y.filter fun y => ∃ q ∈ L, y ∈ phaseIIPart Y q (βq q)) : ℝ) < (#Y : ℝ) / 2 := by
  have hm1 : 1 ≤ m := by omega
  have hfour : (4 : ℝ) < (m : ℝ) ^ δ := by
    have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ (δ * Real.logb 2 (m : ℝ)) := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hδm
      norm_num at this
      exact this
    rw [two_rpow_mul_logb hm1 δ] at h8
    linarith
  exact card_badY_lt_half hm hfour hL hX hY βq hbad

/-! ### Real Triangle Half-Rectangle Lemma and 6×6 Counterexample (`paper.md:539`) -/

/-- The complement of a triangle in `X ×ˢ Y` is also a triangle (by reversing both orders). -/
theorem isTriangle_sdiff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {Y : Finset β} {T : Finset (α × β)}
    (hT : IsTriangle X Y T) : IsTriangle X Y ((X ×ˢ Y) \ T) := by
  rcases hT with ⟨_, ltX, ltY, hXirr, hXtrans, hXtrich, hYirr, hYtrans, hYtrich, hXdown, hYdown⟩
  refine ⟨sdiff_subset, fun a b => ltX b a, fun a b => ltY b a,
    fun x hx => hXirr x hx,
    fun x₁ hx₁ x₂ hx₂ x₃ hx₃ h12 h23 => hXtrans x₃ hx₃ x₂ hx₂ x₁ hx₁ h23 h12,
    fun x₁ hx₁ x₂ hx₂ hne => (hXtrich x₁ hx₁ x₂ hx₂ hne).symm,
    fun y hy => hYirr y hy,
    fun y₁ hy₁ y₂ hy₂ y₃ hy₃ h12 h23 => hYtrans y₃ hy₃ y₂ hy₂ y₁ hy₁ h23 h12,
    fun y₁ hy₁ y₂ hy₂ hne => (hYtrich y₁ hy₁ y₂ hy₂ hne).symm,
    ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ y hy hlt h2
    rw [mem_sdiff] at h2 ⊢
    exact ⟨mem_product.2 ⟨hx₁, hy⟩, fun h1 => h2.2 (hXdown x₂ hx₂ x₁ hx₁ y hy hlt h1)⟩
  · intro x hx y₁ hy₁ y₂ hy₂ hlt h2
    rw [mem_sdiff] at h2 ⊢
    exact ⟨mem_product.2 ⟨hx, hy₁⟩, fun h1 => h2.2 (hYdown x hx y₂ hy₂ y₁ hy₁ hlt h1)⟩

private theorem exists_orderIso_of_strictTotal {α : Type*} (X : Finset α)
    (ltX : α → α → Prop)
    (hirr : ∀ x ∈ X, ¬ ltX x x)
    (htrans : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ x₃ ∈ X, ltX x₁ x₂ → ltX x₂ x₃ → ltX x₁ x₃)
    (htrich : ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ ≠ x₂ → ltX x₁ x₂ ∨ ltX x₂ x₁) :
    ∃ f : Fin #X → α,
      Function.Injective f ∧
      (∀ i, f i ∈ X) ∧
      (∀ i j : Fin #X, i < j → ltX (f i) (f j)) := by
  classical
  let instOrd : LinearOrder {x // x ∈ X} :=
    { le := fun a b => a = b ∨ ltX a.1 b.1
      lt := fun a b => ltX a.1 b.1
      le_refl := fun _ => Or.inl rfl
      le_trans := by
        intro a b c hab hbc
        rcases hab with hab | hab
        · rw [hab]
          exact hbc
        · rcases hbc with hbc | hbc
          · rw [← hbc]
            exact Or.inr hab
          · exact Or.inr (htrans a.1 a.2 b.1 b.2 c.1 c.2 hab hbc)
      lt_iff_le_not_ge := by
        intro a b
        constructor
        · intro hab
          refine ⟨Or.inr hab, ?_⟩
          intro hba
          rcases hba with hba | hba
          · rw [hba] at hab
            exact hirr a.1 a.2 hab
          · exact hirr a.1 a.2 (htrans a.1 a.2 b.1 b.2 a.1 a.2 hab hba)
        · rintro ⟨hab | hab, hba⟩
          · exact absurd (Or.inl hab.symm) hba
          · exact hab
      le_antisymm := by
        intro a b hab hba
        rcases hab with hab | hab
        · exact hab
        · rcases hba with hba | hba
          · exact hba.symm
          · exact absurd (htrans a.1 a.2 b.1 b.2 a.1 a.2 hab hba) (hirr a.1 a.2)
      le_total := by
        intro a b
        by_cases heq : a = b
        · exact Or.inl (Or.inl heq)
        · have hne : a.1 ≠ b.1 := fun h => heq (Subtype.ext h)
          rcases htrich a.1 a.2 b.1 b.2 hne with hab | hba
          · exact Or.inl (Or.inr hab)
          · exact Or.inr (Or.inr hba)
      toDecidableLE := fun _ _ => Classical.propDecidable _
      toDecidableEq := fun _ _ => Classical.propDecidable _
      toDecidableLT := fun _ _ => Classical.propDecidable _ }
  have hcard : Fintype.card {x // x ∈ X} = #X := Fintype.card_coe X
  let e : Fin #X ≃o {x : {x // x ∈ X} // x ∈ (univ : Finset {x // x ∈ X})} :=
    (Finset.univ : Finset {x // x ∈ X}).orderIsoOfFin (by rw [Finset.card_univ, hcard])
  refine ⟨fun i => (e i).1.1, ?_, fun i => (e i).1.2, fun i j hij => ?_⟩
  · intro i j hij
    exact e.injective (Subtype.ext (Subtype.ext hij))
  · exact (e.strictMono hij : (e i).1 < (e j).1)

private theorem card_fin_filter_le (n k : ℕ) (hk : k < n) :
    #(univ.filter fun i : Fin n => i.val ≤ k) = k + 1 := by
  have heq : (univ.filter fun i : Fin n => i.val ≤ k) =
      (univ : Finset (Fin (k + 1))).map ⟨Fin.castLE hk, Fin.castLE_injective _⟩ := by
    ext ⟨i, hi⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk,
      Fin.ext_iff, Fin.val_castLE]
    exact ⟨fun h => ⟨⟨i, Nat.lt_succ_of_le h⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ Nat.le_of_lt_succ j.2⟩
  rw [heq, card_map, card_fin]

private theorem card_fin_filter_lt (n k : ℕ) (hk : k ≤ n) :
    #(univ.filter fun i : Fin n => i.val < k) = k := by
  have heq : (univ.filter fun i : Fin n => i.val < k) =
      (univ : Finset (Fin k)).map ⟨Fin.castLE hk, Fin.castLE_injective _⟩ := by
    ext ⟨i, hi⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk,
      Fin.ext_iff, Fin.val_castLE]
    exact ⟨fun h => ⟨⟨i, h⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
  rw [heq, card_map, card_fin]

/-- **Real Triangle Half-Rectangle Lemma** (`paper.md:539`): if `T₀, T₁` partition `X ×ˢ Y`
and `T₀` is a combinatorial triangle, then some side `b` (`T₀` or `T₁`) contains a subrectangle
`X' ×ˢ Y'` with `#X ≤ 2 * #X'` and `#Y ≤ 2 * #Y'`. -/
theorem exists_half_rect_of_isTriangle {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {Y : Finset β} {T₀ T₁ : Finset (α × β)}
    (hunion : T₀ ∪ T₁ = X ×ˢ Y) (hT₀ : IsTriangle X Y T₀) :
    ∃ (b : Bool) (X' : Finset α) (Y' : Finset β),
      X' ⊆ X ∧ Y' ⊆ Y ∧ #X ≤ 2 * #X' ∧ #Y ≤ 2 * #Y' ∧
        X' ×ˢ Y' ⊆ (if b then T₀ else T₁) := by
  by_cases hX : X.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hX
    exact ⟨true, ∅, Y, hX ▸ Subset.rfl, Subset.rfl, by simp [hX], by omega, by simp⟩
  by_cases hY : Y.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hY
    exact ⟨true, X, ∅, Subset.rfl, hY ▸ Subset.rfl, by omega, by simp [hY], by simp⟩
  rcases hT₀ with ⟨_, ltX, ltY, hXirr, hXtrans, hXtrich, hYirr, hYtrans, hYtrich, hXdown, hYdown⟩
  obtain ⟨fX, hfXinj, hfXmem, hfXmono⟩ :=
    exists_orderIso_of_strictTotal X ltX hXirr hXtrans hXtrich
  obtain ⟨fY, hfYinj, hfYmem, hfYmono⟩ :=
    exists_orderIso_of_strictTotal Y ltY hYirr hYtrans hYtrich
  have hkX : #X / 2 < #X := Nat.div_lt_self (card_pos.2 hX) (by norm_num)
  have hkY : #Y / 2 < #Y := Nat.div_lt_self (card_pos.2 hY) (by norm_num)
  let iMid : Fin #X := ⟨#X / 2, hkX⟩
  let jMid : Fin #Y := ⟨#Y / 2, hkY⟩
  by_cases hmid : (fX iMid, fY jMid) ∈ T₀
  · let I : Finset (Fin #X) := univ.filter fun i => i.val ≤ #X / 2
    let J : Finset (Fin #Y) := univ.filter fun j => j.val ≤ #Y / 2
    refine ⟨true, I.image fX, J.image fY, ?_, ?_, ?_, ?_, ?_⟩
    · exact image_subset_iff.2 fun i _ => hfXmem i
    · exact image_subset_iff.2 fun j _ => hfYmem j
    · rw [card_image_of_injective _ hfXinj, card_fin_filter_le #X (#X / 2) hkX]
      omega
    · rw [card_image_of_injective _ hfYinj, card_fin_filter_le #Y (#Y / 2) hkY]
      omega
    · intro p hp
      simp only [mem_product, mem_image] at hp
      rcases hp with ⟨⟨i, hi, hix⟩, ⟨j, hj, hjy⟩⟩
      simp only [I, mem_filter, mem_univ, true_and] at hi
      simp only [J, mem_filter, mem_univ, true_and] at hj
      have hi' : i ≤ iMid := hi
      have hj' : j ≤ jMid := hj
      have hxy : p = (fX i, fY j) := Prod.ext hix.symm hjy.symm
      rw [hxy]
      have h1 : (fX i, fY jMid) ∈ T₀ := by
        rcases lt_or_eq_of_le hi' with hlt | rfl
        · exact hXdown (fX i) (hfXmem i) (fX iMid) (hfXmem iMid) (fY jMid) (hfYmem jMid)
            (hfXmono i iMid hlt) hmid
        · exact hmid
      rcases lt_or_eq_of_le hj' with hlt | rfl
      · exact hYdown (fX i) (hfXmem i) (fY j) (hfYmem j) (fY jMid) (hfYmem jMid)
          (hfYmono j jMid hlt) h1
      · exact h1
  · let I : Finset (Fin #X) := univ.filter fun i => #X / 2 ≤ i.val
    let J : Finset (Fin #Y) := univ.filter fun j => #Y / 2 ≤ j.val
    refine ⟨false, I.image fX, J.image fY, ?_, ?_, ?_, ?_, ?_⟩
    · exact image_subset_iff.2 fun i _ => hfXmem i
    · exact image_subset_iff.2 fun j _ => hfYmem j
    · rw [card_image_of_injective _ hfXinj]
      have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin #X)))
        (p := fun i => #X / 2 ≤ i.val)
      have hnot : (univ.filter fun i : Fin #X => ¬ #X / 2 ≤ i.val) =
          univ.filter fun i : Fin #X => i.val < #X / 2 := by
        ext i
        simp [not_le]
      rw [hnot, card_fin_filter_lt #X (#X / 2) hkX.le, card_univ, Fintype.card_fin] at hpart
      change I.card + #X / 2 = #X at hpart
      omega
    · rw [card_image_of_injective _ hfYinj]
      have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin #Y)))
        (p := fun j => #Y / 2 ≤ j.val)
      have hnot : (univ.filter fun j : Fin #Y => ¬ #Y / 2 ≤ j.val) =
          univ.filter fun j : Fin #Y => j.val < #Y / 2 := by
        ext j
        simp [not_le]
      rw [hnot, card_fin_filter_lt #Y (#Y / 2) hkY.le, card_univ, Fintype.card_fin] at hpart
      change J.card + #Y / 2 = #Y at hpart
      omega
    · intro p hp
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [mem_product, mem_image] at hp
      rcases hp with ⟨⟨i, hi, hix⟩, ⟨j, hj, hjy⟩⟩
      simp only [I, mem_filter, mem_univ, true_and] at hi
      simp only [J, mem_filter, mem_univ, true_and] at hj
      have hi' : iMid ≤ i := hi
      have hj' : jMid ≤ j := hj
      have hxy : p = (fX i, fY j) := Prod.ext hix.symm hjy.symm
      rw [hxy]
      have hprod : (fX i, fY j) ∈ T₀ ∪ T₁ := hunion ▸ mem_product.2 ⟨hfXmem i, hfYmem j⟩
      rcases mem_union.1 hprod with hT | hT
      · exfalso
        apply hmid
        have h1 : (fX iMid, fY j) ∈ T₀ := by
          rcases lt_or_eq_of_le hi' with hlt | rfl
          · exact hXdown (fX iMid) (hfXmem iMid) (fX i) (hfXmem i) (fY j) (hfYmem j)
              (hfXmono iMid i hlt) hT
          · exact hT
        rcases lt_or_eq_of_le hj' with hlt | rfl
        · exact hYdown (fX iMid) (hfXmem iMid) (fY jMid) (hfYmem jMid) (fY j) (hfYmem j)
            (hfYmono jMid j hlt) h1
        · exact h1
      · exact hT

/-- **6×6 Counterexample** (`paper.md:539`): Taking `T₀ = {(x, y) ∈ [6] × [6] | x ≤ 1 ∨ y ≤ 1}`
and `T₁ = ([6] × [6]) \ T₀`, both `T₀` and `T₁` are triangles, `#T₁ = 16 < 20 = #T₀`, yet `T₀`
contains no `3 × 3` subrectangle. (Thus the proof sketch remark in `paper.md:539` to take the
larger `T_b` fails, whereas median splitting succeeds.) -/
theorem triangle_max_side_counterexample :
    let X : Finset (Fin 6) := univ
    let Y : Finset (Fin 6) := univ
    let T₀ : Finset (Fin 6 × Fin 6) := (X ×ˢ Y).filter fun p => p.1.val ≤ 1 ∨ p.2.val ≤ 1
    let T₁ : Finset (Fin 6 × Fin 6) := (X ×ˢ Y) \ T₀
    IsTriangle X Y T₀ ∧ IsTriangle X Y T₁ ∧ #T₁ < #T₀ ∧
      ¬ ∃ X' ⊆ X, ∃ Y' ⊆ Y, 3 ≤ #X' ∧ 3 ≤ #Y' ∧ X' ×ˢ Y' ⊆ T₀ := by
  intro X Y T₀ T₁
  have hT₀ : IsTriangle X Y T₀ := by
    refine ⟨filter_subset _ _, (· < ·), (· < ·),
      fun x _ => lt_irrefl x,
      fun x₁ _ x₂ _ x₃ _ => lt_trans,
      fun x₁ _ x₂ _ hne => lt_or_gt_of_ne hne,
      fun y _ => lt_irrefl y,
      fun y₁ _ y₂ _ y₃ _ => lt_trans,
      fun y₁ _ y₂ _ hne => lt_or_gt_of_ne hne,
      ?_, ?_⟩
    · intro x₁ hx₁ x₂ _ y hy hlt h2
      simp only [T₀, mem_filter, mem_product] at h2 ⊢
      refine ⟨⟨hx₁, hy⟩, ?_⟩
      rcases h2.2 with hx₂ | hy'
      · exact Or.inl (le_trans (Nat.le_of_lt hlt) hx₂)
      · exact Or.inr hy'
    · intro x hx y₁ hy₁ y₂ _ hlt h2
      simp only [T₀, mem_filter, mem_product] at h2 ⊢
      refine ⟨⟨hx, hy₁⟩, ?_⟩
      rcases h2.2 with hx' | hy₂
      · exact Or.inl hx'
      · exact Or.inr (le_trans (Nat.le_of_lt hlt) hy₂)
  refine ⟨hT₀, isTriangle_sdiff hT₀, ?_, ?_⟩
  · decide
  · rintro ⟨X', _, Y', _, hX', hY', hrect⟩
    have hXbig : ∃ x ∈ X', 2 ≤ x.val := by
      by_contra hcon
      push Not at hcon
      have hsub : X' ⊆ {0, 1} := fun x hx => by
        have := hcon x hx
        fin_cases x <;> simp_all
      have := card_le_card hsub
      have h01 : ({0, 1} : Finset (Fin 6)).card = 2 := by decide
      omega
    have hYbig : ∃ y ∈ Y', 2 ≤ y.val := by
      by_contra hcon
      push Not at hcon
      have hsub : Y' ⊆ {0, 1} := fun y hy => by
        have := hcon y hy
        fin_cases y <;> simp_all
      have := card_le_card hsub
      have h01 : ({0, 1} : Finset (Fin 6)).card = 2 := by decide
      omega
    obtain ⟨x, hx, hx2⟩ := hXbig
    obtain ⟨y, hy, hy2⟩ := hYbig
    have hmem := hrect (mk_mem_product hx hy)
    simp only [T₀, mem_filter] at hmem
    rcases hmem.2 with hx1 | hy1 <;> omega

end Papers.lipics_itcs_2022_104
