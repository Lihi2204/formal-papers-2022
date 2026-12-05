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

public import Papers.lipics_itcs_2022_104.Defs
public import Papers.lipics_itcs_2022_104.RectanglePartition
public import Papers.lipics_itcs_2022_104.SunflowersAndCNF

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2022_104.ProtocolBasics

/-!
# Good-Piece Lemma and Master Simulation (Algorithm 2)

This module formalizes Lemma 17 (existence of a good piece in the density-restoring rectangle
partition) and Algorithm 2 (the master simulation of a real communication protocol by a
deterministic decision tree, together with its general and nice-search-problem specializations)
from Lovett–Meka–Mertz–Pitassi–Zhang, *Lifting with Sunflowers* (ITCS 2022), under standard Lean
axioms.

## Main definitions

* `Papers.«lipics-itcs-2022-104».SimInv`: loop invariant maintained at step `t` of Algorithm 2.
* `Papers.«lipics-itcs-2022-104».queryCoords`: decision-tree gadget querying a list of coordinates.

## Main results

* `Papers.«lipics-itcs-2022-104».card_le_pow_of_fixed`,
  `Papers.«lipics-itcs-2022-104».setDeficiency_nonneg_of_fixed`: nonnegativity of `setDeficiency`
  for sets fixed on `fixCoords ρ`.
* `Papers.«lipics-itcs-2022-104».fixCoords_add_piece_I_le_div`,
  `Papers.«lipics-itcs-2022-104».fixCoords_add_piece_I_le_d`: upper bounds on
  `#(fixCoords ρ) + #q.I` for every piece `q ∈ L`.
* `Papers.«lipics-itcs-2022-104».lemma17_good_piece`: **Lemma 17** (`paper.md:358`), existence of
  a good piece `q ∈ L` whose Phase II parts all satisfy `|Y^{q,β}| ≥ |Y₁| / m^{|q.I|}`.
* `Papers.«lipics-itcs-2022-104».eval_queryCoords`,
  `Papers.«lipics-itcs-2022-104».depth_queryCoords_add_le`: evaluation and depth bounds for
  `queryCoords`.
* `Papers.«lipics-itcs-2022-104».master_simulation_of_leaf`: **Algorithm 2** (`paper.md:400–457`)
  parameterized by a leaf solver.
* `Papers.«lipics-itcs-2022-104».master_simulation_general`: general lifting simulation using
  Lemma 12 (`lemma12_full_range`).
* `Papers.«lipics-itcs-2022-104».master_simulation_nice`: small-`d` lifting simulation for nice
  search problems using Lemma 21 (`lemma21_d_full_range`).
-/

public section

namespace Papers.lipics_itcs_2022_104

open Finset

/-! ### Arithmetic and Cardinality Helpers -/

private theorem two_rpow_mul_logb {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    (2 : ℝ) ^ (c * Real.logb 2 (m : ℝ)) = (m : ℝ) ^ c := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hm0]

private theorem two_rpow_nat_mul_logb {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 (m : ℝ)) = (m : ℝ) ^ k := by
  rw [two_rpow_mul_logb hm (k : ℝ), Real.rpow_natCast]

private theorem one_le_logb_two_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
  rw [show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one one_lt_two).symm]
  exact Real.logb_le_logb_of_le one_lt_two zero_lt_two (by exact_mod_cast hm)

private theorem emptyRestriction_apply (n : ℕ) (i : Fin n) :
    emptyRestriction n i = none := rfl

private theorem hasBlockwiseMinEntropy_eq_isDense {n m : ℕ} {h : ℝ} {F : Finset (Fin n)}
    {X : Finset (Fin n → Fin m)} :
    HasBlockwiseMinEntropy h F X ↔ Cslib.Communication.Lifting.IsDense ((2 : ℝ) ^ h) F X :=
  Iff.rfl

private theorem setDeficiency_eq {n : ℕ} (m : ℕ) (F : Finset (Fin n))
    (X : Finset (Fin n → Fin m)) :
    setDeficiency m F X = (#F : ℝ) * Real.logb 2 (m : ℝ) - Real.logb 2 (#X : ℝ) := rfl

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

private theorem liftSearch_iff {n m : ℕ} {O : Type*} {f : (Fin n → Bool) → O → Prop}
    {x : Fin n → Fin m} {y : Fin n → Fin m → Bool} {o : O} :
    liftSearch (m := m) f x y o ↔ f (indGadget x y) o := Iff.rfl

private theorem indGadget_apply {n m : ℕ} (x : Fin n → Fin m) (y : Fin n → Fin m → Bool)
    (i : Fin n) : indGadget x y i = y i (x i) := rfl

private theorem run_branch_of_le {X Y O : Type*} (A : X → ℝ) (B : Y → ℝ)
    (pGe pLt : RealProtocol X Y O) {x : X} {y : Y} (h : B y ≤ A x) :
    (RealProtocol.branch A B pGe pLt).run x y = pGe.run x y := by
  change @ite _ (B y ≤ A x) (Classical.propDecidable _) (pGe.run x y) (pLt.run x y) = _
  exact ite_eq_left_iff.mpr fun hnot => absurd h hnot

private theorem run_branch_of_lt {X Y O : Type*} (A : X → ℝ) (B : Y → ℝ)
    (pGe pLt : RealProtocol X Y O) {x : X} {y : Y} (h : A x < B y) :
    (RealProtocol.branch A B pGe pLt).run x y = pLt.run x y := by
  change @ite _ (B y ≤ A x) (Classical.propDecidable _) (pGe.run x y) (pLt.run x y) = _
  exact ite_eq_right_iff.mpr fun hle => absurd h (not_lt.mpr hle)

/-- If every pair of inputs in `X` agrees on `fixCoords ρ`, then `#X ≤ m ^ #(freeCoords ρ)`. -/
theorem card_le_pow_of_fixed {n m : ℕ} {ρ : Restriction n}
    {X : Finset (Fin n → Fin m)}
    (hFix : ∀ x ∈ X, ∀ x' ∈ X, ∀ i ∈ fixCoords ρ, x i = x' i) :
    #X ≤ m ^ #(freeCoords ρ) := by
  let restr : (Fin n → Fin m) → ({i : Fin n // i ∈ freeCoords ρ} → Fin m) :=
    fun x i => x i.1
  have hinj : Set.InjOn restr (X : Set (Fin n → Fin m)) := by
    intro x hx x' hx' heq
    funext i
    by_cases hi : i ∈ fixCoords ρ
    · exact hFix x hx x' hx' i hi
    · have hfree : i ∈ freeCoords ρ := by
        change i ∈ (fixCoords ρ)ᶜ
        exact mem_compl.mpr hi
      exact congr_fun heq ⟨i, hfree⟩
  have hle : #X ≤ #(Finset.univ : Finset ({i : Fin n // i ∈ freeCoords ρ} → Fin m)) :=
    card_le_card_of_injOn restr (fun _ _ => mem_univ _) hinj
  rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hle
  exact hle

/-- Nonnegativity of `setDeficiency m (freeCoords ρ) X` whenever `X` is nonempty and fixed on
`fixCoords ρ`. -/
theorem setDeficiency_nonneg_of_fixed {n m : ℕ} {ρ : Restriction n}
    {X : Finset (Fin n → Fin m)} (hXne : X.Nonempty)
    (hFix : ∀ x ∈ X, ∀ x' ∈ X, ∀ i ∈ fixCoords ρ, x i = x' i) :
    0 ≤ setDeficiency m (freeCoords ρ) X := by
  have hXpos : (0 : ℝ) < (#X : ℝ) := by exact_mod_cast card_pos.2 hXne
  have hcard : (#X : ℝ) ≤ (m : ℝ) ^ #(freeCoords ρ) := by
    exact_mod_cast card_le_pow_of_fixed hFix
  have hlog : Real.logb 2 (#X : ℝ) ≤ Real.logb 2 ((m : ℝ) ^ #(freeCoords ρ)) :=
    Real.logb_le_logb_of_le one_lt_two hXpos hcard
  rw [Real.logb_pow] at hlog
  change 0 ≤ (#(freeCoords ρ) : ℝ) * Real.logb 2 (m : ℝ) - Real.logb 2 (#X : ℝ)
  linarith

/-! ### Section 1: Piece Size Bounds and Lemma 17 (`paper.md:358`) -/

private theorem card_fixCoords_pieceRestriction {n m : ℕ} {τ : ℝ} {ρ : Restriction n}
    {X : Finset (Fin n → Fin m)} {L : List (Cslib.Communication.Lifting.Piece n m)}
    (hL : Cslib.Communication.Lifting.IsPartition τ (freeCoords ρ) X L)
    {q : Cslib.Communication.Lifting.Piece n m} (hq : q ∈ L) (β : Fin n → Bool) :
    #(fixCoords (pieceRestriction ρ q β)) = #(fixCoords ρ) + #q.I := by
  rw [fixCoords_pieceRestriction]
  refine card_union_of_disjoint ?_
  rw [disjoint_left]
  intro i hi hiI
  have hfree := hL.I_subset q hq hiI
  change i ∈ (fixCoords ρ)ᶜ at hfree
  exact (mem_compl.mp hfree) hi

/-- From Claim 16 and nonnegativity of `setDeficiency`, every piece `q ∈ L` satisfies
`#(fixCoords ρ) + #q.I ≤ 2 * (t + 1) / (δ * log₂ m)`. -/
theorem fixCoords_add_piece_I_le_div {n m t : ℕ} {δ : ℝ} {ρ : Restriction n}
    {X₁ : Finset (Fin n → Fin m)} {L : List (Cslib.Communication.Lifting.Piece n m)}
    (hm : 2 ≤ m) (hδ0 : 0 < δ) (hX₁ne : X₁.Nonempty)
    (hL : Cslib.Communication.Lifting.IsPartition
      ((2 : ℝ) ^ ((1 - δ) * Real.logb 2 (m : ℝ))) (freeCoords ρ) X₁ L)
    (hFix : ∀ x ∈ X₁, ∀ x' ∈ X₁, ∀ i ∈ fixCoords ρ, x i = x' i)
    (hDef : setDeficiency m (freeCoords ρ) X₁ ≤
      2 * (t : ℝ) + 1 - δ * (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ))
    {q : Cslib.Communication.Lifting.Piece n m} (hq : q ∈ L) :
    (#(fixCoords ρ) : ℝ) + (#q.I : ℝ) ≤
      2 * ((t : ℝ) + 1) / (δ * Real.logb 2 (m : ℝ)) := by
  have hlogm : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := one_le_logb_two_of_two_le hm
  have hden : 0 < δ * Real.logb 2 (m : ℝ) := mul_pos hδ0 (by linarith)
  let β0 : Fin n → Bool := fun _ => false
  have hPne : q.P.Nonempty := piece_nonempty_of_isPartition hL hX₁ne hq
  have hPfix := (claim14_rectPartition_fixed (Y := ∅) hL hq β0).2.1 hFix
  have hDefNonneg : 0 ≤ setDeficiency m (freeCoords (pieceRestriction ρ q β0)) q.P :=
    setDeficiency_nonneg_of_fixed hPne hPfix
  have hClaim16 := claim16_rectPartition_deficiency hL hX₁ne hq β0
  rw [le_div_iff₀ hden]
  nlinarith

/-- Under `t + 1 ≤ (1/4) * δ * log₂(m) * d`, every piece `q ∈ L` satisfies
`#(fixCoords ρ) + #q.I ≤ d` (in fact `≤ d / 2`). -/
theorem fixCoords_add_piece_I_le_d {n m t : ℕ} {δ d : ℝ} {ρ : Restriction n}
    {X₁ : Finset (Fin n → Fin m)} {L : List (Cslib.Communication.Lifting.Piece n m)}
    (hm : 2 ≤ m) (hδ0 : 0 < δ) (hd : 1 ≤ d)
    (ht : (t : ℝ) + 1 ≤ (1 / 4 : ℝ) * δ * Real.logb 2 (m : ℝ) * d)
    (hX₁ne : X₁.Nonempty)
    (hL : Cslib.Communication.Lifting.IsPartition
      ((2 : ℝ) ^ ((1 - δ) * Real.logb 2 (m : ℝ))) (freeCoords ρ) X₁ L)
    (hFix : ∀ x ∈ X₁, ∀ x' ∈ X₁, ∀ i ∈ fixCoords ρ, x i = x' i)
    (hDef : setDeficiency m (freeCoords ρ) X₁ ≤
      2 * (t : ℝ) + 1 - δ * (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ))
    {q : Cslib.Communication.Lifting.Piece n m} (hq : q ∈ L) :
    (#(fixCoords ρ) : ℝ) + (#q.I : ℝ) ≤ d := by
  have hlogm : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := one_le_logb_two_of_two_le hm
  have hden : 0 < δ * Real.logb 2 (m : ℝ) := mul_pos hδ0 (by linarith)
  have hdiv := fixCoords_add_piece_I_le_div hm hδ0 hX₁ne hL hFix hDef hq
  have hhalf : 2 * ((t : ℝ) + 1) / (δ * Real.logb 2 (m : ℝ)) ≤ (1 / 2 : ℝ) * d := by
    rw [div_le_iff₀ hden]
    linarith
  linarith

private theorem lemma17_good_piece_of_s {n m t s : ℕ} {δ d : ℝ} {ρ : Restriction n}
    {X₁ : Finset (Fin n → Fin m)} {Y₁ : Finset (Fin n → Fin m → Bool)}
    {L : List (Cslib.Communication.Lifting.Piece n m)}
    (hm : 2 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδm : 3 ≤ δ * Real.logb 2 (m : ℝ))
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hsGe : min (Nat.floor d) n ≤ s)
    (ht : (t : ℝ) + 1 ≤ (1 / 4 : ℝ) * δ * Real.logb 2 (m : ℝ) * d)
    (hX₁ne : X₁.Nonempty) (hY₁ne : Y₁.Nonempty)
    (hL : Cslib.Communication.Lifting.IsPartition
      ((2 : ℝ) ^ ((1 - δ) * Real.logb 2 (m : ℝ))) (freeCoords ρ) X₁ L)
    (hEnt : HasBlockwiseMinEntropy ((1 - δ) * Real.logb 2 (m : ℝ) - 1) (freeCoords ρ) X₁)
    (hY₁ : (2 : ℝ) ^ ((m * n : ℝ) - (t : ℝ) - 1 -
      (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ)) ≤ (#Y₁ : ℝ))
    (hFix : ∀ x ∈ X₁, ∀ x' ∈ X₁, ∀ i ∈ fixCoords ρ, x i = x' i)
    (hDef : setDeficiency m (freeCoords ρ) X₁ ≤
      2 * (t : ℝ) + 1 - δ * (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ))
    (hParam : K_sun_logb * (2 : ℝ) ^ (2 : ℝ) *
      (Real.logb 2 (s : ℝ) + 2 * d * Real.logb 2 (m : ℝ)) ≤ (m : ℝ) ^ (1 - δ)) :
    ∃ q ∈ L, ∀ β : Fin n → Bool,
      (#Y₁ : ℝ) / (m : ℝ) ^ #q.I ≤ (#(phaseIIPart Y₁ q β) : ℝ) := by
  classical
  by_contra hNo
  push Not at hNo
  let βq : Cslib.Communication.Lifting.Piece n m → Fin n → Bool := fun q =>
    if hq : q ∈ L then (hNo q hq).choose else fun _ => false
  have hbad : ∀ q ∈ L, (#(phaseIIPart Y₁ q (βq q)) : ℝ) < (#Y₁ : ℝ) / (m : ℝ) ^ #q.I := by
    intro q hq
    simp only [βq, hq, ↓reduceDIte]
    exact (hNo q hq).choose_spec
  have hLrpow := isPartition_rpow_of_two_rpow (by omega) hL
  have hBadLt := card_badY_lt_half_of_logb hm hδm hLrpow hX₁ne hY₁ne βq hbad
  let Yneq : Finset (Fin n → Fin m → Bool) :=
    Y₁.filter fun y => ¬ ∃ q ∈ L, y ∈ phaseIIPart Y₁ q (βq q)
  have hYsplit : (#(Y₁.filter fun y => ∃ q ∈ L, y ∈ phaseIIPart Y₁ q (βq q)) : ℝ) +
      (#Yneq : ℝ) = (#Y₁ : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not
      (s := Y₁) (p := fun y => ∃ q ∈ L, y ∈ phaseIIPart Y₁ q (βq q))
  have hlogm : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := one_le_logb_two_of_two_le hm
  have hDef0 : 0 ≤ setDeficiency m (freeCoords ρ) X₁ :=
    setDeficiency_nonneg_of_fixed hX₁ne hFix
  have hFixLog : (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ) ≤
      (1 / 2 : ℝ) * d * Real.logb 2 (m : ℝ) := by
    have h1 : δ * ((#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ)) ≤
        δ * ((1 / 2 : ℝ) * d * Real.logb 2 (m : ℝ)) := by nlinarith
    exact le_of_mul_le_mul_left h1 hδ0
  have hExpLe : (t : ℝ) + 2 + (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ) ≤
      2 * d * Real.logb 2 (m : ℝ) := by
    have htLe : (t : ℝ) + 1 ≤ (1 / 4 : ℝ) * d * Real.logb 2 (m : ℝ) := by
      have h1 : (1 / 4 : ℝ) * δ * Real.logb 2 (m : ℝ) * d ≤
          (1 / 4 : ℝ) * 1 * Real.logb 2 (m : ℝ) * d := by nlinarith
      linarith
    nlinarith
  have hYneqBound : (2 : ℝ) ^ ((m * n : ℝ) - 2 * d * Real.logb 2 (m : ℝ)) < (#Yneq : ℝ) := by
    have hPow1 : (2 : ℝ) ^ ((m * n : ℝ) - 2 * d * Real.logb 2 (m : ℝ)) ≤
        (2 : ℝ) ^ ((m * n : ℝ) - (t : ℝ) - 2 - (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have hPow2 :
        (2 : ℝ) ^ ((m * n : ℝ) - (t : ℝ) - 2 - (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ)) =
        (2 : ℝ) ^ ((m * n : ℝ) - (t : ℝ) - 1 - (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ)) / 2 := by
      rw [show (m * n : ℝ) - (t : ℝ) - 2 - (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ) =
          ((m * n : ℝ) - (t : ℝ) - 1 - (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ)) - 1 by ring,
        Real.rpow_sub zero_lt_two, Real.rpow_one]
    linarith
  let X' : Finset (Fin n → Fin m) := L.toFinset.biUnion (·.P)
  have hX'sub : X' ⊆ X₁ := by
    intro x hx
    obtain ⟨q, hqL, hxq⟩ := mem_biUnion.mp hx
    exact hL.subset q (List.mem_toFinset.mp hqL) hxq
  have hSumLe : (L.map fun q => (#q.P : ℝ)).sum ≤ (#X' : ℝ) := by
    refine Cslib.Communication.Lifting.sum_card_le_of_pairwise (fun q hq x hx => ?_) hL.pairwise
    exact mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq, hx⟩
  have hX'card : (#X₁ : ℝ) ≤ 2 * (#X' : ℝ) := by linarith [hL.cover]
  have hX'ne : X'.Nonempty := by
    have hX₁pos : (0 : ℝ) < (#X₁ : ℝ) := by exact_mod_cast card_pos.2 hX₁ne
    have hX'pos : (0 : ℝ) < (#X' : ℝ) := by linarith
    exact card_pos.mp (by exact_mod_cast hX'pos)
  have hEnt' : HasBlockwiseMinEntropy ((1 - δ) * Real.logb 2 (m : ℝ) - 2) (freeCoords ρ) X' := by
    have hDense := Cslib.Communication.Lifting.IsDense.of_subset hEnt
      (Real.rpow_nonneg zero_le_two _) (by norm_num : (1 : ℝ) ≤ 2) hX'sub hX'card
    have hPowEq : (2 : ℝ) ^ ((1 - δ) * Real.logb 2 (m : ℝ) - 1) / 2 =
        (2 : ℝ) ^ ((1 - δ) * Real.logb 2 (m : ℝ) - 2) := by
      have h := Real.rpow_sub zero_lt_two ((1 - δ) * Real.logb 2 (m : ℝ) - 1) 1
      rw [Real.rpow_one] at h
      rw [← h]
      congr 1
      ring
    rw [hasBlockwiseMinEntropy_eq_isDense, ← hPowEq]
    exact hDense
  let κ : ℝ := (2 : ℝ) ^ (-(2 * d * Real.logb 2 (m : ℝ)))
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos zero_lt_two _
  have hκ1 : κ ≤ 1 / 2 := by
    have hExp : -(2 * d * Real.logb 2 (m : ℝ)) ≤ -1 := by nlinarith
    calc κ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hExp
      _ = 1 / 2 := by norm_num
  have hH : K_sun * Real.log ((s : ℝ) / κ) ≤
      (2 : ℝ) ^ ((1 - δ) * Real.logb 2 (m : ℝ) - 2) := by
    have hsPos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    rw [K_sun_mul_log, Real.logb_div hsPos.ne' hκ0.ne']
    have hLogκ : Real.logb 2 κ = -(2 * d * Real.logb 2 (m : ℝ)) :=
      Real.logb_rpow zero_lt_two (by norm_num)
    rw [hLogκ, sub_neg_eq_add]
    have hPowM : (2 : ℝ) ^ ((1 - δ) * Real.logb 2 (m : ℝ) - 2) =
        (m : ℝ) ^ (1 - δ) / (2 : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_sub zero_lt_two, two_rpow_mul_logb (by omega) (1 - δ)]
    rw [hPowM, le_div_iff₀ (Real.rpow_pos_of_pos zero_lt_two (2 : ℝ))]
    calc K_sun_logb * (Real.logb 2 (s : ℝ) + 2 * d * Real.logb 2 (m : ℝ)) * (2 : ℝ) ^ (2 : ℝ)
        = K_sun_logb * (2 : ℝ) ^ (2 : ℝ) *
            (Real.logb 2 (s : ℝ) + 2 * d * Real.logb 2 (m : ℝ)) := by ring
      _ ≤ (m : ℝ) ^ (1 - δ) := hParam
  have hYκ : κ * (2 : ℝ) ^ (m * n) < (#Yneq : ℝ) := by
    have hEq : κ * (2 : ℝ) ^ (m * n) =
        (2 : ℝ) ^ ((m * n : ℝ) - 2 * d * Real.logb 2 (m : ℝ)) := by
      dsimp only [κ]
      rw [← Real.rpow_natCast (2 : ℝ) (m * n), ← Real.rpow_add zero_lt_two]
      push_cast
      ring_nf
    rwa [hEq]
  obtain ⟨x, hxX', hxFull⟩ := fullRange_master hX'ne hEnt' hs hκ0 hκ1 hH hYκ
  obtain ⟨q, hqL', hxq⟩ := mem_biUnion.mp hxX'
  have hqL : q ∈ L := List.mem_toFinset.mp hqL'
  have hqIsub : q.I ⊆ freeCoords ρ := hL.I_subset q hqL
  have hqIcard : #q.I ≤ s := by
    have hqId : (#q.I : ℝ) ≤ d := by
      have h := fixCoords_add_piece_I_le_d hm hδ0 hd ht hX₁ne hL hFix hDef hqL
      linarith [Nat.cast_nonneg (α := ℝ) #(fixCoords ρ)]
    have hqIfloor : #q.I ≤ Nat.floor d := Nat.le_floor hqId
    have hqIn : #q.I ≤ n := (card_le_univ q.I).trans_eq (Fintype.card_fin n)
    exact (le_min hqIfloor hqIn).trans hsGe
  obtain ⟨y, hyYneq, hyMatch⟩ := hxFull q.I hqIsub hqIcard (βq q)
  obtain ⟨hyY₁, hyNotBad⟩ := mem_filter.mp hyYneq
  apply hyNotBad
  refine ⟨q, hqL, mem_phaseIIPart.mpr ⟨hyY₁, fun i hi => ?_⟩⟩
  rw [← hL.fixed q hqL x hxq i hi]
  exact hyMatch i hi

/-- **Lemma 17** (`paper.md:358`): under the parameters of Algorithm 2, the density-restoring
partition `L` of `X₁` contains a good piece `q ∈ L` such that for every `β : Fin n → Bool`,
`|Y₁^{q, β}| ≥ |Y₁| / m^{|q.I|}`. -/
theorem lemma17_good_piece {n m t : ℕ} {δ d : ℝ} {ρ : Restriction n}
    {X₁ : Finset (Fin n → Fin m)} {Y₁ : Finset (Fin n → Fin m → Bool)}
    {L : List (Cslib.Communication.Lifting.Piece n m)}
    (hm : 2 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδm : 3 ≤ δ * Real.logb 2 (m : ℝ))
    (hd : 1 ≤ d)
    (ht : (t : ℝ) + 1 ≤ (1 / 4 : ℝ) * δ * Real.logb 2 (m : ℝ) * d)
    (hX₁ne : X₁.Nonempty) (hY₁ne : Y₁.Nonempty)
    (hL : Cslib.Communication.Lifting.IsPartition
      ((2 : ℝ) ^ ((1 - δ) * Real.logb 2 (m : ℝ))) (freeCoords ρ) X₁ L)
    (hEnt : HasBlockwiseMinEntropy ((1 - δ) * Real.logb 2 (m : ℝ) - 1) (freeCoords ρ) X₁)
    (hY₁ : (2 : ℝ) ^ ((m * n : ℝ) - (t : ℝ) - 1 -
      (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ)) ≤ (#Y₁ : ℝ))
    (hFix : ∀ x ∈ X₁, ∀ x' ∈ X₁, ∀ i ∈ fixCoords ρ, x i = x' i)
    (hDef : setDeficiency m (freeCoords ρ) X₁ ≤
      2 * (t : ℝ) + 1 - δ * (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ))
    (hParam : K_sun_logb * (2 : ℝ) ^ (2 : ℝ) *
      (Real.logb 2 ((max (Nat.floor d) 1 : ℕ) : ℝ) + 2 * d * Real.logb 2 (m : ℝ)) ≤
      (m : ℝ) ^ (1 - δ)) :
    ∃ q ∈ L, ∀ β : Fin n → Bool,
      (#Y₁ : ℝ) / (m : ℝ) ^ #q.I ≤ (#(phaseIIPart Y₁ q β) : ℝ) :=
  lemma17_good_piece_of_s hm hδ0 hδ1 hδm hd (le_max_right _ 1)
    ((min_le_left _ _).trans (le_max_left _ 1)) ht hX₁ne hY₁ne hL hEnt hY₁ hFix hDef hParam

/-! ### Section 2: `queryCoords` Decision-Tree Gadget -/

/-- Sequentially query all coordinates in `ls`, recording the observed bits into `acc`, and then
run the continuation decision tree `cont` on the updated assignment. -/
@[expose] def queryCoords {n : ℕ} {O : Type*} :
    List (Fin n) → (Fin n → Bool) → ((Fin n → Bool) → Cslib.DecisionTree (Fin n) O) →
    Cslib.DecisionTree (Fin n) O
  | [], acc, cont => cont acc
  | i :: ls, acc, cont =>
      .node i
        (queryCoords ls (Function.update acc i false) cont)
        (queryCoords ls (Function.update acc i true) cont)

/-- Evaluating `queryCoords ls acc cont` on `z` evaluates `cont` at the assignment that agrees
with `z` on `ls` and with `acc` outside `ls`. -/
theorem eval_queryCoords {n : ℕ} {O : Type*} (ls : List (Fin n)) (acc : Fin n → Bool)
    (cont : (Fin n → Bool) → Cslib.DecisionTree (Fin n) O) (z : Fin n → Bool) :
    (queryCoords ls acc cont).eval z =
      (cont fun i => if i ∈ ls then z i else acc i).eval z := by
  induction ls generalizing acc with
  | nil => simp [queryCoords]
  | cons i ls ih =>
    simp only [queryCoords, Cslib.DecisionTree.eval_node]
    cases hz : z i
    · simp only [Bool.cond_false, ih]
      congr 2
      funext j
      by_cases hj : j ∈ ls <;> by_cases hji : j = i <;> simp [hj, hji, hz]
    · simp only [Bool.cond_true, ih]
      congr 2
      funext j
      by_cases hj : j ∈ ls <;> by_cases hji : j = i <;> simp [hj, hji, hz]

/-- Natural-number depth bound for `queryCoords`. -/
theorem depth_queryCoords_add_le {n : ℕ} {O : Type*} (ls : List (Fin n)) (acc : Fin n → Bool)
    (cont : (Fin n → Bool) → Cslib.DecisionTree (Fin n) O) {k : ℕ}
    (hcont : ∀ β, (cont β).depth ≤ k) :
    (queryCoords ls acc cont).depth ≤ ls.length + k := by
  induction ls generalizing acc with
  | nil => simpa [queryCoords] using hcont acc
  | cons i ls ih =>
    simp only [queryCoords, Cslib.DecisionTree.depth_node, List.length_cons]
    have h0 := ih (Function.update acc i false)
    have h1 := ih (Function.update acc i true)
    omega

private theorem depth_queryCoords_le_real {n : ℕ} {O : Type*} (ls : List (Fin n))
    (acc : Fin n → Bool) (cont : (Fin n → Bool) → Cslib.DecisionTree (Fin n) O) {R : ℝ}
    (hcont : ∀ β, ((cont β).depth : ℝ) ≤ R) :
    ((queryCoords ls acc cont).depth : ℝ) ≤ (ls.length : ℝ) + R := by
  induction ls generalizing acc with
  | nil => simpa [queryCoords] using hcont acc
  | cons i ls ih =>
    simp only [queryCoords, Cslib.DecisionTree.depth_node, List.length_cons, Nat.cast_add,
      Nat.cast_one, Nat.cast_max]
    have h0 := ih (Function.update acc i false)
    have h1 := ih (Function.update acc i true)
    have hmax : max (((queryCoords ls (Function.update acc i false) cont).depth : ℝ))
        (((queryCoords ls (Function.update acc i true) cont).depth : ℝ)) ≤
        (ls.length : ℝ) + R := max_le h0 h1
    linarith

/-! ### Section 3: Algorithm 2 Invariants and Master Simulation (`paper.md:400–457`) -/

/-- Simulation invariant maintained at step `t` of Algorithm 2 (`paper.md:400–457`):
`X × Y` is nonempty, `IND(X, Y)` agrees with `ρ`, `X` is fixed on `fixCoords ρ` and has
blockwise min-entropy `(1 - δ) log₂ m` on `freeCoords ρ`,
`|Y| ≥ 2^{m n - t - |fix(ρ)| log₂ m}`, and
`setDeficiency m (freeCoords ρ) X ≤ 2 t - δ |fix(ρ)| log₂ m`. -/
@[ext] structure SimInv {n : ℕ} (m : ℕ) (δ : ℝ) (t : ℕ) (ρ : Restriction n)
    (X : Finset (Fin n → Fin m)) (Y : Finset (Fin n → Fin m → Bool)) : Prop where
  X_nonempty : X.Nonempty
  Y_nonempty : Y.Nonempty
  ind_fixed : ∀ x ∈ X, ∀ y ∈ Y, ∀ i b, ρ i = some b → y i (x i) = b
  X_fixed : ∀ x ∈ X, ∀ x' ∈ X, ∀ i ∈ fixCoords ρ, x i = x' i
  X_dense : HasBlockwiseMinEntropy ((1 - δ) * Real.logb 2 (m : ℝ)) (freeCoords ρ) X
  Y_large : (2 : ℝ) ^ ((m * n : ℝ) - (t : ℝ) -
    (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ)) ≤ (#Y : ℝ)
  X_def : setDeficiency m (freeCoords ρ) X ≤
    2 * (t : ℝ) - δ * (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ)

/-- Initial simulation invariant at `t = 0`, `ρ = emptyRestriction n`, `X = univ`, `Y = univ`. -/
theorem SimInv.init {n m : ℕ} {δ : ℝ} (hm : 2 ≤ m) (hδ0 : 0 < δ) :
    SimInv m δ 0 (emptyRestriction n) Finset.univ Finset.univ := by
  have hm1 : 1 ≤ m := by omega
  have hmGe1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  refine ⟨univ_nonempty, univ_nonempty, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ i b hρ
    rw [emptyRestriction_apply] at hρ
    cases hρ
  · intro _ _ _ _ i hi
    simp at hi
  · rw [freeCoords_emptyRestriction, hasBlockwiseMinEntropy_eq_isDense,
      two_rpow_mul_logb hm1 (1 - δ)]
    refine Cslib.Communication.Lifting.isDense_univ (by positivity) ?_ Finset.univ
    calc (m : ℝ) ^ (1 - δ) ≤ (m : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hmGe1 (by linarith)
      _ = (m : ℝ) := Real.rpow_one _
  · rw [fixCoords_emptyRestriction, card_empty, Nat.cast_zero, zero_mul, sub_zero, sub_zero,
      card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat,
      ← Real.rpow_natCast (2 : ℝ) (m * n), Nat.cast_mul]
  · rw [fixCoords_emptyRestriction, freeCoords_emptyRestriction, card_empty, Nat.cast_zero,
      setDeficiency_eq, card_univ, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_pow, Real.logb_pow]
    ring_nf
    exact le_rfl

/-- Any state satisfying `SimInv` has `#(fixCoords ρ) ≤ 2 * t / (δ * log₂ m)`. -/
theorem SimInv.fixCoords_card_le {n m t : ℕ} {δ : ℝ} {ρ : Restriction n}
    {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)}
    (hm : 2 ≤ m) (hδ0 : 0 < δ) (hInv : SimInv m δ t ρ X Y) :
    (#(fixCoords ρ) : ℝ) ≤ 2 * (t : ℝ) / (δ * Real.logb 2 (m : ℝ)) := by
  have hlogm : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := one_le_logb_two_of_two_le hm
  have hden : 0 < δ * Real.logb 2 (m : ℝ) := mul_pos hδ0 (by linarith)
  have hDef0 : 0 ≤ setDeficiency m (freeCoords ρ) X :=
    setDeficiency_nonneg_of_fixed hInv.X_nonempty hInv.X_fixed
  rw [le_div_iff₀ hden]
  nlinarith [hInv.X_def]

/-- Under `t ≤ (1/4) * δ * log₂(m) * d`, `SimInv` implies `|Y| > 2^{m n - 2 d log₂ m}`. -/
theorem SimInv.Y_gt_two_d {n m t : ℕ} {δ d : ℝ} {ρ : Restriction n}
    {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)}
    (hm : 2 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hd : 1 ≤ d)
    (ht : (t : ℝ) ≤ (1 / 4 : ℝ) * δ * Real.logb 2 (m : ℝ) * d)
    (hInv : SimInv m δ t ρ X Y) :
    (2 : ℝ) ^ ((m * n : ℝ) - 2 * d * Real.logb 2 (m : ℝ)) < (#Y : ℝ) := by
  have hlogm : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := one_le_logb_two_of_two_le hm
  have hDef0 : 0 ≤ setDeficiency m (freeCoords ρ) X :=
    setDeficiency_nonneg_of_fixed hInv.X_nonempty hInv.X_fixed
  have hFixLog : (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ) ≤
      (1 / 2 : ℝ) * d * Real.logb 2 (m : ℝ) := by
    have h1 : δ * ((#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ)) ≤
        δ * ((1 / 2 : ℝ) * d * Real.logb 2 (m : ℝ)) := by nlinarith [hInv.X_def]
    exact le_of_mul_le_mul_left h1 hδ0
  have htLe : (t : ℝ) ≤ (1 / 4 : ℝ) * d * Real.logb 2 (m : ℝ) := by
    have h1 : (1 / 4 : ℝ) * δ * Real.logb 2 (m : ℝ) * d ≤
        (1 / 4 : ℝ) * 1 * Real.logb 2 (m : ℝ) * d := by nlinarith
    linarith
  have hExpLt : (m * n : ℝ) - 2 * d * Real.logb 2 (m : ℝ) <
      (m * n : ℝ) - (t : ℝ) - (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ) := by
    have hPos : 0 < d * Real.logb 2 (m : ℝ) := by nlinarith
    linarith
  exact lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hExpLt) hInv.Y_large

/-- One induction step of Algorithm 2: transitioning from `SimInv m δ t ρ X Y` at a branch node
to `SimInv m δ (t + 1) (pieceRestriction ρ q β) q.P (phaseIIPart Y₁ q β)`. -/
private theorem simInv_step {n m t : ℕ} {δ : ℝ} {ρ : Restriction n}
    {X₁ : Finset (Fin n → Fin m)} {Y₁ : Finset (Fin n → Fin m → Bool)}
    {L : List (Cslib.Communication.Lifting.Piece n m)}
    (hm : 2 ≤ m) (hX₁ne : X₁.Nonempty) (hY₁ne : Y₁.Nonempty)
    (hX₁ind : ∀ x ∈ X₁, ∀ y ∈ Y₁, ∀ i b, ρ i = some b → y i (x i) = b)
    (hX₁fix : ∀ x ∈ X₁, ∀ x' ∈ X₁, ∀ i ∈ fixCoords ρ, x i = x' i)
    (hY₁large : (2 : ℝ) ^ ((m * n : ℝ) - (t : ℝ) - 1 -
      (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ)) ≤ (#Y₁ : ℝ))
    (hX₁def : setDeficiency m (freeCoords ρ) X₁ ≤
      2 * (t : ℝ) + 1 - δ * (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ))
    (hL : Cslib.Communication.Lifting.IsPartition
      ((2 : ℝ) ^ ((1 - δ) * Real.logb 2 (m : ℝ))) (freeCoords ρ) X₁ L)
    {q : Cslib.Communication.Lifting.Piece n m} (hq : q ∈ L) (β : Fin n → Bool)
    (hGood : (#Y₁ : ℝ) / (m : ℝ) ^ #q.I ≤ (#(phaseIIPart Y₁ q β) : ℝ)) :
    SimInv m δ (t + 1) (pieceRestriction ρ q β) q.P (phaseIIPart Y₁ q β) := by
  have hm1 : 1 ≤ m := by omega
  have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hY₁pos : (0 : ℝ) < (#Y₁ : ℝ) := by exact_mod_cast card_pos.2 hY₁ne
  have hY'ne : (phaseIIPart Y₁ q β).Nonempty := by
    have hpos : (0 : ℝ) < (#(phaseIIPart Y₁ q β) : ℝ) :=
      lt_of_lt_of_le (div_pos hY₁pos (pow_pos hmPos _)) hGood
    exact card_pos.mp (by exact_mod_cast hpos)
  have hFixCard : #(fixCoords (pieceRestriction ρ q β)) = #(fixCoords ρ) + #q.I :=
    card_fixCoords_pieceRestriction hL hq β
  have hClaim14 := claim14_rectPartition_fixed (Y := Y₁) hL hq β
  refine ⟨piece_nonempty_of_isPartition hL hX₁ne hq, hY'ne, hClaim14.2.2 hX₁ind,
    hClaim14.2.1 hX₁fix, claim15_rectPartition_minEntropy hL hq β, ?_, ?_⟩
  · have hPow : (2 : ℝ) ^ ((m * n : ℝ) - ((t + 1 : ℕ) : ℝ) -
        (#(fixCoords (pieceRestriction ρ q β)) : ℝ) * Real.logb 2 (m : ℝ)) =
        (2 : ℝ) ^ ((m * n : ℝ) - (t : ℝ) - 1 - (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ)) /
          (m : ℝ) ^ #q.I := by
      rw [hFixCard, Nat.cast_add, Nat.cast_add, Nat.cast_one,
        show (m * n : ℝ) - ((t : ℝ) + 1) - ((#(fixCoords ρ) : ℝ) + (#q.I : ℝ)) *
            Real.logb 2 (m : ℝ) =
          ((m * n : ℝ) - (t : ℝ) - 1 - (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ)) -
            (#q.I : ℝ) * Real.logb 2 (m : ℝ) by ring,
        Real.rpow_sub zero_lt_two, two_rpow_nat_mul_logb hm1 #q.I]
    rw [hPow]
    exact (div_le_div_of_nonneg_right hY₁large (pow_nonneg hmPos.le _)).trans hGood
  · have hClaim16 := claim16_rectPartition_deficiency hL hX₁ne hq β
    rw [hFixCard, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    linarith

private theorem master_simulation_ind {n m s : ℕ} {O : Type*} {δ d : ℝ}
    {f : (Fin n → Bool) → O → Prop}
    (hm : 2 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδm : 3 ≤ δ * Real.logb 2 (m : ℝ))
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hsGe : min (Nat.floor d) n ≤ s)
    (hParam : K_sun_logb * (2 : ℝ) ^ (2 : ℝ) *
      (Real.logb 2 (s : ℝ) + 2 * d * Real.logb 2 (m : ℝ)) ≤ (m : ℝ) ^ (1 - δ))
    {D : ℕ} (hD : (D : ℝ) ≤ (1 / 4 : ℝ) * δ * Real.logb 2 (m : ℝ) * d)
    (hLeaf : ∀ {t : ℕ} {ρ : Restriction n} {X : Finset (Fin n → Fin m)}
      {Y : Finset (Fin n → Fin m → Bool)} {o : O},
      t ≤ D → SimInv m δ t ρ X Y →
      (∀ x ∈ X, ∀ y ∈ Y, liftSearch (m := m) f x y o) →
      ∀ z, Cslib.QueryComplexity.Agrees ρ z → f z o)
    (p : RealProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) O) :
    ∀ {t : ℕ} {ρ : Restriction n} {X : Finset (Fin n → Fin m)}
      {Y : Finset (Fin n → Fin m → Bool)},
      t + p.depth ≤ D →
      SimInv m δ t ρ X Y →
      p.Solves (liftSearch (m := m) f) (X : Set _) (Y : Set _) →
      ∃ t_dt : Cslib.DecisionTree (Fin n) O,
        (∀ z, Cslib.QueryComplexity.Agrees ρ z → f z (t_dt.eval z)) ∧
        (#(fixCoords ρ) : ℝ) + (t_dt.depth : ℝ) ≤
          2 * ((t + p.depth : ℕ) : ℝ) / (δ * Real.logb 2 (m : ℝ)) := by
  induction p with
  | output o =>
    intro t ρ X Y htD hInv hp
    refine ⟨.leaf o, fun z hz => ?_, ?_⟩
    · simp only [Cslib.DecisionTree.eval_leaf]
      refine hLeaf (by simpa using htD) hInv (fun x hx y hy => ?_) z hz
      exact hp x hx y hy
    · simp only [Cslib.DecisionTree.depth_leaf, Nat.cast_zero, add_zero, RealProtocol.depth_output]
      exact hInv.fixCoords_card_le hm hδ0
  | branch A B pGe pLt ihGe ihLt =>
    intro t ρ X Y htD hInv hp
    have hlogm : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := one_le_logb_two_of_two_le hm
    obtain ⟨b, X₁, Y₁, hX₁sub, hY₁sub, hX₁card, hY₁card, hRect⟩ :=
      exists_half_rect_of_isTriangle (union_branchTriangles A B X Y)
        (isTriangle_branchLeftTriangle A B X Y)
    have hX₁ne : X₁.Nonempty := by
      have hpos : 0 < #X := card_pos.2 hInv.X_nonempty
      exact card_pos.mp (by omega)
    have hY₁ne : Y₁.Nonempty := by
      have hpos : 0 < #Y := card_pos.2 hInv.Y_nonempty
      exact card_pos.mp (by omega)
    have hX₁ind : ∀ x ∈ X₁, ∀ y ∈ Y₁, ∀ i b', ρ i = some b' → y i (x i) = b' :=
      fun x hx y hy => hInv.ind_fixed x (hX₁sub hx) y (hY₁sub hy)
    have hX₁fix : ∀ x ∈ X₁, ∀ x' ∈ X₁, ∀ i ∈ fixCoords ρ, x i = x' i :=
      fun x hx x' hx' => hInv.X_fixed x (hX₁sub hx) x' (hX₁sub hx')
    have hX₁ent : HasBlockwiseMinEntropy ((1 - δ) * Real.logb 2 (m : ℝ) - 1) (freeCoords ρ) X₁ := by
      have hDense := Cslib.Communication.Lifting.IsDense.of_subset hInv.X_dense
        (Real.rpow_nonneg zero_le_two _) (by norm_num : (1 : ℝ) ≤ 2) hX₁sub
        (by exact_mod_cast hX₁card)
      have hPowEq : (2 : ℝ) ^ ((1 - δ) * Real.logb 2 (m : ℝ)) / 2 =
          (2 : ℝ) ^ ((1 - δ) * Real.logb 2 (m : ℝ) - 1) := by
        rw [Real.rpow_sub zero_lt_two, Real.rpow_one]
      rw [hasBlockwiseMinEntropy_eq_isDense, ← hPowEq]
      exact hDense
    have hY₁large : (2 : ℝ) ^ ((m * n : ℝ) - (t : ℝ) - 1 -
        (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ)) ≤ (#Y₁ : ℝ) := by
      have hPow : (2 : ℝ) ^ ((m * n : ℝ) - (t : ℝ) - 1 -
            (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ)) =
          (2 : ℝ) ^ ((m * n : ℝ) - (t : ℝ) -
            (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ)) / 2 := by
        rw [show (m * n : ℝ) - (t : ℝ) - 1 - (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ) =
            ((m * n : ℝ) - (t : ℝ) - (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ)) - 1 by ring,
          Real.rpow_sub zero_lt_two, Real.rpow_one]
      have hYcardR : (#Y : ℝ) ≤ 2 * (#Y₁ : ℝ) := by exact_mod_cast hY₁card
      linarith [hInv.Y_large]
    have hX₁def : setDeficiency m (freeCoords ρ) X₁ ≤
        2 * (t : ℝ) + 1 - δ * (#(fixCoords ρ) : ℝ) * Real.logb 2 (m : ℝ) := by
      have hXpos : (0 : ℝ) < (#X : ℝ) := by exact_mod_cast card_pos.2 hInv.X_nonempty
      have hX₁pos : (0 : ℝ) < (#X₁ : ℝ) := by exact_mod_cast card_pos.2 hX₁ne
      have hlog : Real.logb 2 (#X : ℝ) ≤ 1 + Real.logb 2 (#X₁ : ℝ) := by
        calc Real.logb 2 (#X : ℝ) ≤ Real.logb 2 (2 * (#X₁ : ℝ)) :=
              Real.logb_le_logb_of_le one_lt_two hXpos (by exact_mod_cast hX₁card)
          _ = 1 + Real.logb 2 (#X₁ : ℝ) := by
              rw [Real.logb_mul (by norm_num) hX₁pos.ne', Real.logb_self_eq_one one_lt_two]
      rw [setDeficiency_eq]
      have hDef := hInv.X_def
      rw [setDeficiency_eq] at hDef
      linarith
    have ht1 : (t : ℝ) + 1 ≤ (1 / 4 : ℝ) * δ * Real.logb 2 (m : ℝ) * d := by
      have hnat : t + 1 ≤ D := by
        simp only [RealProtocol.depth_branch] at htD
        omega
      exact (by exact_mod_cast hnat : (t : ℝ) + 1 ≤ (D : ℝ)).trans hD
    obtain ⟨L, hL, _, _⟩ := exists_pieces_nonempty δ ρ hX₁ne
    obtain ⟨q, hqL, hqGood⟩ := lemma17_good_piece_of_s hm hδ0 hδ1 hδm hd hs hsGe ht1 hX₁ne hY₁ne
      hL hX₁ent hY₁large hX₁fix hX₁def hParam
    have hChild : ∀ β : Fin n → Bool,
        ∃ t_β : Cslib.DecisionTree (Fin n) O,
          (∀ z, Cslib.QueryComplexity.Agrees (pieceRestriction ρ q β) z → f z (t_β.eval z)) ∧
          (#(fixCoords (pieceRestriction ρ q β)) : ℝ) + (t_β.depth : ℝ) ≤
            2 * ((t + (RealProtocol.branch A B pGe pLt).depth : ℕ) : ℝ) /
              (δ * Real.logb 2 (m : ℝ)) := by
      intro β
      have hInv' := simInv_step hm hX₁ne hY₁ne hX₁ind hX₁fix hY₁large hX₁def hL hqL β (hqGood β)
      cases b
      · have hSolLt : pLt.Solves (liftSearch (m := m) f)
            (q.P : Set _) (phaseIIPart Y₁ q β : Set _) := by
          intro x hx y hy
          have hx₁ : x ∈ X₁ := hL.subset q hqL hx
          have hy₁ : y ∈ Y₁ := phaseIIPart_subset Y₁ q β hy
          have hmem : (x, y) ∈ branchRightTriangle A B X Y := by
            simpa using hRect (mk_mem_product hx₁ hy₁)
          have hlt : A x < B y := (mem_branchRightTriangle A B X Y (x, y)).mp hmem |>.2.2
          have hsol := hp x (hX₁sub hx₁) y (hY₁sub hy₁)
          rwa [run_branch_of_lt A B pGe pLt hlt] at hsol
        have hDepLt : (t + 1) + pLt.depth ≤ t + (RealProtocol.branch A B pGe pLt).depth := by
          simp only [RealProtocol.depth_branch]; omega
        obtain ⟨t_β, ht_β_sol, ht_β_dep⟩ := ihLt (hDepLt.trans htD) hInv' hSolLt
        exact ⟨t_β, ht_β_sol, ht_β_dep.trans (by gcongr)⟩
      · have hSolGe : pGe.Solves (liftSearch (m := m) f)
            (q.P : Set _) (phaseIIPart Y₁ q β : Set _) := by
          intro x hx y hy
          have hx₁ : x ∈ X₁ := hL.subset q hqL hx
          have hy₁ : y ∈ Y₁ := phaseIIPart_subset Y₁ q β hy
          have hmem : (x, y) ∈ branchLeftTriangle A B X Y := by
            simpa using hRect (mk_mem_product hx₁ hy₁)
          have hle : B y ≤ A x := (mem_branchLeftTriangle A B X Y (x, y)).mp hmem |>.2.2
          have hsol := hp x (hX₁sub hx₁) y (hY₁sub hy₁)
          rwa [run_branch_of_le A B pGe pLt hle] at hsol
        have hDepGe : (t + 1) + pGe.depth ≤ t + (RealProtocol.branch A B pGe pLt).depth := by
          simp only [RealProtocol.depth_branch]; omega
        obtain ⟨t_β, ht_β_sol, ht_β_dep⟩ := ihGe (hDepGe.trans htD) hInv' hSolGe
        exact ⟨t_β, ht_β_sol, ht_β_dep.trans (by gcongr)⟩
    let cont : (Fin n → Bool) → Cslib.DecisionTree (Fin n) O := fun β => (hChild β).choose
    refine ⟨queryCoords q.I.toList (fun _ => false) cont, ?_, ?_⟩
    · intro z hz
      rw [eval_queryCoords]
      let βz : Fin n → Bool := fun i => if i ∈ q.I.toList then z i else false
      refine (hChild βz).choose_spec.1 z ?_
      intro i bi hρ'i
      by_cases hi : i ∈ q.I
      · rw [pieceRestriction_apply_of_mem ρ q βz hi, Option.some.injEq] at hρ'i
        have hβi : βz i = z i := by simp [βz, hi]
        exact (hρ'i.symm.trans hβi).symm
      · rw [pieceRestriction_apply_of_notMem ρ q βz hi] at hρ'i
        exact hz i bi hρ'i
    · have hcontDep : ∀ β : Fin n → Bool,
          ((cont β).depth : ℝ) ≤
            2 * ((t + (RealProtocol.branch A B pGe pLt).depth : ℕ) : ℝ) /
              (δ * Real.logb 2 (m : ℝ)) - (#(fixCoords ρ) : ℝ) - (#q.I : ℝ) := by
        intro β
        have hdep : (#(fixCoords (pieceRestriction ρ q β)) : ℝ) + ((cont β).depth : ℝ) ≤
            2 * ((t + (RealProtocol.branch A B pGe pLt).depth : ℕ) : ℝ) /
              (δ * Real.logb 2 (m : ℝ)) := (hChild β).choose_spec.2
        have hfc : (#(fixCoords (pieceRestriction ρ q β)) : ℝ) =
            (#(fixCoords ρ) : ℝ) + (#q.I : ℝ) := by
          exact_mod_cast card_fixCoords_pieceRestriction hL hqL β
        linarith
      have hqDep := depth_queryCoords_le_real q.I.toList (fun _ => false) cont hcontDep
      rw [length_toList] at hqDep
      linarith

/-- **Algorithm 2** (`paper.md:400–457`), parameterized by a leaf solver property: any real
communication protocol `p` solving `liftSearch f` of depth at most `(1/4) δ (log₂ m) d` yields
a deterministic decision tree `t_dt` solving `f` of depth at most `2 * p.depth / (δ * log₂ m)`. -/
theorem master_simulation_of_leaf {n m : ℕ} {O : Type*} {δ d : ℝ}
    {f : (Fin n → Bool) → O → Prop}
    {p : RealProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) O}
    (hm : 2 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδm : 3 ≤ δ * Real.logb 2 (m : ℝ))
    (hd : 1 ≤ d)
    (hdepth : (p.depth : ℝ) ≤ (1 / 4 : ℝ) * δ * Real.logb 2 (m : ℝ) * d)
    (hParam : K_sun_logb * (2 : ℝ) ^ (2 : ℝ) *
      (Real.logb 2 ((max (Nat.floor d) 1 : ℕ) : ℝ) + 2 * d * Real.logb 2 (m : ℝ)) ≤
      (m : ℝ) ^ (1 - δ))
    (hp : p.Solves (liftSearch (m := m) f) Set.univ Set.univ)
    (hLeaf : ∀ {t : ℕ} {ρ : Restriction n} {X : Finset (Fin n → Fin m)}
      {Y : Finset (Fin n → Fin m → Bool)} {o : O},
      t ≤ p.depth → SimInv m δ t ρ X Y →
      (∀ x ∈ X, ∀ y ∈ Y, liftSearch (m := m) f x y o) →
      ∀ z, Cslib.QueryComplexity.Agrees ρ z → f z o) :
    ∃ t_dt : Cslib.DecisionTree (Fin n) O,
      SolvesDT t_dt f ∧ (t_dt.depth : ℝ) ≤ 2 * (p.depth : ℝ) / (δ * Real.logb 2 (m : ℝ)) := by
  have hpFin : p.Solves (liftSearch (m := m) f)
      ((Finset.univ : Finset (Fin n → Fin m)) : Set _)
      ((Finset.univ : Finset (Fin n → Fin m → Bool)) : Set _) := by simpa using hp
  obtain ⟨t_dt, hSol, hDep⟩ :=
    master_simulation_ind hm hδ0 hδ1 hδm hd (le_max_right _ 1)
      ((min_le_left _ _).trans (le_max_left _ 1)) hParam hdepth hLeaf p
      (Nat.zero_add p.depth).le (SimInv.init hm hδ0) hpFin
  refine ⟨t_dt, fun z => hSol z (fun _ _ h => by
    rw [emptyRestriction_apply] at h; cases h), ?_⟩
  simpa [fixCoords_emptyRestriction] using hDep

/-- **General Master Simulation** (Algorithm 2 + Lemma 12): any real communication protocol `p`
solving `liftSearch f` of depth at most `(1/4) δ (log₂ m) d` yields a deterministic decision tree
solving `f` of depth at most `2 * p.depth / (δ * log₂ m)`. -/
theorem master_simulation_general {n m : ℕ} {O : Type*} {δ d : ℝ}
    {f : (Fin n → Bool) → O → Prop}
    {p : RealProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) O}
    (hm : 2 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδm : 3 ≤ δ * Real.logb 2 (m : ℝ))
    (hd : 1 ≤ d)
    (hdepth : (p.depth : ℝ) ≤ (1 / 4 : ℝ) * δ * Real.logb 2 (m : ℝ) * d)
    (hParam : K_sun_logb * 4 *
      (Real.logb 2 ((max n 1 : ℕ) : ℝ) + 2 * d * Real.logb 2 (m : ℝ)) ≤ (m : ℝ) ^ (1 - δ))
    (hp : p.Solves (liftSearch (m := m) f) Set.univ Set.univ) :
    ∃ t_dt : Cslib.DecisionTree (Fin n) O,
      SolvesDT t_dt f ∧ (t_dt.depth : ℝ) ≤ 2 * (p.depth : ℝ) / (δ * Real.logb 2 (m : ℝ)) := by
  have hParamPow : K_sun_logb * (2 : ℝ) ^ (2 : ℝ) *
      (Real.logb 2 ((max n 1 : ℕ) : ℝ) + 2 * d * Real.logb 2 (m : ℝ)) ≤ (m : ℝ) ^ (1 - δ) := by
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rwa [h4]
  have hParamLeaf : K_sun_logb * (2 : ℝ) ^ (0 : ℝ) *
      (Real.logb 2 ((max n 1 : ℕ) : ℝ) + 2 * d * Real.logb 2 (m : ℝ)) ≤ (m : ℝ) ^ (1 - δ) := by
    have hlogn : 0 ≤ Real.logb 2 ((max n 1 : ℕ) : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast le_max_right n 1)
    have hsum : 0 ≤ Real.logb 2 ((max n 1 : ℕ) : ℝ) + 2 * d * Real.logb 2 (m : ℝ) := by nlinarith
    have hK : 0 ≤ K_sun_logb := K_sun_logb_pos.le
    calc K_sun_logb * (2 : ℝ) ^ (0 : ℝ) *
          (Real.logb 2 ((max n 1 : ℕ) : ℝ) + 2 * d * Real.logb 2 (m : ℝ))
        = K_sun_logb * (Real.logb 2 ((max n 1 : ℕ) : ℝ) + 2 * d * Real.logb 2 (m : ℝ)) := by simp
      _ ≤ K_sun_logb * 4 *
          (Real.logb 2 ((max n 1 : ℕ) : ℝ) + 2 * d * Real.logb 2 (m : ℝ)) := by nlinarith
      _ ≤ (m : ℝ) ^ (1 - δ) := hParam
  have hLeaf : ∀ {t : ℕ} {ρ : Restriction n} {X : Finset (Fin n → Fin m)}
      {Y : Finset (Fin n → Fin m → Bool)} {o : O},
      t ≤ p.depth → SimInv m δ t ρ X Y →
      (∀ x ∈ X, ∀ y ∈ Y, liftSearch (m := m) f x y o) →
      ∀ z, Cslib.QueryComplexity.Agrees ρ z → f z o := by
    intro t ρ X Y o ht hInv hSol z hz
    have htReal : (t : ℝ) ≤ (1 / 4 : ℝ) * δ * Real.logb 2 (m : ℝ) * d :=
      (by exact_mod_cast ht : (t : ℝ) ≤ (p.depth : ℝ)).trans hdepth
    have hYgt := hInv.Y_gt_two_d hm hδ0 hδ1 hd htReal
    have hEnt0 : HasBlockwiseMinEntropy ((1 - δ) * Real.logb 2 (m : ℝ) - 0) (freeCoords ρ) X := by
      simpa using hInv.X_dense
    obtain ⟨x, hxX, hxFull⟩ := lemma12_full_range hm (by linarith : (1 : ℝ) ≤ 2 * d)
      hInv.X_nonempty hEnt0 hYgt hParamLeaf
    obtain ⟨y, hyY, hyFree⟩ := hxFull z
    have hind : indGadget x y = z := by
      funext i
      rw [indGadget_apply]
      by_cases hi : i ∈ fixCoords ρ
      · rw [Cslib.QueryComplexity.mem_support] at hi
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hi
        exact (hInv.ind_fixed x hxX y hyY i b hb).trans (hz i b hb).symm
      · have hfree : i ∈ freeCoords ρ := by
          change i ∈ (fixCoords ρ)ᶜ
          exact mem_compl.mpr hi
        exact hyFree i hfree
    have hxy := liftSearch_iff.mp (hSol x hxX y hyY)
    rwa [hind] at hxy
  have hpFin : p.Solves (liftSearch (m := m) f)
      ((Finset.univ : Finset (Fin n → Fin m)) : Set _)
      ((Finset.univ : Finset (Fin n → Fin m → Bool)) : Set _) := by simpa using hp
  obtain ⟨t_dt, hSol, hDep⟩ :=
    master_simulation_ind hm hδ0 hδ1 hδm hd (le_max_right n 1)
      ((min_le_right _ _).trans (le_max_left n 1)) hParamPow hdepth hLeaf p
      (Nat.zero_add p.depth).le (SimInv.init hm hδ0) hpFin
  refine ⟨t_dt, fun z => hSol z (fun _ _ h => by
    rw [emptyRestriction_apply] at h; cases h), ?_⟩
  simpa [fixCoords_emptyRestriction] using hDep

/-- **Nice-Search-Problem Master Simulation** (Algorithm 2 + Lemma 21, Section 6.2): for any
`C`-nice search problem `f` with `1 ≤ Pdt f ≤ min d m`, a real communication protocol `p` solving
`liftSearch f` of depth at most `(1/4) δ (log₂ m) d` yields a deterministic decision tree solving
`f` of depth at most `2 * p.depth / (δ * log₂ m)`. -/
theorem master_simulation_nice {n m : ℕ} {O : Type*} {C δ d : ℝ}
    {f : (Fin n → Bool) → O → Prop}
    {p : RealProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) O}
    (hm : 2 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδm : 3 ≤ δ * Real.logb 2 (m : ℝ))
    (hNice : IsNice C f) (hC : 0 ≤ C) (hPdt1 : 1 ≤ Pdt f)
    (hPdt_le_d : (Pdt f : ℝ) ≤ d) (hPdt_le_m : (Pdt f : ℝ) ≤ (m : ℝ))
    (hdepth : (p.depth : ℝ) ≤ (1 / 4 : ℝ) * δ * Real.logb 2 (m : ℝ) * d)
    (hParam1 : K_sun_logb * 4 *
      (Real.logb 2 ((max (Nat.floor d) 1 : ℕ) : ℝ) + 2 * d * Real.logb 2 (m : ℝ)) ≤
      (m : ℝ) ^ (1 - δ))
    (hParam2 : K_sun_logb * (C + 2) * d * Real.logb 2 (m : ℝ) ≤ (m : ℝ) ^ (1 - δ))
    (hp : p.Solves (liftSearch (m := m) f) Set.univ Set.univ) :
    ∃ t_dt : Cslib.DecisionTree (Fin n) O,
      SolvesDT t_dt f ∧ (t_dt.depth : ℝ) ≤ 2 * (p.depth : ℝ) / (δ * Real.logb 2 (m : ℝ)) := by
  have hd : 1 ≤ d := le_trans (by exact_mod_cast hPdt1) hPdt_le_d
  have hParam1Pow : K_sun_logb * (2 : ℝ) ^ (2 : ℝ) *
      (Real.logb 2 ((max (Nat.floor d) 1 : ℕ) : ℝ) + 2 * d * Real.logb 2 (m : ℝ)) ≤
      (m : ℝ) ^ (1 - δ) := by
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rwa [h4]
  have hParam2Pow : K_sun_logb * (2 : ℝ) ^ (0 : ℝ) * ((C + 2) * d * Real.logb 2 (m : ℝ)) ≤
      (m : ℝ) ^ (1 - δ) := by
    have hEq : K_sun_logb * (2 : ℝ) ^ (0 : ℝ) * ((C + 2) * d * Real.logb 2 (m : ℝ)) =
        K_sun_logb * (C + 2) * d * Real.logb 2 (m : ℝ) := by simp [mul_assoc]
    rwa [hEq]
  refine master_simulation_of_leaf hm hδ0 hδ1 hδm hd hdepth hParam1Pow hp ?_
  intro t ρ X Y o ht hInv hSol z hz
  by_contra hnotf
  obtain ⟨x₀, hx₀⟩ := hInv.X_nonempty
  obtain ⟨y₀, hy₀⟩ := hInv.Y_nonempty
  have hAdmits : ∃ z₀ : Fin n → Bool, Cslib.QueryComplexity.Agrees ρ z₀ ∧ f z₀ o :=
    ⟨indGadget x₀ y₀, fun i b hb => hInv.ind_fixed x₀ hx₀ y₀ hy₀ i b hb, hSol x₀ hx₀ y₀ hy₀⟩
  let S : Set ℕ := {k : ℕ | ∃ ρ'' : Restriction n,
    RestrictionExtends ρ ρ'' ∧ CertifiesNotOutput f o ρ'' ∧
    #(fixCoords ρ'' ∩ freeCoords ρ) = k}
  have hSne : S.Nonempty := by
    let ρz : Restriction n := fun i => some (z i)
    refine ⟨#(fixCoords ρz ∩ freeCoords ρ), ρz, fun i b hb => by simp [ρz, hz i b hb], ?_, rfl⟩
    intro w hw
    have hEq : w = z := funext fun i => hw i (z i) rfl
    rwa [hEq]
  obtain ⟨ρ', hExt, hCert, hCardMin⟩ := Nat.sInf_mem hSne
  have hMin : ∀ ρ'' : Restriction n, RestrictionExtends ρ ρ'' → CertifiesNotOutput f o ρ'' →
      #(fixCoords ρ' ∩ freeCoords ρ) ≤ #(fixCoords ρ'' ∩ freeCoords ρ) := fun ρ'' hE hC' =>
    hCardMin ▸ Nat.sInf_le ⟨ρ'', hE, hC', rfl⟩
  have hSizeNice := hNice o ρ hAdmits ρ' hExt hCert hMin
  have hMaxLeM : max (Pdt f : ℝ) 2 ≤ (m : ℝ) := max_le hPdt_le_m (by exact_mod_cast hm)
  have hMaxPos : (0 : ℝ) < max (Pdt f : ℝ) 2 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hLogLe : Real.logb 2 (max (Pdt f : ℝ) 2) ≤ Real.logb 2 (m : ℝ) :=
    Real.logb_le_logb_of_le one_lt_two hMaxPos hMaxLeM
  have hLogNonneg : 0 ≤ Real.logb 2 (max (Pdt f : ℝ) 2) :=
    Real.logb_nonneg one_lt_two (le_trans (by norm_num) (le_max_right _ _))
  have hExpLe : C * (Pdt f : ℝ) * Real.logb 2 (max (Pdt f : ℝ) 2) ≤
      C * d * Real.logb 2 (m : ℝ) :=
    (by gcongr : C * (Pdt f : ℝ) * Real.logb 2 (max (Pdt f : ℝ) 2) ≤
      C * d * Real.logb 2 (max (Pdt f : ℝ) 2)).trans (by gcongr)
  have hJ'card : (#(fixCoords ρ' ∩ freeCoords ρ) : ℝ) ≤
      (2 : ℝ) ^ (C * d * Real.logb 2 (m : ℝ)) :=
    hSizeNice.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hExpLe)
  have htReal : (t : ℝ) ≤ (1 / 4 : ℝ) * δ * Real.logb 2 (m : ℝ) * d :=
    (by exact_mod_cast ht : (t : ℝ) ≤ (p.depth : ℝ)).trans hdepth
  have hYgt := hInv.Y_gt_two_d hm hδ0 hδ1 hd htReal
  have hEnt0 : HasBlockwiseMinEntropy ((1 - δ) * Real.logb 2 (m : ℝ) - 0) (freeCoords ρ) X := by
    simpa using hInv.X_dense
  obtain ⟨x, hxX, hxFull⟩ := lemma21_d_full_range hm hC hd hInv.X_nonempty hEnt0 hYgt hParam2Pow
  let J' : Finset (Fin n) := fixCoords ρ' ∩ freeCoords ρ
  let β' : Fin n → Bool := fun i => (ρ' i).getD false
  obtain ⟨y, hyY, hyJ'⟩ := hxFull J' inter_subset_right hJ'card β'
  have hAgrees' : Cslib.QueryComplexity.Agrees ρ' (indGadget x y) := by
    intro i b hρ'i
    rw [indGadget_apply]
    by_cases hi : i ∈ fixCoords ρ
    · rw [Cslib.QueryComplexity.mem_support] at hi
      obtain ⟨b₀, hb₀⟩ := Option.isSome_iff_exists.mp hi
      have hbEq : b₀ = b := Option.some.inj ((hExt i b₀ hb₀).symm.trans hρ'i)
      exact (hInv.ind_fixed x hxX y hyY i b₀ hb₀).trans hbEq
    · have hfree : i ∈ freeCoords ρ := by
        change i ∈ (fixCoords ρ)ᶜ
        exact mem_compl.mpr hi
      have hfix' : i ∈ fixCoords ρ' := by
        rw [Cslib.QueryComplexity.mem_support, hρ'i]
        rfl
      have hmatch := hyJ' i (mem_inter.mpr ⟨hfix', hfree⟩)
      simpa [β', hρ'i] using hmatch
  exact hCert (indGadget x y) hAgrees' (hSol x hxX y hyY)

end Papers.lipics_itcs_2022_104
