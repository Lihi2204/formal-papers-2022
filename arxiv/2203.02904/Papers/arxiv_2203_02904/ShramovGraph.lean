module

/- Source paper attribution (adapted work):
Title: Isometric Embeddings of Bounded Metric Spaces into the Gromov-Hausdorff Class
Authors: Alexander O. Ivanov, Alexey A. Tuzhilin
Source: arXiv:2203.02904 (v1), https://arxiv.org/abs/2203.02904
Copyright: Copyright (c) 2022 Alexander O. Ivanov, Alexey A. Tuzhilin
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Data.Sym.Sym2.Card
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.Positivity

/-!
# Off-Diagonal Unordered Pairs, Shramov's Rigid Graph, and Generic Metric Spaces

This module formalizes the set-theoretic, graph-theoretic, and metric constructions of generic
metric spaces of arbitrary finite (`n ≥ 3`) and infinite cardinalities from `arXiv:2203.02904v1`:

1. **Two-element subsets `OffDiagSym2 I` (`I^{(2)}`)**:
   - The carrier `OffDiagSym2 I` of non-diagonal unordered pairs `{i, j}` (`i ≠ j`), its
     constructor `OffDiagSym2.mkOfNe`, equivalence transport `OffDiagSym2.equivCongr`,
     and nonemptiness equivalence `Nonempty (OffDiagSym2 I) ↔ Nontrivial I`.
   - Exact finite cardinality formulas `(Nat.card I).choose 2` and `(Fintype.card I).choose 2`,
     the comparison `#I ≤ #(OffDiagSym2 I)` for `3 ≤ #I`, and the cardinal fixed-point
     characterization `#(OffDiagSym2 I) = #I ↔ #I = 3 ∨ ℵ₀ ≤ #I` whenever `2 ≤ #I`.
2. **Shramov's rigid graph construction (`shramovGraph X`)**:
   - Rigidity of `WellOrderingRel` under order-automorphisms
     (`wellOrderingRel_aut_eq_refl`) and the oriented edge type
     `ShramovEdge X` with bijection `ShramovEdge.equivOffDiagSym2`.
   - The subdivided vertex set `ShramovVertex X` (`# = #X` for infinite `X`) and
     undirected graph `shramovGraph X` replacing each oriented edge `e = (x, y)` with
     three vertices `u_e, v_e, w_e` and four edges `{x, u_e}`, `{u_e, v_e}`, `{v_e, y}`,
     `{v_e, w_e}`.
   - Exact neighbor-set and degree characterizations (`1` at `w_e`, `2` at `u_e`, `3` at `v_e`,
     and infinite exclusively at `base x` when `X` is infinite), culminating in triviality of the
     automorphism group (`shramovGraph_aut_eq_refl`).
3. **Generic metric spaces of every cardinality `≥ 3`**:
   - The `{1, 1 + δ}` graph-edge metric space `GraphOnePlusMetric G δ hδ₀ hδ₁` (`0 < δ < 1`)
     and its specialization `ShramovSpace X δ hδ₀ hδ₁` on infinite `X`, proving exact
     pairwise separation `1`, exact strict triangle slack `1 - δ`, and exact distortion `δ` for
     every non-identity self-bijection.
   - The explicit finite dyadic-perturbation metric space `FiniteGenericSpace n` on `Fin n`,
     proving strict separation `> 2 / 3`, strict triangle slack `≥ 3 / 4`, and strictly positive
     minimal non-identity bijection distortion for every `n ≥ 3`, contrasted with `n = 2`.

## Main declarations

- Off-diagonal unordered pairs (`Sym2`):
  `OffDiagSym2`, `OffDiagSym2.mkOfNe`, `OffDiagSym2.equivDiagSetCompl`,
  `OffDiagSym2.equivCongr`, `OffDiagSym2.nonempty_iff`,
  `two_mul_cardinalMk_offDiagSym2_add`, `natCard_offDiagSym2`, `card_offDiagSym2`,
  `cardinalMk_offDiagSym2_of_infinite`, `cardinalMk_le_offDiagSym2`,
  `cardinalMk_offDiagSym2_eq_iff`.
- Shramov's rigid graph (`SimpleGraph`):
  `wellOrderingRel_aut_eq_refl`, `ShramovEdge`,
  `ShramovEdge.equivOffDiagSym2`, `cardinalMk_shramovEdge_of_infinite`,
  `ShramovVertex`, `cardinalMk_shramovVertex_of_infinite`,
  `shramovGraph`, `shramovGraph_infinite_neighborSet_iff`,
  `shramovGraph_aut_eq_refl`, `instSubsingletonAutShramovGraph`.
- `{1, 1 + δ}` graph metric, Shramov space, and finite generic spaces (`Metric`):
  `GraphOnePlusMetric`, `ShramovSpace`,
  `sInf_dist_shramovSpace`, `sInf_triangleSlack_shramovSpace`,
  `iSup_edist_dist_shramovSpace_of_ne_refl`, `iInf_edistortion_shramovSpace`,
  `shramovSpace_isometryEquiv_eq_refl`, `FiniteGenericSpace`,
  `two_div_three_lt_sInf_dist_finiteGenericSpace`,
  `pos_sInf_triangleSlack_finiteGenericSpace`,
  `pos_iInf_edistortion_finiteGenericSpace`,
  `exists_ne_refl_edistortion_eq_zero_of_card_eq_two`.

## Source correspondence

`IsoEmbGHEng.tex` (`arXiv:2203.02904v1`):
- Section 3, opening paragraph (cardinality of `\mathcal{N} = I^{(2)}`):
  `OffDiagSym2`, `card_offDiagSym2`, `cardinalMk_offDiagSym2_eq_iff`.
- Section 4, finite generic space construction and :
  `shramovGraph`, `shramovGraph_aut_eq_refl`, `GraphOnePlusMetric`,
  `ShramovSpace`, `iSup_edist_dist_shramovSpace_of_ne_refl`,
  `FiniteGenericSpace`, `pos_iInf_edistortion_finiteGenericSpace`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2203_02904

public section

open Metric Sym2 SimpleGraph

universe u v

open scoped Cardinal ENNReal

private lemma infinite_subtype_ne {α : Type u} [Infinite α] (a : α) :
    Infinite {x : α // x ≠ a} := by
  have hcompl : (Set.univ \ {a} : Set α).Infinite :=
    Set.infinite_univ.sdiff (Set.finite_singleton a)
  have heq : (Set.univ \ {a} : Set α) = {x : α | x ≠ a} := by ext x; simp
  rw [heq] at hcompl
  exact hcompl.to_subtype

private lemma two_mul_choose_two_nat (m : ℕ) : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      have hk : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      have hdiv : ((k + 1) * k + 2 * (k + 1)) / 2 = (k + 1) * k / 2 + (k + 1) :=
        Nat.add_mul_div_left _ _ (by positivity)
      change 2 * (((k + 2) * (k + 1)) / 2) = (k + 2) * (k + 1)
      have ih' : 2 * ((k + 1) * k / 2) = (k + 1) * k := ih
      rw [hk, hdiv]; omega

/-! ### 1. Off-Diagonal Unordered Pairs `OffDiagSym2` -/


/-- The type of two-element subsets (non-diagonal unordered pairs `{i, j}` with `i ≠ j`) of `I`. -/
@[expose]
def OffDiagSym2 (I : Type u) : Type u := {z : Sym2 I // ¬z.IsDiag}

namespace OffDiagSym2

section Basic

variable {I : Type u} {J : Type v}

/-- Extensionality for `OffDiagSym2 I` via the underlying element of `Sym2 I`. -/
@[ext]
theorem ext {p q : OffDiagSym2 I} (h : p.1 = q.1) : p = q := Subtype.ext h

/-- Constructs an element of `OffDiagSym2 I` from two distinct elements `i ≠ j` of `I`. -/
@[expose]
def mkOfNe {i j : I} (h : i ≠ j) : OffDiagSym2 I := ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩

lemma mkOfNe_def {i j : I} (h : i ≠ j) :
    mkOfNe h = ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr h⟩ := rfl

@[simp, grind =] lemma val_mkOfNe {i j : I} (h : i ≠ j) : (mkOfNe h).1 = s(i, j) := rfl

/-- Unordered symmetry of `mkOfNe`: swapping `i` and `j` yields the same pair. -/
lemma mkOfNe_symm {i j : I} (h : i ≠ j) : mkOfNe h = mkOfNe h.symm := ext Sym2.eq_swap

@[simp, grind =]
lemma mkOfNe_eq_mkOfNe_iff {i j k l : I} (hij : i ≠ j) (hkl : k ≠ l) :
    mkOfNe hij = mkOfNe hkl ↔ (i = k ∧ j = l) ∨ (i = l ∧ j = k) :=
  Subtype.ext_iff.trans Sym2.eq_iff

/-- Every element of `OffDiagSym2 I` arises as `mkOfNe h` for two distinct elements of `I`. -/
theorem exists_eq_mkOfNe (p : OffDiagSym2 I) : ∃ (i j : I) (h : i ≠ j), p = mkOfNe h := by
  rcases p with ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ i j => exact ⟨i, j, Sym2.mk_isDiag_iff.not.mp hz, rfl⟩

/-- Canonical equivalence between `OffDiagSym2 I` and `(Sym2.diagSetᶜ : Set (Sym2 I))`. -/
@[expose]
def equivDiagSetCompl (I : Type u) : OffDiagSym2 I ≃ (Sym2.diagSetᶜ : Set (Sym2 I)) :=
  Equiv.subtypeEquivRight fun _ ↦ Iff.rfl

lemma equivDiagSetCompl_def (I : Type u) :
    equivDiagSetCompl I = Equiv.subtypeEquivRight fun _ ↦ Iff.rfl := rfl

@[simp, grind =]
lemma val_equivDiagSetCompl_apply (p : OffDiagSym2 I) : (equivDiagSetCompl I p).1 = p.1 := rfl

@[simp, grind =]
lemma val_equivDiagSetCompl_symm_apply (p : (Sym2.diagSetᶜ : Set (Sym2 I))) :
    ((equivDiagSetCompl I).symm p).1 = p.1 := rfl

/-- Functorial equivalence `OffDiagSym2 I ≃ OffDiagSym2 J` induced by `e : I ≃ J`. -/
@[expose]
def equivCongr (e : I ≃ J) : OffDiagSym2 I ≃ OffDiagSym2 J where
  toFun p := ⟨Sym2.map e p.1, by
    rcases p with ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ i j => exact Sym2.mk_isDiag_iff.not.mpr (e.injective.ne (Sym2.mk_isDiag_iff.not.mp hz))⟩
  invFun q := ⟨Sym2.map e.symm q.1, by
    rcases q with ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ i j =>
      exact Sym2.mk_isDiag_iff.not.mpr (e.symm.injective.ne (Sym2.mk_isDiag_iff.not.mp hz))⟩
  left_inv p := ext (by simp [Sym2.map_map])
  right_inv q := ext (by simp [Sym2.map_map])

lemma equivCongr_def (e : I ≃ J) (p : OffDiagSym2 I) : (equivCongr e p).1 = Sym2.map e p.1 := rfl

@[simp, grind =]
lemma val_equivCongr_apply (e : I ≃ J) (p : OffDiagSym2 I) :
    (equivCongr e p).1 = Sym2.map e p.1 := rfl

@[simp, grind =]
lemma equivCongr_mkOfNe (e : I ≃ J) {i j : I} (h : i ≠ j) :
    equivCongr e (mkOfNe h) = mkOfNe (e.injective.ne h) := ext rfl

@[simp, grind =]
lemma equivCongr_symm (e : I ≃ J) : (equivCongr e).symm = equivCongr e.symm := rfl

@[simp, grind =]
lemma equivCongr_refl : equivCongr (Equiv.refl I) = Equiv.refl (OffDiagSym2 I) := by
  ext p; simp

/-- Composition law for `OffDiagSym2.equivCongr`. -/
lemma equivCongr_trans {K : Type*} (e₁ : I ≃ J) (e₂ : J ≃ K) :
    (equivCongr e₁).trans (equivCongr e₂) = equivCongr (e₁.trans e₂) := by
  ext p; simp [Sym2.map_map]

/-- `OffDiagSym2 I` is nonempty if and only if `I` has at least two distinct elements. -/
theorem nonempty_iff (I : Type u) : Nonempty (OffDiagSym2 I) ↔ Nontrivial I := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun ⟨⟨i, j, hij⟩⟩ ↦ ⟨mkOfNe hij⟩⟩
  rcases exists_eq_mkOfNe p with ⟨i, j, hij, -⟩
  exact ⟨⟨i, j, hij⟩⟩

/-- Cardinal form of `nonempty_iff`: `2 ≤ #I` iff `OffDiagSym2 I` is nonempty. -/
theorem two_le_cardinalMk_iff_nonempty (I : Type u) : 2 ≤ #I ↔ Nonempty (OffDiagSym2 I) := by
  rw [Cardinal.two_le_iff, ← nontrivial_iff, nonempty_iff]

/-- `OffDiagSym2 I` is nonempty whenever `I` is nontrivial. -/
instance instNonempty [Nontrivial I] : Nonempty (OffDiagSym2 I) := (nonempty_iff I).mpr ‹_›

/-- `OffDiagSym2 I` is empty whenever `I` is a subsingleton. -/
instance instIsEmpty [Subsingleton I] : IsEmpty (OffDiagSym2 I) :=
  ⟨fun p ↦ by rcases exists_eq_mkOfNe p with ⟨i, j, hij, -⟩; exact hij (Subsingleton.elim i j)⟩

/-- `OffDiagSym2 I` is finite whenever `I` is finite. -/
instance instFinite [Finite I] : Finite (OffDiagSym2 I) := Subtype.finite

/-- Injection `{j : I // j ≠ i₀} ↪ OffDiagSym2 I` pairing every `j ≠ i₀` with `i₀`. -/
@[expose]
def starEmbedding (i₀ : I) : {j : I // j ≠ i₀} ↪ OffDiagSym2 I where
  toFun j := mkOfNe j.2
  inj' j₁ j₂ h := by
    rcases (mkOfNe_eq_mkOfNe_iff j₁.2 j₂.2).mp h with ⟨h₁, -⟩ | ⟨h₁, -⟩
    · exact Subtype.ext h₁
    · exact False.elim (j₁.2 h₁)

/-- `OffDiagSym2 I` is infinite whenever `I` is infinite. -/
instance instInfinite [Infinite I] : Infinite (OffDiagSym2 I) := by
  obtain ⟨i₀⟩ : Nonempty I := inferInstance
  have : Infinite {j : I // j ≠ i₀} := infinite_subtype_ne i₀
  exact Infinite.of_injective (starEmbedding i₀) (starEmbedding i₀).injective

end Basic

end OffDiagSym2

/-- Cardinal identity `2 * #(OffDiagSym2 I) + #I = #I * #I` valid for every type `I`. -/
theorem two_mul_cardinalMk_offDiagSym2_add (I : Type u) :
    2 * #(OffDiagSym2 I) + #I = #I * #I := by
  rw [(OffDiagSym2.equivDiagSetCompl I).cardinal_eq]
  exact Sym2.two_mul_cardinalMk_diagSet_compl_add_cardinalMk I

/-- `Nat.card` formula `#(OffDiagSym2 I) = (Nat.card I).choose 2` valid unconditionally. -/
theorem natCard_offDiagSym2 (I : Type u) :
    Nat.card (OffDiagSym2 I) = (Nat.card I).choose 2 := by
  rcases finite_or_infinite I with hfin | hinf
  · have hcard := two_mul_cardinalMk_offDiagSym2_add I
    rw [← Nat.cast_card (α := OffDiagSym2 I), ← Nat.cast_card (α := I)] at hcard
    norm_cast at hcard
    rw [Nat.choose_two_right]
    have heven := two_mul_choose_two_nat (Nat.card I)
    have hmul : Nat.card I * (Nat.card I - 1) + Nat.card I = Nat.card I * Nat.card I := by
      cases Nat.card I with
      | zero => rfl
      | succ m => simp; ring
    omega
  · simp [Nat.card_eq_zero_of_infinite]

/-- Expanded `Nat.card` formula `Nat.card (OffDiagSym2 I) = Nat.card I * (Nat.card I - 1) / 2`. -/
theorem natCard_offDiagSym2_eq_mul_sub_div (I : Type u) :
    Nat.card (OffDiagSym2 I) = Nat.card I * (Nat.card I - 1) / 2 := by
  rw [natCard_offDiagSym2, Nat.choose_two_right]

/-- `Fintype.card` formula `Fintype.card (OffDiagSym2 I) = (Fintype.card I).choose 2`. -/
theorem card_offDiagSym2 (I : Type u) [Fintype I] [Fintype (OffDiagSym2 I)] :
    Fintype.card (OffDiagSym2 I) = (Fintype.card I).choose 2 := by
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, natCard_offDiagSym2]

/-- Expanded `Fintype.card` formula `Fintype.card I * (Fintype.card I - 1) / 2`. -/
theorem card_offDiagSym2_eq_mul_sub_div (I : Type u) [Fintype I] [Fintype (OffDiagSym2 I)] :
    Fintype.card (OffDiagSym2 I) = Fintype.card I * (Fintype.card I - 1) / 2 := by
  rw [card_offDiagSym2, Nat.choose_two_right]

/-- For every infinite type `I`, `#(OffDiagSym2 I) = #I`. -/
@[simp]
theorem cardinalMk_offDiagSym2_of_infinite (I : Type u) [Infinite I] :
    #(OffDiagSym2 I) = #I := by
  have hinf : ℵ₀ ≤ #I := Cardinal.aleph0_le_mk I
  apply le_antisymm
  · have hle : #(OffDiagSym2 I) ≤ 2 * #(OffDiagSym2 I) + #I := by
      calc
        #(OffDiagSym2 I) ≤ #(OffDiagSym2 I) + #(OffDiagSym2 I) := le_self_add
        _ = 2 * #(OffDiagSym2 I) := (two_mul _).symm
        _ ≤ 2 * #(OffDiagSym2 I) + #I := le_self_add
    rw [two_mul_cardinalMk_offDiagSym2_add, Cardinal.mul_eq_self hinf] at hle
    exact hle
  · classical
    obtain ⟨i₀⟩ : Nonempty I := inferInstance
    have hinf_sub : Infinite {j : I // j ≠ i₀} := infinite_subtype_ne i₀
    obtain ⟨j₀⟩ : Nonempty {j : I // j ≠ i₀} := inferInstance
    have hstar : #{j : I // j ≠ i₀} ≤ #(OffDiagSym2 I) :=
      Cardinal.mk_le_of_injective (OffDiagSym2.starEmbedding i₀).injective
    have hsing_le : #{j : I // ¬j ≠ i₀} ≤ #{j : I // j ≠ i₀} := by
      refine Cardinal.mk_le_of_injective (f := fun _ ↦ j₀) fun a b _ ↦ ?_
      exact Subtype.ext ((not_not.mp a.2).trans (not_not.mp b.2).symm)
    have hsum : #{j : I // j ≠ i₀} + #{j : I // ¬j ≠ i₀} = #I := by
      simpa only [Cardinal.mk_sum, Cardinal.lift_id] using (Equiv.sumCompl (· ≠ i₀)).cardinal_eq
    calc
      #I = #{j : I // j ≠ i₀} + #{j : I // ¬j ≠ i₀} := hsum.symm
      _ ≤ #{j : I // j ≠ i₀} + #{j : I // j ≠ i₀} := add_le_add_right hsing_le _
      _ = #{j : I // j ≠ i₀} := Cardinal.add_eq_self (Cardinal.aleph0_le_mk _)
      _ ≤ #(OffDiagSym2 I) := hstar

/-- For every infinite type `I`, `OffDiagSym2 I` is in bijection with `I`. -/
theorem nonempty_equiv_offDiagSym2_of_infinite (I : Type u) [Infinite I] :
    Nonempty (OffDiagSym2 I ≃ I) :=
  Cardinal.eq.mp (cardinalMk_offDiagSym2_of_infinite I)

/-- Whenever `3 ≤ #I` (finite or infinite), `#I ≤ #(OffDiagSym2 I)`. -/
theorem cardinalMk_le_offDiagSym2 {I : Type u} (hI : 3 ≤ #I) : #I ≤ #(OffDiagSym2 I) := by
  rcases finite_or_infinite I with hfin | hinf
  · have hcard := two_mul_cardinalMk_offDiagSym2_add I
    rw [← Nat.cast_card] at hI ⊢
    rw [← Nat.cast_card]
    rw [← Nat.cast_card, ← Nat.cast_card] at hcard
    norm_cast at hI hcard ⊢
    nlinarith
  · exact (cardinalMk_offDiagSym2_of_infinite I).ge

/-- Whenever `3 ≤ #I`, there exists an injection `I ↪ OffDiagSym2 I`. -/
theorem nonempty_embedding_offDiagSym2 {I : Type u} (hI : 3 ≤ #I) :
    Nonempty (I ↪ OffDiagSym2 I) :=
  (Cardinal.le_def I (OffDiagSym2 I)).mp (cardinalMk_le_offDiagSym2 hI)

/-- For any type `I` with `2 ≤ #I`, the family `OffDiagSym2 I` of two-element subsets has the same
cardinality as `I` if and only if `#I = 3` or `I` is infinite (`ℵ₀ ≤ #I`). -/
theorem cardinalMk_offDiagSym2_eq_iff {I : Type u} (hI : 2 ≤ #I) :
    #(OffDiagSym2 I) = #I ↔ #I = 3 ∨ ℵ₀ ≤ #I := by
  rcases finite_or_infinite I with hfin | hinf
  · have hnot : ¬(ℵ₀ ≤ #I) := not_le.mpr (Cardinal.lt_aleph0_of_finite I)
    simp only [hnot, or_false]
    have hcard := two_mul_cardinalMk_offDiagSym2_add I
    rw [← Nat.cast_card] at hI hcard ⊢
    rw [← Nat.cast_card] at hcard ⊢
    norm_cast at hI hcard ⊢
    constructor <;> intro h <;> nlinarith
  · exact ⟨fun _ ↦ Or.inr (Cardinal.aleph0_le_mk I),
      fun _ ↦ cardinalMk_offDiagSym2_of_infinite I⟩


/-! ### 2. Shramov's Rigid Graph Construction (`shramovGraph`) -/


/-- Any self-bijection of `X` preserving `WellOrderingRel` is the identity equivalence. -/
theorem wellOrderingRel_aut_eq_refl {X : Type u} (π : X ≃ X)
    (hπ : ∀ x y : X, WellOrderingRel x y ↔ WellOrderingRel (π x) (π y)) :
    π = Equiv.refl X := by
  ext x
  induction x using WellOrderingRel.isWellOrder.wf.induction with
  | h x ih =>
    rcases trichotomous_of WellOrderingRel (π x) x with hlt | heq | hgt
    · exact False.elim (irrefl x (π.injective (ih (π x) hlt) ▸ hlt))
    · exact heq
    · exfalso
      let z := π.symm x
      have hz : WellOrderingRel z x := (hπ z x).mpr (by simpa [z] using hgt)
      have hzx : x = z := by simpa [z] using ih z hz
      exact irrefl z (hzx ▸ hz)

/-- Oriented edge type of the well-ordered tournament `G_o` on `X`, consisting of ordered pairs
`(x, y)` with `WellOrderingRel x y`. -/
@[expose]
def ShramovEdge (X : Type u) : Type u := {e : X × X // WellOrderingRel e.1 e.2}

namespace ShramovEdge

section Basic

variable {X : Type u}

/-- The two endpoints of a `ShramovEdge X` are distinct. -/
lemma fst_ne_snd (e : ShramovEdge X) : e.1.1 ≠ e.1.2 := fun h ↦ irrefl e.1.2 (h ▸ e.2)

/-- Canonical bijection between `ShramovEdge X` and `OffDiagSym2 X` induced by the strict
trichotomy of `WellOrderingRel`. -/
@[expose]
noncomputable def equivOffDiagSym2 (X : Type u) : ShramovEdge X ≃ OffDiagSym2 X where
  toFun e := OffDiagSym2.mkOfNe e.fst_ne_snd
  invFun p :=
    have hne : p.1.out.1 ≠ p.1.out.2 := fun h ↦
      p.2 (p.1.mk_fst_out_snd_out ▸ Sym2.mk_isDiag_iff.mpr h)
    @dite _ (WellOrderingRel p.1.out.1 p.1.out.2) (Classical.propDecidable _)
      (fun h ↦ ⟨(p.1.out.1, p.1.out.2), h⟩)
      (fun h ↦ ⟨(p.1.out.2, p.1.out.1),
        ((trichotomous_of WellOrderingRel p.1.out.1 p.1.out.2).resolve_left h).resolve_left hne⟩)
  left_inv e := by
    dsimp only
    set p : OffDiagSym2 X := OffDiagSym2.mkOfNe e.fst_ne_snd
    have hs : ∀ e' : ShramovEdge X, s(e'.1.1, e'.1.2) = p.1 → e' = e := by
      intro e' he'
      rcases Sym2.eq_iff.mp he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext (Prod.ext h1 h2)
      · exact False.elim (asymm e.2 (h1 ▸ h2 ▸ e'.2))
    apply hs
    by_cases h : WellOrderingRel p.1.out.1 p.1.out.2
    · simp only [h, ↓reduceDIte]; exact p.1.mk_fst_out_snd_out
    · simp only [h, ↓reduceDIte]; exact Sym2.eq_swap.trans p.1.mk_fst_out_snd_out
  right_inv p := by
    apply OffDiagSym2.ext
    dsimp only
    by_cases h : WellOrderingRel p.1.out.1 p.1.out.2
    · simp only [h, ↓reduceDIte]; exact p.1.mk_fst_out_snd_out
    · simp only [h, ↓reduceDIte]; exact Sym2.eq_swap.trans p.1.mk_fst_out_snd_out

@[simp, grind =]
lemma equivOffDiagSym2_apply (e : ShramovEdge X) :
    equivOffDiagSym2 X e = OffDiagSym2.mkOfNe e.fst_ne_snd := rfl

/-- `ShramovEdge X` is nonempty whenever `X` is nontrivial. -/
instance instNonempty [Nontrivial X] : Nonempty (ShramovEdge X) :=
  (equivOffDiagSym2 X).nonempty_congr.mpr inferInstance

/-- `ShramovEdge X` is infinite whenever `X` is infinite. -/
instance instInfinite [Infinite X] : Infinite (ShramovEdge X) :=
  Infinite.of_injective (⇑(equivOffDiagSym2 X).symm) (equivOffDiagSym2 X).symm.injective

end Basic

end ShramovEdge

/-- `ShramovEdge X` has the same cardinality as `OffDiagSym2 X`. -/
theorem cardinalMk_shramovEdge (X : Type u) : #(ShramovEdge X) = #(OffDiagSym2 X) :=
  (ShramovEdge.equivOffDiagSym2 X).cardinal_eq

/-- For every infinite type `X`, `#(ShramovEdge X) = #X`. -/
@[simp]
theorem cardinalMk_shramovEdge_of_infinite (X : Type u) [Infinite X] : #(ShramovEdge X) = #X := by
  rw [cardinalMk_shramovEdge, cardinalMk_offDiagSym2_of_infinite]

/-- Vertex type of Shramov's subdivided graph `H` associated to `X`, consisting of the base
vertices `X` and three subdivision vertices `u e`, `v e`, `w e` for each oriented edge `e`. -/
inductive ShramovVertex (X : Type u) : Type u
  /-- Base vertex corresponding to an element `x : X`. -/
  | base (x : X)
  /-- First path-subdivision vertex `u_e` adjacent to `base e.1.1` and `v e`. -/
  | u (e : ShramovEdge X)
  /-- Second path-subdivision vertex `v_e` adjacent to `u e`, `base e.1.2`, and `w e`. -/
  | v (e : ShramovEdge X)
  /-- Degree-one pendant vertex `w_e` attached at `v e`. -/
  | w (e : ShramovEdge X)

namespace ShramovVertex

/-- Sum decomposition of `ShramovVertex X` into `X` and three copies of `ShramovEdge X`. -/
@[expose]
def equivSum (X : Type u) :
    ShramovVertex X ≃ X ⊕ ShramovEdge X ⊕ ShramovEdge X ⊕ ShramovEdge X where
  toFun
    | .base x => .inl x
    | .u e => .inr (.inl e)
    | .v e => .inr (.inr (.inl e))
    | .w e => .inr (.inr (.inr e))
  invFun
    | .inl x => .base x
    | .inr (.inl e) => .u e
    | .inr (.inr (.inl e)) => .v e
    | .inr (.inr (.inr e)) => .w e
  left_inv z := by cases z <;> rfl
  right_inv z := by rcases z with x | e | e | e <;> rfl

@[simp, grind =] lemma equivSum_base {X : Type u} (x : X) : equivSum X (.base x) = .inl x := rfl
@[simp, grind =] lemma equivSum_u {X : Type u} (e : ShramovEdge X) :
    equivSum X (.u e) = .inr (.inl e) := rfl
@[simp, grind =] lemma equivSum_v {X : Type u} (e : ShramovEdge X) :
    equivSum X (.v e) = .inr (.inr (.inl e)) := rfl
@[simp, grind =] lemma equivSum_w {X : Type u} (e : ShramovEdge X) :
    equivSum X (.w e) = .inr (.inr (.inr e)) := rfl

/-- `ShramovVertex X` is nonempty whenever `X` is nonempty. -/
instance instNonempty {X : Type u} [Nonempty X] : Nonempty (ShramovVertex X) :=
  Nonempty.map base ‹_›

/-- `ShramovVertex X` is infinite whenever `X` is infinite. -/
instance instInfinite {X : Type u} [Infinite X] : Infinite (ShramovVertex X) :=
  Infinite.of_injective base fun _ _ h ↦ by injection h

end ShramovVertex

/-- For every infinite type `X`, `#(ShramovVertex X) = #X`. -/
@[simp]
theorem cardinalMk_shramovVertex_of_infinite (X : Type u) [Infinite X] :
    #(ShramovVertex X) = #X := by
  have hinf : ℵ₀ ≤ #X := Cardinal.aleph0_le_mk X
  rw [(ShramovVertex.equivSum X).cardinal_eq]
  simp only [Cardinal.mk_sum, Cardinal.lift_id, cardinalMk_shramovEdge_of_infinite]
  rw [Cardinal.add_eq_self hinf, Cardinal.add_eq_self hinf, Cardinal.add_eq_self hinf]

/-- For every infinite type `X`, `ShramovVertex X` is in bijection with `X`. -/
theorem nonempty_equiv_shramovVertex_of_infinite (X : Type u) [Infinite X] :
    Nonempty (ShramovVertex X ≃ X) :=
  Cardinal.eq.mp (cardinalMk_shramovVertex_of_infinite X)

private def shramovDirAdj {X : Type u} : ShramovVertex X → ShramovVertex X → Prop
  | .base x, .u e => x = e.1.1
  | .u e, .v e' => e = e'
  | .v e, .base y => y = e.1.2
  | .v e, .w e' => e = e'
  | _, _ => False

private lemma shramovDirAdj_irrefl {X : Type u} (z : ShramovVertex X) : ¬shramovDirAdj z z := by
  cases z <;> exact id

/-- Shramov's undirected simple graph `H` on `ShramovVertex X`, with edges `{base x, u e}`,
`{u e, v e}`, `{v e, base y}`, and `{v e, w e}` for every oriented edge `e = (x, y)`. -/
def shramovGraph (X : Type u) : SimpleGraph (ShramovVertex X) where
  Adj a b := shramovDirAdj a b ∨ shramovDirAdj b a
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun z h ↦ h.elim (shramovDirAdj_irrefl z) (shramovDirAdj_irrefl z)⟩

section ShramovGraphAPI

variable {X : Type u}

@[simp] lemma shramovGraph_adj_base_base (x y : X) :
    ¬(shramovGraph X).Adj (.base x) (.base y) := by rintro (h | h) <;> exact h

@[simp, grind =] lemma shramovGraph_adj_base_u (x : X) (e : ShramovEdge X) :
    (shramovGraph X).Adj (.base x) (.u e) ↔ x = e.1.1 := by
  change (x = e.1.1 ∨ False) ↔ x = e.1.1; simp

@[simp, grind =] lemma shramovGraph_adj_u_base (e : ShramovEdge X) (x : X) :
    (shramovGraph X).Adj (.u e) (.base x) ↔ x = e.1.1 := by
  rw [adj_comm, shramovGraph_adj_base_u]

@[simp, grind =] lemma shramovGraph_adj_base_v (y : X) (e : ShramovEdge X) :
    (shramovGraph X).Adj (.base y) (.v e) ↔ y = e.1.2 := by
  change (False ∨ y = e.1.2) ↔ y = e.1.2; simp

@[simp, grind =] lemma shramovGraph_adj_v_base (e : ShramovEdge X) (y : X) :
    (shramovGraph X).Adj (.v e) (.base y) ↔ y = e.1.2 := by
  rw [adj_comm, shramovGraph_adj_base_v]

@[simp] lemma shramovGraph_adj_base_w (x : X) (e : ShramovEdge X) :
    ¬(shramovGraph X).Adj (.base x) (.w e) := by rintro (h | h) <;> exact h

@[simp] lemma shramovGraph_adj_w_base (e : ShramovEdge X) (x : X) :
    ¬(shramovGraph X).Adj (.w e) (.base x) := by rw [adj_comm]; exact shramovGraph_adj_base_w x e

@[simp] lemma shramovGraph_adj_u_u (e e' : ShramovEdge X) :
    ¬(shramovGraph X).Adj (.u e) (.u e') := by rintro (h | h) <;> exact h

@[simp, grind =] lemma shramovGraph_adj_u_v (e e' : ShramovEdge X) :
    (shramovGraph X).Adj (.u e) (.v e') ↔ e = e' := by change (e = e' ∨ False) ↔ e = e'; simp

@[simp, grind =] lemma shramovGraph_adj_v_u (e e' : ShramovEdge X) :
    (shramovGraph X).Adj (.v e) (.u e') ↔ e' = e := by rw [adj_comm, shramovGraph_adj_u_v]

@[simp] lemma shramovGraph_adj_u_w (e e' : ShramovEdge X) :
    ¬(shramovGraph X).Adj (.u e) (.w e') := by rintro (h | h) <;> exact h

@[simp] lemma shramovGraph_adj_w_u (e e' : ShramovEdge X) :
    ¬(shramovGraph X).Adj (.w e) (.u e') := by rw [adj_comm]; exact shramovGraph_adj_u_w e' e

@[simp] lemma shramovGraph_adj_v_v (e e' : ShramovEdge X) :
    ¬(shramovGraph X).Adj (.v e) (.v e') := by rintro (h | h) <;> exact h

@[simp, grind =] lemma shramovGraph_adj_v_w (e e' : ShramovEdge X) :
    (shramovGraph X).Adj (.v e) (.w e') ↔ e = e' := by change (e = e' ∨ False) ↔ e = e'; simp

@[simp, grind =] lemma shramovGraph_adj_w_v (e e' : ShramovEdge X) :
    (shramovGraph X).Adj (.w e) (.v e') ↔ e' = e := by rw [adj_comm, shramovGraph_adj_v_w]

@[simp] lemma shramovGraph_adj_w_w (e e' : ShramovEdge X) :
    ¬(shramovGraph X).Adj (.w e) (.w e') := by rintro (h | h) <;> exact h

/-- In `shramovGraph X`, the pendant vertex `w e` has singleton neighbor set `{v e}`. -/
@[simp] theorem shramovGraph_neighborSet_w (e : ShramovEdge X) :
    (shramovGraph X).neighborSet (.w e) = {.v e} := by
  ext z; cases z <;> simp [mem_neighborSet, eq_comm]

/-- In `shramovGraph X`, `u e` has two-element neighbor set `{base e.1.1, v e}`. -/
@[simp] theorem shramovGraph_neighborSet_u (e : ShramovEdge X) :
    (shramovGraph X).neighborSet (.u e) = {.base e.1.1, .v e} := by
  ext z; cases z <;> simp [mem_neighborSet, eq_comm]

/-- In `shramovGraph X`, `v e` has three-element neighbor set `{u e, base e.1.2, w e}`. -/
@[simp] theorem shramovGraph_neighborSet_v (e : ShramovEdge X) :
    (shramovGraph X).neighborSet (.v e) = {.u e, .base e.1.2, .w e} := by
  ext z; cases z <;> simp [mem_neighborSet, eq_comm]

/-- Every pendant vertex `w e` has finite neighbor set in `shramovGraph X`. -/
theorem shramovGraph_finite_neighborSet_w (e : ShramovEdge X) :
    ((shramovGraph X).neighborSet (.w e)).Finite := by
  rw [shramovGraph_neighborSet_w]; exact Set.finite_singleton _

/-- Every vertex `u e` has finite neighbor set in `shramovGraph X`. -/
theorem shramovGraph_finite_neighborSet_u (e : ShramovEdge X) :
    ((shramovGraph X).neighborSet (.u e)).Finite := by
  rw [shramovGraph_neighborSet_u]; exact (Set.finite_singleton _).insert _

/-- Every vertex `v e` has finite neighbor set in `shramovGraph X`. -/
theorem shramovGraph_finite_neighborSet_v (e : ShramovEdge X) :
    ((shramovGraph X).neighborSet (.v e)).Finite := by
  rw [shramovGraph_neighborSet_v]; exact ((Set.finite_singleton _).insert _).insert _

/-- Every pendant vertex `w e` has degree (`Set.ncard` of `neighborSet`) equal to `1`. -/
theorem shramovGraph_ncard_neighborSet_w (e : ShramovEdge X) :
    ((shramovGraph X).neighborSet (.w e)).ncard = 1 := by
  rw [shramovGraph_neighborSet_w, Set.ncard_singleton]

/-- Every vertex `u e` has degree (`Set.ncard` of `neighborSet`) equal to `2`. -/
theorem shramovGraph_ncard_neighborSet_u (e : ShramovEdge X) :
    ((shramovGraph X).neighborSet (.u e)).ncard = 2 := by
  rw [shramovGraph_neighborSet_u, Set.ncard_pair (by simp)]

/-- Every vertex `v e` has degree (`Set.ncard` of `neighborSet`) equal to `3`. -/
theorem shramovGraph_ncard_neighborSet_v (e : ShramovEdge X) :
    ((shramovGraph X).neighborSet (.v e)).ncard = 3 := by
  rw [shramovGraph_neighborSet_v,
    Set.ncard_insert_of_notMem (by simp) ((Set.finite_singleton _).insert _),
    Set.ncard_pair (by simp)]

/-- When `X` is infinite, every base vertex `base x` has an infinite neighbor set in
`shramovGraph X`. -/
theorem shramovGraph_infinite_neighborSet_base [Infinite X] (x : X) :
    ((shramovGraph X).neighborSet (.base x)).Infinite := by
  classical
  have : Infinite {y : X // y ≠ x} := infinite_subtype_ne x
  let emb : {y : X // y ≠ x} → (shramovGraph X).neighborSet (.base x) := fun y ↦
    if hxy : WellOrderingRel x y.1 then
      ⟨.u ⟨(x, y.1), hxy⟩, (shramovGraph_adj_base_u x ⟨(x, y.1), hxy⟩).mpr rfl⟩
    else
      ⟨.v ⟨(y.1, x), ((trichotomous_of WellOrderingRel x y.1).resolve_left hxy).resolve_left
        y.2.symm⟩, (shramovGraph_adj_base_v x _).mpr rfl⟩
  have hinj : Function.Injective emb := by
    intro y₁ y₂ h
    have hval : (emb y₁).1 = (emb y₂).1 := congrArg Subtype.val h
    dsimp only [emb] at hval
    by_cases h₁ : WellOrderingRel x y₁.1 <;> by_cases h₂ : WellOrderingRel x y₂.1 <;>
      simp only [h₁, h₂, ↓reduceDIte] at hval
    · injection hval with he; injection he with hp; exact Subtype.ext (Prod.mk.inj hp).2
    · nomatch hval
    · nomatch hval
    · injection hval with he; injection he with hp; exact Subtype.ext (Prod.mk.inj hp).1
  have : Infinite ((shramovGraph X).neighborSet (.base x)) := Infinite.of_injective emb hinj
  exact Set.infinite_coe_iff.mp inferInstance

/-- When `X` is infinite, a vertex of `shramovGraph X` has infinite neighbor set if and only if it
is a base vertex `base x`. -/
theorem shramovGraph_infinite_neighborSet_iff [Infinite X] (z : ShramovVertex X) :
    ((shramovGraph X).neighborSet z).Infinite ↔ ∃ x : X, z = .base x := by
  cases z with
  | base x => exact ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ shramovGraph_infinite_neighborSet_base x⟩
  | u e => exact ⟨fun h ↦ False.elim (h (shramovGraph_finite_neighborSet_u e)),
      by rintro ⟨_, h⟩; nomatch h⟩
  | v e => exact ⟨fun h ↦ False.elim (h (shramovGraph_finite_neighborSet_v e)),
      by rintro ⟨_, h⟩; nomatch h⟩
  | w e => exact ⟨fun h ↦ False.elim (h (shramovGraph_finite_neighborSet_w e)),
      by rintro ⟨_, h⟩; nomatch h⟩

private lemma iso_image_neighborSet {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (a : V) : φ '' G.neighborSet a = H.neighborSet (φ a) := by
  ext b; simp only [Set.mem_image, mem_neighborSet]
  exact ⟨fun ⟨c, hc, hcb⟩ ↦ hcb ▸ φ.map_rel_iff.mpr hc,
    fun hb ↦ ⟨φ.symm b, by rwa [← φ.map_rel_iff, φ.apply_symm_apply], φ.apply_symm_apply b⟩⟩

private lemma iso_infinite_neighborSet_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (a : V) : (H.neighborSet (φ a)).Infinite ↔ (G.neighborSet a).Infinite := by
  rw [← iso_image_neighborSet φ a, Set.infinite_image_iff φ.injective.injOn]

private lemma iso_ncard_neighborSet {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (a : V) : (H.neighborSet (φ a)).ncard = (G.neighborSet a).ncard := by
  rw [← iso_image_neighborSet φ a, Set.ncard_image_of_injective _ φ.injective]

private lemma shramovGraph_path3_iff {a b : X} {p q : ShramovVertex X} :
    (shramovGraph X).Adj (.base a) p ∧ (shramovGraph X).Adj p q ∧
        (shramovGraph X).Adj q (.base b) ↔
      (∃ e : ShramovEdge X, e.1 = (a, b) ∧ p = .u e ∧ q = .v e) ∨
        (∃ e : ShramovEdge X, e.1 = (b, a) ∧ p = .v e ∧ q = .u e) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    cases p with
    | base _ => exact False.elim (shramovGraph_adj_base_base _ _ h1)
    | w _ => exact False.elim (shramovGraph_adj_base_w _ _ h1)
    | u e₁ =>
      have ha : a = e₁.1.1 := (shramovGraph_adj_base_u a e₁).mp h1
      cases q with
      | base _ => exact False.elim (shramovGraph_adj_base_base _ _ h3)
      | u _ => exact False.elim (shramovGraph_adj_u_u _ _ h2)
      | w _ => exact False.elim (shramovGraph_adj_u_w _ _ h2)
      | v e₂ =>
        subst ha
        obtain rfl : e₁ = e₂ := (shramovGraph_adj_u_v e₁ e₂).mp h2
        have hb : b = e₁.1.2 := (shramovGraph_adj_v_base e₁ b).mp h3
        exact Or.inl ⟨e₁, Prod.ext rfl hb.symm, rfl, rfl⟩
    | v e₁ =>
      have ha : a = e₁.1.2 := (shramovGraph_adj_base_v a e₁).mp h1
      cases q with
      | base _ => exact False.elim (shramovGraph_adj_base_base _ _ h3)
      | v _ => exact False.elim (shramovGraph_adj_v_v _ _ h2)
      | w _ => exact False.elim (shramovGraph_adj_w_base _ _ h3)
      | u e₂ =>
        subst ha
        obtain rfl : e₂ = e₁ := (shramovGraph_adj_v_u e₁ e₂).mp h2
        have hb : b = e₂.1.1 := (shramovGraph_adj_u_base e₂ b).mp h3
        exact Or.inr ⟨e₂, Prod.ext hb.symm rfl, rfl, rfl⟩
  · rintro (⟨e, he, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩) <;>
      exact ⟨by simp [he], by simp, by simp [he]⟩

/-- Shramov's rigidity theorem: for every infinite type `X`, `shramovGraph X` has no non-identity
automorphisms. -/
theorem shramovGraph_aut_eq_refl [Infinite X]
    (ν : shramovGraph X ≃g shramovGraph X) : ν = RelIso.refl _ := by
  classical
  have hbase_mem : ∀ (φ : shramovGraph X ≃g shramovGraph X) (x : X),
      ∃ y : X, φ (.base x) = .base y := fun φ x ↦
    (shramovGraph_infinite_neighborSet_iff (φ (.base x))).mp
      ((iso_infinite_neighborSet_iff φ (.base x)).mpr (shramovGraph_infinite_neighborSet_base x))
  let πFun : X → X := fun x ↦ (hbase_mem ν x).choose
  have hπFun : ∀ x : X, ν (.base x) = .base (πFun x) := fun x ↦ (hbase_mem ν x).choose_spec
  let πInv : X → X := fun x ↦ (hbase_mem ν.symm x).choose
  have hπInv : ∀ x : X, ν.symm (.base x) = .base (πInv x) :=
    fun x ↦ (hbase_mem ν.symm x).choose_spec
  let π : X ≃ X :=
    { toFun := πFun
      invFun := πInv
      left_inv := fun x ↦ by
        have h := ν.symm_apply_apply (.base x); rw [hπFun, hπInv] at h; injection h
      right_inv := fun x ↦ by
        have h := ν.apply_symm_apply (.base x); rw [hπInv, hπFun] at h; injection h }
  have hν_base : ∀ x : X, ν (.base x) = .base (π x) := hπFun
  have hpath_step : ∀ e : ShramovEdge X,
      ∃ f : ShramovEdge X, f.1 = (π e.1.1, π e.1.2) ∧ ν (.u e) = .u f ∧ ν (.v e) = .v f := by
    intro e
    have hp1 : (shramovGraph X).Adj (.base (π e.1.1)) (ν (.u e)) := by
      rw [← hν_base]; exact ν.map_rel_iff.mpr (by simp)
    have hp2 : (shramovGraph X).Adj (ν (.u e)) (ν (.v e)) := ν.map_rel_iff.mpr (by simp)
    have hp3 : (shramovGraph X).Adj (ν (.v e)) (.base (π e.1.2)) := by
      rw [← hν_base]; exact ν.map_rel_iff.mpr (by simp)
    rcases shramovGraph_path3_iff.mp ⟨hp1, hp2, hp3⟩ with ⟨f, hf⟩ | ⟨f, _, _, hve⟩
    · exact ⟨f, hf⟩
    · exfalso
      have hdeg := iso_ncard_neighborSet ν (.v e)
      rw [hve, shramovGraph_ncard_neighborSet_u, shramovGraph_ncard_neighborSet_v] at hdeg
      omega
  have hord : ∀ x y : X, WellOrderingRel x y ↔ WellOrderingRel (π x) (π y) := by
    intro x y; constructor
    · intro hxy
      rcases hpath_step ⟨(x, y), hxy⟩ with ⟨f, hf, -, -⟩
      have h := f.2; rwa [hf] at h
    · intro hxy
      rcases trichotomous_of WellOrderingRel x y with hlt | rfl | hgt
      · exact hlt
      · exact False.elim (irrefl (π x) hxy)
      · rcases hpath_step ⟨(y, x), hgt⟩ with ⟨f, hf, -, -⟩
        have h := f.2; rw [hf] at h
        exact False.elim (asymm hxy h)
  have hπ_id : π = Equiv.refl X := wellOrderingRel_aut_eq_refl π hord
  have hbase_fix : ∀ x : X, ν (.base x) = .base x := fun x ↦ by rw [hν_base, hπ_id]; rfl
  have huv_fix : ∀ e : ShramovEdge X, ν (.u e) = .u e ∧ ν (.v e) = .v e := by
    intro e; rcases hpath_step e with ⟨f, hf, hu, hv⟩
    rw [hπ_id] at hf; obtain rfl : f = e := Subtype.ext hf; exact ⟨hu, hv⟩
  have hw_fix : ∀ e : ShramovEdge X, ν (.w e) = .w e := by
    intro e
    have hadj : (shramovGraph X).Adj (.v e) (ν (.w e)) := by
      rw [← (huv_fix e).2]; exact ν.map_rel_iff.mpr (by simp)
    have hmem : ν (.w e) ∈ (shramovGraph X).neighborSet (.v e) := hadj
    rw [shramovGraph_neighborSet_v] at hmem
    rcases hmem with h | h | h
    · exfalso; have heq := ν.injective (h.trans (huv_fix e).1.symm); nomatch heq
    · exfalso; have heq := ν.injective (h.trans (hbase_fix e.1.2).symm); nomatch heq
    · exact h
  ext z
  cases z with
  | base x => exact hbase_fix x
  | u e => exact (huv_fix e).1
  | v e => exact (huv_fix e).2
  | w e => exact hw_fix e

/-- The automorphism group `shramovGraph X ≃g shramovGraph X` is a subsingleton for infinite `X`. -/
instance instSubsingletonAutShramovGraph (X : Type u) [Infinite X] :
    Subsingleton (shramovGraph X ≃g shramovGraph X) :=
  ⟨fun ν₁ ν₂ ↦ (shramovGraph_aut_eq_refl ν₁).trans (shramovGraph_aut_eq_refl ν₂).symm⟩

end ShramovGraphAPI


/-! ### 3. `{1, 1 + δ}` Graph Metric, Shramov's Generic Metric Space, and Finite Generic Spaces -/


/-- Wrapper equipping the vertex set `V` of a simple graph `G` with the `{1, 1 + δ}` perturbation
metric (`0 < δ < 1`), assigning distance `0` on the diagonal, `1 + δ` to adjacent pairs, and `1`
to distinct non-adjacent pairs. -/
@[ext]
structure GraphOnePlusMetric {V : Type u} (G : SimpleGraph V) (δ : ℝ)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) : Type u where
  /-- Underlying vertex of `G`. -/
  val : V

section GraphOnePlusMetricAPI

variable {V : Type u} (G : SimpleGraph V) (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)

/-- Canonical equivalence between `GraphOnePlusMetric G δ hδ₀ hδ₁` and `V`. -/
@[expose]
def GraphOnePlusMetric.equivVal : GraphOnePlusMetric G δ hδ₀ hδ₁ ≃ V where
  toFun a := a.val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma GraphOnePlusMetric.equivVal_apply (a : GraphOnePlusMetric G δ hδ₀ hδ₁) :
    GraphOnePlusMetric.equivVal G δ hδ₀ hδ₁ a = a.val := rfl

@[simp, grind =] lemma GraphOnePlusMetric.equivVal_symm_apply (v : V) :
    (GraphOnePlusMetric.equivVal G δ hδ₀ hδ₁).symm v = ⟨v⟩ := rfl

/-- `GraphOnePlusMetric` inherits `Nonempty` from `V`. -/
instance GraphOnePlusMetric.instNonempty [Nonempty V] :
    Nonempty (GraphOnePlusMetric G δ hδ₀ hδ₁) :=
  (GraphOnePlusMetric.equivVal G δ hδ₀ hδ₁).nonempty_congr.mpr ‹_›

/-- `GraphOnePlusMetric` inherits `Nontrivial` from `V`. -/
instance GraphOnePlusMetric.instNontrivial [Nontrivial V] :
    Nontrivial (GraphOnePlusMetric G δ hδ₀ hδ₁) :=
  (GraphOnePlusMetric.equivVal G δ hδ₀ hδ₁).symm.injective.nontrivial

/-- `GraphOnePlusMetric` inherits `Infinite` from `V`. -/
instance GraphOnePlusMetric.instInfinite [Infinite V] :
    Infinite (GraphOnePlusMetric G δ hδ₀ hδ₁) :=
  Infinite.of_injective (⇑(GraphOnePlusMetric.equivVal G δ hδ₀ hδ₁).symm)
    (GraphOnePlusMetric.equivVal G δ hδ₀ hδ₁).symm.injective

/-- `GraphOnePlusMetric` inherits `Fintype` from `V`. -/
instance GraphOnePlusMetric.instFintype [Fintype V] :
    Fintype (GraphOnePlusMetric G δ hδ₀ hδ₁) :=
  Fintype.ofEquiv V (GraphOnePlusMetric.equivVal G δ hδ₀ hδ₁).symm

/-- `GraphOnePlusMetric` inherits `Finite` from `V`. -/
instance GraphOnePlusMetric.instFinite [Finite V] :
    Finite (GraphOnePlusMetric G δ hδ₀ hδ₁) :=
  Finite.of_equiv V (GraphOnePlusMetric.equivVal G δ hδ₀ hδ₁).symm

/-- Distance function on `GraphOnePlusMetric G δ hδ₀ hδ₁`: `0` if `a = b`, `1 + δ` if
`G.Adj a.val b.val`, and `1` otherwise. -/
noncomputable instance GraphOnePlusMetric.instDist :
    Dist (GraphOnePlusMetric G δ hδ₀ hδ₁) where
  dist a b :=
    have := Classical.propDecidable (a = b)
    have := Classical.propDecidable (G.Adj a.val b.val)
    if a = b then 0 else if G.Adj a.val b.val then 1 + δ else 1

section ImplicitParams

variable {G δ hδ₀ hδ₁}

lemma GraphOnePlusMetric.dist_def (a b : GraphOnePlusMetric G δ hδ₀ hδ₁) :
    dist a b =
      (have := Classical.propDecidable (a = b)
       have := Classical.propDecidable (G.Adj a.val b.val)
       if a = b then 0 else if G.Adj a.val b.val then 1 + δ else 1) := rfl

lemma GraphOnePlusMetric.dist_self_eq (a : GraphOnePlusMetric G δ hδ₀ hδ₁) : dist a a = 0 := by
  classical simp [GraphOnePlusMetric.dist_def]

/-- Adjacent vertices in `G` sit at distance `1 + δ`. -/
theorem GraphOnePlusMetric.dist_of_adj {a b : GraphOnePlusMetric G δ hδ₀ hδ₁}
    (h : G.Adj a.val b.val) : dist a b = 1 + δ := by
  classical
  have hne : a ≠ b := fun hab ↦ G.ne_of_adj h (congrArg GraphOnePlusMetric.val hab)
  simp [GraphOnePlusMetric.dist_def, hne, h]

/-- Distinct non-adjacent vertices in `G` sit at distance `1`. -/
theorem GraphOnePlusMetric.dist_of_ne_of_not_adj {a b : GraphOnePlusMetric G δ hδ₀ hδ₁}
    (hne : a ≠ b) (h : ¬G.Adj a.val b.val) : dist a b = 1 := by
  classical simp [GraphOnePlusMetric.dist_def, hne, h]

/-- Every pair of distinct vertices in `GraphOnePlusMetric G δ hδ₀ hδ₁` has distance `1` or
`1 + δ`. -/
theorem GraphOnePlusMetric.dist_eq_one_or_one_add_of_ne {a b : GraphOnePlusMetric G δ hδ₀ hδ₁}
    (hne : a ≠ b) : dist a b = 1 ∨ dist a b = 1 + δ := by
  by_cases h : G.Adj a.val b.val
  · exact Or.inr (GraphOnePlusMetric.dist_of_adj h)
  · exact Or.inl (GraphOnePlusMetric.dist_of_ne_of_not_adj hne h)

/-- Every pair of distinct vertices has distance at least `1`. -/
theorem GraphOnePlusMetric.one_le_dist_of_ne {a b : GraphOnePlusMetric G δ hδ₀ hδ₁}
    (hne : a ≠ b) : 1 ≤ dist a b := by
  rcases GraphOnePlusMetric.dist_eq_one_or_one_add_of_ne hne with h | h <;> linarith

/-- Every pair of vertices has distance at most `1 + δ`. -/
theorem GraphOnePlusMetric.dist_le_one_add (a b : GraphOnePlusMetric G δ hδ₀ hδ₁) :
    dist a b ≤ 1 + δ := by
  by_cases hne : a = b
  · subst hne; rw [GraphOnePlusMetric.dist_self_eq]; linarith
  · rcases GraphOnePlusMetric.dist_eq_one_or_one_add_of_ne hne with h | h <;> linarith

/-- Every triple of pairwise distinct vertices in `GraphOnePlusMetric G δ hδ₀ hδ₁` satisfies the
strict triangle slack bound `1 - δ ≤ dist a b + dist b c - dist a c`. -/
theorem GraphOnePlusMetric.one_sub_le_triangleSlack
    {a b c : GraphOnePlusMetric G δ hδ₀ hδ₁} (hab : a ≠ b) (hbc : b ≠ c) :
    1 - δ ≤ dist a b + dist b c - dist a c := by
  linarith [GraphOnePlusMetric.one_le_dist_of_ne hab, GraphOnePlusMetric.one_le_dist_of_ne hbc,
    GraphOnePlusMetric.dist_le_one_add a c]

end ImplicitParams

/-- `MetricSpace` structure on `GraphOnePlusMetric G δ hδ₀ hδ₁` whenever `0 < δ < 1`. -/
noncomputable instance GraphOnePlusMetric.instMetricSpace :
    MetricSpace (GraphOnePlusMetric G δ hδ₀ hδ₁) where
  dist_self := GraphOnePlusMetric.dist_self_eq
  dist_comm a b := by
    classical
    by_cases hab : a = b
    · subst hab; rfl
    · simp [GraphOnePlusMetric.dist_def, hab, Ne.symm hab, G.adj_comm]
  dist_triangle a b c := by
    by_cases hab : a = b
    · subst hab; rw [GraphOnePlusMetric.dist_self_eq, zero_add]
    · by_cases hbc : b = c
      · subst hbc; rw [GraphOnePlusMetric.dist_self_eq, add_zero]
      · linarith [GraphOnePlusMetric.one_sub_le_triangleSlack hab hbc]
  eq_of_dist_eq_zero {a b} h := by
    by_contra hne; linarith [GraphOnePlusMetric.one_le_dist_of_ne hne]

/-- `GraphOnePlusMetric G δ hδ₀ hδ₁` is a bounded metric space. -/
instance GraphOnePlusMetric.instBoundedSpace :
    BoundedSpace (GraphOnePlusMetric G δ hδ₀ hδ₁) where
  bounded_univ := isBounded_iff.mpr ⟨1 + δ, fun a _ b _ ↦ GraphOnePlusMetric.dist_le_one_add a b⟩

/-- The diameter of `GraphOnePlusMetric G δ hδ₀ hδ₁` is at most `1 + δ`. -/
theorem diam_univ_graphOnePlusMetric_le :
    diam (Set.univ : Set (GraphOnePlusMetric G δ hδ₀ hδ₁)) ≤ 1 + δ :=
  diam_le_of_forall_dist_le (by linarith) fun a _ b _ ↦ GraphOnePlusMetric.dist_le_one_add a b

section Distortion

variable {G δ hδ₀ hδ₁}

/-- Adjacency in `G` is recovered metrically in `GraphOnePlusMetric G δ hδ₀ hδ₁` as the level set
`dist a b = 1 + δ`. -/
theorem GraphOnePlusMetric.adj_iff_dist_eq (a b : GraphOnePlusMetric G δ hδ₀ hδ₁) :
    G.Adj a.val b.val ↔ dist a b = 1 + δ := by
  refine ⟨GraphOnePlusMetric.dist_of_adj, fun hd ↦ ?_⟩
  by_cases hab : a = b
  · subst hab; rw [dist_self] at hd; linarith
  · by_contra hnadj; linarith [GraphOnePlusMetric.dist_of_ne_of_not_adj hab hnadj]

/-- For every self-bijection `f` of `GraphOnePlusMetric G δ hδ₀ hδ₁` and every pair `(a, b)`,
`|dist a b - dist (f a) (f b)| ≤ δ`. -/
theorem GraphOnePlusMetric.abs_dist_sub_dist_le
    (f : GraphOnePlusMetric G δ hδ₀ hδ₁ ≃ GraphOnePlusMetric G δ hδ₀ hδ₁)
    (a b : GraphOnePlusMetric G δ hδ₀ hδ₁) : |dist a b - dist (f a) (f b)| ≤ δ := by
  by_cases hab : a = b
  · subst hab; simp [le_of_lt hδ₀]
  · rcases GraphOnePlusMetric.dist_eq_one_or_one_add_of_ne hab with h1 | h1 <;>
      rcases GraphOnePlusMetric.dist_eq_one_or_one_add_of_ne (f.injective.ne hab) with h2 | h2 <;>
      rw [h1, h2]
    · simp [le_of_lt hδ₀]
    · rw [show (1 : ℝ) - (1 + δ) = -δ by ring, abs_neg, abs_of_pos hδ₀]
    · rw [show (1 + δ) - 1 = δ by ring, abs_of_pos hδ₀]
    · simp [le_of_lt hδ₀]

/-- Extended-real distortion upper bound: every self-bijection `f` of
`GraphOnePlusMetric G δ hδ₀ hδ₁` has distortion at most `ENNReal.ofReal δ`. -/
theorem GraphOnePlusMetric.iSup_edist_dist_le
    (f : GraphOnePlusMetric G δ hδ₀ hδ₁ ≃ GraphOnePlusMetric G δ hδ₀ hδ₁) :
    (⨆ (a : GraphOnePlusMetric G δ hδ₀ hδ₁) (b : GraphOnePlusMetric G δ hδ₀ hδ₁),
      edist (dist a b) (dist (f a) (f b))) ≤ ENNReal.ofReal δ := by
  refine iSup₂_le fun a b ↦ ?_
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (GraphOnePlusMetric.abs_dist_sub_dist_le f a b)

/-- Every self-bijection `f` of `GraphOnePlusMetric G δ hδ₀ hδ₁` that fails to preserve `G.Adj`
has exact extended-real distortion `ENNReal.ofReal δ`. -/
theorem GraphOnePlusMetric.iSup_edist_dist_eq_of_not_adj_iff
    {f : GraphOnePlusMetric G δ hδ₀ hδ₁ ≃ GraphOnePlusMetric G δ hδ₀ hδ₁}
    (hf : ¬∀ a b : GraphOnePlusMetric G δ hδ₀ hδ₁,
      G.Adj a.val b.val ↔ G.Adj (f a).val (f b).val) :
    (⨆ (a : GraphOnePlusMetric G δ hδ₀ hδ₁) (b : GraphOnePlusMetric G δ hδ₀ hδ₁),
      edist (dist a b) (dist (f a) (f b))) = ENNReal.ofReal δ := by
  apply le_antisymm (GraphOnePlusMetric.iSup_edist_dist_le f)
  push Not at hf
  rcases hf with ⟨a, b, ⟨hadj, hnadj⟩ | ⟨hnadj, hadj⟩⟩
  · have hab : a ≠ b := fun h ↦ G.ne_of_adj hadj (congrArg GraphOnePlusMetric.val h)
    have heq : edist (dist a b) (dist (f a) (f b)) = ENNReal.ofReal δ := by
      rw [edist_dist, Real.dist_eq, GraphOnePlusMetric.dist_of_adj hadj,
        GraphOnePlusMetric.dist_of_ne_of_not_adj (f.injective.ne hab) hnadj,
        show (1 + δ) - 1 = δ by ring, abs_of_pos hδ₀]
    exact heq ▸ le_iSup₂_of_le a b le_rfl
  · have hfab : f a ≠ f b := fun h ↦ G.ne_of_adj hadj (congrArg GraphOnePlusMetric.val h)
    have hab : a ≠ b := fun h ↦ hfab (congrArg f h)
    have heq : edist (dist a b) (dist (f a) (f b)) = ENNReal.ofReal δ := by
      rw [edist_dist, Real.dist_eq, GraphOnePlusMetric.dist_of_ne_of_not_adj hab hnadj,
        GraphOnePlusMetric.dist_of_adj hadj,
        show (1 : ℝ) - (1 + δ) = -δ by ring, abs_neg, abs_of_pos hδ₀]
    exact heq ▸ le_iSup₂_of_le a b le_rfl

end Distortion

end GraphOnePlusMetricAPI

/-! ### 4. Shramov's Generic Metric Space `ShramovSpace` -/

/-- Shramov's `{1, 1 + δ}` metric space on `ShramovVertex X` (`0 < δ < 1`). -/
abbrev ShramovSpace (X : Type u) (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) : Type u :=
  GraphOnePlusMetric (shramovGraph X) δ hδ₀ hδ₁

/-- For every infinite type `X`, `#(ShramovSpace X δ hδ₀ hδ₁) = #X`. -/
theorem cardinalMk_shramovSpace (X : Type u) [Infinite X] (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    #(ShramovSpace X δ hδ₀ hδ₁) = #X := by
  rw [(GraphOnePlusMetric.equivVal (shramovGraph X) δ hδ₀ hδ₁).cardinal_eq,
    cardinalMk_shramovVertex_of_infinite]

/-- For every infinite type `X`, `ShramovSpace X δ hδ₀ hδ₁` is in bijection with `X`. -/
theorem nonempty_equiv_shramovSpace (X : Type u) [Infinite X] (δ : ℝ)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) : Nonempty (ShramovSpace X δ hδ₀ hδ₁ ≃ X) :=
  Cardinal.eq.mp (cardinalMk_shramovSpace X δ hδ₀ hδ₁)

/-- For every infinite type `X`, `3 ≤ #(ShramovSpace X δ hδ₀ hδ₁)`. -/
theorem three_le_cardinalMk_shramovSpace (X : Type u) [Infinite X] (δ : ℝ)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) : 3 ≤ #(ShramovSpace X δ hδ₀ hδ₁) := by
  rw [cardinalMk_shramovSpace]
  exact le_trans (by norm_num) (Cardinal.aleph0_le_mk X)

section ShramovSpaceAPI

variable {X : Type u} [Infinite X] {δ : ℝ} {hδ₀ : 0 < δ} {hδ₁ : δ < 1}

/-- Existence of distinct vertices at exact distance `1` in `ShramovSpace X δ hδ₀ hδ₁`. -/
theorem exists_ne_dist_eq_one_shramovSpace :
    ∃ a b : ShramovSpace X δ hδ₀ hδ₁, a ≠ b ∧ dist a b = 1 := by
  obtain ⟨e⟩ : Nonempty (ShramovEdge X) := inferInstance
  have hne : (⟨.u e⟩ : ShramovSpace X δ hδ₀ hδ₁) ≠ ⟨.w e⟩ :=
    fun h ↦ by have hv := congrArg GraphOnePlusMetric.val h; nomatch hv
  exact ⟨⟨.u e⟩, ⟨.w e⟩, hne, GraphOnePlusMetric.dist_of_ne_of_not_adj hne (by simp)⟩

/-- Exact diameter `diam univ = 1 + δ` of `ShramovSpace X δ hδ₀ hδ₁`. -/
theorem diam_univ_shramovSpace :
    diam (Set.univ : Set (ShramovSpace X δ hδ₀ hδ₁)) = 1 + δ := by
  apply le_antisymm (diam_univ_graphOnePlusMetric_le _ δ hδ₀ hδ₁)
  obtain ⟨e⟩ : Nonempty (ShramovEdge X) := inferInstance
  have hd : dist (⟨.u e⟩ : ShramovSpace X δ hδ₀ hδ₁) ⟨.v e⟩ = 1 + δ :=
    GraphOnePlusMetric.dist_of_adj (by simp)
  rw [← hd]
  exact dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ _) (Set.mem_univ _)

/-- Exact minimum pairwise separation `s(V) = 1` in `ℝ` for `ShramovSpace X δ hδ₀ hδ₁`. -/
theorem sInf_dist_shramovSpace :
    sInf {r : ℝ | ∃ a b : ShramovSpace X δ hδ₀ hδ₁, a ≠ b ∧ r = dist a b} = 1 := by
  rcases exists_ne_dist_eq_one_shramovSpace (X := X) (hδ₀ := hδ₀) (hδ₁ := hδ₁) with
    ⟨a₀, b₀, hne₀, hd₀⟩
  refine le_antisymm (csInf_le ⟨1, ?_⟩ ⟨a₀, b₀, hne₀, hd₀.symm⟩)
    (le_csInf ⟨1, a₀, b₀, hne₀, hd₀.symm⟩ ?_) <;>
    (rintro r ⟨a, b, hne, rfl⟩; exact GraphOnePlusMetric.one_le_dist_of_ne hne)

/-- Exact minimum pairwise separation `1` in `ℝ≥0∞` for `ShramovSpace X δ hδ₀ hδ₁`. -/
theorem iInf_edist_shramovSpace :
    (⨅ p : {p : ShramovSpace X δ hδ₀ hδ₁ × ShramovSpace X δ hδ₀ hδ₁ // p.1 ≠ p.2},
      edist p.1.1 p.1.2) = 1 := by
  rcases exists_ne_dist_eq_one_shramovSpace (X := X) (hδ₀ := hδ₀) (hδ₁ := hδ₁) with
    ⟨a₀, b₀, hne₀, hd₀⟩
  apply le_antisymm
  · refine iInf_le_of_le ⟨(a₀, b₀), hne₀⟩ ?_
    rw [edist_dist, hd₀, ENNReal.ofReal_one]
  · refine le_iInf fun p ↦ ?_
    rw [edist_dist, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (GraphOnePlusMetric.one_le_dist_of_ne p.2)

/-- Existence of a pairwise distinct triple in `ShramovSpace X δ hδ₀ hδ₁` achieving the minimum
triangle slack `1 - δ` (via `u e`, `w e'`, `v e` for two distinct edges `e ≠ e'`). -/
theorem exists_triangleSlack_eq_one_sub_shramovSpace :
    ∃ a b c : ShramovSpace X δ hδ₀ hδ₁,
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ dist a b + dist b c - dist a c = 1 - δ := by
  obtain ⟨e, e', hee'⟩ := exists_pair_ne (ShramovEdge X)
  let a : ShramovSpace X δ hδ₀ hδ₁ := ⟨.u e⟩
  let b : ShramovSpace X δ hδ₀ hδ₁ := ⟨.w e'⟩
  let c : ShramovSpace X δ hδ₀ hδ₁ := ⟨.v e⟩
  have hab : a ≠ b := fun h ↦ by have hv := congrArg GraphOnePlusMetric.val h; nomatch hv
  have hbc : b ≠ c := fun h ↦ by have hv := congrArg GraphOnePlusMetric.val h; nomatch hv
  have hca : c ≠ a := fun h ↦ by have hv := congrArg GraphOnePlusMetric.val h; nomatch hv
  refine ⟨a, b, c, hab, hbc, hca, ?_⟩
  rw [GraphOnePlusMetric.dist_of_ne_of_not_adj hab (by simp [a, b]),
    GraphOnePlusMetric.dist_of_ne_of_not_adj hbc (by simp [b, c, hee']),
    GraphOnePlusMetric.dist_of_adj (by simp [a, c])]
  ring

/-- Exact minimum strict triangle slack `t(V) = 1 - δ` in `ℝ` for `ShramovSpace X δ hδ₀ hδ₁`. -/
theorem sInf_triangleSlack_shramovSpace :
    sInf {r : ℝ | ∃ a b c : ShramovSpace X δ hδ₀ hδ₁,
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ r = dist a b + dist b c - dist a c} = 1 - δ := by
  rcases exists_triangleSlack_eq_one_sub_shramovSpace (X := X) (hδ₀ := hδ₀) (hδ₁ := hδ₁) with
    ⟨a₀, b₀, c₀, hab₀, hbc₀, hca₀, hslack₀⟩
  refine le_antisymm (csInf_le ⟨1 - δ, ?_⟩ ⟨a₀, b₀, c₀, hab₀, hbc₀, hca₀, hslack₀.symm⟩)
    (le_csInf ⟨1 - δ, a₀, b₀, c₀, hab₀, hbc₀, hca₀, hslack₀.symm⟩ ?_) <;>
    (rintro r ⟨a, b, c, hab, hbc, -, rfl⟩
     exact GraphOnePlusMetric.one_sub_le_triangleSlack hab hbc)

/-- Every non-identity bijection `f` of `ShramovSpace X δ hδ₀ hδ₁` onto itself has exact
extended-real distortion `ENNReal.ofReal δ`. -/
theorem iSup_edist_dist_shramovSpace_of_ne_refl
    {f : ShramovSpace X δ hδ₀ hδ₁ ≃ ShramovSpace X δ hδ₀ hδ₁} (hf : f ≠ Equiv.refl _) :
    (⨆ (a : ShramovSpace X δ hδ₀ hδ₁) (b : ShramovSpace X δ hδ₀ hδ₁),
      edist (dist a b) (dist (f a) (f b))) = ENNReal.ofReal δ := by
  apply GraphOnePlusMetric.iSup_edist_dist_eq_of_not_adj_iff
  intro hadj_iff; apply hf
  let eV := GraphOnePlusMetric.equivVal (shramovGraph X) δ hδ₀ hδ₁
  let ν : shramovGraph X ≃g shramovGraph X :=
    { toEquiv := eV.symm.trans (f.trans eV)
      map_rel_iff' := fun {z₁ z₂} ↦ (hadj_iff ⟨z₁⟩ ⟨z₂⟩).symm }
  have hν : ν = RelIso.refl _ := shramovGraph_aut_eq_refl ν
  ext a; exact DFunLike.congr_fun hν a.val

/-- Real-valued `sSup` distortion formula: every non-identity self-bijection `f` of
`ShramovSpace X δ hδ₀ hδ₁` has real distortion `δ`. -/
theorem sSup_abs_dist_sub_shramovSpace_of_ne_refl
    {f : ShramovSpace X δ hδ₀ hδ₁ ≃ ShramovSpace X δ hδ₀ hδ₁} (hf : f ≠ Equiv.refl _) :
    sSup {r : ℝ | ∃ a b : ShramovSpace X δ hδ₀ hδ₁, r = |dist a b - dist (f a) (f b)|} = δ := by
  have hext := iSup_edist_dist_shramovSpace_of_ne_refl hf
  obtain ⟨a₀⟩ : Nonempty (ShramovSpace X δ hδ₀ hδ₁) := inferInstance
  have hne_set : {r : ℝ | ∃ a b : ShramovSpace X δ hδ₀ hδ₁,
      r = |dist a b - dist (f a) (f b)|}.Nonempty := ⟨_, a₀, a₀, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ a b : ShramovSpace X δ hδ₀ hδ₁,
      r = |dist a b - dist (f a) (f b)|} :=
    ⟨δ, fun _ ⟨a, b, hr⟩ ↦ hr ▸ GraphOnePlusMetric.abs_dist_sub_dist_le f a b⟩
  refine le_antisymm (csSup_le hne_set fun _ ⟨a, b, hr⟩ ↦
    hr ▸ GraphOnePlusMetric.abs_dist_sub_dist_le f a b) ?_
  by_contra hlt; push Not at hlt
  set S := sSup {r : ℝ | ∃ a b : ShramovSpace X δ hδ₀ hδ₁, r = |dist a b - dist (f a) (f b)|}
  have hle_S : (⨆ (a : ShramovSpace X δ hδ₀ hδ₁) (b : ShramovSpace X δ hδ₀ hδ₁),
      edist (dist a b) (dist (f a) (f b))) ≤ ENNReal.ofReal S := by
    refine iSup₂_le fun a b ↦ ?_
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨a, b, rfl⟩)
  rw [hext] at hle_S
  have hδ_le_S : δ ≤ S :=
    (ENNReal.ofReal_le_ofReal_iff').mp hle_S |>.resolve_right (not_le_of_gt hδ₀)
  linarith

/-- Exact asymmetry invariant `e(V) = ENNReal.ofReal δ` in `ℝ≥0∞` for `ShramovSpace X δ hδ₀ hδ₁`. -/
theorem iInf_edistortion_shramovSpace :
    (⨅ f : {f : ShramovSpace X δ hδ₀ hδ₁ ≃ ShramovSpace X δ hδ₀ hδ₁ // f ≠ Equiv.refl _},
      ⨆ (a : ShramovSpace X δ hδ₀ hδ₁) (b : ShramovSpace X δ hδ₀ hδ₁),
        edist (dist a b) (dist (f.1 a) (f.1 b))) = ENNReal.ofReal δ := by
  classical
  obtain ⟨a₀, b₀, hne₀⟩ := exists_pair_ne (ShramovSpace X δ hδ₀ hδ₁)
  have hswap : Equiv.swap a₀ b₀ ≠ Equiv.refl _ := fun h ↦
    hne₀ (by simpa using (DFunLike.congr_fun h a₀).symm)
  have : Nonempty {f : ShramovSpace X δ hδ₀ hδ₁ ≃ ShramovSpace X δ hδ₀ hδ₁ //
      f ≠ Equiv.refl _} := ⟨⟨Equiv.swap a₀ b₀, hswap⟩⟩
  simp_rw [fun f : {f : ShramovSpace X δ hδ₀ hδ₁ ≃ ShramovSpace X δ hδ₀ hδ₁ // f ≠ Equiv.refl _} ↦
    iSup_edist_dist_shramovSpace_of_ne_refl f.2]
  exact ciInf_const

/-- Exact asymmetry invariant `e(V) = δ` in `ℝ` for `ShramovSpace X δ hδ₀ hδ₁`. -/
theorem sInf_distortion_shramovSpace :
    sInf {r : ℝ | ∃ f : ShramovSpace X δ hδ₀ hδ₁ ≃ ShramovSpace X δ hδ₀ hδ₁,
      f ≠ Equiv.refl _ ∧
        r = sSup {d : ℝ | ∃ a b : ShramovSpace X δ hδ₀ hδ₁,
          d = |dist a b - dist (f a) (f b)|}} = δ := by
  classical
  obtain ⟨a₀, b₀, hne₀⟩ := exists_pair_ne (ShramovSpace X δ hδ₀ hδ₁)
  have hswap : Equiv.swap a₀ b₀ ≠ Equiv.refl _ := fun h ↦
    hne₀ (by simpa using (DFunLike.congr_fun h a₀).symm)
  have hset : {r : ℝ | ∃ f : ShramovSpace X δ hδ₀ hδ₁ ≃ ShramovSpace X δ hδ₀ hδ₁,
      f ≠ Equiv.refl _ ∧
        r = sSup {d : ℝ | ∃ a b : ShramovSpace X δ hδ₀ hδ₁,
          d = |dist a b - dist (f a) (f b)|}} = {δ} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨f, hf, hr⟩ ↦ hr.trans (sSup_abs_dist_sub_shramovSpace_of_ne_refl hf),
      fun hr ↦ ⟨Equiv.swap a₀ b₀, hswap,
        hr.trans (sSup_abs_dist_sub_shramovSpace_of_ne_refl hswap).symm⟩⟩
  rw [hset, csInf_singleton]

/-- Every self-isometry equivalence of `ShramovSpace X δ hδ₀ hδ₁` is the identity. -/
theorem shramovSpace_isometryEquiv_eq_refl
    (φ : ShramovSpace X δ hδ₀ hδ₁ ≃ᵢ ShramovSpace X δ hδ₀ hδ₁) : φ = IsometryEquiv.refl _ := by
  by_contra hne
  have hne_eq : φ.toEquiv ≠ Equiv.refl _ :=
    fun h ↦ hne (IsometryEquiv.ext fun x ↦ DFunLike.congr_fun h x)
  have hdist := iSup_edist_dist_shramovSpace_of_ne_refl hne_eq
  have hzero : (⨆ (a : ShramovSpace X δ hδ₀ hδ₁) (b : ShramovSpace X δ hδ₀ hδ₁),
      edist (dist a b) (dist (φ.toEquiv a) (φ.toEquiv b))) = 0 := by simp [φ.dist_eq]
  rw [hzero] at hdist
  exact (ENNReal.ofReal_pos.mpr hδ₀).ne hdist

end ShramovSpaceAPI

/-- The group of self-isometries of `ShramovSpace X δ hδ₀ hδ₁` is a subsingleton. -/
instance instSubsingletonIsometryEquivShramovSpace (X : Type u) [Infinite X] (δ : ℝ)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    Subsingleton (ShramovSpace X δ hδ₀ hδ₁ ≃ᵢ ShramovSpace X δ hδ₀ hδ₁) :=
  ⟨fun φ₁ φ₂ ↦ (shramovSpace_isometryEquiv_eq_refl φ₁).trans
    (shramovSpace_isometryEquiv_eq_refl φ₂).symm⟩

/-! ### 5. Finite Generic Metric Spaces (`FiniteGenericSpace`, `n ≥ 3`) -/

/-- Explicit finite generic metric space on `Fin n` obtained by adding distinct dyadic
perturbations `(1 / 4) * (1 / 2) ^ k` (`≤ 1 / 4 < 1 / 3`) to the off-diagonal distances of the
one-distance space `Δ_n`. -/
@[ext]
structure FiniteGenericSpace (n : ℕ) : Type where
  /-- Underlying element of `Fin n`. -/
  val : Fin n
  deriving DecidableEq

namespace FiniteGenericSpace

/-- Canonical equivalence between `FiniteGenericSpace n` and `Fin n`. -/
@[expose]
def equivFin (n : ℕ) : FiniteGenericSpace n ≃ Fin n where
  toFun a := a.val
  invFun i := ⟨i⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma equivFin_apply {n : ℕ} (a : FiniteGenericSpace n) :
    equivFin n a = a.val := rfl
@[simp, grind =] lemma equivFin_symm_apply {n : ℕ} (i : Fin n) :
    (equivFin n).symm i = ⟨i⟩ := rfl

/-- `Fintype` instance on `FiniteGenericSpace n` via `equivFin n`. -/
instance instFintype (n : ℕ) : Fintype (FiniteGenericSpace n) :=
  Fintype.ofEquiv (Fin n) (equivFin n).symm

/-- `FiniteGenericSpace n` has exact cardinality `n`. -/
@[simp] theorem card_eq (n : ℕ) : Fintype.card (FiniteGenericSpace n) = n := by
  rw [Fintype.card_congr (equivFin n), Fintype.card_fin]

/-- Lexicographic triangular index `max i j * (max i j - 1) / 2 + min i j` enumerating unordered
off-diagonal pairs of `ℕ` injectively. -/
@[expose]
def pairIndex (i j : ℕ) : ℕ := max i j * (max i j - 1) / 2 + min i j

lemma pairIndex_comm (i j : ℕ) : pairIndex i j = pairIndex j i := by
  simp [pairIndex, max_comm, min_comm]

private lemma pairIndex_lt_of_max_lt {q₁ p₁ q₂ p₂ : ℕ} (h1 : q₁ < p₁) (hp : p₁ < p₂) :
    p₁ * (p₁ - 1) / 2 + q₁ < p₂ * (p₂ - 1) / 2 + q₂ := by
  have he1 := two_mul_choose_two_nat p₁
  have he2 := two_mul_choose_two_nat p₂
  have hmul : p₁ * (p₁ + 1) ≤ p₂ * (p₂ - 1) :=
    (Nat.mul_le_mul (by omega) hp).trans_eq (Nat.mul_comm _ _)
  have hexp : p₁ * (p₁ - 1) + 2 * p₁ = p₁ * (p₁ + 1) := by
    cases p₁ with
    | zero => omega
    | succ k => simp; ring
  omega

/-- Two distinct pairs `(i, j)` (`i ≠ j`) and `(k, l)` (`k ≠ l`) have the same `pairIndex` if and
only if they define the same unordered pair `s(i, j) = s(k, l)`. -/
theorem pairIndex_eq_iff {i j k l : ℕ} (hij : i ≠ j) (hkl : k ≠ l) :
    pairIndex i j = pairIndex k l ↔ s(i, j) = s(k, l) := by
  constructor
  · intro heq
    have hmax : max i j = max k l := by
      rcases lt_trichotomy (max i j) (max k l) with hlt | h | hgt
      · exact False.elim ((pairIndex_lt_of_max_lt (by omega) hlt).ne heq)
      · exact h
      · exact False.elim ((pairIndex_lt_of_max_lt (by omega) hgt).ne heq.symm)
    have hmin : min i j = min k l := by dsimp only [pairIndex] at heq; rw [hmax] at heq; omega
    rw [Sym2.eq_iff]; omega
  · rintro hs; rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact pairIndex_comm i j

/-- Dyadic-perturbation distance on `FiniteGenericSpace n`: `0` on the diagonal and
`1 + (1 / 4) * (1 / 2) ^ pairIndex a.val b.val` off the diagonal. -/
noncomputable instance instDist (n : ℕ) : Dist (FiniteGenericSpace n) where
  dist a b := if a = b then 0 else 1 + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ pairIndex a.val b.val

lemma dist_def {n : ℕ} (a b : FiniteGenericSpace n) :
    dist a b = if a = b then 0 else 1 + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ pairIndex a.val b.val := rfl

/-- For distinct points `a ≠ b` in `FiniteGenericSpace n`, `1 < dist a b` and `dist a b ≤ 5 / 4`
(in particular `|dist a b - 1| ≤ 1 / 4 < 1 / 3`). -/
theorem one_lt_and_dist_le {n : ℕ} {a b : FiniteGenericSpace n} (hne : a ≠ b) :
    1 < dist a b ∧ dist a b ≤ 5 / 4 := by
  rw [dist_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ pairIndex a.val b.val := by positivity
  have hle1 : (1 / 2 : ℝ) ^ pairIndex a.val b.val ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  constructor <;> linarith

/-- Every distinct pair in `FiniteGenericSpace n` differs from `1` by less than `1 / 3`. -/
theorem abs_dist_sub_one_lt_one_div_three {n : ℕ} {a b : FiniteGenericSpace n} (hne : a ≠ b) :
    |dist a b - 1| < 1 / 3 := by
  rcases one_lt_and_dist_le hne with ⟨h1, h2⟩
  rw [abs_lt]; constructor <;> linarith

/-- Every triple of pairwise distinct points in `FiniteGenericSpace n` has triangle slack at least
`3 / 4`. -/
theorem three_div_four_le_triangleSlack {n : ℕ} {a b c : FiniteGenericSpace n}
    (hab : a ≠ b) (hbc : b ≠ c) : 3 / 4 ≤ dist a b + dist b c - dist a c := by
  have h3 : dist a c ≤ 5 / 4 := by
    by_cases hac : a = c
    · subst hac; simp only [dist_def, ↓reduceIte]; norm_num
    · exact (one_lt_and_dist_le hac).2
  linarith [(one_lt_and_dist_le hab).1, (one_lt_and_dist_le hbc).1]

/-- `MetricSpace` instance on `FiniteGenericSpace n`. -/
noncomputable instance instMetricSpace (n : ℕ) : MetricSpace (FiniteGenericSpace n) where
  dist_self a := by simp [dist_def]
  dist_comm a b := by
    by_cases hab : a = b
    · subst hab; rfl
    · simp [dist_def, hab, Ne.symm hab, pairIndex_comm]
  dist_triangle a b c := by
    by_cases hab : a = b
    · subst hab; simp [dist_def]
    · by_cases hbc : b = c
      · subst hbc; simp [dist_def]
      · linarith [three_div_four_le_triangleSlack hab hbc]
  eq_of_dist_eq_zero {a b} h := by by_contra hne; linarith [(one_lt_and_dist_le hne).1]

/-- `BoundedSpace` instance on `FiniteGenericSpace n`. -/
instance instBoundedSpace (n : ℕ) : BoundedSpace (FiniteGenericSpace n) where
  bounded_univ := isBounded_iff.mpr ⟨5 / 4, fun a _ b _ ↦ by
    by_cases hab : a = b
    · subst hab; rw [dist_self]; norm_num
    · exact (one_lt_and_dist_le hab).2⟩

private lemma half_pow_injective : Function.Injective (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) := by
  have hlt : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → (1 / 2 : ℝ) ^ k₂ < (1 / 2 : ℝ) ^ k₁ := by
    intro k₁ k₂ hk
    obtain ⟨m, rfl⟩ : ∃ m, k₂ = k₁ + (m + 1) := ⟨k₂ - k₁ - 1, by omega⟩
    rw [pow_add, pow_succ]
    have hp1 : (0 : ℝ) < (1 / 2 : ℝ) ^ k₁ := by positivity
    have hp2 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  intro k₁ k₂ heq
  rcases lt_trichotomy k₁ k₂ with h | h | h
  · exact False.elim ((hlt h).ne heq.symm)
  · exact h
  · exact False.elim ((hlt h).ne heq)

/-- Off-diagonal distances in `FiniteGenericSpace n` uniquely determine the unordered pair
`s(a, b)`. -/
theorem dist_eq_dist_iff_sym2_eq {n : ℕ} {a b c d : FiniteGenericSpace n}
    (hab : a ≠ b) (hcd : c ≠ d) : dist a b = dist c d ↔ s(a, b) = s(c, d) := by
  simp only [dist_def, hab, hcd, ↓reduceIte]
  constructor
  · intro hd
    have hpow : (1 / 2 : ℝ) ^ pairIndex a.val b.val = (1 / 2 : ℝ) ^ pairIndex c.val d.val := by
      linarith
    have hidx : pairIndex a.val b.val = pairIndex c.val d.val := half_pow_injective hpow
    have hab_val : (a.val : ℕ) ≠ b.val := fun h ↦ hab (congrArg mk (Fin.ext h))
    have hcd_val : (c.val : ℕ) ≠ d.val := fun h ↦ hcd (congrArg mk (Fin.ext h))
    rcases Sym2.eq_iff.mp ((pairIndex_eq_iff hab_val hcd_val).mp hidx) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg mk (Fin.ext h1), congrArg mk (Fin.ext h2)⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg mk (Fin.ext h1), congrArg mk (Fin.ext h2)⟩)
  · rintro hs; rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [pairIndex_comm]

/-- For `3 ≤ n`, every distance-preserving bijection of `FiniteGenericSpace n` is the identity. -/
theorem equiv_eq_refl_of_dist_eq {n : ℕ} (hn : 3 ≤ n)
    (f : FiniteGenericSpace n ≃ FiniteGenericSpace n)
    (hf : ∀ a b : FiniteGenericSpace n, dist (f a) (f b) = dist a b) : f = Equiv.refl _ := by
  by_contra hne
  have hex : ∃ a : FiniteGenericSpace n, f a ≠ a := by
    by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
  rcases hex with ⟨a, hfa⟩
  have hcard_lt : ({a, f a} : Finset (FiniteGenericSpace n)).card <
      (Finset.univ : Finset (FiniteGenericSpace n)).card := by
    rw [Finset.card_univ, card_eq]
    have hle : ({a, f a} : Finset (FiniteGenericSpace n)).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨c, -, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc_not
  rcases hc_not with ⟨hca, hcfa⟩
  have hac : a ≠ c := Ne.symm hca
  have hsym : s(f a, f c) = s(a, c) :=
    (dist_eq_dist_iff_sym2_eq (f.injective.ne hac) hac).mp (hf a c)
  rcases Sym2.eq_iff.mp hsym with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact hfa h1
  · exact hcfa h1.symm

/-- Every self-isometry equivalence of `FiniteGenericSpace n` (`3 ≤ n`) is the identity. -/
theorem isometryEquiv_eq_refl {n : ℕ} (hn : 3 ≤ n)
    (φ : FiniteGenericSpace n ≃ᵢ FiniteGenericSpace n) : φ = IsometryEquiv.refl _ :=
  IsometryEquiv.ext fun x ↦ DFunLike.congr_fun (equiv_eq_refl_of_dist_eq hn φ.toEquiv φ.dist_eq) x

/-- The self-isometry group of `FiniteGenericSpace n` is a subsingleton whenever `3 ≤ n`. -/
theorem subsingleton_isometryEquiv {n : ℕ} (hn : 3 ≤ n) :
    Subsingleton (FiniteGenericSpace n ≃ᵢ FiniteGenericSpace n) :=
  ⟨fun φ₁ φ₂ ↦ (isometryEquiv_eq_refl hn φ₁).trans (isometryEquiv_eq_refl hn φ₂).symm⟩

end FiniteGenericSpace

/-- For `3 ≤ n`, the minimum distinct-point distance `s(FiniteGenericSpace n)` exceeds `2 / 3`
(in fact is at least `1`). -/
theorem two_div_three_lt_sInf_dist_finiteGenericSpace {n : ℕ} (hn : 3 ≤ n) :
    2 / 3 < sInf {r : ℝ | ∃ a b : FiniteGenericSpace n, a ≠ b ∧ r = dist a b} := by
  let a₀ : FiniteGenericSpace n := ⟨⟨0, by omega⟩⟩
  let b₀ : FiniteGenericSpace n := ⟨⟨1, by omega⟩⟩
  have hne₀ : a₀ ≠ b₀ := fun h ↦ by
    have hv := congrArg (fun z : FiniteGenericSpace n ↦ z.val.val) h; simp [a₀, b₀] at hv
  have hle : 1 ≤ sInf {r : ℝ | ∃ a b : FiniteGenericSpace n, a ≠ b ∧ r = dist a b} := by
    refine le_csInf ⟨dist a₀ b₀, a₀, b₀, hne₀, rfl⟩ ?_
    rintro r ⟨a, b, hab, rfl⟩
    exact (FiniteGenericSpace.one_lt_and_dist_le hab).1.le
  linarith

/-- For `3 ≤ n`, the minimum strict triangle slack `t(FiniteGenericSpace n)` is strictly positive
(at least `3 / 4`). -/
theorem pos_sInf_triangleSlack_finiteGenericSpace {n : ℕ} (hn : 3 ≤ n) :
    0 < sInf {r : ℝ | ∃ a b c : FiniteGenericSpace n,
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ r = dist a b + dist b c - dist a c} := by
  let a₀ : FiniteGenericSpace n := ⟨⟨0, by omega⟩⟩
  let b₀ : FiniteGenericSpace n := ⟨⟨1, by omega⟩⟩
  let c₀ : FiniteGenericSpace n := ⟨⟨2, by omega⟩⟩
  have hab₀ : a₀ ≠ b₀ := fun h ↦ by
    have hv := congrArg (fun z : FiniteGenericSpace n ↦ z.val.val) h; simp [a₀, b₀] at hv
  have hbc₀ : b₀ ≠ c₀ := fun h ↦ by
    have hv := congrArg (fun z : FiniteGenericSpace n ↦ z.val.val) h; simp [b₀, c₀] at hv
  have hca₀ : c₀ ≠ a₀ := fun h ↦ by
    have hv := congrArg (fun z : FiniteGenericSpace n ↦ z.val.val) h; simp [c₀, a₀] at hv
  have hle : 3 / 4 ≤ sInf {r : ℝ | ∃ a b c : FiniteGenericSpace n,
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ r = dist a b + dist b c - dist a c} := by
    refine le_csInf ⟨_, a₀, b₀, c₀, hab₀, hbc₀, hca₀, rfl⟩ ?_
    rintro r ⟨a, b, c, hab, hbc, -, rfl⟩
    exact FiniteGenericSpace.three_div_four_le_triangleSlack hab hbc
  linarith

/-- For `3 ≤ n`, the minimal extended-real distortion `e(FiniteGenericSpace n)` over all
non-identity self-bijections is strictly positive. -/
theorem pos_iInf_edistortion_finiteGenericSpace {n : ℕ} (hn : 3 ≤ n) :
    0 < (⨅ f : {f : FiniteGenericSpace n ≃ FiniteGenericSpace n // f ≠ Equiv.refl _},
      ⨆ (a : FiniteGenericSpace n) (b : FiniteGenericSpace n),
        edist (dist a b) (dist (f.1 a) (f.1 b))) := by
  let a₀ : FiniteGenericSpace n := ⟨⟨0, by omega⟩⟩
  let b₀ : FiniteGenericSpace n := ⟨⟨1, by omega⟩⟩
  have hne₀ : a₀ ≠ b₀ := fun h ↦ by
    have hv := congrArg (fun z : FiniteGenericSpace n ↦ z.val.val) h; simp [a₀, b₀] at hv
  have hswap : Equiv.swap a₀ b₀ ≠ Equiv.refl _ := fun h ↦
    hne₀ (by simpa using (DFunLike.congr_fun h a₀).symm)
  have : Nonempty {f : FiniteGenericSpace n ≃ FiniteGenericSpace n // f ≠ Equiv.refl _} :=
    ⟨⟨Equiv.swap a₀ b₀, hswap⟩⟩
  obtain ⟨f₀, hf₀⟩ := Finite.exists_min fun
    f : {f : FiniteGenericSpace n ≃ FiniteGenericSpace n // f ≠ Equiv.refl _} ↦
      ⨆ (a : FiniteGenericSpace n) (b : FiniteGenericSpace n),
        edist (dist a b) (dist (f.1 a) (f.1 b))
  have hmin : (⨅ f : {f : FiniteGenericSpace n ≃ FiniteGenericSpace n // f ≠ Equiv.refl _},
      ⨆ (a : FiniteGenericSpace n) (b : FiniteGenericSpace n),
        edist (dist a b) (dist (f.1 a) (f.1 b))) =
      ⨆ (a : FiniteGenericSpace n) (b : FiniteGenericSpace n),
        edist (dist a b) (dist (f₀.1 a) (f₀.1 b)) :=
    le_antisymm (iInf_le _ f₀) (le_iInf hf₀)
  rw [hmin]
  by_contra hnotpos
  have hzero : (⨆ (a : FiniteGenericSpace n) (b : FiniteGenericSpace n),
      edist (dist a b) (dist (f₀.1 a) (f₀.1 b))) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnotpos)
  have hdist_eq : ∀ a b : FiniteGenericSpace n, dist (f₀.1 a) (f₀.1 b) = dist a b := fun a b ↦
    (edist_eq_zero.mp (nonpos_iff_eq_zero.mp (hzero ▸ le_iSup₂_of_le a b le_rfl))).symm
  exact f₀.2 (FiniteGenericSpace.equiv_eq_refl_of_dist_eq hn f₀.1 hdist_eq)

/-- Sharpness of `3 ≤ n` for total asymmetry: on any two-element pseudo-metric space `M`
(`Fintype.card M = 2`), the transposition swapping its two points is a non-identity bijection with
zero distortion. -/
theorem exists_ne_refl_edistortion_eq_zero_of_card_eq_two {M : Type u} [PseudoMetricSpace M]
    [Fintype M] (hM : Fintype.card M = 2) :
    ∃ f : M ≃ M, f ≠ Equiv.refl M ∧
      (⨆ (a : M) (b : M), edist (dist a b) (dist (f a) (f b))) = 0 := by
  classical
  have : Nontrivial M := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  have huniv : ∀ z : M, z = x ∨ z = y := by
    intro z; by_contra hz; push Not at hz
    have hcard : ({z, x, y} : Finset M).card ≤ (Finset.univ : Finset M).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_univ, hM, Finset.card_insert_of_notMem (by simp [hz.1, hz.2]),
      Finset.card_pair hxy] at hcard
    omega
  refine ⟨Equiv.swap x y, fun h ↦ hxy (by simpa using (DFunLike.congr_fun h x).symm), ?_⟩
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun a b ↦ ?_)
  have heq : dist (Equiv.swap x y a) (Equiv.swap x y b) = dist a b := by
    rcases huniv a with rfl | rfl <;> rcases huniv b with rfl | rfl <;> simp [dist_comm]
  simp [heq]


end

end Papers.arxiv_2203_02904
