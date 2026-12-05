module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Bavaud, "Exact first moments of
   the RV coefficient by invariant orthogonal integration", arXiv:2210.00639,
   https://arxiv.org/abs/2210.00639. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2210_00639.WeingartenExpansion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Form Weingarten Matrices ($q = 3, 4$) and the Fourth Moment of the CV Coefficient

This module evaluates the closed-form orthogonal Weingarten matrices at orders $q = 3$ and
$q = 4$ (Sections 3.6--3.7 of `arXiv:2210.00639v1`) and derives the exact fourth centered
moment of the rotated CV coefficient (Theorem 1 part 4 / Equation (9) / ):

1. `Papers.arxiv_2210_00639.weingartenMatrix_three_eq` (Section 3.7, lines 782--784).
2. `Papers.arxiv_2210_00639.weingartenMatrix_four_eq` (Section 3.6,  and
   , lines 653--664).
3. `Papers.arxiv_2210_00639.coeffQ3_eq` and
   `Papers.arxiv_2210_00639.cvCenteredMoment_three_weingarten` (Section 3.7 and Table 2 /
   ).
4. `Papers.arxiv_2210_00639.cvCenteredMoment_four` (Theorem 1 part 4 / Equation (9) /
   , via Table 1 / ).

## Source correspondence

- `ArXivVersionFirstRvMomentsFB.tex`:
  - Section 3.1 (, Eq. (9) / , lines 263--266):
    `cvCenteredMoment_four`.
  - Section 3.6 (, lines 653--664, Table 1 /  lines 712--728,
    and lines 752--767): `weingartenMatrix_four_eq`, `cvCenteredMoment_four`.
  - Section 3.7 (, lines 772--802, , Table 2 /
    ): `weingartenMatrix_three_eq`, `coeffQ3_eq`,
    `cvCenteredMoment_three_weingarten`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix PaperLib
open scoped BigOperators Matrix

namespace Papers.arxiv_2210_00639

/-! ### 3. Closed-Form Weingarten Values ($q = 3, 4$) and Theorem 1 Part 4 -/

section FourthOrderComputation

private def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

/-- Sorted half-block sizes of a join type, used as a canonical computable partition key. -/
private def normType : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNat x (normType xs)

private lemma insertNat_perm (x : ℕ) : ∀ L : List ℕ, (insertNat x L).Perm (x :: L)
  | [] => List.Perm.refl [x]
  | y :: ys => by
    dsimp only [insertNat]
    split_ifs with h
    · exact List.Perm.refl _
    · exact ((insertNat_perm x ys).cons y).trans (List.Perm.swap x y ys)

private lemma normType_perm : ∀ L : List ℕ, (normType L).Perm L
  | [] => List.Perm.refl []
  | x :: xs => (insertNat_perm x (normType xs)).trans ((normType_perm xs).cons x)

private lemma mem_insertNat {a x : ℕ} {L : List ℕ} : a ∈ insertNat x L ↔ a = x ∨ a ∈ L := by
  simpa only [List.mem_cons] using (insertNat_perm x L).mem_iff

private lemma pairwise_insertNat (x : ℕ) :
    ∀ {L : List ℕ}, L.Pairwise (· ≤ ·) → (insertNat x L).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, hL => by
    dsimp only [insertNat]
    split_ifs with h
    · rw [List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, hL⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact h
      · exact h.trans ((List.pairwise_cons.mp hL).1 z hz')
    · rw [List.pairwise_cons] at hL ⊢
      refine ⟨fun z hz ↦ ?_, pairwise_insertNat x hL.2⟩
      rw [mem_insertNat] at hz
      rcases hz with rfl | hz'
      · omega
      · exact hL.1 z hz'

private lemma pairwise_normType : ∀ L : List ℕ, (normType L).Pairwise (· ≤ ·)
  | [] => List.Pairwise.nil
  | x :: xs => pairwise_insertNat x (pairwise_normType xs)

private lemma normType_eq_multiset_sort (L : List ℕ) :
    normType L = (L : Multiset ℕ).sort (· ≤ ·) := by
  have h1 : (normType L).Pairwise (· ≤ ·) := pairwise_normType L
  have h2 : ((L : Multiset ℕ).sort (· ≤ ·)).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hperm : (normType L).Perm ((L : Multiset ℕ).sort (· ≤ ·)) :=
    (normType_perm L).trans
      (Multiset.coe_eq_coe.mp (Multiset.sort_eq (L : Multiset ℕ) (· ≤ ·)).symm)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ ha hb ↦ Nat.le_antisymm ha hb) h1 h2 hperm

private lemma normType_fastJoinHalfSizes_eq_sort {q : ℕ} {L₁ L₂ : List (ℕ × ℕ)}
    (h₁ : L₁ ∈ Matrix.allPairingLists q)
    (h₂ : L₂ ∈ Matrix.allPairingLists q) :
    normType (Matrix.fastJoinHalfSizes q L₁ L₂) =
      (Matrix.pairingJoinType
        (Matrix.pairListToPairing q ⟨L₁, h₁⟩)
        (Matrix.pairListToPairing q ⟨L₂, h₂⟩)).parts.sort (· ≤ ·) := by
  rw [normType_eq_multiset_sort, Matrix.fastJoinHalfSizes_eq_parts h₁ h₂]

private lemma list_attach_sum_eq {α : Type*} :
    ∀ (l : List α) (g : {x // x ∈ l} → ℝ) (h : α → ℝ),
      (∀ (x : α) (hx : x ∈ l), g ⟨x, hx⟩ = h x) →
      (l.attach.map g).sum = (l.map h).sum
  | [], _, _, _ => rfl
  | a :: l, g, h, hgh => by
    rw [List.attach_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      List.map_map, hgh a List.mem_cons_self]
    congr 1
    exact list_attach_sum_eq l (fun x ↦ g ⟨x.1, List.mem_cons_of_mem a x.2⟩) h
      fun x hx ↦ hgh x (List.mem_cons_of_mem a hx)

private lemma list_sum_filter {α : Type*} (p : α → Bool) (f : α → ℝ) :
    ∀ l : List α, ((l.filter p).map f).sum = (l.map fun x ↦ if p x = true then f x else 0).sum
  | [] => rfl
  | a :: l => by
    cases hp : p a
    · simp [hp, list_sum_filter p f l]
    · simp [hp, list_sum_filter p f l]

private def pairingCongrEquiv {q : ℕ} (π : Equiv.Perm (Fin (2 * q))) :
    TauCeti.PerfectMatching (Fin (2 * q)) ≃ TauCeti.PerfectMatching (Fin (2 * q)) where
  toFun ρ := ρ.congr π
  invFun ρ := ρ.congr π⁻¹
  left_inv ρ := Subtype.ext (Equiv.ext fun x ↦ by
    have h1 := TauCeti.PerfectMatching.congr_val_apply_apply π⁻¹ (ρ.congr π) (π x)
    simpa [TauCeti.PerfectMatching.congr_val_apply_apply] using h1)
  right_inv ρ := Subtype.ext (Equiv.ext fun x ↦ by
    have h1 := TauCeti.PerfectMatching.congr_val_apply_apply π (ρ.congr π⁻¹) (π⁻¹ x)
    simpa [TauCeti.PerfectMatching.congr_val_apply_apply] using h1)

/-- Closed-form orthogonal Weingarten value $\mathrm{Wg}_{d,3}(\ell)$ in dimension $d$
(Section 3.7, lines 782--784 of `arXiv:2210.00639v1` with $d = n - 1$). -/
noncomputable def wg3Val (d : ℕ) (t : List ℕ) : ℝ :=
  let denom : ℝ := ((d : ℝ) - 2) * ((d : ℝ) - 1) * (d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4)
  if t = [1, 1, 1] then ((d : ℝ) ^ 2 + 3 * (d : ℝ) - 2) / denom
  else if t = [1, 2] then -((d : ℝ) + 2) / denom
  else if t = [3] then 2 / denom
  else 0

/-- Closed-form orthogonal Weingarten value $\mathrm{Wg}_{d,4}(\ell)$ in dimension $d$
(Section 3.6,  and , lines 653--664 of
`arXiv:2210.00639v1` with $d = n - 1$). -/
noncomputable def wg4Val (d : ℕ) (t : List ℕ) : ℝ :=
  let phi : ℝ := 1 / (((d : ℝ) - 3) * ((d : ℝ) - 2) * ((d : ℝ) - 1) * (d : ℝ) *
    ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) + 4) * ((d : ℝ) + 6))
  if t = [1, 1, 1, 1] then phi * (((d : ℝ) - 2) * ((d : ℝ) + 3) * ((d : ℝ) ^ 2 + 6 * (d : ℝ) + 1))
  else if t = [1, 1, 2] then phi * (-((d : ℝ) ^ 3 + 6 * (d : ℝ) ^ 2 + 3 * (d : ℝ) - 6))
  else if t = [2, 2] then phi * ((d : ℝ) ^ 2 + 5 * (d : ℝ) + 18)
  else if t = [1, 3] then phi * ((d : ℝ) * (2 * (d : ℝ) + 8))
  else if t = [4] then -phi * (5 * (d : ℝ) + 6)
  else 0

private def L3_111 : List (ℕ × ℕ) := [(0, 1), (2, 3), (4, 5)]
private def L3_21 : List (ℕ × ℕ) := [(0, 2), (1, 3), (4, 5)]
private def L3_3 : List (ℕ × ℕ) := [(0, 2), (1, 4), (3, 5)]

private def L4_1111 : List (ℕ × ℕ) := [(0, 1), (2, 3), (4, 5), (6, 7)]
private def L4_211 : List (ℕ × ℕ) := [(0, 2), (1, 3), (4, 5), (6, 7)]
private def L4_22 : List (ℕ × ℕ) := [(0, 2), (1, 3), (4, 6), (5, 7)]
private def L4_31 : List (ℕ × ℕ) := [(0, 2), (1, 4), (3, 5), (6, 7)]
private def L4_4 : List (ℕ × ℕ) := [(0, 2), (1, 4), (3, 6), (5, 7)]

private lemma L3_reps_mem :
    L3_111 ∈ Matrix.allPairingLists 3 ∧
    L3_21 ∈ Matrix.allPairingLists 3 ∧
    L3_3 ∈ Matrix.allPairingLists 3 := by decide

private lemma L4_reps_mem :
    L4_1111 ∈ Matrix.allPairingLists 4 ∧
    L4_211 ∈ Matrix.allPairingLists 4 ∧
    L4_22 ∈ Matrix.allPairingLists 4 ∧
    L4_31 ∈ Matrix.allPairingLists 4 ∧
    L4_4 ∈ Matrix.allPairingLists 4 := by decide

private lemma sum_ge_length_of_pos :
    ∀ l : List ℕ, (∀ i ∈ l, 0 < i) → l.length ≤ l.sum
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    have hx : 0 < x := h x List.mem_cons_self
    have ih := sum_ge_length_of_pos xs fun i hi ↦ h i (List.mem_cons_of_mem x hi)
    simp only [List.length_cons, List.sum_cons]
    omega

private lemma sorted_pos_sum_three :
    ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → (∀ i ∈ l, 0 < i) → l.sum = 3 →
      l ∈ [[1, 1, 1], [1, 2], [3]]
  | [], _, _, hs => by simp at hs
  | [a], _, _, hs => by
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs
    subst hs; simp
  | [a, b], hpair, hpos, hs => by
    have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    have hab : a ≤ b := (List.pairwise_cons.mp hpair).1 b (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs
    have ha1 : a = 1 := by omega
    have hb2 : b = 2 := by omega
    subst ha1; subst hb2; simp
  | [a, b, c], _, hpos, hs => by
    have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    have hc : 0 < c := hpos c (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    have hc1 : c = 1 := by omega
    subst ha1; subst hb1; subst hc1; simp
  | _ :: _ :: _ :: _ :: xs, _, hpos, hs => by
    have hlen := sum_ge_length_of_pos (_ :: _ :: _ :: _ :: xs) hpos
    simp only [List.length_cons] at hlen
    omega

private lemma sorted_pos_sum_four :
    ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → (∀ i ∈ l, 0 < i) → l.sum = 4 →
      l ∈ [[1, 1, 1, 1], [1, 1, 2], [2, 2], [1, 3], [4]]
  | [], _, _, hs => by simp at hs
  | [a], _, _, hs => by
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs
    subst hs; simp
  | [a, b], hpair, hpos, hs => by
    have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    have hab : a ≤ b := (List.pairwise_cons.mp hpair).1 b (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs
    have hcases : (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  | [a, b, c], hpair, hpos, hs => by
    have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    have hc : 0 < c := hpos c (by simp)
    have hab : a ≤ b := (List.pairwise_cons.mp hpair).1 b (by simp)
    have hbc : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 c (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    have hc2 : c = 2 := by omega
    subst ha1; subst hb1; subst hc2; simp
  | [a, b, c, d], _, hpos, hs => by
    have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    have hc : 0 < c := hpos c (by simp)
    have hd : 0 < d := hpos d (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    have hc1 : c = 1 := by omega
    have hd1 : d = 1 := by omega
    subst ha1; subst hb1; subst hc1; subst hd1; simp
  | _ :: _ :: _ :: _ :: _ :: xs, _, hpos, hs => by
    have hlen := sum_ge_length_of_pos (_ :: _ :: _ :: _ :: _ :: xs) hpos
    simp only [List.length_cons] at hlen
    omega

private lemma fastJoinHalfSizes_length_le {q : ℕ} {L₁ L₂ : List (ℕ × ℕ)}
    (h₁ : L₁ ∈ Matrix.allPairingLists q) (h₂ : L₂ ∈ Matrix.allPairingLists q) :
    (Matrix.fastJoinHalfSizes q L₁ L₂).length ≤ q := by
  rw [← (normType_perm _).length_eq, normType_fastJoinHalfSizes_eq_sort h₁ h₂]
  set P := Matrix.pairingJoinType
    (Matrix.pairListToPairing q ⟨L₁, h₁⟩) (Matrix.pairListToPairing q ⟨L₂, h₂⟩)
  calc (P.parts.sort (· ≤ ·)).length
      ≤ (P.parts.sort (· ≤ ·)).sum := sum_ge_length_of_pos _ fun i hi ↦ by
        rw [Multiset.mem_sort] at hi
        exact P.parts_pos hi
    _ = P.parts.sum := by rw [← Multiset.sum_coe, Multiset.sort_eq]
    _ = q := P.parts_sum

private lemma L3_all_types :
    ∀ L₁ ∈ Matrix.allPairingLists 3,
      ∀ L₂ ∈ Matrix.allPairingLists 3,
        normType (Matrix.fastJoinHalfSizes 3 L₁ L₂) ∈
          [[1, 1, 1], [1, 2], [3]] := by
  intro L₁ h₁ L₂ h₂
  rw [normType_fastJoinHalfSizes_eq_sort h₁ h₂]
  set P := Matrix.pairingJoinType
    (Matrix.pairListToPairing 3 ⟨L₁, h₁⟩) (Matrix.pairListToPairing 3 ⟨L₂, h₂⟩)
  refine sorted_pos_sum_three (Multiset.pairwise_sort P.parts (· ≤ ·)) (fun i hi ↦ ?_) ?_
  · rw [Multiset.mem_sort] at hi
    exact P.parts_pos hi
  · rw [← Multiset.sum_coe, Multiset.sort_eq]
    exact P.parts_sum

private lemma L4_all_types :
    ∀ L₁ ∈ Matrix.allPairingLists 4,
      ∀ L₂ ∈ Matrix.allPairingLists 4,
        normType (Matrix.fastJoinHalfSizes 4 L₁ L₂) ∈
          [[1, 1, 1, 1], [1, 1, 2], [2, 2], [1, 3], [4]] := by
  intro L₁ h₁ L₂ h₂
  rw [normType_fastJoinHalfSizes_eq_sort h₁ h₂]
  set P := Matrix.pairingJoinType
    (Matrix.pairListToPairing 4 ⟨L₁, h₁⟩) (Matrix.pairListToPairing 4 ⟨L₂, h₂⟩)
  refine sorted_pos_sum_four (Multiset.pairwise_sort P.parts (· ≤ ·)) (fun i hi ↦ ?_) ?_
  · rw [Multiset.mem_sort] at hi
    exact P.parts_pos hi
  · rw [← Multiset.sum_coe, Multiset.sort_eq]
    exact P.parts_sum

private def incAt : List ℤ → ℕ → List ℤ
  | [], _ => []
  | c :: cs, 0 => (c + 1) :: cs
  | c :: cs, k + 1 => c :: incAt cs k

private def incTbl : List (List ℤ) → ℕ → ℕ → List (List ℤ)
  | [], _, _ => []
  | poly :: rest, 0, deg => incAt poly deg :: rest
  | poly :: rest, idx + 1, deg => poly :: incTbl rest idx deg

private def evalTbl {M K : ℕ} (d : ℕ) (weights : Fin M → ℝ) (tbl : List (List ℤ)) : ℝ :=
  ∑ i : Fin M,
    (∑ k : Fin K, ((tbl.getD i.val []).getD k.val 0 : ℝ) * (d : ℝ) ^ k.val) * weights i

private lemma incAt_length : ∀ (poly : List ℤ) (deg : ℕ), (incAt poly deg).length = poly.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: cs, k + 1 => congrArg Nat.succ (incAt_length cs k)

private lemma incTbl_length :
    ∀ (tbl : List (List ℤ)) (idx deg : ℕ), (incTbl tbl idx deg).length = tbl.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: rest, idx + 1, deg => congrArg Nat.succ (incTbl_length rest idx deg)

private lemma incTbl_getElem_length :
    ∀ (tbl : List (List ℤ)) (idx deg i : ℕ) (hi : i < tbl.length),
      ((incTbl tbl idx deg)[i]'(by rw [incTbl_length]; exact hi)).length = (tbl[i]'hi).length
  | [], _, _, _, hi => by simp at hi
  | _ :: _, 0, _, 0, _ => by simp [incTbl, incAt_length]
  | _ :: _, 0, _, _ + 1, _ => by simp [incTbl]
  | _ :: _, _ + 1, _, 0, _ => by simp [incTbl]
  | _ :: rest, idx + 1, deg, i + 1, hi => by
      simpa [incTbl] using incTbl_getElem_length rest idx deg i (by simpa using hi)

private lemma incAt_getD : ∀ (poly : List ℤ) (deg k : ℕ), k < poly.length →
    (incAt poly deg).getD k 0 = poly.getD k 0 + if k = deg then 1 else 0
  | [], _, _, hk => by simp at hk
  | _ :: _, 0, 0, _ => by simp [incAt, List.getD_eq_getElem?_getD]
  | _ :: _, 0, _ + 1, _ => by simp [incAt, List.getD_eq_getElem?_getD]
  | _ :: _, _ + 1, 0, _ => by simp [incAt, List.getD_eq_getElem?_getD]
  | _ :: cs, deg + 1, k + 1, hk => by
      simpa [incAt, List.getD_eq_getElem?_getD] using incAt_getD cs deg k (by simpa using hk)

private lemma incTbl_getD : ∀ (tbl : List (List ℤ)) (idx deg i : ℕ), i < tbl.length →
    (incTbl tbl idx deg).getD i [] =
      if i = idx then incAt (tbl.getD i []) deg else tbl.getD i []
  | [], _, _, _, hi => by simp at hi
  | _ :: _, 0, _, 0, _ => by simp [incTbl, List.getD_eq_getElem?_getD]
  | _ :: _, 0, _, _ + 1, _ => by simp [incTbl, List.getD_eq_getElem?_getD]
  | _ :: _, _ + 1, _, 0, _ => by simp [incTbl, List.getD_eq_getElem?_getD]
  | _ :: rest, idx + 1, deg, i + 1, hi => by
      simpa [incTbl, List.getD_eq_getElem?_getD] using
        incTbl_getD rest idx deg i (by simpa using hi)

private def addTbl1 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | r :: rs, [] => r :: rs
  | r₁ :: rs₁, r₂ :: rs₂ => [r₁.getD 0 0 + r₂.getD 0 0] :: addTbl1 rs₁ rs₂

private lemma addTbl1_length : ∀ (a b : List (List ℤ)), (addTbl1 a b).length = a.length
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: as, _ :: bs => congrArg Nat.succ (addTbl1_length as bs)

private lemma addTbl1_getD_0 :
    ∀ (a b : List (List ℤ)) (i : ℕ), i < a.length → i < b.length →
      ((addTbl1 a b).getD i []).getD 0 0 = (a.getD i []).getD 0 0 + (b.getD i []).getD 0 0
  | [], _, _, hi, _ => by simp at hi
  | _ :: _, [], _, _, hj => by simp at hj
  | _ :: _, _ :: _, 0, _, _ => by simp [addTbl1, List.getD_eq_getElem?_getD]
  | _ :: as, _ :: bs, i + 1, hi, hj => by
      simpa [addTbl1, List.getD_eq_getElem?_getD] using
        addTbl1_getD_0 as bs i (by simpa using hi) (by simpa using hj)

private lemma evalTbl_addTbl1 {M : ℕ} (weights : Fin M → ℝ) (a b : List (List ℤ))
    (ha : a.length = M) (hb : b.length = M) :
    evalTbl (M := M) (K := 1) 1 weights (addTbl1 a b) =
      evalTbl (M := M) (K := 1) 1 weights a + evalTbl (M := M) (K := 1) 1 weights b := by
  dsimp only [evalTbl]
  simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [addTbl1_getD_0 a b i.val (by omega) (by omega), Int.cast_add, add_mul]

private lemma evalTbl_incTbl {M K : ℕ} (d : ℕ) (weights : Fin M → ℝ) (tbl : List (List ℤ))
    (idx deg : ℕ) (hidx : idx < M) (hdeg : deg < K)
    (hlen : tbl.length = M) (hinner_len : ∀ i < M, (tbl.getD i []).length = K) :
    evalTbl (M := M) (K := K) d weights (incTbl tbl idx deg) =
      evalTbl (M := M) (K := K) d weights tbl + (d : ℝ) ^ deg * weights ⟨idx, hidx⟩ := by
  dsimp only [evalTbl]
  have hterm : ∀ i : Fin M,
      (∑ k : Fin K, (((incTbl tbl idx deg).getD i.val []).getD k.val 0 : ℝ) * (d : ℝ) ^ k.val) *
        weights i =
      (∑ k : Fin K, ((tbl.getD i.val []).getD k.val 0 : ℝ) * (d : ℝ) ^ k.val) * weights i +
        if i = ⟨idx, hidx⟩ then (d : ℝ) ^ deg * weights ⟨idx, hidx⟩ else 0 := by
    intro i
    have hi_lt : i.val < tbl.length := by omega
    rw [incTbl_getD tbl idx deg i.val hi_lt]
    by_cases hi_eq : i.val = idx
    · have hi_fin : i = ⟨idx, hidx⟩ := Fin.ext hi_eq
      subst hi_fin
      simp only [ite_true]
      have hpoly_len : (tbl.getD idx []).length = K := hinner_len idx hidx
      have hinner : ∀ k : Fin K,
          (((incAt (tbl.getD idx []) deg).getD k.val 0 : ℝ) * (d : ℝ) ^ k.val) =
          ((tbl.getD idx []).getD k.val 0 : ℝ) * (d : ℝ) ^ k.val +
            if k = ⟨deg, hdeg⟩ then (d : ℝ) ^ deg else 0 := by
        intro k
        have hk_lt : k.val < (tbl.getD idx []).length := by omega
        rw [incAt_getD _ deg k.val hk_lt]
        by_cases hk_eq : k.val = deg
        · have hk_fin : k = ⟨deg, hdeg⟩ := Fin.ext hk_eq
          subst hk_fin
          simp only [ite_true, Int.cast_add, Int.cast_one]
          ring
        · have hk_ne : k ≠ ⟨deg, hdeg⟩ := Fin.ext_iff.not.mpr hk_eq
          simp [hk_eq, hk_ne]
      simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [ite_true, add_mul]
    · have hi_ne : i ≠ ⟨idx, hidx⟩ := Fin.ext_iff.not.mpr hi_eq
      simp [hi_eq, hi_ne]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [ite_true]

private def rowPoly3 (Lτ : List (ℕ × ℕ)) : List (List ℤ) :=
  (Matrix.allPairingLists 3).foldl
    (fun acc Lρ ↦
      let c := (Matrix.fastJoinHalfSizes 3 L3_111 Lρ).length
      let t := normType (Matrix.fastJoinHalfSizes 3 Lρ Lτ)
      let idx := if t = [1, 1, 1] then 0 else if t = [1, 2] then 1 else 2
      incTbl acc idx c)
    [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]

private lemma rowPoly3_eval :
    rowPoly3 L3_111 = [[0, 0, 0, 1], [0, 0, 6, 0], [0, 8, 0, 0]] ∧
    rowPoly3 L3_21 = [[0, 0, 1, 0], [0, 4, 1, 1], [0, 4, 4, 0]] ∧
    rowPoly3 L3_3 = [[0, 1, 0, 0], [0, 3, 3, 0], [0, 4, 3, 1]] := by decide

private def rowPoly4 (Lτ : List (ℕ × ℕ)) : List (List ℤ) :=
  (Matrix.allPairingLists 4).foldl
    (fun acc Lρ ↦
      let c := (Matrix.fastJoinHalfSizes 4 L4_1111 Lρ).length
      let t := normType (Matrix.fastJoinHalfSizes 4 Lρ Lτ)
      let idx :=
        if t = [1, 1, 1, 1] then 0
        else if t = [1, 1, 2] then 1
        else if t = [2, 2] then 2
        else if t = [1, 3] then 3
        else 4
      incTbl acc idx c)
    [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]

private lemma rowPoly4_1111_eval :
    rowPoly4 L4_1111 =
      [[0, 0, 0, 0, 1], [0, 0, 0, 12, 0], [0, 0, 12, 0, 0], [0, 0, 32, 0, 0],
        [0, 48, 0, 0, 0]] := by decide

private lemma rowPoly4_211_eval :
    rowPoly4 L4_211 =
      [[0, 0, 0, 1, 0], [0, 0, 10, 1, 1], [0, 8, 2, 2, 0], [0, 16, 8, 8, 0],
        [0, 24, 24, 0, 0]] := by decide

private lemma rowPoly4_22_eval :
    rowPoly4 L4_22 =
      [[0, 0, 1, 0, 0], [0, 8, 2, 2, 0], [0, 4, 5, 2, 1], [0, 16, 16, 0, 0],
        [0, 20, 20, 8, 0]] := by decide

private lemma rowPoly4_31_eval :
    rowPoly4 L4_31 =
      [[0, 0, 1, 0, 0], [0, 6, 3, 3, 0], [0, 6, 6, 0, 0], [0, 12, 16, 3, 1],
        [0, 24, 18, 6, 0]] := by decide

private lemma rowPoly4_4_eval :
    rowPoly4 L4_4 =
      [[0, 1, 0, 0, 0], [0, 6, 6, 0, 0], [0, 5, 5, 2, 0], [0, 16, 12, 4, 0],
        [0, 20, 21, 6, 1]] := by decide

private lemma foldl_incTbl_sum {α : Type*} {M K : ℕ} (d : ℕ) (weights : Fin M → ℝ)
    (idxOf : α → ℕ) (degOf : α → ℕ) (hidx : ∀ x, idxOf x < M) :
    ∀ (Ls : List α) (acc : List (List ℤ)) (s : ℝ),
      (∀ x ∈ Ls, degOf x < K) →
      acc.length = M → (∀ i < M, (acc.getD i []).length = K) →
      evalTbl (M := M) (K := K) d weights acc = s →
      evalTbl (M := M) (K := K) d weights
        (Ls.foldl (fun a x ↦ incTbl a (idxOf x) (degOf x)) acc) =
      s + (Ls.map fun x ↦ (d : ℝ) ^ degOf x * weights ⟨idxOf x, hidx x⟩).sum
  | [], acc, s, _, _, _, hs => by simpa using hs
  | x :: Ls, acc, s, hdeg, hlen, hinner, hs => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hstep := evalTbl_incTbl d weights acc (idxOf x) (degOf x) (hidx x)
      (hdeg x List.mem_cons_self) hlen hinner
    rw [hs] at hstep
    have hlen' : (incTbl acc (idxOf x) (degOf x)).length = M := by
      rw [incTbl_length, hlen]
    have hinner' : ∀ i < M, ((incTbl acc (idxOf x) (degOf x)).getD i []).length = K := by
      intro i hi
      have hi' : i < acc.length := by omega
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [incTbl_length]; exact hi'),
        Option.getD_some, incTbl_getElem_length acc (idxOf x) (degOf x) i hi']
      have h1 := hinner i hi
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some] at h1
    rw [foldl_incTbl_sum d weights idxOf degOf hidx Ls _ _
      (fun y hy ↦ hdeg y (List.mem_cons_of_mem x hy)) hlen' hinner' hstep]
    ring

private lemma rowPoly3_sum_eq (d : ℕ) (Lτ : List (ℕ × ℕ))
    (hτ : Lτ ∈ Matrix.allPairingLists 3) :
    ((Matrix.allPairingLists 3).map fun Lρ ↦
      (d : ℝ) ^ (Matrix.fastJoinHalfSizes 3 L3_111 Lρ).length *
        wg3Val d (normType (Matrix.fastJoinHalfSizes 3 Lρ Lτ))).sum =
      evalTbl (M := 3) (K := 4) d
        ![wg3Val d [1, 1, 1], wg3Val d [1, 2], wg3Val d [3]] (rowPoly3 Lτ) := by
  have hdeg : ∀ Lρ ∈ Matrix.allPairingLists 3,
      (Matrix.fastJoinHalfSizes 3 L3_111 Lρ).length < 4 :=
    fun Lρ hLρ ↦ Nat.lt_succ_of_le (fastJoinHalfSizes_length_le L3_reps_mem.1 hLρ)
  let idxOf : List (ℕ × ℕ) → ℕ := fun Lρ ↦
    let t := normType (Matrix.fastJoinHalfSizes 3 Lρ Lτ)
    if t = [1, 1, 1] then 0 else if t = [1, 2] then 1 else 2
  have hidx : ∀ Lρ, idxOf Lρ < 3 := fun Lρ ↦ by
    dsimp only [idxOf]; split_ifs <;> omega
  have hfold := foldl_incTbl_sum (M := 3) (K := 4) d
    ![wg3Val d [1, 1, 1], wg3Val d [1, 2], wg3Val d [3]]
    idxOf (fun Lρ ↦ (Matrix.fastJoinHalfSizes 3 L3_111 Lρ).length)
    hidx (Matrix.allPairingLists 3)
    [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] 0 hdeg (by simp)
    (by intro i hi; interval_cases i <;> simp)
    (by simp [evalTbl, Fin.sum_univ_three, Fin.sum_univ_four])
  rw [zero_add] at hfold
  change evalTbl d ![wg3Val d [1, 1, 1], wg3Val d [1, 2], wg3Val d [3]] (rowPoly3 Lτ) = _ at hfold
  rw [hfold]
  congr 1
  refine List.map_congr_left fun Lρ hLρ ↦ ?_
  have ht := L3_all_types Lρ hLρ Lτ hτ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  dsimp only [idxOf]
  rcases ht with ht | ht | ht <;> simp [ht]

/-- Closed-form orthogonal Weingarten matrix entries at $q = 3$ for $3 \le d$
(Section 3.7, lines 782--784 of `arXiv:2210.00639v1`). -/
theorem weingartenMatrix_three_eq {d : ℕ} (hd : 3 ≤ d)
    (σ τ : TauCeti.PerfectMatching (Fin (2 * 3))) :
    Matrix.orthWeingarten d 3 σ τ =
      wg3Val d ((Matrix.pairingJoinType σ τ).parts.sort (· ≤ ·)) := by
  have hd0 : (d : ℝ) ≠ 0 := by have : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by have : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith
  have hd2 : (d : ℝ) - 2 ≠ 0 := by have : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith
  have hdp2 : (d : ℝ) + 2 ≠ 0 := by have : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith
  have hdp4 : (d : ℝ) + 4 ≠ 0 := by have : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith
  let W : Matrix (TauCeti.PerfectMatching (Fin (2 * 3)))
      (TauCeti.PerfectMatching (Fin (2 * 3))) ℝ :=
    Matrix.of fun σ' τ' ↦
      wg3Val d ((Matrix.pairingJoinType σ' τ').parts.sort (· ≤ ·))
  have hW_congr : ∀ (σ' τ' : TauCeti.PerfectMatching (Fin (2 * 3)))
      (π : Equiv.Perm (Fin (2 * 3))), W (σ'.congr π) (τ'.congr π) = W σ' τ' := by
    intro σ' τ' π
    simp only [W, Matrix.of_apply, Matrix.pairingJoinType_congr]
  have hGW : Matrix.pairingGram d 3 * W = 1 := by
    ext σ' τ'
    obtain ⟨⟨Lσ, hLσ⟩, rfl⟩ := (Matrix.pairListToPairing_bijective 3).2 σ'
    obtain ⟨⟨Lτ, hLτ⟩, rfl⟩ := (Matrix.pairListToPairing_bijective 3).2 τ'
    have htype := L3_all_types Lσ hLσ Lτ hLτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at htype
    have hrep : ∃ Lrep ∈ Matrix.allPairingLists 3,
        normType (Matrix.fastJoinHalfSizes 3 Lσ Lτ) =
          normType (Matrix.fastJoinHalfSizes 3 L3_111 Lrep) ∧
        (Lrep = L3_111 ∨ Lrep = L3_21 ∨ Lrep = L3_3) := by
      rcases htype with h1 | h2 | h3
      · exact ⟨L3_111, L3_reps_mem.1, h1.trans (by decide), Or.inl rfl⟩
      · exact ⟨L3_21, L3_reps_mem.2.1, h2.trans (by decide), Or.inr (Or.inl rfl)⟩
      · exact ⟨L3_3, L3_reps_mem.2.2, h3.trans (by decide), Or.inr (Or.inr rfl)⟩
    obtain ⟨Lrep, hLrep, hnorm_eq, hcases⟩ := hrep
    have hjtype_eq : Matrix.pairingJoinType
        (Matrix.pairListToPairing 3 ⟨L3_111, L3_reps_mem.1⟩)
        (Matrix.pairListToPairing 3 ⟨Lrep, hLrep⟩) =
        Matrix.pairingJoinType
        (Matrix.pairListToPairing 3 ⟨Lσ, hLσ⟩)
        (Matrix.pairListToPairing 3 ⟨Lτ, hLτ⟩) := by
      refine Nat.Partition.ext ?_
      have h1 := normType_fastJoinHalfSizes_eq_sort L3_reps_mem.1 hLrep
      have h2 := normType_fastJoinHalfSizes_eq_sort hLσ hLτ
      rw [← Multiset.sort_eq (Matrix.pairingJoinType _ _).parts (· ≤ ·),
        ← h1, ← hnorm_eq, h2, Multiset.sort_eq]
    obtain ⟨π, hπ1, hπ2⟩ := Matrix.exists_perm_congr_eq_of_pairingJoinType_eq hjtype_eq
    have hprod_congr : (Matrix.pairingGram d 3 * W)
        (Matrix.pairListToPairing 3 ⟨Lσ, hLσ⟩)
        (Matrix.pairListToPairing 3 ⟨Lτ, hLτ⟩) =
        (Matrix.pairingGram d 3 * W)
        (Matrix.pairListToPairing 3 ⟨L3_111, L3_reps_mem.1⟩)
        (Matrix.pairListToPairing 3 ⟨Lrep, hLrep⟩) := by
      rw [← hπ1, ← hπ2]
      simp only [Matrix.mul_apply, Matrix.pairingGram_apply]
      refine (Fintype.sum_equiv (pairingCongrEquiv π) _ _ fun ρ ↦ ?_).symm
      have hρ : (pairingCongrEquiv π) ρ = ρ.congr π := rfl
      rw [hρ, Matrix.pairingLoopCount_congr, hW_congr]
    have hone_congr : (1 : Matrix (TauCeti.PerfectMatching (Fin (2 * 3)))
        (TauCeti.PerfectMatching (Fin (2 * 3))) ℝ)
        (Matrix.pairListToPairing 3 ⟨Lσ, hLσ⟩)
        (Matrix.pairListToPairing 3 ⟨Lτ, hLτ⟩) =
        (1 : Matrix (TauCeti.PerfectMatching (Fin (2 * 3)))
        (TauCeti.PerfectMatching (Fin (2 * 3))) ℝ)
        (Matrix.pairListToPairing 3 ⟨L3_111, L3_reps_mem.1⟩)
        (Matrix.pairListToPairing 3 ⟨Lrep, hLrep⟩) := by
      rw [← hπ1, ← hπ2]
      simp only [Matrix.one_apply]
      have hinj : (Matrix.pairListToPairing 3 ⟨L3_111, L3_reps_mem.1⟩).congr π =
          (Matrix.pairListToPairing 3 ⟨Lrep, hLrep⟩).congr π ↔
          Matrix.pairListToPairing 3 ⟨L3_111, L3_reps_mem.1⟩ =
          Matrix.pairListToPairing 3 ⟨Lrep, hLrep⟩ := by
        refine ⟨fun h ↦ Subtype.ext (Equiv.ext fun x ↦ ?_), fun h ↦ by rw [h]⟩
        have h1 := congrArg (fun ρ : TauCeti.PerfectMatching (Fin (2 * 3)) ↦ ρ.val (π x)) h
        simpa [TauCeti.PerfectMatching.congr_val_apply_apply] using h1
      simp only [hinj]
    rw [hprod_congr, hone_congr, Matrix.mul_apply,
      Matrix.sum_perfectMatching_eq_allPairingLists 3]
    have hsum_list : (((Matrix.allPairingLists 3).attach.map fun Lρ ↦
        Matrix.pairingGram d 3
          (Matrix.pairListToPairing 3 ⟨L3_111, L3_reps_mem.1⟩)
          (Matrix.pairListToPairing 3 Lρ) *
        W (Matrix.pairListToPairing 3 Lρ)
          (Matrix.pairListToPairing 3 ⟨Lrep, hLrep⟩)).sum) =
        ((Matrix.allPairingLists 3).map fun Lρ ↦
          (d : ℝ) ^ (Matrix.fastJoinHalfSizes 3 L3_111 Lρ).length *
            wg3Val d (normType (Matrix.fastJoinHalfSizes 3 Lρ Lrep))).sum := by
      refine list_attach_sum_eq _ _ _ fun Lρ hLρ ↦ ?_
      simp only [Matrix.pairingGram_apply, W,
        Matrix.of_apply, Matrix.fastJoinHalfSizes_length L3_reps_mem.1 hLρ,
        normType_fastJoinHalfSizes_eq_sort hLρ hLrep]
    have hv0 : ((Matrix.pairListToPairing 3
        ⟨L3_111, L3_reps_mem.1⟩).val 0).val = 1 := by decide
    have hv21 : ((Matrix.pairListToPairing 3
        ⟨L3_21, L3_reps_mem.2.1⟩).val 0).val = 2 := by decide
    have hv3 : ((Matrix.pairListToPairing 3
        ⟨L3_3, L3_reps_mem.2.2⟩).val 0).val = 2 := by decide
    rw [hsum_list, rowPoly3_sum_eq d Lrep hLrep]
    rcases hcases with rfl | rfl | rfl
    · rw [rowPoly3_eval.1]
      simp only [Matrix.one_apply, ↓reduceIte, evalTbl, Fin.sum_univ_three, Fin.sum_univ_four,
        wg3Val]
      norm_num
      field_simp
      ring
    · have hne : Matrix.pairListToPairing 3 ⟨L3_111, L3_reps_mem.1⟩ ≠
          Matrix.pairListToPairing 3 ⟨L3_21, hLrep⟩ := by
        intro h
        have h0 := congrArg (fun ρ : TauCeti.PerfectMatching (Fin (2 * 3)) ↦ (ρ.val 0).val) h
        rw [hv0, hv21] at h0
        omega
      rw [rowPoly3_eval.2.1]
      simp only [Matrix.one_apply, hne, ↓reduceIte, evalTbl, Fin.sum_univ_three, Fin.sum_univ_four,
        wg3Val]
      norm_num
      field_simp
      ring
    · have hne : Matrix.pairListToPairing 3 ⟨L3_111, L3_reps_mem.1⟩ ≠
          Matrix.pairListToPairing 3 ⟨L3_3, hLrep⟩ := by
        intro h
        have h0 := congrArg (fun ρ : TauCeti.PerfectMatching (Fin (2 * 3)) ↦ (ρ.val 0).val) h
        rw [hv0, hv3] at h0
        omega
      rw [rowPoly3_eval.2.2]
      simp only [Matrix.one_apply, hne, ↓reduceIte, evalTbl, Fin.sum_univ_three, Fin.sum_univ_four,
        wg3Val]
      norm_num
      field_simp
      ring
  have hinv : Matrix.orthWeingarten d 3 = W := by
    rw [Matrix.orthWeingarten_def]
    exact Matrix.inv_eq_right_inv hGW
  rw [hinv]
  rfl

private lemma rowPoly4_sum_eq (d : ℕ) (Lτ : List (ℕ × ℕ))
    (hτ : Lτ ∈ Matrix.allPairingLists 4) :
    ((Matrix.allPairingLists 4).map fun Lρ ↦
      (d : ℝ) ^ (Matrix.fastJoinHalfSizes 4 L4_1111 Lρ).length *
        wg4Val d (normType (Matrix.fastJoinHalfSizes 4 Lρ Lτ))).sum =
      evalTbl (M := 5) (K := 5) d
        ![wg4Val d [1, 1, 1, 1], wg4Val d [1, 1, 2], wg4Val d [2, 2],
          wg4Val d [1, 3], wg4Val d [4]] (rowPoly4 Lτ) := by
  have hdeg : ∀ Lρ ∈ Matrix.allPairingLists 4,
      (Matrix.fastJoinHalfSizes 4 L4_1111 Lρ).length < 5 :=
    fun Lρ hLρ ↦ Nat.lt_succ_of_le (fastJoinHalfSizes_length_le L4_reps_mem.1 hLρ)
  let idxOf : List (ℕ × ℕ) → ℕ := fun Lρ ↦
    let t := normType (Matrix.fastJoinHalfSizes 4 Lρ Lτ)
    if t = [1, 1, 1, 1] then 0
    else if t = [1, 1, 2] then 1
    else if t = [2, 2] then 2
    else if t = [1, 3] then 3
    else 4
  have hidx : ∀ Lρ, idxOf Lρ < 5 := fun Lρ ↦ by
    dsimp only [idxOf]; split_ifs <;> omega
  have hfold := foldl_incTbl_sum (M := 5) (K := 5) d
    ![wg4Val d [1, 1, 1, 1], wg4Val d [1, 1, 2], wg4Val d [2, 2],
      wg4Val d [1, 3], wg4Val d [4]]
    idxOf (fun Lρ ↦ (Matrix.fastJoinHalfSizes 4 L4_1111 Lρ).length)
    hidx (Matrix.allPairingLists 4)
    [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]
    0 hdeg (by simp)
    (by intro i hi; interval_cases i <;> simp)
    (by simp [evalTbl, Fin.sum_univ_five])
  rw [zero_add] at hfold
  change evalTbl d ![wg4Val d [1, 1, 1, 1], wg4Val d [1, 1, 2], wg4Val d [2, 2],
    wg4Val d [1, 3], wg4Val d [4]] (rowPoly4 Lτ) = _ at hfold
  rw [hfold]
  congr 1
  refine List.map_congr_left fun Lρ hLρ ↦ ?_
  have ht := L4_all_types Lρ hLρ Lτ hτ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  dsimp only [idxOf]
  rcases ht with ht | ht | ht | ht | ht <;> simp [ht]

/-- Closed-form orthogonal Weingarten matrix entries at $q = 4$ for $4 \le d$
(Section 3.6,  and , lines 653--664 of
`arXiv:2210.00639v1`). -/
theorem weingartenMatrix_four_eq {d : ℕ} (hd : 4 ≤ d)
    (σ τ : TauCeti.PerfectMatching (Fin (2 * 4))) :
    Matrix.orthWeingarten d 4 σ τ =
      wg4Val d ((Matrix.pairingJoinType σ τ).parts.sort (· ≤ ·)) := by
  have hd0 : (d : ℝ) ≠ 0 := by have : (4 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by have : (4 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith
  have hd2 : (d : ℝ) - 2 ≠ 0 := by have : (4 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith
  have hd3 : (d : ℝ) - 3 ≠ 0 := by have : (4 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith
  have hdp1 : (d : ℝ) + 1 ≠ 0 := by have : (4 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith
  have hdp2 : (d : ℝ) + 2 ≠ 0 := by have : (4 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith
  have hdp4 : (d : ℝ) + 4 ≠ 0 := by have : (4 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith
  have hdp6 : (d : ℝ) + 6 ≠ 0 := by have : (4 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith
  let W : Matrix (TauCeti.PerfectMatching (Fin (2 * 4)))
      (TauCeti.PerfectMatching (Fin (2 * 4))) ℝ :=
    Matrix.of fun σ' τ' ↦
      wg4Val d ((Matrix.pairingJoinType σ' τ').parts.sort (· ≤ ·))
  have hW_congr : ∀ (σ' τ' : TauCeti.PerfectMatching (Fin (2 * 4)))
      (π : Equiv.Perm (Fin (2 * 4))), W (σ'.congr π) (τ'.congr π) = W σ' τ' := by
    intro σ' τ' π
    simp only [W, Matrix.of_apply, Matrix.pairingJoinType_congr]
  have hGW : Matrix.pairingGram d 4 * W = 1 := by
    ext σ' τ'
    obtain ⟨⟨Lσ, hLσ⟩, rfl⟩ := (Matrix.pairListToPairing_bijective 4).2 σ'
    obtain ⟨⟨Lτ, hLτ⟩, rfl⟩ := (Matrix.pairListToPairing_bijective 4).2 τ'
    have htype := L4_all_types Lσ hLσ Lτ hLτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at htype
    have hrep : ∃ Lrep ∈ Matrix.allPairingLists 4,
        normType (Matrix.fastJoinHalfSizes 4 Lσ Lτ) =
          normType (Matrix.fastJoinHalfSizes 4 L4_1111 Lrep) ∧
        (Lrep = L4_1111 ∨ Lrep = L4_211 ∨ Lrep = L4_22 ∨ Lrep = L4_31 ∨ Lrep = L4_4) := by
      rcases htype with h1 | h2 | h3 | h4 | h5
      · exact ⟨L4_1111, L4_reps_mem.1, h1.trans (by decide), Or.inl rfl⟩
      · exact ⟨L4_211, L4_reps_mem.2.1, h2.trans (by decide), Or.inr (Or.inl rfl)⟩
      · exact ⟨L4_22, L4_reps_mem.2.2.1, h3.trans (by decide), Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨L4_31, L4_reps_mem.2.2.2.1, h4.trans (by decide),
          Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact ⟨L4_4, L4_reps_mem.2.2.2.2, h5.trans (by decide),
          Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
    obtain ⟨Lrep, hLrep, hnorm_eq, hcases⟩ := hrep
    have hjtype_eq : Matrix.pairingJoinType
        (Matrix.pairListToPairing 4 ⟨L4_1111, L4_reps_mem.1⟩)
        (Matrix.pairListToPairing 4 ⟨Lrep, hLrep⟩) =
        Matrix.pairingJoinType
        (Matrix.pairListToPairing 4 ⟨Lσ, hLσ⟩)
        (Matrix.pairListToPairing 4 ⟨Lτ, hLτ⟩) := by
      refine Nat.Partition.ext ?_
      have h1 := normType_fastJoinHalfSizes_eq_sort L4_reps_mem.1 hLrep
      have h2 := normType_fastJoinHalfSizes_eq_sort hLσ hLτ
      rw [← Multiset.sort_eq (Matrix.pairingJoinType _ _).parts (· ≤ ·),
        ← h1, ← hnorm_eq, h2, Multiset.sort_eq]
    obtain ⟨π, hπ1, hπ2⟩ := Matrix.exists_perm_congr_eq_of_pairingJoinType_eq hjtype_eq
    have hprod_congr : (Matrix.pairingGram d 4 * W)
        (Matrix.pairListToPairing 4 ⟨Lσ, hLσ⟩)
        (Matrix.pairListToPairing 4 ⟨Lτ, hLτ⟩) =
        (Matrix.pairingGram d 4 * W)
        (Matrix.pairListToPairing 4 ⟨L4_1111, L4_reps_mem.1⟩)
        (Matrix.pairListToPairing 4 ⟨Lrep, hLrep⟩) := by
      rw [← hπ1, ← hπ2]
      simp only [Matrix.mul_apply, Matrix.pairingGram_apply]
      refine (Fintype.sum_equiv (pairingCongrEquiv π) _ _ fun ρ ↦ ?_).symm
      have hρ : (pairingCongrEquiv π) ρ = ρ.congr π := rfl
      rw [hρ, Matrix.pairingLoopCount_congr, hW_congr]
    have hone_congr : (1 : Matrix (TauCeti.PerfectMatching (Fin (2 * 4)))
        (TauCeti.PerfectMatching (Fin (2 * 4))) ℝ)
        (Matrix.pairListToPairing 4 ⟨Lσ, hLσ⟩)
        (Matrix.pairListToPairing 4 ⟨Lτ, hLτ⟩) =
        (1 : Matrix (TauCeti.PerfectMatching (Fin (2 * 4)))
        (TauCeti.PerfectMatching (Fin (2 * 4))) ℝ)
        (Matrix.pairListToPairing 4 ⟨L4_1111, L4_reps_mem.1⟩)
        (Matrix.pairListToPairing 4 ⟨Lrep, hLrep⟩) := by
      rw [← hπ1, ← hπ2]
      simp only [Matrix.one_apply]
      have hinj : (Matrix.pairListToPairing 4 ⟨L4_1111, L4_reps_mem.1⟩).congr π =
          (Matrix.pairListToPairing 4 ⟨Lrep, hLrep⟩).congr π ↔
          Matrix.pairListToPairing 4 ⟨L4_1111, L4_reps_mem.1⟩ =
          Matrix.pairListToPairing 4 ⟨Lrep, hLrep⟩ := by
        refine ⟨fun h ↦ Subtype.ext (Equiv.ext fun x ↦ ?_), fun h ↦ by rw [h]⟩
        have h1 := congrArg (fun ρ : TauCeti.PerfectMatching (Fin (2 * 4)) ↦ ρ.val (π x)) h
        simpa [TauCeti.PerfectMatching.congr_val_apply_apply] using h1
      simp only [hinj]
    rw [hprod_congr, hone_congr, Matrix.mul_apply,
      Matrix.sum_perfectMatching_eq_allPairingLists 4]
    have hsum_list : (((Matrix.allPairingLists 4).attach.map fun Lρ ↦
        Matrix.pairingGram d 4
          (Matrix.pairListToPairing 4 ⟨L4_1111, L4_reps_mem.1⟩)
          (Matrix.pairListToPairing 4 Lρ) *
        W (Matrix.pairListToPairing 4 Lρ)
          (Matrix.pairListToPairing 4 ⟨Lrep, hLrep⟩)).sum) =
        ((Matrix.allPairingLists 4).map fun Lρ ↦
          (d : ℝ) ^ (Matrix.fastJoinHalfSizes 4 L4_1111 Lρ).length *
            wg4Val d (normType (Matrix.fastJoinHalfSizes 4 Lρ Lrep))).sum := by
      refine list_attach_sum_eq _ _ _ fun Lρ hLρ ↦ ?_
      simp only [Matrix.pairingGram_apply, W,
        Matrix.of_apply, Matrix.fastJoinHalfSizes_length L4_reps_mem.1 hLρ,
        normType_fastJoinHalfSizes_eq_sort hLρ hLrep]
    have hv0 : ((Matrix.pairListToPairing 4
        ⟨L4_1111, L4_reps_mem.1⟩).val 0).val = 1 := by decide
    have hv211 : ((Matrix.pairListToPairing 4
        ⟨L4_211, L4_reps_mem.2.1⟩).val 0).val = 2 := by decide
    have hv22 : ((Matrix.pairListToPairing 4
        ⟨L4_22, L4_reps_mem.2.2.1⟩).val 0).val = 2 := by decide
    have hv31 : ((Matrix.pairListToPairing 4
        ⟨L4_31, L4_reps_mem.2.2.2.1⟩).val 0).val = 2 := by decide
    have hv4 : ((Matrix.pairListToPairing 4
        ⟨L4_4, L4_reps_mem.2.2.2.2⟩).val 0).val = 2 := by decide
    rw [hsum_list, rowPoly4_sum_eq d Lrep hLrep]
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · rw [rowPoly4_1111_eval]
      simp only [Matrix.one_apply, ↓reduceIte, evalTbl, Fin.sum_univ_five, wg4Val]
      norm_num
      field_simp
      ring
    · have hne : Matrix.pairListToPairing 4 ⟨L4_1111, L4_reps_mem.1⟩ ≠
          Matrix.pairListToPairing 4 ⟨L4_211, hLrep⟩ := by
        intro h
        have h0 := congrArg (fun ρ : TauCeti.PerfectMatching (Fin (2 * 4)) ↦ (ρ.val 0).val) h
        rw [hv0, hv211] at h0
        omega
      rw [rowPoly4_211_eval]
      simp only [Matrix.one_apply, hne, ↓reduceIte, evalTbl, Fin.sum_univ_five, wg4Val]
      norm_num
      field_simp
      ring
    · have hne : Matrix.pairListToPairing 4 ⟨L4_1111, L4_reps_mem.1⟩ ≠
          Matrix.pairListToPairing 4 ⟨L4_22, hLrep⟩ := by
        intro h
        have h0 := congrArg (fun ρ : TauCeti.PerfectMatching (Fin (2 * 4)) ↦ (ρ.val 0).val) h
        rw [hv0, hv22] at h0
        omega
      rw [rowPoly4_22_eval]
      simp only [Matrix.one_apply, hne, ↓reduceIte, evalTbl, Fin.sum_univ_five, wg4Val]
      norm_num
      field_simp
      ring
    · have hne : Matrix.pairListToPairing 4 ⟨L4_1111, L4_reps_mem.1⟩ ≠
          Matrix.pairListToPairing 4 ⟨L4_31, hLrep⟩ := by
        intro h
        have h0 := congrArg (fun ρ : TauCeti.PerfectMatching (Fin (2 * 4)) ↦ (ρ.val 0).val) h
        rw [hv0, hv31] at h0
        omega
      rw [rowPoly4_31_eval]
      simp only [Matrix.one_apply, hne, ↓reduceIte, evalTbl, Fin.sum_univ_five, wg4Val]
      norm_num
      field_simp
      ring
    · have hne : Matrix.pairListToPairing 4 ⟨L4_1111, L4_reps_mem.1⟩ ≠
          Matrix.pairListToPairing 4 ⟨L4_4, hLrep⟩ := by
        intro h
        have h0 := congrArg (fun ρ : TauCeti.PerfectMatching (Fin (2 * 4)) ↦ (ρ.val 0).val) h
        rw [hv0, hv4] at h0
        omega
      rw [rowPoly4_4_eval]
      simp only [Matrix.one_apply, hne, ↓reduceIte, evalTbl, Fin.sum_univ_five, wg4Val]
      norm_num
      field_simp
      ring
  have hinv : Matrix.orthWeingarten d 4 = W := by
    rw [Matrix.orthWeingarten_def]
    exact Matrix.inv_eq_right_inv hGW
  rw [hinv]
  rfl

private def boxCount3 : List (List ℤ) :=
  let c3 := (Matrix.allPairingLists 3).filter fun L ↦
    normType (Matrix.fastJoinHalfSizes 3 L L3_111) = [3]
  c3.foldl (fun acc L₁ ↦
    addTbl1 acc (c3.foldl (fun acc' L₂ ↦
      let t := normType (Matrix.fastJoinHalfSizes 3 L₁ L₂)
      let idx := if t = [1, 1, 1] then 0 else if t = [1, 2] then 1 else 2
      incTbl acc' idx 0) [[0], [0], [0]]))
    [[0], [0], [0]]

private lemma boxCount3_eval : boxCount3 = [[8], [24], [32]] := by decide

private def boxCount4 (t₁ t₂ : List ℕ) : List (List ℤ) :=
  let c₁ := (Matrix.allPairingLists 4).filter fun L ↦
    normType (Matrix.fastJoinHalfSizes 4 L L4_1111) = t₁
  let c₂ := (Matrix.allPairingLists 4).filter fun L ↦
    normType (Matrix.fastJoinHalfSizes 4 L L4_1111) = t₂
  c₁.foldl (fun acc L₁ ↦
    addTbl1 acc (c₂.foldl (fun acc' L₂ ↦
      let t := normType (Matrix.fastJoinHalfSizes 4 L₁ L₂)
      let idx :=
        if t = [1, 1, 1, 1] then 0
        else if t = [1, 1, 2] then 1
        else if t = [2, 2] then 2
        else if t = [1, 3] then 3
        else 4
      incTbl acc' idx 0) [[0], [0], [0], [0], [0]]))
    [[0], [0], [0], [0], [0]]

private lemma boxCount4_22_22_eval :
    boxCount4 [2, 2] [2, 2] = [[12], [24], [60], [0], [48]] := by decide

private lemma boxCount4_4_4_eval :
    boxCount4 [4] [4] = [[48], [288], [240], [768], [960]] := by decide

private lemma boxCount4_4_22_eval :
    boxCount4 [4] [2, 2] = [[0], [96], [48], [192], [240]] := by decide

private lemma boxCount4_22_4_eval :
    boxCount4 [2, 2] [4] = [[0], [96], [48], [192], [240]] := by decide

/-- Section 3.7 Weingarten proportionality identity (, lines 775--779 of
`arXiv:2210.00639v1`):
$(n - 1)^2 [8\,\mathrm{Wg}(1^3) + 24\,\mathrm{Wg}(2,1) + 32\,\mathrm{Wg}(3)] =
\frac{8(n - 1)^3}{(n - 3)(n - 2)(n + 1)(n + 3)}$. -/
theorem coeffQ3_eq {n : ℕ} (hn : 4 ≤ n) :
    ((n : ℝ) - 1) ^ 2 *
      (8 * wg3Val (n - 1) [1, 1, 1] + 24 * wg3Val (n - 1) [1, 2] + 32 * wg3Val (n - 1) [3]) =
      8 * ((n : ℝ) - 1) ^ 3 /
        (((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) + 1) * ((n : ℝ) + 3)) := by
  have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hn3 : (n : ℝ) - 3 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hnp1 : (n : ℝ) + 1 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hnp3 : (n : ℝ) + 3 ≠ 0 := by have : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  simp only [wg3Val, hm_cast]
  norm_num
  rw [show (n : ℝ) - 1 - 2 = (n : ℝ) - 3 by ring,
    show (n : ℝ) - 1 - 1 = (n : ℝ) - 2 by ring,
    show (n : ℝ) - 1 + 2 = (n : ℝ) + 1 by ring,
    show (n : ℝ) - 1 + 4 = (n : ℝ) + 3 by ring]
  field_simp
  ring

private lemma centered_cosetNormalizedTrace_eq_zero_of_one_mem {m q : ℕ} (hm : 0 < m)
    (lam : Fin m → ℝ) {L : List (ℕ × ℕ)} (hL : L ∈ Matrix.allPairingLists q)
    (h1 : 1 ∈ normType (Matrix.fastJoinHalfSizes q L (refPairingList q))) :
    cosetNormalizedTrace q (fun α ↦ lam α - spectralMoment lam 1)
      (Matrix.pairListToPairing q ⟨L, hL⟩) = 0 := by
  have href : refMatching q =
      Matrix.pairListToPairing q ⟨refPairingList q, refPairingList_mem q⟩ := rfl
  have hmem_parts : 1 ∈ (Matrix.pairingJoinType
      (Matrix.pairListToPairing q ⟨L, hL⟩) (refMatching q)).parts := by
    rw [href, ← Matrix.fastJoinHalfSizes_eq_parts hL (refPairingList_mem q),
      Multiset.mem_coe, ← (normType_perm _).mem_iff]
    exact h1
  rw [cosetNormalizedTrace_def, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  refine ⟨1, hmem_parts, ?_⟩
  rw [spectralMoment_def]
  have hc := centeredSpectralMoment_one hm lam
  rw [centeredSpectralMoment_def] at hc
  simpa only [pow_one] using hc

private lemma centered_cosetNormalizedTrace_three {m : ℕ} (lam : Fin m → ℝ)
    {L : List (ℕ × ℕ)} (hL : L ∈ Matrix.allPairingLists 3)
    (h3 : normType (Matrix.fastJoinHalfSizes 3 L (refPairingList 3)) = [3]) :
    cosetNormalizedTrace 3 (fun α ↦ lam α - spectralMoment lam 1)
      (Matrix.pairListToPairing 3 ⟨L, hL⟩) =
      centeredSpectralMoment lam 3 := by
  have href : refMatching 3 =
      Matrix.pairListToPairing 3 ⟨refPairingList 3, refPairingList_mem 3⟩ := rfl
  have hparts : (Matrix.pairingJoinType
      (Matrix.pairListToPairing 3 ⟨L, hL⟩) (refMatching 3)).parts =
      ([3] : Multiset ℕ) := by
    rw [href, ← Matrix.fastJoinHalfSizes_eq_parts hL (refPairingList_mem 3)]
    have hsort := normType_perm (Matrix.fastJoinHalfSizes 3 L (refPairingList 3))
    rw [h3] at hsort
    exact (Multiset.coe_eq_coe.mpr hsort).symm
  rw [cosetNormalizedTrace_def, hparts]
  simp [centeredSpectralMoment_def, spectralMoment_def]

private lemma centered_cosetNormalizedTrace_four_22 {m : ℕ} (lam : Fin m → ℝ)
    {L : List (ℕ × ℕ)} (hL : L ∈ Matrix.allPairingLists 4)
    (h22 : normType (Matrix.fastJoinHalfSizes 4 L (refPairingList 4)) = [2, 2]) :
    cosetNormalizedTrace 4 (fun α ↦ lam α - spectralMoment lam 1)
      (Matrix.pairListToPairing 4 ⟨L, hL⟩) =
      centeredSpectralMoment lam 2 ^ 2 := by
  have href : refMatching 4 =
      Matrix.pairListToPairing 4 ⟨refPairingList 4, refPairingList_mem 4⟩ := rfl
  have hparts : (Matrix.pairingJoinType
      (Matrix.pairListToPairing 4 ⟨L, hL⟩) (refMatching 4)).parts =
      ([2, 2] : Multiset ℕ) := by
    rw [href, ← Matrix.fastJoinHalfSizes_eq_parts hL (refPairingList_mem 4)]
    have hsort := normType_perm (Matrix.fastJoinHalfSizes 4 L (refPairingList 4))
    rw [h22] at hsort
    exact (Multiset.coe_eq_coe.mpr hsort).symm
  rw [cosetNormalizedTrace_def, hparts]
  simp [centeredSpectralMoment_def, spectralMoment_def, sq]

private lemma centered_cosetNormalizedTrace_four_4 {m : ℕ} (lam : Fin m → ℝ)
    {L : List (ℕ × ℕ)} (hL : L ∈ Matrix.allPairingLists 4)
    (h4 : normType (Matrix.fastJoinHalfSizes 4 L (refPairingList 4)) = [4]) :
    cosetNormalizedTrace 4 (fun α ↦ lam α - spectralMoment lam 1)
      (Matrix.pairListToPairing 4 ⟨L, hL⟩) =
      centeredSpectralMoment lam 4 := by
  have href : refMatching 4 =
      Matrix.pairListToPairing 4 ⟨refPairingList 4, refPairingList_mem 4⟩ := rfl
  have hparts : (Matrix.pairingJoinType
      (Matrix.pairListToPairing 4 ⟨L, hL⟩) (refMatching 4)).parts =
      ([4] : Multiset ℕ) := by
    rw [href, ← Matrix.fastJoinHalfSizes_eq_parts hL (refPairingList_mem 4)]
    have hsort := normType_perm (Matrix.fastJoinHalfSizes 4 L (refPairingList 4))
    rw [h4] at hsort
    exact (Multiset.coe_eq_coe.mpr hsort).symm
  rw [cosetNormalizedTrace_def, hparts]
  simp [centeredSpectralMoment_def, spectralMoment_def]

private lemma foldl_incTbl_len_pres {α : Type*} (M K : ℕ)
    (idxOf : α → ℕ) (degOf : α → ℕ) :
    ∀ (Ms : List α) (a : List (List ℤ)),
      a.length = M → (∀ i < M, (a.getD i []).length = K) →
      (Ms.foldl (fun a' x ↦ incTbl a' (idxOf x) (degOf x)) a).length = M ∧
      (∀ i < M,
        ((Ms.foldl (fun a' x ↦ incTbl a' (idxOf x) (degOf x)) a).getD i []).length = K)
  | [], a, hl, hi => ⟨hl, hi⟩
  | x :: Ms, a, hl, hi => by
    apply foldl_incTbl_len_pres M K idxOf degOf Ms
    · rw [incTbl_length, hl]
    · intro i hi_lt
      have hi' : i < a.length := by omega
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [incTbl_length]; exact hi'),
        Option.getD_some, incTbl_getElem_length a (idxOf x) (degOf x) i hi']
      have h1 := hi i hi_lt
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some] at h1

private lemma foldl_boxCount_sum {α : Type*} {M : ℕ} (weights : Fin M → ℝ)
    (idxOf : α → α → ℕ) (hidx : ∀ x y, idxOf x y < M)
    (init : List (List ℤ)) (hinit_len : init.length = M)
    (hinit_inner : ∀ i < M, (init.getD i []).length = 1)
    (hinit_eval : evalTbl (M := M) (K := 1) 1 weights init = 0) (c₂ : List α) :
    ∀ (Ls : List α) (acc : List (List ℤ)) (s : ℝ),
      acc.length = M → evalTbl (M := M) (K := 1) 1 weights acc = s →
      evalTbl (M := M) (K := 1) 1 weights
        (Ls.foldl (fun a x ↦ addTbl1 a (c₂.foldl (fun a' y ↦ incTbl a' (idxOf x y) 0) init))
          acc) =
      s + (Ls.map fun x ↦ (c₂.map fun y ↦ weights ⟨idxOf x y, hidx x y⟩).sum).sum
  | [], acc, s, _, hs => by simpa using hs
  | L₁ :: Ls, acc, s, hlen, hs => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hrow := foldl_incTbl_sum (M := M) (K := 1) 1 weights (idxOf L₁) (fun _ ↦ 0)
      (hidx L₁) c₂ init 0 (fun _ _ ↦ by omega) hinit_len hinit_inner hinit_eval
    have ⟨hrow_len, _⟩ :=
      foldl_incTbl_len_pres M 1 (idxOf L₁) (fun _ ↦ 0) c₂ init hinit_len hinit_inner
    have h1 : ∀ y : α, ((1 : ℕ) : ℝ) ^ 0 * weights ⟨idxOf L₁ y, hidx L₁ y⟩ =
        weights ⟨idxOf L₁ y, hidx L₁ y⟩ := fun _ ↦ by simp
    simp_rw [h1, zero_add] at hrow
    have hadd_eval : evalTbl (M := M) (K := 1) 1 weights
        (addTbl1 acc (c₂.foldl (fun a' y ↦ incTbl a' (idxOf L₁ y) 0) init)) =
        s + (c₂.map fun y ↦ weights ⟨idxOf L₁ y, hidx L₁ y⟩).sum := by
      rw [evalTbl_addTbl1 weights acc _ hlen hrow_len, hs, hrow]
    have hadd_len : (addTbl1 acc (c₂.foldl (fun a' y ↦ incTbl a' (idxOf L₁ y) 0) init)).length =
        M := by
      rw [addTbl1_length, hlen]
    rw [foldl_boxCount_sum weights idxOf hidx init hinit_len hinit_inner hinit_eval c₂ Ls _ _
      hadd_len hadd_eval]
    ring

private lemma pairingLoopCount_ref_eq {q : ℕ} (k : ℕ) {L : List (ℕ × ℕ)}
    (ht : (normType (Matrix.fastJoinHalfSizes q L (refPairingList q))).length = k)
    (hL : L ∈ Matrix.allPairingLists q) :
    Matrix.pairingLoopCount (Matrix.pairListToPairing q ⟨L, hL⟩) (refMatching q) = k := by
  change Matrix.pairingLoopCount (Matrix.pairListToPairing q ⟨L, hL⟩)
    (Matrix.pairListToPairing q ⟨refPairingList q, refPairingList_mem q⟩) = k
  rw [← Matrix.fastJoinHalfSizes_length hL (refPairingList_mem q),
    ← (normType_perm (Matrix.fastJoinHalfSizes q L (refPairingList q))).length_eq, ht]

/-- Section 3.7 Weingarten derivation of the third centered CV moment, independently confirming
`cvCenteredMoment_three` via Table 2 and . -/
theorem cvCenteredMoment_three_weingarten {n : ℕ} (hn : 4 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} {s : Fin n → ℝ}
    (hU : U * Uᵀ = 1 - Matrix.vecMulVec s s) (hU' : Uᵀ * U = 1) (hUs : Uᵀ *ᵥ s = 0)
    (hV : V * Vᵀ = 1 - Matrix.vecMulVec s s) (hV' : Vᵀ * V = 1) (hVs : Vᵀ *ᵥ s = 0)
    (lam μ : Fin (n - 1) → ℝ) :
    cvCenteredMoment U V lam μ 3 =
      8 * ((n : ℝ) - 1) ^ 3 /
        (((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) + 1) * ((n : ℝ) + 3)) *
        centeredSpectralMoment lam 3 * centeredSpectralMoment μ 3 := by
  have hd : 0 < n - 1 := by omega
  have href3 : refPairingList 3 = L3_111 := rfl
  have hcoset_cases : ∀ L ∈ Matrix.allPairingLists 3,
      1 ∈ normType (Matrix.fastJoinHalfSizes 3 L L3_111) ∨
        normType (Matrix.fastJoinHalfSizes 3 L L3_111) = [3] := by
    intro L hL
    have ht := L3_all_types L hL L3_111 L3_reps_mem.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with h | h | h
    · left; rw [h]; decide
    · left; rw [h]; decide
    · right; exact h
  rw [cvCenteredMoment_eq_sum_weingarten (by omega) (by omega) hU hU' hUs hV hV' hVs]
  simp_rw [Matrix.sum_perfectMatching_eq_allPairingLists 3]
  have hmap1 : (((Matrix.allPairingLists 3).attach.map fun L₁ ↦
      ((Matrix.allPairingLists 3).attach.map fun L₂ ↦
        ((n : ℝ) - 1) ^
          (Matrix.pairingLoopCount
            (Matrix.pairListToPairing 3 L₁) (refMatching 3) +
           Matrix.pairingLoopCount
            (Matrix.pairListToPairing 3 L₂) (refMatching 3)) *
        Matrix.orthWeingarten (n - 1) 3
          (Matrix.pairListToPairing 3 L₁)
          (Matrix.pairListToPairing 3 L₂) *
        cosetNormalizedTrace 3 (fun α ↦ lam α - spectralMoment lam 1)
          (Matrix.pairListToPairing 3 L₁) *
        cosetNormalizedTrace 3 (fun β ↦ μ β - spectralMoment μ 1)
          (Matrix.pairListToPairing 3 L₂)).sum).sum) =
      ((Matrix.allPairingLists 3).map fun L₁ ↦
        ((Matrix.allPairingLists 3).map fun L₂ ↦
          if normType (Matrix.fastJoinHalfSizes 3 L₁ L3_111) = [3] ∧
             normType (Matrix.fastJoinHalfSizes 3 L₂ L3_111) = [3] then
            ((n : ℝ) - 1) ^ 2 *
              wg3Val (n - 1) (normType (Matrix.fastJoinHalfSizes 3 L₁ L₂)) *
              centeredSpectralMoment lam 3 * centeredSpectralMoment μ 3
          else 0).sum).sum := by
    refine list_attach_sum_eq _ _ _ fun L₁ hL₁ ↦ ?_
    refine list_attach_sum_eq _ _ _ fun L₂ hL₂ ↦ ?_
    rcases hcoset_cases L₁ hL₁ with h1_1 | h1_3
    · rw [centered_cosetNormalizedTrace_eq_zero_of_one_mem hd lam hL₁ (href3 ▸ h1_1)]
      have hne : ¬ (normType (Matrix.fastJoinHalfSizes 3 L₁ L3_111) = [3] ∧
          normType (Matrix.fastJoinHalfSizes 3 L₂ L3_111) = [3]) := by
        intro ⟨h, _⟩; rw [h] at h1_1; simp at h1_1
      simp [hne]
    · rcases hcoset_cases L₂ hL₂ with h2_1 | h2_3
      · rw [centered_cosetNormalizedTrace_eq_zero_of_one_mem hd μ hL₂ (href3 ▸ h2_1)]
        have hne : ¬ (normType (Matrix.fastJoinHalfSizes 3 L₁ L3_111) = [3] ∧
            normType (Matrix.fastJoinHalfSizes 3 L₂ L3_111) = [3]) := by
          intro ⟨_, h⟩; rw [h] at h2_1; simp at h2_1
        simp [hne]
      · have hb1 := pairingLoopCount_ref_eq 1 (by rw [href3, h1_3]; rfl) hL₁
        have hb2 := pairingLoopCount_ref_eq 1 (by rw [href3, h2_3]; rfl) hL₂
        simp only [h1_3, h2_3, and_self, ↓reduceIte, hb1, hb2,
          weingartenMatrix_three_eq (d := n - 1) (by omega),
          normType_fastJoinHalfSizes_eq_sort hL₁ hL₂,
          centered_cosetNormalizedTrace_three lam hL₁ (href3 ▸ h1_3),
          centered_cosetNormalizedTrace_three μ hL₂ (href3 ▸ h2_3)]
  let c3 := (Matrix.allPairingLists 3).filter fun L ↦
    normType (Matrix.fastJoinHalfSizes 3 L L3_111) = [3]
  have hfilt1 : ((Matrix.allPairingLists 3).map fun L₁ ↦
      ((Matrix.allPairingLists 3).map fun L₂ ↦
        if normType (Matrix.fastJoinHalfSizes 3 L₁ L3_111) = [3] ∧
           normType (Matrix.fastJoinHalfSizes 3 L₂ L3_111) = [3] then
          ((n : ℝ) - 1) ^ 2 *
            wg3Val (n - 1) (normType (Matrix.fastJoinHalfSizes 3 L₁ L₂)) *
            centeredSpectralMoment lam 3 * centeredSpectralMoment μ 3
        else 0).sum).sum =
      (c3.map fun L₁ ↦ (c3.map fun L₂ ↦
        ((n : ℝ) - 1) ^ 2 *
          wg3Val (n - 1) (normType (Matrix.fastJoinHalfSizes 3 L₁ L₂)) *
          centeredSpectralMoment lam 3 * centeredSpectralMoment μ 3).sum).sum := by
    simp only [c3, list_sum_filter, decide_eq_true_eq]
    congr 1
    refine List.map_congr_left fun L₁ _ ↦ ?_
    by_cases h1 : normType (Matrix.fastJoinHalfSizes 3 L₁ L3_111) = [3]
    · simp only [h1, true_and, ↓reduceIte]
    · simp [h1]
  let w3 : Fin 3 → ℝ := ![
    ((n : ℝ) - 1) ^ 2 * wg3Val (n - 1) [1, 1, 1] *
      centeredSpectralMoment lam 3 * centeredSpectralMoment μ 3,
    ((n : ℝ) - 1) ^ 2 * wg3Val (n - 1) [1, 2] *
      centeredSpectralMoment lam 3 * centeredSpectralMoment μ 3,
    ((n : ℝ) - 1) ^ 2 * wg3Val (n - 1) [3] *
      centeredSpectralMoment lam 3 * centeredSpectralMoment μ 3]
  let idx3 : List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ := fun L₁ L₂ ↦
    let t := normType (Matrix.fastJoinHalfSizes 3 L₁ L₂)
    if t = [1, 1, 1] then 0 else if t = [1, 2] then 1 else 2
  have hidx3 : ∀ L₁ L₂, idx3 L₁ L₂ < 3 := fun L₁ L₂ ↦ by dsimp only [idx3]; split_ifs <;> omega
  have hbox : (c3.map fun L₁ ↦ (c3.map fun L₂ ↦
      ((n : ℝ) - 1) ^ 2 *
        wg3Val (n - 1) (normType (Matrix.fastJoinHalfSizes 3 L₁ L₂)) *
        centeredSpectralMoment lam 3 * centeredSpectralMoment μ 3).sum).sum =
      evalTbl (M := 3) (K := 1) 1 w3 boxCount3 := by
    have h0 := foldl_boxCount_sum (M := 3) w3 idx3 hidx3
      [[0], [0], [0]] (by simp)
      (by intro i hi; interval_cases i <;> simp)
      (by simp [evalTbl, Fin.sum_univ_three]) c3 c3
      [[0], [0], [0]] 0 (by simp)
      (by simp [evalTbl, Fin.sum_univ_three])
    rw [zero_add] at h0
    change evalTbl (M := 3) (K := 1) 1 w3 boxCount3 = _ at h0
    rw [h0]
    exact congrArg List.sum (List.map_congr_left fun L₁ hL₁ ↦
      congrArg List.sum (List.map_congr_left fun L₂ hL₂ ↦ by
        have ht := L3_all_types L₁ (List.mem_filter.mp hL₁).1 L₂ (List.mem_filter.mp hL₂).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        dsimp only [idx3, w3]
        rcases ht with ht | ht | ht <;> simp [ht]))
  rw [hmap1, hfilt1, hbox, boxCount3_eval]
  simp only [evalTbl, Fin.sum_univ_three, Fin.sum_univ_one, w3, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num
  have hfactor : (((8 : ℝ) * (((n : ℝ) - 1) ^ 2 * wg3Val (n - 1) [1, 1, 1] *
      centeredSpectralMoment lam 3 * centeredSpectralMoment μ 3) +
      (24 : ℝ) * (((n : ℝ) - 1) ^ 2 * wg3Val (n - 1) [1, 2] *
      centeredSpectralMoment lam 3 * centeredSpectralMoment μ 3)) +
      (32 : ℝ) * (((n : ℝ) - 1) ^ 2 * wg3Val (n - 1) [3] *
      centeredSpectralMoment lam 3 * centeredSpectralMoment μ 3)) =
      (((n : ℝ) - 1) ^ 2 *
        (8 * wg3Val (n - 1) [1, 1, 1] + 24 * wg3Val (n - 1) [1, 2] + 32 * wg3Val (n - 1) [3])) *
        centeredSpectralMoment lam 3 * centeredSpectralMoment μ 3 := by ring
  rw [hfactor, coeffQ3_eq hn]

/-- Theorem 1 part 4 (Equation (9) /  of `arXiv:2210.00639v1`): fourth
centered moment of the rotated CV coefficient:
$\mathbb{E}({\tt CV}_c^4) = \frac{12(n - 1)^3}{(n - 4)(n - 3)(n - 2)n(n + 1)(n + 3)(n + 5)}
\bigl\{ 4(n^2 - n + 2)\overline{\bm{\lambda}_c^4}\overline{\bm{\mu}_c^4}
+ (n^4 + n^3 - 15n^2 - 13n + 98)(\overline{\bm{\lambda}_c^2})^2(\overline{\bm{\mu}_c^2})^2
- 4(2n^2 - n - 7)(\overline{\bm{\lambda}_c^4}(\overline{\bm{\mu}_c^2})^2 +
  (\overline{\bm{\lambda}_c^2})^2\overline{\bm{\mu}_c^4}) \bigr\}$. -/
theorem cvCenteredMoment_four {n : ℕ} (hn : 5 ≤ n)
    {U V : Matrix (Fin n) (Fin (n - 1)) ℝ} {s : Fin n → ℝ}
    (hU : U * Uᵀ = 1 - Matrix.vecMulVec s s) (hU' : Uᵀ * U = 1) (hUs : Uᵀ *ᵥ s = 0)
    (hV : V * Vᵀ = 1 - Matrix.vecMulVec s s) (hV' : Vᵀ * V = 1) (hVs : Vᵀ *ᵥ s = 0)
    (lam μ : Fin (n - 1) → ℝ) :
    cvCenteredMoment U V lam μ 4 =
      12 * ((n : ℝ) - 1) ^ 3 /
        (((n : ℝ) - 4) * ((n : ℝ) - 3) * ((n : ℝ) - 2) * (n : ℝ) *
         ((n : ℝ) + 1) * ((n : ℝ) + 3) * ((n : ℝ) + 5)) *
        (4 * ((n : ℝ) ^ 2 - (n : ℝ) + 2) *
           centeredSpectralMoment lam 4 * centeredSpectralMoment μ 4 +
         ((n : ℝ) ^ 4 + (n : ℝ) ^ 3 - 15 * (n : ℝ) ^ 2 - 13 * (n : ℝ) + 98) *
           centeredSpectralMoment lam 2 ^ 2 * centeredSpectralMoment μ 2 ^ 2 -
         4 * (2 * (n : ℝ) ^ 2 - (n : ℝ) - 7) *
           (centeredSpectralMoment lam 4 * centeredSpectralMoment μ 2 ^ 2 +
            centeredSpectralMoment lam 2 ^ 2 * centeredSpectralMoment μ 4)) := by
  have hd : 0 < n - 1 := by omega
  have href4 : refPairingList 4 = L4_1111 := rfl
  have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hn0 : (n : ℝ) ≠ 0 := by have : (5 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by have : (5 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by have : (5 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hn3 : (n : ℝ) - 3 ≠ 0 := by have : (5 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hn4 : (n : ℝ) - 4 ≠ 0 := by have : (5 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hnp1 : (n : ℝ) + 1 ≠ 0 := by have : (5 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hnp3 : (n : ℝ) + 3 ≠ 0 := by have : (5 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hnp5 : (n : ℝ) + 5 ≠ 0 := by have : (5 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hcoset_cases : ∀ L ∈ Matrix.allPairingLists 4,
      1 ∈ normType (Matrix.fastJoinHalfSizes 4 L L4_1111) ∨
        normType (Matrix.fastJoinHalfSizes 4 L L4_1111) = [2, 2] ∨
        normType (Matrix.fastJoinHalfSizes 4 L L4_1111) = [4] := by
    intro L hL
    have ht := L4_all_types L hL L4_1111 L4_reps_mem.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with h | h | h | h | h
    · left; rw [h]; decide
    · left; rw [h]; decide
    · right; left; exact h
    · left; rw [h]; decide
    · right; right; exact h
  rw [cvCenteredMoment_eq_sum_weingarten (by omega) (by omega) hU hU' hUs hV hV' hVs]
  simp_rw [Matrix.sum_perfectMatching_eq_allPairingLists 4]
  let term : List (ℕ × ℕ) → List (ℕ × ℕ) → ℝ := fun L₁ L₂ ↦
    let t₁ := normType (Matrix.fastJoinHalfSizes 4 L₁ L4_1111)
    let t₂ := normType (Matrix.fastJoinHalfSizes 4 L₂ L4_1111)
    let wg := wg4Val (n - 1) (normType (Matrix.fastJoinHalfSizes 4 L₁ L₂))
    if t₁ = [2, 2] ∧ t₂ = [2, 2] then
      ((n : ℝ) - 1) ^ 4 * wg * centeredSpectralMoment lam 2 ^ 2 * centeredSpectralMoment μ 2 ^ 2
    else if t₁ = [4] ∧ t₂ = [4] then
      ((n : ℝ) - 1) ^ 2 * wg * centeredSpectralMoment lam 4 * centeredSpectralMoment μ 4
    else if t₁ = [4] ∧ t₂ = [2, 2] then
      ((n : ℝ) - 1) ^ 3 * wg * centeredSpectralMoment lam 4 * centeredSpectralMoment μ 2 ^ 2
    else if t₁ = [2, 2] ∧ t₂ = [4] then
      ((n : ℝ) - 1) ^ 3 * wg * centeredSpectralMoment lam 2 ^ 2 * centeredSpectralMoment μ 4
    else 0
  have hmap4 :
      (((Matrix.allPairingLists 4).attach.map fun L₁ ↦
        ((Matrix.allPairingLists 4).attach.map fun L₂ ↦
          ((n : ℝ) - 1) ^
            (Matrix.pairingLoopCount
              (Matrix.pairListToPairing 4 L₁) (refMatching 4) +
             Matrix.pairingLoopCount
              (Matrix.pairListToPairing 4 L₂) (refMatching 4)) *
          Matrix.orthWeingarten (n - 1) 4
            (Matrix.pairListToPairing 4 L₁)
            (Matrix.pairListToPairing 4 L₂) *
          cosetNormalizedTrace 4 (fun α ↦ lam α - spectralMoment lam 1)
            (Matrix.pairListToPairing 4 L₁) *
          cosetNormalizedTrace 4 (fun β ↦ μ β - spectralMoment μ 1)
            (Matrix.pairListToPairing 4 L₂)).sum).sum) =
      ((Matrix.allPairingLists 4).map fun L₁ ↦
        ((Matrix.allPairingLists 4).map fun L₂ ↦ term L₁ L₂).sum).sum := by
    refine list_attach_sum_eq _ _ _ fun L₁ hL₁ ↦ ?_
    refine list_attach_sum_eq _ _ _ fun L₂ hL₂ ↦ ?_
    have h22_ne_4 : ([2, 2] : List ℕ) ≠ [4] := by decide
    have h4_ne_22 : ([4] : List ℕ) ≠ [2, 2] := by decide
    rcases hcoset_cases L₁ hL₁ with h1_1 | h1_22 | h1_4
    · rw [centered_cosetNormalizedTrace_eq_zero_of_one_mem hd lam hL₁ (href4 ▸ h1_1)]
      have hne1 : normType (Matrix.fastJoinHalfSizes 4 L₁ L4_1111) ≠ [2, 2] := by
        intro h; rw [h] at h1_1; simp at h1_1
      have hne2 : normType (Matrix.fastJoinHalfSizes 4 L₁ L4_1111) ≠ [4] := by
        intro h; rw [h] at h1_1; simp at h1_1
      simp [term, hne1, hne2]
    · rcases hcoset_cases L₂ hL₂ with h2_1 | h2_22 | h2_4
      · rw [centered_cosetNormalizedTrace_eq_zero_of_one_mem hd μ hL₂ (href4 ▸ h2_1)]
        have hne1 : normType (Matrix.fastJoinHalfSizes 4 L₂ L4_1111) ≠ [2, 2] := by
          intro h; rw [h] at h2_1; simp at h2_1
        have hne2 : normType (Matrix.fastJoinHalfSizes 4 L₂ L4_1111) ≠ [4] := by
          intro h; rw [h] at h2_1; simp at h2_1
        simp [term, hne1, hne2]
      · have hb1 := pairingLoopCount_ref_eq 2 (by rw [href4, h1_22]; rfl) hL₁
        have hb2 := pairingLoopCount_ref_eq 2 (by rw [href4, h2_22]; rfl) hL₂
        simp only [term, h1_22, h2_22, and_self, ↓reduceIte, hb1, hb2,
          weingartenMatrix_four_eq (d := n - 1) (by omega),
          normType_fastJoinHalfSizes_eq_sort hL₁ hL₂,
          centered_cosetNormalizedTrace_four_22 lam hL₁ (href4 ▸ h1_22),
          centered_cosetNormalizedTrace_four_22 μ hL₂ (href4 ▸ h2_22)]
      · have hb1 := pairingLoopCount_ref_eq 2 (by rw [href4, h1_22]; rfl) hL₁
        have hb2 := pairingLoopCount_ref_eq 1 (by rw [href4, h2_4]; rfl) hL₂
        simp only [term, h1_22, h2_4, h22_ne_4, h4_ne_22, and_self, and_false, false_and,
          ↓reduceIte, hb1, hb2, weingartenMatrix_four_eq (d := n - 1) (by omega),
          normType_fastJoinHalfSizes_eq_sort hL₁ hL₂,
          centered_cosetNormalizedTrace_four_22 lam hL₁ (href4 ▸ h1_22),
          centered_cosetNormalizedTrace_four_4 μ hL₂ (href4 ▸ h2_4)]
    · rcases hcoset_cases L₂ hL₂ with h2_1 | h2_22 | h2_4
      · rw [centered_cosetNormalizedTrace_eq_zero_of_one_mem hd μ hL₂ (href4 ▸ h2_1)]
        have hne1 : normType (Matrix.fastJoinHalfSizes 4 L₂ L4_1111) ≠ [2, 2] := by
          intro h; rw [h] at h2_1; simp at h2_1
        have hne2 : normType (Matrix.fastJoinHalfSizes 4 L₂ L4_1111) ≠ [4] := by
          intro h; rw [h] at h2_1; simp at h2_1
        simp [term, hne1, hne2]
      · have hb1 := pairingLoopCount_ref_eq 1 (by rw [href4, h1_4]; rfl) hL₁
        have hb2 := pairingLoopCount_ref_eq 2 (by rw [href4, h2_22]; rfl) hL₂
        simp only [term, h1_4, h2_22, h22_ne_4, h4_ne_22, and_self, and_false, false_and,
          ↓reduceIte, hb1, hb2, weingartenMatrix_four_eq (d := n - 1) (by omega),
          normType_fastJoinHalfSizes_eq_sort hL₁ hL₂,
          centered_cosetNormalizedTrace_four_4 lam hL₁ (href4 ▸ h1_4),
          centered_cosetNormalizedTrace_four_22 μ hL₂ (href4 ▸ h2_22)]
      · have hb1 := pairingLoopCount_ref_eq 1 (by rw [href4, h1_4]; rfl) hL₁
        have hb2 := pairingLoopCount_ref_eq 1 (by rw [href4, h2_4]; rfl) hL₂
        simp only [term, h1_4, h2_4, h4_ne_22, and_self, ↓reduceIte, hb1, hb2,
          weingartenMatrix_four_eq (d := n - 1) (by omega),
          normType_fastJoinHalfSizes_eq_sort hL₁ hL₂,
          centered_cosetNormalizedTrace_four_4 lam hL₁ (href4 ▸ h1_4),
          centered_cosetNormalizedTrace_four_4 μ hL₂ (href4 ▸ h2_4)]
  let idx4 : List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ := fun L₁ L₂ ↦
    let t := normType (Matrix.fastJoinHalfSizes 4 L₁ L₂)
    if t = [1, 1, 1, 1] then 0
    else if t = [1, 1, 2] then 1
    else if t = [2, 2] then 2
    else if t = [1, 3] then 3
    else 4
  have hidx4 : ∀ L₁ L₂, idx4 L₁ L₂ < 5 := fun L₁ L₂ ↦ by dsimp only [idx4]; split_ifs <;> omega
  have heval_block : ∀ (t₁ t₂ : List ℕ) (scale : ℝ),
      let c₁ := (Matrix.allPairingLists 4).filter fun L ↦
        normType (Matrix.fastJoinHalfSizes 4 L L4_1111) = t₁
      let c₂ := (Matrix.allPairingLists 4).filter fun L ↦
        normType (Matrix.fastJoinHalfSizes 4 L L4_1111) = t₂
      (c₁.map fun L₁ ↦ (c₂.map fun L₂ ↦
        scale * wg4Val (n - 1) (normType (Matrix.fastJoinHalfSizes 4 L₁ L₂))).sum).sum =
      evalTbl (M := 5) (K := 1) 1
        ![scale * wg4Val (n - 1) [1, 1, 1, 1], scale * wg4Val (n - 1) [1, 1, 2],
          scale * wg4Val (n - 1) [2, 2], scale * wg4Val (n - 1) [1, 3],
          scale * wg4Val (n - 1) [4]]
        (boxCount4 t₁ t₂) := by
    intro t₁ t₂ scale c₁ c₂
    let w4 : Fin 5 → ℝ :=
      ![scale * wg4Val (n - 1) [1, 1, 1, 1], scale * wg4Val (n - 1) [1, 1, 2],
        scale * wg4Val (n - 1) [2, 2], scale * wg4Val (n - 1) [1, 3],
        scale * wg4Val (n - 1) [4]]
    have h0 := foldl_boxCount_sum (M := 5) w4 idx4 hidx4
      [[0], [0], [0], [0], [0]] (by simp)
      (by intro i hi; interval_cases i <;> simp)
      (by simp [evalTbl, Fin.sum_univ_five]) c₂ c₁
      [[0], [0], [0], [0], [0]] 0 (by simp)
      (by simp [evalTbl, Fin.sum_univ_five])
    rw [zero_add] at h0
    change evalTbl (M := 5) (K := 1) 1 w4 (boxCount4 t₁ t₂) = _ at h0
    rw [h0]
    exact congrArg List.sum (List.map_congr_left fun L₁ hL₁ ↦
      congrArg List.sum (List.map_congr_left fun L₂ hL₂ ↦ by
        have ht := L4_all_types L₁ (List.mem_filter.mp hL₁).1 L₂ (List.mem_filter.mp hL₂).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        dsimp only [idx4, w4]
        rcases ht with ht | ht | ht | ht | ht <;> simp [ht]))
  let c22 := (Matrix.allPairingLists 4).filter fun L ↦
    normType (Matrix.fastJoinHalfSizes 4 L L4_1111) = [2, 2]
  let c4 := (Matrix.allPairingLists 4).filter fun L ↦
    normType (Matrix.fastJoinHalfSizes 4 L L4_1111) = [4]
  have hsplit_sum :
      ((Matrix.allPairingLists 4).map fun L₁ ↦
        ((Matrix.allPairingLists 4).map fun L₂ ↦ term L₁ L₂).sum).sum =
      (c22.map fun L₁ ↦ (c22.map fun L₂ ↦
        ((n : ℝ) - 1) ^ 4 * centeredSpectralMoment lam 2 ^ 2 * centeredSpectralMoment μ 2 ^ 2 *
          wg4Val (n - 1) (normType (Matrix.fastJoinHalfSizes 4 L₁ L₂))).sum).sum +
      (c4.map fun L₁ ↦ (c4.map fun L₂ ↦
        ((n : ℝ) - 1) ^ 2 * centeredSpectralMoment lam 4 * centeredSpectralMoment μ 4 *
          wg4Val (n - 1) (normType (Matrix.fastJoinHalfSizes 4 L₁ L₂))).sum).sum +
      (c4.map fun L₁ ↦ (c22.map fun L₂ ↦
        ((n : ℝ) - 1) ^ 3 * centeredSpectralMoment lam 4 * centeredSpectralMoment μ 2 ^ 2 *
          wg4Val (n - 1) (normType (Matrix.fastJoinHalfSizes 4 L₁ L₂))).sum).sum +
      (c22.map fun L₁ ↦ (c4.map fun L₂ ↦
        ((n : ℝ) - 1) ^ 3 * centeredSpectralMoment lam 2 ^ 2 * centeredSpectralMoment μ 4 *
          wg4Val (n - 1) (normType (Matrix.fastJoinHalfSizes 4 L₁ L₂))).sum).sum := by
    simp only [c22, c4, list_sum_filter, decide_eq_true_eq, ← List.sum_map_add]
    have h22_ne_4 : ([2, 2] : List ℕ) ≠ [4] := by decide
    have h4_ne_22 : ([4] : List ℕ) ≠ [2, 2] := by decide
    congr 1
    refine List.map_congr_left fun L₁ _ ↦ ?_
    by_cases h1_22 : normType (Matrix.fastJoinHalfSizes 4 L₁ L4_1111) = [2, 2] <;>
      by_cases h1_4 : normType (Matrix.fastJoinHalfSizes 4 L₁ L4_1111) = [4]
    · simp [h1_22] at h1_4
    · simp only [h1_22, h22_ne_4, ↓reduceIte, add_zero, ← List.sum_map_add]
      exact congrArg List.sum (List.map_congr_left fun L₂ _ ↦ by
        dsimp only [term]
        by_cases h2_22 : normType (Matrix.fastJoinHalfSizes 4 L₂ L4_1111) = [2, 2] <;>
          by_cases h2_4 : normType (Matrix.fastJoinHalfSizes 4 L₂ L4_1111) = [4] <;>
          simp [h1_22, h2_22, h2_4] <;> ring)
    · simp only [h1_4, h4_ne_22, ↓reduceIte, add_zero, zero_add, ← List.sum_map_add]
      exact congrArg List.sum (List.map_congr_left fun L₂ _ ↦ by
        dsimp only [term]
        by_cases h2_22 : normType (Matrix.fastJoinHalfSizes 4 L₂ L4_1111) = [2, 2] <;>
          by_cases h2_4 : normType (Matrix.fastJoinHalfSizes 4 L₂ L4_1111) = [4] <;>
          simp [h1_4, h2_22, h2_4] <;> ring)
    · simp only [h1_22, h1_4, ↓reduceIte, add_zero]
      have hzero : ∀ L₂, term L₁ L₂ = 0 := fun L₂ ↦ by simp [term, h1_22, h1_4]
      simp [hzero]
  rw [hmap4, hsplit_sum,
    heval_block [2, 2] [2, 2]
      (((n : ℝ) - 1) ^ 4 * centeredSpectralMoment lam 2 ^ 2 * centeredSpectralMoment μ 2 ^ 2),
    heval_block [4] [4]
      (((n : ℝ) - 1) ^ 2 * centeredSpectralMoment lam 4 * centeredSpectralMoment μ 4),
    heval_block [4] [2, 2]
      (((n : ℝ) - 1) ^ 3 * centeredSpectralMoment lam 4 * centeredSpectralMoment μ 2 ^ 2),
    heval_block [2, 2] [4]
      (((n : ℝ) - 1) ^ 3 * centeredSpectralMoment lam 2 ^ 2 * centeredSpectralMoment μ 4),
    boxCount4_22_22_eval, boxCount4_4_4_eval, boxCount4_4_22_eval, boxCount4_22_4_eval]
  simp only [evalTbl, Fin.sum_univ_five, Fin.sum_univ_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, wg4Val,
    hm_cast]
  norm_num
  rw [show (n : ℝ) - 1 - 3 = (n : ℝ) - 4 by ring,
    show (n : ℝ) - 1 - 2 = (n : ℝ) - 3 by ring,
    show (n : ℝ) - 1 - 1 = (n : ℝ) - 2 by ring,
    show (n : ℝ) - 1 + 2 = (n : ℝ) + 1 by ring,
    show (n : ℝ) - 1 + 4 = (n : ℝ) + 3 by ring,
    show (n : ℝ) - 1 + 6 = (n : ℝ) + 5 by ring]
  field_simp
  ring

end FourthOrderComputation

end Papers.arxiv_2210_00639
