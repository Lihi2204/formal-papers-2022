module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fran Herr, Legrand Jones, "Iterated Jump
   Graphs", arXiv:2205.01796, https://arxiv.org/abs/2205.01796. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01796.DissipatingGraphs
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Tactic.FinCases

/-!
# Remaining Dissipating Graphs and Star-Plus-Edge Family

This module formalizes the remaining concrete dissipating graphs and the `S_n + K_2` family from
the Section 3 dissipation tree (`fig:dissipating_graphs`) of Fran Herr and Legrand Jones II,
*"Iterated Jump Graphs"* (`arXiv:2205.01796`), under standard Lean axioms:

1. **Concrete dissipating graphs**: `fourK2` (`d = 5`), `p4PlusK2` (`d = 4`), `pawPlusK2`
   (`d = 4`), `p3PlusTwoK2` (`d = 5`), `twoP3` (`d = 5`), `k3PlusK2` (`d = 3`), `weirdGraph4`
   (`d = 6`), and `otherDiagSquareLeaf` (`d = 6`), together with `Dissipates` proofs.
2. **Star-plus-edge family**: `starPlusK2 n` (`S_n + K_2` on `Fin (n + 3)`), with exact jump
   recurrence `d(starPlusK2 n) = 1 + d(starGraph (0 : Fin (n + 1)))`, upper bound `≤ 3`, exact
   value `= 3` for `1 ≤ n`, and `dissipates_starPlusK2`.

## Source correspondence

- `Paper.tex` (`arXiv:2205.01796`, Section 3,
  `fig:dissipating_graphs`):
  - `K2 x 4`: `fourK2` (`d = 5`, via `J(4K_2) ≃g K_4`).
  - `P4 + P2`: `p4PlusK2` (`d = 4`, via `J(P_4 + P_2) ≃g triStarLeaves 1`).
  - `K3 one leaf + P2`: `pawPlusK2` (`d = 4`, via `J(paw + K_2) ≃g triStarLeaves 2`).
  - `P3 + 2 x P2`: `p3PlusTwoK2` (`d = 5`, via `J(P_3 + 2K_2) ≃g diamondGraph`).
  - `2 x P3`: `twoP3` (`d = 5`, via `J(2P_3) ≃g C_4`).
  - `K3 + K2`: `k3PlusK2` (`d = 3`, via `J(K_3 + K_2) ≃g S_3`).
  - `weird graph 4`: `weirdGraph4` (`d = 6`, via `J(weirdGraph4) ≃g diagSquareLeaf`).
  - `other diag square leaf`: `otherDiagSquareLeaf` (`d = 6`, via `J ≃g eShape`).
  - `Sn + K2`: `starPlusK2 n` (`d = 3` for `1 ≤ n`, `d = 2` for `n = 0`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_01796

open SimpleGraph Finset

public section

/-! ### 1. Transport Helpers -/

section Helpers

private lemma disjoint_sym2_iff {V : Type*} {a b c d : V} :
    Disjoint (s(a, b) : Set V) (s(c, d) : Set V) ↔ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  rw [Set.disjoint_left]
  refine ⟨fun h ↦ ⟨fun hac ↦ h (Sym2.mem_mk_left a b) (hac ▸ Sym2.mem_mk_left c d),
      fun had ↦ h (Sym2.mem_mk_left a b) (had ▸ Sym2.mem_mk_right c d),
      fun hbc ↦ h (Sym2.mem_mk_right a b) (hbc ▸ Sym2.mem_mk_left c d),
      fun hbd ↦ h (Sym2.mem_mk_right a b) (hbd ▸ Sym2.mem_mk_right c d)⟩, ?_⟩
  rintro ⟨hac, had, hbc, hbd⟩ x hx1 hx2
  rcases Sym2.mem_iff.mp hx1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hx2 with h | h <;>
    first | exact hac h | exact had h | exact hbc h | exact hbd h

private def finJumpEmb {m n : ℕ} {G : SimpleGraph (Fin (n + 1))} {H : SimpleGraph (Fin (m + 1))}
    (f : Fin (m + 1) → Fin (n + 1) × Fin (n + 1))
    (hf_adj : ∀ i, G.Adj (f i).1 (f i).2)
    (hf_inj : ∀ i j, i ≠ j → s((f i).1, (f i).2) ≠ s((f j).1, (f j).2))
    (hf_map : ∀ i j, ((f i).1 ≠ (f j).1 ∧ (f i).1 ≠ (f j).2 ∧
      (f i).2 ≠ (f j).1 ∧ (f i).2 ≠ (f j).2) ↔ H.Adj i j) :
    H ↪g G.jumpGraph where
  toFun i := ⟨s((f i).1, (f i).2), hf_adj i⟩
  inj' i j hij := by by_contra hne; exact hf_inj i j hne (congrArg Subtype.val hij)
  map_rel_iff' {i j} := by
    change G.jumpGraph.Adj ⟨s((f i).1, (f i).2), hf_adj i⟩
      ⟨s((f j).1, (f j).2), hf_adj j⟩ ↔ H.Adj i j
    rw [jumpGraph_adj, disjoint_sym2_iff]
    exact hf_map i j

private lemma finJumpIso_eq {m n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    {H : SimpleGraph (Fin (m + 1))} {d k : ℕ∞}
    (hd : dissipationNumber H = d) (hk : 1 + d = k)
    (f : Fin (m + 1) → Fin (n + 1) × Fin (n + 1))
    (hf_adj : ∀ i, G.Adj (f i).1 (f i).2)
    (hf_inj : ∀ i j, i ≠ j → s((f i).1, (f i).2) ≠ s((f j).1, (f j).2))
    (hf_map : ∀ i j, ((f i).1 ≠ (f j).1 ∧ (f i).1 ≠ (f j).2 ∧
      (f i).2 ≠ (f j).1 ∧ (f i).2 ≠ (f j).2) ↔ H.Adj i j)
    (hsurj : ∀ u v : Fin (n + 1), G.Adj u v →
      ∃ i : Fin (m + 1), s((f i).1, (f i).2) = s(u, v)) :
    dissipationNumber G = k := by
  have h := dissipationNumber_eq_one_add_of_jumpEmbedding_support
    ⟨s((f 0).1, (f 0).2), hf_adj 0⟩
    (finJumpEmb f hf_adj hf_inj hf_map) fun ⟨z, hz⟩ _ ↦ by
      induction z using Sym2.ind with | _ u v =>
      obtain ⟨i, hi⟩ := hsurj u v hz
      exact ⟨i, Subtype.ext hi⟩
  rw [h, hd, hk]

end Helpers

/-! ### 2. Concrete Dissipating Graphs -/

section ConcreteExamples

/-- The `8`-vertex matching `4 K_2` (`0-1`, `2-3`, `4-5`, and `6-7`). -/
@[expose] def fourK2 : SimpleGraph (Fin 8) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(6, 7)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩
@[simp] theorem fourK2_adj {u v : Fin 8} :
    fourK2.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(6, 7) := Iff.rfl
instance instDecidableRelFourK2 : DecidableRel fourK2.Adj :=
  fun _ _ ↦ decidable_of_iff' _ fourK2_adj

/-- The `6`-vertex graph `P_4 + K_2` (`0-1-2-3` together with `4-5`). -/
@[expose] def p4PlusK2 : SimpleGraph (Fin 6) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(4, 5)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩
@[simp] theorem p4PlusK2_adj {u v : Fin 6} :
    p4PlusK2.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(4, 5) := Iff.rfl
instance instDecidableRelP4PlusK2 : DecidableRel p4PlusK2.Adj :=
  fun _ _ ↦ decidable_of_iff' _ p4PlusK2_adj

/-- The `6`-vertex paw-plus-edge graph (`0-1-2-0`, leaf `0-3`, and disjoint edge `4-5`). -/
@[expose] def pawPlusK2 : SimpleGraph (Fin 6) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 2) ∨
    s(u, v) = s(0, 3) ∨ s(u, v) = s(4, 5)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩
@[simp] theorem pawPlusK2_adj {u v : Fin 6} :
    pawPlusK2.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 2) ∨
      s(u, v) = s(0, 3) ∨ s(u, v) = s(4, 5) := Iff.rfl
instance instDecidableRelPawPlusK2 : DecidableRel pawPlusK2.Adj :=
  fun _ _ ↦ decidable_of_iff' _ pawPlusK2_adj

/-- The `7`-vertex graph `P_3 + 2 K_2` (`0-1-2` together with `3-4` and `5-6`). -/
@[expose] def p3PlusTwoK2 : SimpleGraph (Fin 7) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(3, 4) ∨ s(u, v) = s(5, 6)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩
@[simp] theorem p3PlusTwoK2_adj {u v : Fin 7} :
    p3PlusTwoK2.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(3, 4) ∨ s(u, v) = s(5, 6) := Iff.rfl
instance instDecidableRelP3PlusTwoK2 : DecidableRel p3PlusTwoK2.Adj :=
  fun _ _ ↦ decidable_of_iff' _ p3PlusTwoK2_adj

/-- The `6`-vertex graph `2 P_3` (`0-1-2` and `3-4-5`). -/
@[expose] def twoP3 : SimpleGraph (Fin 6) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(3, 4) ∨ s(u, v) = s(4, 5)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩
@[simp] theorem twoP3_adj {u v : Fin 6} :
    twoP3.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(3, 4) ∨ s(u, v) = s(4, 5) := Iff.rfl
instance instDecidableRelTwoP3 : DecidableRel twoP3.Adj :=
  fun _ _ ↦ decidable_of_iff' _ twoP3_adj

/-- The `5`-vertex graph `K_3 + K_2` (`0-1-2-0` together with `3-4`). -/
@[expose] def k3PlusK2 : SimpleGraph (Fin 5) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(3, 4)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩
@[simp] theorem k3PlusK2_adj {u v : Fin 5} :
    k3PlusK2.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(3, 4) := Iff.rfl
instance instDecidableRelK3PlusK2 : DecidableRel k3PlusK2.Adj :=
  fun _ _ ↦ decidable_of_iff' _ k3PlusK2_adj

/-- The `7`-vertex graph `weirdGraph4`: `broomGraph 2` on `0..4` together with `5-6`. -/
@[expose] def weirdGraph4 : SimpleGraph (Fin 7) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 3) ∨
    s(u, v) = s(0, 4) ∨ s(u, v) = s(5, 6)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩
@[simp] theorem weirdGraph4_adj {u v : Fin 7} :
    weirdGraph4.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(0, 3) ∨
      s(u, v) = s(0, 4) ∨ s(u, v) = s(5, 6) := Iff.rfl
instance instDecidableRelWeirdGraph4 : DecidableRel weirdGraph4.Adj :=
  fun _ _ ↦ decidable_of_iff' _ weirdGraph4_adj

/-- The `5`-vertex diagonal square with leaf off the diagonal (`0-1-2-3-0`, `1-3`, and `2-4`). -/
@[expose] def otherDiagSquareLeaf : SimpleGraph (Fin 5) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(3, 0) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(2, 4)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨by decide⟩
@[simp] theorem otherDiagSquareLeaf_adj {u v : Fin 5} :
    otherDiagSquareLeaf.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(3, 0) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(2, 4) := Iff.rfl
instance instDecidableRelOtherDiagSquareLeaf : DecidableRel otherDiagSquareLeaf.Adj :=
  fun _ _ ↦ decidable_of_iff' _ otherDiagSquareLeaf_adj

/-- `d(fourK2) = 5`. -/
theorem dissipationNumber_fourK2 : dissipationNumber fourK2 = 5 :=
  finJumpIso_eq dissipationNumber_complete_four (by norm_num)
    ![(0, 1), (2, 3), (4, 5), (6, 7)] (by decide) (by decide) (by decide) (by decide)

/-- `fourK2` dissipates. -/
theorem dissipates_fourK2 : Dissipates fourK2 :=
  dissipates_of_dissipationNumber_le dissipationNumber_fourK2.le

/-- `d(p4PlusK2) = 4`. -/
theorem dissipationNumber_p4PlusK2 : dissipationNumber p4PlusK2 = 4 :=
  finJumpIso_eq (dissipationNumber_triStarLeaves_eq (n := 1) (by decide)) (by norm_num)
    ![(4, 5), (0, 1), (2, 3), (1, 2)] (by decide) (by decide) (by decide) (by decide)

/-- `p4PlusK2` dissipates. -/
theorem dissipates_p4PlusK2 : Dissipates p4PlusK2 :=
  dissipates_of_dissipationNumber_le dissipationNumber_p4PlusK2.le

/-- `d(pawPlusK2) = 4`. -/
theorem dissipationNumber_pawPlusK2 : dissipationNumber pawPlusK2 = 4 :=
  finJumpIso_eq (dissipationNumber_triStarLeaves_eq (n := 2) (by decide)) (by norm_num)
    ![(4, 5), (0, 3), (1, 2), (0, 1), (0, 2)] (by decide) (by decide) (by decide) (by decide)

/-- `pawPlusK2` dissipates. -/
theorem dissipates_pawPlusK2 : Dissipates pawPlusK2 :=
  dissipates_of_dissipationNumber_le dissipationNumber_pawPlusK2.le

/-- `d(p3PlusTwoK2) = 5`. -/
theorem dissipationNumber_p3PlusTwoK2 : dissipationNumber p3PlusTwoK2 = 5 :=
  finJumpIso_eq dissipationNumber_diamondGraph (by norm_num)
    ![(0, 1), (3, 4), (5, 6), (1, 2)] (by decide) (by decide) (by decide) (by decide)

/-- `p3PlusTwoK2` dissipates. -/
theorem dissipates_p3PlusTwoK2 : Dissipates p3PlusTwoK2 :=
  dissipates_of_dissipationNumber_le dissipationNumber_p3PlusTwoK2.le

/-- `d(twoP3) = 5`. -/
theorem dissipationNumber_twoP3 : dissipationNumber twoP3 = 5 :=
  finJumpIso_eq dissipationNumber_cycleGraph_four (by norm_num)
    ![(0, 1), (3, 4), (1, 2), (4, 5)] (by decide) (by decide) (by decide) (by decide)

/-- `twoP3` dissipates. -/
theorem dissipates_twoP3 : Dissipates twoP3 :=
  dissipates_of_dissipationNumber_le dissipationNumber_twoP3.le

/-- `d(k3PlusK2) = 3`. -/
theorem dissipationNumber_k3PlusK2 : dissipationNumber k3PlusK2 = 3 :=
  finJumpIso_eq (dissipationNumber_starGraph_eq (n := 3) (by decide)) (by norm_num)
    ![(3, 4), (0, 1), (1, 2), (0, 2)] (by decide) (by decide) (by decide) (by decide)

/-- `k3PlusK2` dissipates. -/
theorem dissipates_k3PlusK2 : Dissipates k3PlusK2 :=
  dissipates_of_dissipationNumber_le dissipationNumber_k3PlusK2.le

/-- `d(weirdGraph4) = 6`. -/
theorem dissipationNumber_weirdGraph4 : dissipationNumber weirdGraph4 = 6 :=
  finJumpIso_eq dissipationNumber_diagSquareLeaf (by norm_num)
    ![(5, 6), (0, 3), (1, 2), (0, 4), (0, 1)] (by decide) (by decide) (by decide) (by decide)

/-- `weirdGraph4` dissipates. -/
theorem dissipates_weirdGraph4 : Dissipates weirdGraph4 :=
  dissipates_of_dissipationNumber_le dissipationNumber_weirdGraph4.le

/-- `d(otherDiagSquareLeaf) = 6`. -/
theorem dissipationNumber_otherDiagSquareLeaf : dissipationNumber otherDiagSquareLeaf = 6 :=
  finJumpIso_eq dissipationNumber_eShape (by norm_num)
    ![(2, 3), (0, 1), (2, 4), (3, 0), (1, 2), (1, 3)]
    (by decide) (by decide) (by decide) (by decide)

/-- `otherDiagSquareLeaf` dissipates. -/
theorem dissipates_otherDiagSquareLeaf : Dissipates otherDiagSquareLeaf :=
  dissipates_of_dissipationNumber_le dissipationNumber_otherDiagSquareLeaf.le

end ConcreteExamples

/-! ### 3. Star-Plus-Edge Family (`S_n + K_2`) -/

section StarPlusK2

/-- The `n`-star plus disjoint `K_2` on `Fin (n + 3)`: edges `(0, k)` for `1 ≤ k ≤ n` together
with `(n + 1, n + 2)`. -/
@[expose] def starPlusK2 (n : ℕ) : SimpleGraph (Fin (n + 3)) where
  Adj u v := u ≠ v ∧ ((u = 0 ∧ 1 ≤ v.val ∧ v.val ≤ n) ∨
    (v = 0 ∧ 1 ≤ u.val ∧ u.val ≤ n) ∨
    (u.val = n + 1 ∧ v.val = n + 2) ∨ (u.val = n + 2 ∧ v.val = n + 1))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
@[simp] theorem starPlusK2_adj {n : ℕ} {u v : Fin (n + 3)} :
    (starPlusK2 n).Adj u v ↔ u ≠ v ∧ ((u = 0 ∧ 1 ≤ v.val ∧ v.val ≤ n) ∨
      (v = 0 ∧ 1 ≤ u.val ∧ u.val ≤ n) ∨
      (u.val = n + 1 ∧ v.val = n + 2) ∨ (u.val = n + 2 ∧ v.val = n + 1)) := Iff.rfl
instance instDecidableRelStarPlusK2 (n : ℕ) : DecidableRel (starPlusK2 n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ starPlusK2_adj

/-- Exact jump recurrence `d(starPlusK2 n) = 1 + d(starGraph (0 : Fin (n + 1)))`. -/
theorem dissipationNumber_starPlusK2_eq_one_add (n : ℕ) :
    dissipationNumber (starPlusK2 n) = 1 + dissipationNumber (starGraph (0 : Fin (n + 1))) := by
  let a : Fin (n + 3) := ⟨n + 1, by omega⟩
  let b : Fin (n + 3) := ⟨n + 2, by omega⟩
  let f : Fin (n + 1) → Fin (n + 3) × Fin (n + 3) :=
    fun k ↦ if k = 0 then (a, b) else (0, ⟨k.val, by omega⟩)
  have hf0 : f 0 = (a, b) := by simp [f]
  have hfne : ∀ {k : Fin (n + 1)}, k ≠ 0 → f k = (0, ⟨k.val, by omega⟩) :=
    fun hk ↦ by simp [f, hk]
  have hval_ne : ∀ {k : Fin (n + 1)}, k ≠ 0 → 1 ≤ k.val ∧ k.val ≤ n :=
    fun {k} hk ↦ ⟨Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext (by simpa using h)),
      Nat.lt_succ_iff.mp k.isLt⟩
  have hf_adj : ∀ i, (starPlusK2 n).Adj (f i).1 (f i).2 := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; rw [hf0]
      exact ⟨by simp [a, b, Fin.ext_iff], Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · have hi_bd := hval_ne hi; rw [hfne hi]
      exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
        Or.inl ⟨rfl, hi_bd⟩⟩
  have hf_inj : ∀ i j, i ≠ j → s((f i).1, (f i).2) ≠ s((f j).1, (f j).2) := by
    intro i j hij heq
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact hij (hi.trans hj.symm)
    · subst hi; rw [hf0, hfne hj] at heq; dsimp only at heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
        have := congrArg Fin.val (by assumption) <;> dsimp [a, b] at this <;> omega
    · subst hj; rw [hfne hi, hf0] at heq; dsimp only at heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h2, _⟩ <;>
        have := congrArg Fin.val (by assumption) <;> dsimp [a, b] at this <;> omega
    · rw [hfne hi, hfne hj] at heq; dsimp only at heq
      have hi_bd := hval_ne hi; have hj_bd := hval_ne hj
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      · have := congrArg Fin.val h; dsimp at this; omega
  have hf_map : ∀ i j, ((f i).1 ≠ (f j).1 ∧ (f i).1 ≠ (f j).2 ∧
      (f i).2 ≠ (f j).1 ∧ (f i).2 ≠ (f j).2) ↔ (starGraph (0 : Fin (n + 1))).Adj i j := by
    intro i j; rw [starGraph_adj]
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi hj; simp [f]
    · subst hi; have hj_bd := hval_ne hj; rw [hf0, hfne hj]
      refine ⟨fun _ ↦ ⟨Ne.symm hj, Or.inl rfl⟩, fun _ ↦ ⟨?_, ?_, ?_, ?_⟩⟩ <;>
        exact fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
    · subst hj; have hi_bd := hval_ne hi; rw [hfne hi, hf0]
      refine ⟨fun _ ↦ ⟨hi, Or.inr rfl⟩, fun _ ↦ ⟨?_, ?_, ?_, ?_⟩⟩ <;>
        exact fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
    · rw [hfne hi, hfne hj]; simp [hi, hj]
  refine dissipationNumber_eq_one_add_of_jumpEmbedding_support ⟨s(a, b), hf_adj 0⟩
    (finJumpEmb f hf_adj hf_inj hf_map) ?_
  rintro ⟨z, hz⟩ _
  induction z using Sym2.ind with | _ u v =>
  rw [mem_edgeSet, starPlusK2_adj] at hz
  rcases hz.2 with ⟨rfl, hv1, hvn⟩ | ⟨rfl, hu1, hun⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hne : (⟨v.val, by omega⟩ : Fin (n + 1)) ≠ 0 :=
      fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    exact ⟨⟨v.val, by omega⟩, Subtype.ext (by
      change s((f _).1, (f _).2) = s(0, v); rw [hfne hne])⟩
  · have hne : (⟨u.val, by omega⟩ : Fin (n + 1)) ≠ 0 :=
      fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    exact ⟨⟨u.val, by omega⟩, Subtype.ext (by
      change s((f _).1, (f _).2) = s(u, 0); rw [hfne hne, Sym2.eq_swap])⟩
  · exact ⟨0, Subtype.ext (by
      change s((f 0).1, (f 0).2) = s(u, v); rw [hf0]
      exact congrArg₂ Sym2.mk (Fin.ext hu.symm) (Fin.ext hv.symm))⟩
  · exact ⟨0, Subtype.ext (by
      change s((f 0).1, (f 0).2) = s(u, v); rw [hf0]
      exact (congrArg₂ Sym2.mk (Fin.ext hv.symm) (Fin.ext hu.symm)).trans Sym2.eq_swap)⟩

/-- For every `n : ℕ`, `d(starPlusK2 n) ≤ 3`. -/
theorem dissipationNumber_starPlusK2_le (n : ℕ) : dissipationNumber (starPlusK2 n) ≤ 3 := by
  rw [dissipationNumber_starPlusK2_eq_one_add]
  calc (1 : ℕ∞) + dissipationNumber (starGraph (0 : Fin (n + 1))) ≤ 1 + 2 :=
      add_le_add_right (dissipationNumber_starGraph_le n) 1
    _ = 3 := by norm_num

/-- For `1 ≤ n`, `d(starPlusK2 n) = 3`. -/
theorem dissipationNumber_starPlusK2_eq {n : ℕ} (hn : 1 ≤ n) :
    dissipationNumber (starPlusK2 n) = 3 := by
  rw [dissipationNumber_starPlusK2_eq_one_add, dissipationNumber_starGraph_eq hn]
  norm_num

/-- Every `starPlusK2 n` dissipates. -/
theorem dissipates_starPlusK2 (n : ℕ) : Dissipates (starPlusK2 n) :=
  dissipates_of_dissipationNumber_le (dissipationNumber_starPlusK2_le n)

end StarPlusK2

end

end Papers.arxiv_2205_01796
