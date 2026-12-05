module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Burnham, "Structure of singular and
   nonsingular tournament matrices", arXiv:2210.12371 (v1), https://arxiv.org/abs/2210.12371.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12371.ShaderBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classification of Trivial and Nontrivial Singular Maximizers

This module formalizes Section 2 (Part 3) of Matt Burnham, *Structure of singular and nonsingular
tournament matrices* (`arXiv:2210.12371v1`), establishing the three-way structural classification of
trivial singular maximizers (`thm:TSE`), the component-splitting `3`-cycle bound for non-strong
tournaments whose strongly connected components have at least `3` vertices, the equivalence between
nontriviality and strong connectivity for singular maximizers of order `n ≥ 7`
(`prop:nontrivialifandonlyifstrong`), and an explicit order-`8` counterexample witnessing the
discrepancy in the printed bound at `main.tex`, line 311.

## Main declarations

- `tfae_isTrivialSingularMaximizer`, `isTrivialSingularMaximizer_iff_exists_scc_card_eq_one`,
  `isTrivialSingularMaximizer_iff_exists_sink_or_source`: three-way classification of trivial
  singular maximizers (`thm:TSE`, `main.tex`, lines 245–284).
- `four_mul_threeCycleCount_le_of_not_isStronglyConnected`,
  `threeCycleCount_le_rat_of_not_isStronglyConnected`,
  `threeCycleCount_le_choose_sub_two_add_one_of_not_isStronglyConnected`,
  `not_isTrivialSingularMaximizer_iff_isStronglyConnected`: component-splitting upper bound for
  non-strong tournaments with SCC sizes `≥ 3` and equivalence between nontriviality and strong
  connectivity for singular maximizers of order `n ≥ 7`
  (`prop:nontrivialifandonlyifstrong`, `main.tex`, lines 286–313).
- `line311_even_bound_counterexample_order8`: order-`8` witness (`addSinkVertex` applied to
  `circulantTournament 3`) showing that the unrevised printed bound in `main.tex`, line 311, fails
  for even `n = 8`.

## Source correspondence

- `main.tex`:
  - Lines 245–284 (`thm:TSE`): `tfae_isTrivialSingularMaximizer`,
    `isTrivialSingularMaximizer_iff_exists_scc_card_eq_one`,
    `isTrivialSingularMaximizer_iff_exists_sink_or_source`.
  - Lines 286–301 (unlabelled lemma): `four_mul_threeCycleCount_le_of_not_isStronglyConnected`,
    `threeCycleCount_le_rat_of_not_isStronglyConnected`,
    `threeCycleCount_le_choose_sub_two_add_one_of_not_isStronglyConnected`.
  - Lines 303–313 (`prop:nontrivialifandonlyifstrong`):
    `not_isTrivialSingularMaximizer_iff_isStronglyConnected`,
    `line311_even_bound_counterexample_order8`.

## Formalization notes

- In the unlabelled lemma (`main.tex`, line 288), the displayed upper bound omits the factor
  `1 / 4`, whereas the proof (`main.tex`, lines 298–300) derives
  `C₃(M) ≤ (1 / 4) * choose (n - 2) 3 + 1`; we formalize both the sharp `(1 / 4)` inequality and
  the literal weaker bound.
- In `thm:TSE` Case 1 (`main.tex`, line 263), "nonsingular minimizer" is a slip for "singular
  maximizer".
- In the proof of the unlabelled lemma (`main.tex`, lines 293, 298), `M(V_ℓ)` is a subscript slip
  for `M(V_i)` (and "if `n` is odd / even" at lines 294–295 refers to `ℓ`).
- In the proof of `prop:nontrivialifandonlyifstrong` (`main.tex`, line 311),
  `2 * choose (n / 2 + 1) 3` should read `2 * choose ((n + 1) / 2) 3` when `n` is odd and
  `(1 / 4) * choose n 3` when `n` is even; for `n = 8`, `line311_even_bound_counterexample_order8`
  exhibits an order-`8` singular maximizer with `C₃ = 14 < 20 = 2 * choose (8 / 2 + 1) 3` and
  `14 < 21 = choose (8 - 2) 3 + 1`.
-/

public section

namespace Papers.arxiv_2210_12371

/-! ### 1. Arithmetic, Component, and Vertex-Deletion Helpers -/

private lemma two_mul_choose_two (n : ℕ) :
    (2 : ℤ) * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  have hnat : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  cases n with
  | zero => simp
  | succ k =>
    have hz : (2 : ℤ) * ((k + 1).choose 2 : ℤ) = ((k + 1 : ℕ) : ℤ) * ((k : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast at hz ⊢; linarith

private lemma six_mul_choose_three (n : ℕ) :
    (6 : ℤ) * (n.choose 3 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  cases n with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp [Nat.choose_eq_zero_of_lt]
    | succ k =>
      have hd := Nat.descFactorial_eq_factorial_mul_choose (k + 2) 3
      have h3 : Nat.factorial 3 = 6 := by decide
      rw [h3, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at hd
      have hd' : k * ((k + 1) * (k + 2)) = 6 * (k + 2).choose 3 := by simpa using hd
      have hz : (6 : ℤ) * ((k + 2).choose 3 : ℤ) =
          (((k + 2 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ) * ((k : ℕ) : ℤ)) := by
        exact_mod_cast (by linarith : 6 * (k + 2).choose 3 = (k + 2) * (k + 1) * k)
      push_cast at hz ⊢; linarith

private lemma sum_outDegree_int {V : Type*} [Fintype V] {D : Digraph V} (hD : D.IsTournament) :
    (2 : ℤ) * ∑ v : V, (D.outDegree v : ℤ) =
      (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 1) := by
  have hs : ∑ v : V, D.outDegree v = (Fintype.card V).choose 2 := by
    rw [D.sum_outDegree_eq_arcCount, hD.arcCount_eq_choose_two]
  have hsz : ∑ v : V, (D.outDegree v : ℤ) = ((Fintype.card V).choose 2 : ℤ) := by
    exact_mod_cast hs
  rw [hsz, two_mul_choose_two]

private lemma one_le_card_of_det_adjMatrix_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hsing : (D.adjMatrix ℤ).det = 0) : 1 ≤ Fintype.card V := by
  by_contra! hlt
  have _ : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
  have h1 : (D.adjMatrix ℤ).det = 1 := Matrix.det_isEmpty
  omega

private lemma card_subtype_ne_eq {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {w : V | w ≠ v} = Fintype.card V - 1 := by
  have hc := Fintype.card_subtype_compl (fun w : V ↦ w = v)
  have hc1 : Fintype.card {w : V // w = v} = 1 := Fintype.card_unique
  change Fintype.card {w : V // ¬ w = v} = Fintype.card V - 1
  rw [hc, hc1]

private lemma isCyclicTriangle_subset_scc_local {V : Type*} {D : Digraph V} {C : Set V}
    (hC : D.IsCyclicTriangle C) : ∃ K : D.SCC, C ⊆ K.carrier := by
  rw [Digraph.isCyclicTriangle_iff] at hC
  obtain ⟨u, v, w, _, _, _, rfl, huv, hvw, hwu⟩ := hC
  refine ⟨D.toSCC u, ?_⟩
  have h1 : D.toSCC u = D.toSCC v :=
    le_antisymm (D.toSCC_le_of_adj huv) ((D.toSCC_le_of_adj hvw).trans (D.toSCC_le_of_adj hwu))
  have h2 : D.toSCC u = D.toSCC w :=
    le_antisymm ((D.toSCC_le_of_adj huv).trans (D.toSCC_le_of_adj hvw)) (D.toSCC_le_of_adj hwu)
  rintro x (rfl | rfl | rfl)
  · exact Digraph.SCC.mem_carrier_self D x
  · exact Digraph.SCC.mem_carrier.mpr h1.symm
  · exact Digraph.SCC.mem_carrier.mpr h2.symm

private lemma outDegree_induce_ne_eq {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (v : V) (u : {w : V | w ≠ v}) :
    (D.induce {w : V | w ≠ v}).outDegree u =
      by classical exact if D.Adj u.1 v then D.outDegree u.1 - 1 else D.outDegree u.1 := by
  classical
  let R := D.induce {w : V | w ≠ v}
  have himg : (Subtype.val '' R.outNeighborSet u).ncard = R.outDegree u := by
    rw [Digraph.outDegree_eq_ncard, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hsub : Subtype.val '' R.outNeighborSet u = {w : V | w ≠ v ∧ D.Adj u.1 w} := by
    ext w
    simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, Set.mem_ofPred_eq, Subtype.exists,
      R, Digraph.induce_adj]
    exact ⟨fun ⟨a, ha, hau, haeq⟩ ↦ haeq ▸ ⟨ha, hau⟩, fun ⟨hw, huw⟩ ↦ ⟨w, hw, huw, rfl⟩⟩
  split_ifs with huv
  · have hvnot : v ∉ Subtype.val '' R.outNeighborSet u := by
      rw [hsub]; rintro ⟨hne, _⟩; exact hne rfl
    have hins : insert v (Subtype.val '' R.outNeighborSet u) = D.outNeighborSet u.1 := by
      rw [hsub]; ext w
      simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Digraph.mem_outNeighborSet_iff]
      refine ⟨fun h ↦ h.elim (· ▸ huv) And.right, fun huw ↦ ?_⟩
      by_cases hwv : w = v <;> [exact .inl hwv; exact .inr ⟨hwv, huw⟩]
    have hnc : D.outDegree u.1 = R.outDegree u + 1 := by
      rw [Digraph.outDegree_eq_ncard, ← hins,
        Set.ncard_insert_of_notMem hvnot (Set.toFinite _), himg]
    change R.outDegree u = D.outDegree u.1 - 1; omega
  · have heq : Subtype.val '' R.outNeighborSet u = D.outNeighborSet u.1 := by
      rw [hsub]; ext w
      simp only [Set.mem_ofPred_eq, Digraph.mem_outNeighborSet_iff]
      exact ⟨And.right, fun huw ↦ ⟨fun hwv ↦ huv (hwv ▸ huw), huw⟩⟩
    rw [← himg, heq, Digraph.outDegree_eq_ncard]

/-! ### 2. Classification of Trivial Singular Maximizers (`thm:TSE`) -/

private lemma scc_finset_eq_singleton_of_outDegree_zero {V : Type*} [Fintype V] {D : Digraph V}
    {v : V} (hv : D.outDegree v = 0) : (D.toSCC v).finset = {v} := by
  ext w; rw [Digraph.SCC.mem_finset, Finset.mem_singleton, Digraph.toSCC_eq_iff]
  refine ⟨fun ⟨_, hvw⟩ ↦ ?_, by rintro rfl; exact ⟨.refl, .refl⟩⟩
  rcases Relation.ReflTransGen.cases_head hvw with rfl | ⟨y, hy, _⟩
  · rfl
  · exact False.elim (Digraph.outDegree_eq_zero_iff.mp hv y hy)

private lemma scc_finset_eq_singleton_of_inDegree_zero {V : Type*} [Fintype V] {D : Digraph V}
    {v : V} (hv : D.inDegree v = 0) : (D.toSCC v).finset = {v} := by
  ext w; rw [Digraph.SCC.mem_finset, Finset.mem_singleton, Digraph.toSCC_eq_iff]
  refine ⟨fun ⟨hwv, _⟩ ↦ ?_, by rintro rfl; exact ⟨.refl, .refl⟩⟩
  rcases Relation.ReflTransGen.cases_tail hwv with rfl | ⟨y, _, hy⟩
  · rfl
  · exact False.elim (Digraph.inDegree_eq_zero_iff.mp hv y hy)

private lemma tse_ii_to_iii {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V} :
    (∃ v : V, (D.inDegree v = 0 ∨ D.outDegree v = 0) ∧
      (IsRegularTournament (D.induce {w : V | w ≠ v}) ∨
        IsAlmostRegularTournament (D.induce {w : V | w ≠ v}))) →
      ∃ K : D.SCC, K.finset.card = 1 := by
  rintro ⟨v, hin | hout, _⟩
  · exact ⟨D.toSCC v, by rw [scc_finset_eq_singleton_of_inDegree_zero hin, Finset.card_singleton]⟩
  · exact ⟨D.toSCC v, by rw [scc_finset_eq_singleton_of_outDegree_zero hout, Finset.card_singleton]⟩

private lemma tse_iii_to_i {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hmax : IsSingularMaximizer D) :
    (∃ K : D.SCC, K.finset.card = 1) → IsTrivialSingularMaximizer D := by
  rintro ⟨K, hcard⟩
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
  have hK : K.carrier = {v} := by rw [← K.coe_finset, hv, Finset.coe_singleton]
  obtain ⟨hD, hsing, hC3⟩ := isSingularMaximizer_iff.mp hmax
  have hn1 : 1 ≤ Fintype.card V := one_le_card_of_det_adjMatrix_eq_zero hsing
  let R := D.induce {w : V | w ≠ v}
  have hR : R.IsTournament := hD.induce _
  have hC3_eq : threeCycleCount R = threeCycleCount D := threeCycleCount_delete_order_one_scc D hK
  have hcardR : Fintype.card {w : V | w ≠ v} = Fintype.card V - 1 := card_subtype_ne_eq v
  rw [isTrivialSingularMaximizer_iff]
  refine ⟨hmax, v, ?_⟩
  by_cases hcard1 : Fintype.card V = 1
  · left
    have _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact Digraph.isRegularTournament_iff.mpr
      ⟨hR, fun u ↦ False.elim (u.2 (Subsingleton.elim u.1 v))⟩
  rcases Nat.even_or_odd (Fintype.card V) with hev | hodd
  · left; obtain ⟨m, hm⟩ := hev
    have hRodd : Odd (Fintype.card {w : V | w ≠ v}) := ⟨m - 1, by omega⟩
    have h4C3 : 4 * threeCycleCount D = (Fintype.card V).choose 3 := by
      rw [hC3, four_mul_maxSingularThreeCycleCount_even ⟨m, hm⟩]
    rw [← four_mul_threeCycleCount_eq_iff_isRegularTournament hR hRodd, hC3_eq, hcardR,
      show Fintype.card V - 1 + 1 = Fintype.card V by omega]
    exact h4C3
  · right; obtain ⟨m, hm⟩ := hodd
    have _ : Nonempty {w : V | w ≠ v} := Fintype.card_pos_iff.mp (by omega)
    have hReven : Even (Fintype.card {w : V | w ≠ v}) := ⟨m, by omega⟩
    have hC3_lb : 2 * (m + 1).choose 3 ≤ threeCycleCount R := by
      rw [hC3_eq, hC3]; simpa [hm, show (2 * m + 1 + 1) / 2 = m + 1 by omega] using
        (maxSingularThreeCycleCount_odd_bounds ⟨m, hm⟩).1
    have hC3_ub : threeCycleCount R ≤ 2 * (m + 1).choose 3 := by
      have h := threeCycleCount_le_of_even hR hReven
      rwa [hcardR, show Fintype.card V - 1 = 2 * m by omega,
        Nat.mul_div_right _ (by decide : 0 < 2)] at h
    rw [← threeCycleCount_eq_iff_isAlmostRegularTournament hR hReven, hcardR,
      show Fintype.card V - 1 = 2 * m by omega, Nat.mul_div_right _ (by decide : 0 < 2)]
    omega

private lemma isAlmostRegularTournament_of_card_eq_two {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) (hcard : Fintype.card V = 2) :
    IsAlmostRegularTournament D := by
  refine Digraph.isAlmostRegularTournament_iff.mpr ⟨hD, le_antisymm ?_ ?_⟩
  · rw [Digraph.irregularity_le_iff]
    intro u
    have hu := hD.outDegree_add_inDegree u
    omega
  · obtain ⟨u⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have hle := D.natAbs_outDegree_sub_inDegree_le_irregularity u
    have hu := hD.outDegree_add_inDegree u
    omega

private lemma tse_i_to_ii_three {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsTournament) (hsing : (D.adjMatrix ℤ).det = 0) (h3 : Fintype.card V = 3) :
    ∃ v : V, (D.inDegree v = 0 ∨ D.outDegree v = 0) ∧
      (IsRegularTournament (D.induce {w : V | w ≠ v}) ∨
        IsAlmostRegularTournament (D.induce {w : V | w ≠ v})) := by
  have h4 := four_mul_threeCycleCount_le_of_det_eq_zero hD hsing; rw [h3] at h4
  have h33 : (3 : ℕ).choose 3 = 1 := by decide
  have hC0 : threeCycleCount D = 0 := by omega
  have hadd := threeCycleCount_add_sum_choose_two hD; rw [hC0, h3, zero_add] at hadd
  have hex2 : ∃ v : V, D.outDegree v = 2 := by
    by_contra! hno
    have hzero : ∀ v : V, (D.outDegree v).choose 2 = 0 := fun v ↦ by
      have hle2 : D.outDegree v ≤ 2 := by have := hD.outDegree_add_inDegree v; omega
      exact Nat.choose_eq_zero_of_lt (by have := Nat.lt_of_le_of_ne hle2 (hno v); omega)
    rw [Finset.sum_eq_zero fun v _ ↦ hzero v] at hadd; simp at hadd
  obtain ⟨v, hv⟩ := hex2
  have hin : D.inDegree v = 0 := by have := hD.outDegree_add_inDegree v; omega
  exact ⟨v, .inl hin, .inr (isAlmostRegularTournament_of_card_eq_two
    (hD.induce _) (by rw [card_subtype_ne_eq v, h3]))⟩

private lemma threeCycleCount_sub_induce_ne {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] (hD : D.IsTournament) (v : V) :
    (threeCycleCount D : ℤ) - (threeCycleCount (D.induce {w : V | w ≠ v}) : ℤ) =
      (∑ u : {w : V | w ≠ v},
          if D.Adj v u.1 then ((D.induce {w : V | w ≠ v}).outDegree u : ℤ) else 0) -
        ((D.outDegree v).choose 2 : ℤ) := by
  classical
  let R := D.induce {w : V | w ≠ v}
  let N : Digraph V := ⟨fun x y ↦ if x = v then False else if y = v then True else D.Adj x y⟩
  have hN : N.IsTournament := by
    rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
    · by_cases hxv : x = v
      · simp only [N, hxv, ↓reduceIte] at hx
      · simp only [N, hxv, ↓reduceIte] at hx; exact hD.isLoopless.not_adj_self x hx
    · by_cases hxv : x = v <;> by_cases hyv : y = v
      · exact absurd (hxv.trans hyv.symm) hxy
      · simp only [N, hxv, hyv, ↓reduceIte, not_true_eq_false]
      · simp only [N, hxv, hyv, ↓reduceIte, not_false_eq_true]
      · simp only [N, hxv, hyv, ↓reduceIte]; exact hD.adj_iff_not_adj hxy
  have hN_C3 : threeCycleCount N = threeCycleCount R := by
    have hKv : (N.toSCC v).carrier = {v} := by
      ext w; rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨_, hvw⟩ ↦ ?_, by rintro rfl; exact ⟨.refl, .refl⟩⟩
      rcases Relation.ReflTransGen.cases_head hvw with rfl | ⟨y, hy, _⟩
      · rfl
      · simp [N] at hy
    have hdel := threeCycleCount_delete_order_one_scc N hKv
    have hNR : N.induce {w : V | w ≠ v} = R := by
      ext x y; have hx : x.1 ≠ v := x.2; have hy : y.1 ≠ v := y.2; simp [N, R, hx, hy]
    rw [← hdel, hNR]
  have hNv : N.outDegree v = 0 := by rw [Digraph.outDegree_eq_zero_iff]; intro w; simp [N]
  have hNw : ∀ u : {w : V | w ≠ v}, N.outDegree u.1 = R.outDegree u + 1 := fun u ↦ by
    have hu : u.1 ≠ v := u.2
    have himg : (Subtype.val '' R.outNeighborSet u).ncard = R.outDegree u := by
      rw [Digraph.outDegree_eq_ncard, Set.ncard_image_of_injective _ Subtype.val_injective]
    have hvnot : v ∉ Subtype.val '' R.outNeighborSet u := by rintro ⟨a, _, ha_eq⟩; exact a.2 ha_eq
    have hins : insert v (Subtype.val '' R.outNeighborSet u) = N.outNeighborSet u.1 := by
      ext z
      simp only [Set.mem_insert_iff, Set.mem_image, Digraph.mem_outNeighborSet_iff,
        Subtype.exists, N, R, Digraph.induce_adj]
      refine ⟨by rintro (rfl | ⟨a, _, hwa, rfl⟩) <;> simp [hu, ‹_›], fun hzw ↦ ?_⟩
      by_cases hzv : z = v
      · exact .inl hzv
      · simp only [hu, ↓reduceIte, hzv] at hzw; exact .inr ⟨z, hzv, hzw, rfl⟩
    rw [Digraph.outDegree_eq_ncard, ← hins, Set.ncard_insert_of_notMem hvnot (Set.toFinite _),
      himg]
  have haddD : (threeCycleCount D : ℤ) + ∑ u : V, ((D.outDegree u).choose 2 : ℤ) =
      ((Fintype.card V).choose 3 : ℤ) := by exact_mod_cast threeCycleCount_add_sum_choose_two hD
  have haddN : (threeCycleCount N : ℤ) + ∑ u : V, ((N.outDegree u).choose 2 : ℤ) =
      ((Fintype.card V).choose 3 : ℤ) := by exact_mod_cast threeCycleCount_add_sum_choose_two hN
  have hdiff : (threeCycleCount D : ℤ) - (threeCycleCount R : ℤ) =
      ∑ u : V, (((N.outDegree u).choose 2 : ℤ) - ((D.outDegree u).choose 2 : ℤ)) := by
    rw [← hN_C3, Finset.sum_sub_distrib]; linarith
  rw [hdiff, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), hNv]
  have herase : Finset.univ.erase v = Finset.univ.filter (fun w : V ↦ w ≠ v) := by
    ext w; simp [ne_comm]
  have hrest : ∑ x ∈ Finset.univ.erase v,
      (((N.outDegree x).choose 2 : ℤ) - ((D.outDegree x).choose 2 : ℤ)) =
      ∑ u : {w : V | w ≠ v}, if D.Adj v u.1 then (R.outDegree u : ℤ) else 0 := by
    rw [herase, Finset.sum_subtype (p := fun w : V ↦ w ≠ v)
      (Finset.univ.filter fun w : V ↦ w ≠ v) (fun _ ↦ by simp)
      (fun x ↦ ((N.outDegree x).choose 2 : ℤ) - ((D.outDegree x).choose 2 : ℤ))]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hNw u, outDegree_induce_ne_eq v u]
    split_ifs with huv hvu1 hvu2
    · exact absurd hvu1 (hD.isOriented.not_adj_symm huv)
    · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Digraph.outDegree_pos_of_adj huv).ne'
      rw [hd]; simp [Nat.choose_succ_succ]
    · rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring
    · exact absurd ((hD.adj_iff_not_adj u.2.symm).mpr huv) hvu2
  rw [hrest]; simp [R]; ring

private lemma sum_ite_almostRegular {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (m : ℕ) (hm1 : 1 ≤ m) (hmem : ∀ u, deg u = m - 1 ∨ deg u = m)
    (S : Finset ι) :
    (∑ u : ι, if u ∈ S then (deg u : ℤ) else 0) =
      (S.card : ℤ) * (m : ℤ) - ((S.filter fun u ↦ deg u = m - 1).card : ℤ) := by
  let S₂ := S.filter fun u ↦ deg u = m - 1
  have hpt : ∀ u : ι, (if u ∈ S then (deg u : ℤ) else 0) =
      (if u ∈ S then (m : ℤ) else 0) - if u ∈ S₂ then 1 else 0 := fun u ↦ by
    by_cases huS : u ∈ S
    · by_cases hu2 : u ∈ S₂
      · have hdeg : deg u = m - 1 := (Finset.mem_filter.mp hu2).2
        have hz : (deg u : ℤ) = (m : ℤ) - 1 := by omega
        simp [huS, hu2, hz]
      · have hdeg : deg u = m := (hmem u).resolve_left fun h ↦ hu2 (Finset.mem_filter.mpr ⟨huS, h⟩)
        simp [huS, hu2, hdeg]
    · have : u ∉ S₂ := fun h ↦ huS (Finset.mem_of_mem_filter u h)
      simp [huS, this]
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul, S₂]
  simp

private lemma tse_i_to_ii {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hmax : IsSingularMaximizer D) :
    IsTrivialSingularMaximizer D →
      ∃ v : V, (D.inDegree v = 0 ∨ D.outDegree v = 0) ∧
        (IsRegularTournament (D.induce {w : V | w ≠ v}) ∨
          IsAlmostRegularTournament (D.induce {w : V | w ≠ v})) := by
  classical
  intro htriv
  obtain ⟨_, v, hv⟩ := (isTrivialSingularMaximizer_iff).mp htriv
  obtain ⟨hD, hsing, _⟩ := isSingularMaximizer_iff.mp hmax
  have hn1 : 1 ≤ Fintype.card V := one_le_card_of_det_adjMatrix_eq_zero hsing
  let n : ℕ := Fintype.card V
  let R := D.induce {w : V | w ≠ v}
  have hcardR : Fintype.card {w : V | w ≠ v} = n - 1 := card_subtype_ne_eq v
  let k : ℕ := D.outDegree v
  by_cases hk0 : k = 0
  · exact ⟨v, .inr hk0, hv⟩
  by_cases hkn : k = n - 1
  · have hin0 : D.inDegree v = 0 := by have := hD.outDegree_add_inDegree v; omega
    exact ⟨v, .inl hin0, hv⟩
  have hk_bounds : 1 ≤ k ∧ k ≤ n - 2 := by have := hD.outDegree_add_inDegree v; omega
  have hn3 : 3 ≤ n := by omega
  have _ : Nonempty {w : V | w ≠ v} := Fintype.card_pos_iff.mp (by omega)
  let S : Finset {w : V | w ≠ v} := Finset.univ.filter fun u ↦ D.Adj v u.1
  have hS_card : S.card = k := by
    have himg : S.image Subtype.val = Finset.univ.filter fun w : V ↦ D.Adj v w := by
      ext w; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Subtype.exists, exists_prop]
      exact ⟨fun ⟨_, _, hadj, heq⟩ ↦ heq ▸ hadj,
        fun h ↦ ⟨w, (hD.isLoopless.ne_of_adj h).symm, h, rfl⟩⟩
    rw [← Finset.card_image_of_injective S Subtype.val_injective, himg,
      show k = D.outDegree v from rfl, D.outDegree_eq_card_filter]
  have hdiff := threeCycleCount_sub_induce_ne hD v
  rcases hv with hreg | halm
  · obtain ⟨m, hm⟩ := hreg.odd_card
    have hT_R := hreg.isTournament
    have hn_even : n = 2 * m + 2 := by omega
    have hdegR : ∀ u : {w : V | w ≠ v}, R.outDegree u = m := fun u ↦ by
      rw [isRegularTournament_outDegree_eq hreg u]; omega
    have hsumS : (∑ u : {w : V | w ≠ v}, if D.Adj v u.1 then (R.outDegree u : ℤ) else 0) =
        (k : ℤ) * (m : ℤ) := by
      have hc : (∑ u : {w : V | w ≠ v}, if D.Adj v u.1 then (R.outDegree u : ℤ) else (0 : ℤ)) =
          ∑ u : {w : V | w ≠ v}, if u ∈ S then (m : ℤ) else (0 : ℤ) :=
        Finset.sum_congr rfl fun u _ ↦ by
          by_cases hu : u ∈ S
          · simp [hu, (Finset.mem_filter.mp hu).2, hdegR u]
          · have hnad : ¬ D.Adj v u.1 := fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
            simp [hu, hnad]
      rw [hc]; simp [hS_card]
    have hdiff_2 : (2 : ℤ) * ((threeCycleCount D : ℤ) - (threeCycleCount R : ℤ)) =
        (k : ℤ) * ((n : ℤ) - (k : ℤ) - 1) := by
      have hdiff' : (threeCycleCount D : ℤ) - (threeCycleCount R : ℤ) =
          (k : ℤ) * (m : ℤ) - ((k.choose 2 : ℕ) : ℤ) := by
        change (threeCycleCount D : ℤ) - (threeCycleCount (D.induce {w : V | w ≠ v}) : ℤ) = _
        rw [hdiff, hsumS]
      have hch := two_mul_choose_two k
      have hn_z : (n : ℤ) = 2 * (m : ℤ) + 2 := by exact_mod_cast hn_even
      nlinarith
    have hR_4 : 4 * threeCycleCount R = (Fintype.card V).choose 3 := by
      have h := (four_mul_threeCycleCount_eq_iff_isRegularTournament hT_R ⟨m, hm⟩).mpr hreg
      rwa [hcardR, show n - 1 + 1 = Fintype.card V by omega] at h
    have hD_4 := four_mul_threeCycleCount_le_of_det_eq_zero hD hsing
    have hC3_le : (threeCycleCount D : ℤ) ≤ (threeCycleCount R : ℤ) := by
      exact_mod_cast (by omega : threeCycleCount D ≤ threeCycleCount R)
    have h1 : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk_bounds.1
    have h2 : (0 : ℤ) < (n : ℤ) - (k : ℤ) - 1 := by
      have hkn2 : (k : ℤ) ≤ (n : ℤ) - 2 := by
        have := Nat.cast_le (α := ℤ).mpr hk_bounds.2; rwa [Nat.cast_sub (by omega)] at this
      omega
    have hpos_prod := mul_pos h1 h2; linarith
  · have hT_R := halm.isTournament
    have hev_R := halm.even_card
    obtain ⟨m, hm⟩ := hev_R
    have hm' : Fintype.card {w : V | w ≠ v} = 2 * m := by omega
    have hn_odd : n = 2 * m + 1 := by omega
    by_cases hm1 : m = 1
    · exact tse_i_to_ii_three hD hsing (by omega)
    have hm2 : 2 ≤ m := by omega
    have hmem : ∀ u : {w : V | w ≠ v}, R.outDegree u = m - 1 ∨ R.outDegree u = m := by
      have h := (isAlmostRegularTournament_iff_outDegree_mem.mp halm).2.2
      intro u; simpa [hm', Nat.mul_div_right _ (by decide : 0 < 2)] using h u
    let A := Finset.univ.filter fun u : {w : V | w ≠ v} ↦ R.outDegree u = m - 1
    have hA_card : A.card = m := by
      have hsumR := sum_outDegree_int hT_R; rw [hm'] at hsumR
      have hsplit := sum_ite_almostRegular (fun u ↦ R.outDegree u) m (by omega) hmem Finset.univ
      simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, hm'] at hsplit
      push_cast at hsumR hsplit; exact_mod_cast (by linarith : (A.card : ℤ) = (m : ℤ))
    let k₂ : ℕ := (S.filter fun u ↦ R.outDegree u = m - 1).card
    have hk₂_le_k : k₂ ≤ k := hS_card ▸ Finset.card_le_card (Finset.filter_subset _ S)
    have hk₂_le_m : k₂ ≤ m := hA_card ▸ Finset.card_le_card fun u hu ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩
    have hsumS : (∑ u : {w : V | w ≠ v}, if D.Adj v u.1 then (R.outDegree u : ℤ) else 0) =
        (k : ℤ) * (m : ℤ) - (k₂ : ℤ) := by
      have hc : (∑ u : {w : V | w ≠ v}, if D.Adj v u.1 then (R.outDegree u : ℤ) else (0 : ℤ)) =
          ∑ u : {w : V | w ≠ v}, if u ∈ S then (R.outDegree u : ℤ) else (0 : ℤ) :=
        Finset.sum_congr rfl fun u _ ↦ by
          by_cases hu : u ∈ S
          · simp [hu, (Finset.mem_filter.mp hu).2]
          · have hnad : ¬ D.Adj v u.1 := fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
            simp [hu, hnad]
      rw [hc, sum_ite_almostRegular _ m (by omega) hmem S, hS_card]
    have hdiff_2 : (2 : ℤ) * ((threeCycleCount D : ℤ) - (threeCycleCount R : ℤ)) =
        (k : ℤ) * ((n : ℤ) - (k : ℤ)) - 2 * (k₂ : ℤ) := by
      have hdiff' : (threeCycleCount D : ℤ) - (threeCycleCount R : ℤ) =
          ((k : ℤ) * (m : ℤ) - (k₂ : ℤ)) - ((k.choose 2 : ℕ) : ℤ) := by
        change (threeCycleCount D : ℤ) - (threeCycleCount (D.induce {w : V | w ≠ v}) : ℤ) = _
        rw [hdiff, hsumS]
      have hch := two_mul_choose_two k
      have hn_z : (n : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hn_odd
      nlinarith
    have hR_eq : threeCycleCount R = 2 * (m + 1).choose 3 := by
      have h := (threeCycleCount_eq_iff_isAlmostRegularTournament hT_R ⟨m, hm⟩).mpr halm
      rwa [hm', Nat.mul_div_right _ (by decide : 0 < 2)] at h
    have hD_4 : 4 * threeCycleCount D ≤ (2 * m + 1).choose 3 := by
      have h := four_mul_threeCycleCount_le_of_det_eq_zero hD hsing
      rwa [show Fintype.card V = 2 * m + 1 by exact hn_odd] at h
    have hgap : ((2 * m + 1).choose 3 : ℤ) - 8 * ((m + 1).choose 3 : ℤ) = (m : ℤ) := by
      have h1 := six_mul_choose_three (2 * m + 1); have h2 := six_mul_choose_three (m + 1)
      push_cast at h1 h2; linarith
    have hbound : 2 * ((k : ℤ) * ((n : ℤ) - (k : ℤ)) - 2 * (k₂ : ℤ)) ≤ (m : ℤ) := by
      have hD_4z : 4 * (threeCycleCount D : ℤ) ≤ ((2 * m + 1).choose 3 : ℤ) := by
        exact_mod_cast hD_4
      have hR_z : (threeCycleCount R : ℤ) = 2 * ((m + 1).choose 3 : ℤ) := by exact_mod_cast hR_eq
      linarith
    have hmin_lb :
        2 * ((m : ℤ) - 1) ≤ (k : ℤ) * ((n : ℤ) - (k : ℤ)) - 2 * min (k : ℤ) (m : ℤ) := by
      have hn_z : (n : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hn_odd
      have hk_lo : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk_bounds.1
      have hk_hi : (k : ℤ) ≤ 2 * (m : ℤ) - 1 := by
        have hle := Nat.cast_le (α := ℤ).mpr (by omega : k ≤ 2 * m - 1)
        rw [Nat.cast_sub (by omega)] at hle; push_cast at hle; exact hle
      rw [hn_z]
      rcases le_or_gt (k : ℤ) (m : ℤ) with hkm | hmk
      · rw [min_eq_left hkm]
        have hnn : 0 ≤ ((k : ℤ) - 1) * (2 * (m : ℤ) - 2 - (k : ℤ)) :=
          mul_nonneg (by omega) (by omega)
        have hid : (k : ℤ) * (2 * (m : ℤ) + 1 - (k : ℤ)) - 2 * (k : ℤ) - 2 * ((m : ℤ) - 1) =
            ((k : ℤ) - 1) * (2 * (m : ℤ) - 2 - (k : ℤ)) := by ring
        linarith
      · rw [min_eq_right hmk.le]
        have hnn : 0 ≤ (2 * (m : ℤ) - 1 - (k : ℤ)) * ((k : ℤ) - 2) :=
          mul_nonneg (by omega) (by omega)
        have hid : (k : ℤ) * (2 * (m : ℤ) + 1 - (k : ℤ)) - 2 * (m : ℤ) - 2 * ((m : ℤ) - 1) =
            (2 * (m : ℤ) - 1 - (k : ℤ)) * ((k : ℤ) - 2) := by ring
        linarith
    have hk2_min : (k₂ : ℤ) ≤ min (k : ℤ) (m : ℤ) :=
      le_min (by exact_mod_cast hk₂_le_k) (by exact_mod_cast hk₂_le_m)
    omega

/-- **Classification of trivial singular maximizers** (`thm:TSE`, `main.tex`, lines 245–284):
for any singular maximizer `D`, being a trivial singular maximizer, having a sink or source whose
deletion leaves a regular or almost regular tournament, and having a strongly connected component
of order `1` are equivalent. -/
theorem tfae_isTrivialSingularMaximizer {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hmax : IsSingularMaximizer D) :
    List.TFAE [
      IsTrivialSingularMaximizer D,
      ∃ v : V, (D.inDegree v = 0 ∨ D.outDegree v = 0) ∧
        (IsRegularTournament (D.induce {w : V | w ≠ v}) ∨
          IsAlmostRegularTournament (D.induce {w : V | w ≠ v})),
      ∃ K : D.SCC, K.finset.card = 1
    ] := by
  tfae_have 1 → 2 := tse_i_to_ii hmax
  tfae_have 2 → 3 := tse_ii_to_iii
  tfae_have 3 → 1 := tse_iii_to_i hmax
  tfae_finish

/-- A singular maximizer `D` is trivial if and only if it has a strongly connected component of
order `1`. -/
theorem isTrivialSingularMaximizer_iff_exists_scc_card_eq_one {V : Type*} [Fintype V]
    [DecidableEq V] {D : Digraph V} (hmax : IsSingularMaximizer D) :
    IsTrivialSingularMaximizer D ↔ ∃ K : D.SCC, K.finset.card = 1 :=
  (tfae_isTrivialSingularMaximizer hmax).out 1 3

/-- A singular maximizer `D` is trivial if and only if it is obtained by adding a sink or source
to a regular or almost regular tournament of order `|V| - 1`. -/
theorem isTrivialSingularMaximizer_iff_exists_sink_or_source {V : Type*} [Fintype V]
    [DecidableEq V] {D : Digraph V} (hmax : IsSingularMaximizer D) :
    IsTrivialSingularMaximizer D ↔
      ∃ v : V, (D.inDegree v = 0 ∨ D.outDegree v = 0) ∧
        (IsRegularTournament (D.induce {w : V | w ≠ v}) ∨
          IsAlmostRegularTournament (D.induce {w : V | w ≠ v})) :=
  (tfae_isTrivialSingularMaximizer hmax).out 1 2

/-! ### 3. Nontrivial Singular Maximizers and Strong Connectivity -/

private lemma ncard_isCyclicTriangle_subset_eq {V : Type*} (D : Digraph V) (S : Set V)
    [Fintype S] :
    {C : Set V | C ⊆ S ∧ D.IsCyclicTriangle C}.ncard = threeCycleCount (D.induce S) := by
  change _ = (D.induce S).cyclicTriangleCount
  rw [Digraph.cyclicTriangleCount_eq_ncard]
  refine Set.ncard_congr (fun C _ ↦ Subtype.val ⁻¹' C) ?_ ?_ ?_
  · intro C hC; exact (Digraph.isCyclicTriangle_iff_induce_preimage hC.1).mp hC.2
  · intro C₁ C₂ h₁ h₂ heq
    have hi₁ : Subtype.val '' (Subtype.val ⁻¹' C₁) = C₁ :=
      Set.image_preimage_eq_iff.mpr (by simpa using h₁.1)
    have hi₂ : Subtype.val '' (Subtype.val ⁻¹' C₂) = C₂ :=
      Set.image_preimage_eq_iff.mpr (by simpa using h₂.1)
    rw [← hi₁, ← hi₂]; exact congrArg (Set.image Subtype.val) heq
  · intro C' hC'; exact ⟨Subtype.val '' C', ⟨Subtype.coe_image_subset S C',
      Digraph.isCyclicTriangle_induce_iff.mp hC'⟩, Set.preimage_image_eq C' Subtype.val_injective⟩

/-- **Non-strong tournament bound** (`main.tex`, lines 286–301, integer form): if a tournament `D`
of order `n ≥ 6` is not strongly connected and every SCC of `D` has at least `3` vertices, then
`4 * C₃(D) ≤ (n - 2).choose 3 + 4`. -/
theorem four_mul_threeCycleCount_le_of_not_isStronglyConnected {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) (hn : 6 ≤ Fintype.card V)
    (hns : ¬ D.IsStronglyConnected) (hK : ∀ K : D.SCC, 3 ≤ K.finset.card) :
    4 * threeCycleCount D ≤ (Fintype.card V - 2).choose 3 + 4 := by
  classical
  set n : ℕ := Fintype.card V
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen] at hns; push Not at hns
  obtain ⟨u, v, huv⟩ := hns
  let K₀ : D.SCC := D.toSCC u; let K₁ : D.SCC := D.toSCC v
  have hne : K₁ ≠ K₀ := fun heq ↦ huv (Digraph.toSCC_eq_iff.mp heq.symm).1
  let S₀ : Set V := K₀.carrier; let S₁ : Set V := {w : V | w ∉ K₀.carrier}
  have _ : Fintype S₀ := Subtype.fintype _
  have _ : Fintype S₁ := Subtype.fintype _
  have hC3_split :
      threeCycleCount D ≤ threeCycleCount (D.induce S₁) + threeCycleCount (D.induce S₀) := by
    let T : Set (Set V) := {C : Set V | D.IsCyclicTriangle C}
    let T₀ : Set (Set V) := {C : Set V | C ⊆ S₀ ∧ D.IsCyclicTriangle C}
    let T₁ : Set (Set V) := {C : Set V | C ⊆ S₁ ∧ D.IsCyclicTriangle C}
    have hfinT : T.Finite := (Set.finite_univ.image fun C : Finset V ↦ (C : Set V)).subset
      fun C hC ↦ by have _ : Fintype C := hC.finite.fintype; exact ⟨C.toFinset, trivial, by simp⟩
    have hfin0 : T₀.Finite := hfinT.subset fun C hC ↦ by simpa [T, T₀] using hC.2
    have hfin1 : T₁.Finite := hfinT.subset fun C hC ↦ by simpa [T, T₁] using hC.2
    have hsub : T ⊆ T₁ ∪ T₀ := fun C hC ↦ by
      obtain ⟨K, hCK⟩ := isCyclicTriangle_subset_scc_local hC
      by_cases hKK₀ : K = K₀
      · subst hKK₀; exact Or.inr ⟨hCK, hC⟩
      · exact Or.inl ⟨fun x hx ↦
          (Digraph.SCC.disjoint_carrier_of_ne hKK₀).notMem_of_mem_left (hCK hx), hC⟩
    change D.cyclicTriangleCount ≤ _
    rw [Digraph.cyclicTriangleCount_eq_ncard, ← ncard_isCyclicTriangle_subset_eq D S₀,
      ← ncard_isCyclicTriangle_subset_eq D S₁]
    exact (Set.ncard_le_ncard hsub (hfin1.union hfin0)).trans (Set.ncard_union_le T₁ T₀)
  let ℓ : ℕ := Fintype.card S₁; let r : ℕ := Fintype.card S₀
  have hbound1 : 4 * threeCycleCount (D.induce S₁) ≤ (ℓ + 1).choose 3 :=
    four_mul_threeCycleCount_le_choose_add_one (hD.induce S₁)
  have hbound0 : 4 * threeCycleCount (D.induce S₀) ≤ (r + 1).choose 3 :=
    four_mul_threeCycleCount_le_choose_add_one (hD.induce S₀)
  have hsum_lr : ℓ + r = n := by
    have hc := Fintype.card_subtype_compl (fun x : V ↦ x ∈ K₀.carrier)
    have hle_r : Fintype.card {x : V // x ∈ K₀.carrier} ≤ n := Fintype.card_subtype_le _
    change Fintype.card {x : V // ¬ x ∈ K₀.carrier} + Fintype.card {x : V // x ∈ K₀.carrier} = n
    omega
  have hr3 : 3 ≤ r := by
    have hr_eq : r = K₀.finset.card := by
      dsimp [r, S₀]; rw [K₀.card_finset_eq_ncard, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have := hK K₀; omega
  have hℓ3 : 3 ≤ ℓ := by
    have hsub_fin : K₁.finset ⊆ Finset.univ.filter (fun x : V ↦ x ∉ K₀.carrier) := fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ x,
        (Digraph.SCC.disjoint_carrier_of_ne hne).notMem_of_mem_left (K₁.mem_finset.mp hx)⟩
    exact (hK K₁).trans ((Finset.card_le_card hsub_fin).trans (Fintype.card_subtype _).symm.le)
  have h4_comb : 4 * threeCycleCount D ≤ (ℓ + 1).choose 3 + (r + 1).choose 3 := by omega
  have hpoly : (6 : ℤ) * ((ℓ + 1 : ℕ).choose 3 + (r + 1 : ℕ).choose 3 : ℤ) ≤
      (6 : ℤ) * ((n - 2).choose 3 + 4 : ℤ) := by
    have h6ℓ := six_mul_choose_three (ℓ + 1); have h6r := six_mul_choose_three (r + 1)
    have h6n2 := six_mul_choose_three (n - 2)
    have hsum_z : (ℓ : ℤ) + (r : ℤ) = (n : ℤ) := by exact_mod_cast hsum_lr
    have hn6_z : (6 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have hℓ3_z : (3 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ3
    have hr3_z : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr3
    have hn2_z : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hn2_z] at h6n2; push_cast at h6ℓ h6r h6n2
    have hnonneg : 0 ≤ 3 * (n : ℤ) * ((ℓ : ℤ) - 3) * ((n : ℤ) - 3 - (ℓ : ℤ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (by linarith)
    have hr_eq : (r : ℤ) = (n : ℤ) - (ℓ : ℤ) := by linarith
    have hid : ((n : ℤ) - 2) * ((n : ℤ) - 3) * ((n : ℤ) - 4) + 24 -
        (((ℓ : ℤ) ^ 3 - (ℓ : ℤ)) + ((r : ℤ) ^ 3 - (r : ℤ))) =
        3 * (n : ℤ) * ((ℓ : ℤ) - 3) * ((n : ℤ) - 3 - (ℓ : ℤ)) := by rw [hr_eq]; ring
    linarith
  have h4z : (4 * threeCycleCount D : ℤ) ≤ ((ℓ + 1).choose 3 + (r + 1).choose 3 : ℤ) := by
    exact_mod_cast h4_comb
  exact_mod_cast (by linarith : (4 * threeCycleCount D : ℤ) ≤ ((n - 2).choose 3 + 4 : ℤ))

/-- **Non-strong tournament bound** (`main.tex`, lines 286–301, rational form): if a tournament
`D` of order `n ≥ 6` is not strongly connected and every SCC of `D` has at least `3` vertices,
then `C₃(D) ≤ (1 / 4) * (n - 2).choose 3 + 1`. -/
theorem threeCycleCount_le_rat_of_not_isStronglyConnected {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) (hn : 6 ≤ Fintype.card V)
    (hns : ¬ D.IsStronglyConnected) (hK : ∀ K : D.SCC, 3 ≤ K.finset.card) :
    (threeCycleCount D : ℚ) ≤ ((Fintype.card V - 2).choose 3 : ℚ) / 4 + 1 := by
  have h : (4 : ℚ) * (threeCycleCount D : ℚ) ≤ ((Fintype.card V - 2).choose 3 : ℚ) + 4 := by
    exact_mod_cast four_mul_threeCycleCount_le_of_not_isStronglyConnected hD hn hns hK
  linarith

/-- **Non-strong tournament bound (literal printed form, `main.tex`, line 288)**: if a tournament
`D` of order `n ≥ 6` is not strongly connected and every SCC of `D` has at least `3` vertices,
then `C₃(D) ≤ (n - 2).choose 3 + 1`. -/
theorem threeCycleCount_le_choose_sub_two_add_one_of_not_isStronglyConnected {V : Type*}
    [Fintype V] {D : Digraph V} (hD : D.IsTournament) (hn : 6 ≤ Fintype.card V)
    (hns : ¬ D.IsStronglyConnected) (hK : ∀ K : D.SCC, 3 ≤ K.finset.card) :
    threeCycleCount D ≤ (Fintype.card V - 2).choose 3 + 1 := by
  have h := four_mul_threeCycleCount_le_of_not_isStronglyConnected hD hn hns hK
  omega

/-- For a singular maximizer `D` of order `n ≥ 7`, `D` is nontrivial if and only if `D` is
strongly connected (`prop:nontrivialifandonlyifstrong`, `main.tex`, lines 303–313). -/
theorem not_isTrivialSingularMaximizer_iff_isStronglyConnected {V : Type*} [Fintype V]
    [DecidableEq V] {D : Digraph V} (hn : 7 ≤ Fintype.card V)
    (hmax : IsSingularMaximizer D) :
    ¬ IsTrivialSingularMaximizer D ↔ D.IsStronglyConnected := by
  obtain ⟨hD, _, hC3⟩ := isSingularMaximizer_iff.mp hmax
  refine ⟨fun hnottriv ↦ ?_, fun hstrong htriv ↦ ?_⟩
  · by_contra hns
    have hK3 : ∀ K : D.SCC, 3 ≤ K.finset.card := fun K ↦ by
      have hpos := K.card_finset_pos
      have hne1 : K.finset.card ≠ 1 := fun h1 ↦
        hnottriv ((isTrivialSingularMaximizer_iff_exists_scc_card_eq_one hmax).mpr ⟨K, h1⟩)
      have hne2 := two_ne_card_scc_of_isTournament hD K; omega
    have hub := four_mul_threeCycleCount_le_of_not_isStronglyConnected hD (by omega) hns hK3
    rcases Nat.even_or_odd (Fintype.card V) with hev | hodd
    · have heq := four_mul_maxSingularThreeCycleCount_even hev; rw [← hC3] at heq
      have h1 := six_mul_choose_three (Fintype.card V)
      have h2 := six_mul_choose_three (Fintype.card V - 2)
      have hn2_z : ((Fintype.card V - 2 : ℕ) : ℤ) = (Fintype.card V : ℤ) - 2 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      have hn7 : (7 : ℤ) ≤ (Fintype.card V : ℤ) := by exact_mod_cast hn
      have hle_z : (4 * threeCycleCount D : ℤ) ≤ ((Fintype.card V - 2).choose 3 : ℤ) + 4 := by
        exact_mod_cast hub
      have heq_z : (4 * threeCycleCount D : ℤ) = ((Fintype.card V).choose 3 : ℤ) := by
        exact_mod_cast heq
      rw [hn2_z] at h2; nlinarith
    · obtain ⟨m, hm⟩ := hodd
      have hm3 : 3 ≤ m := by omega
      have hlb := (maxSingularThreeCycleCount_odd_bounds ⟨m, hm⟩).1
      rw [← hC3, hm, show (2 * m + 1 + 1) / 2 = m + 1 by omega] at hlb
      have h1 := six_mul_choose_three (2 * m - 1); have h2 := six_mul_choose_three (m + 1)
      have hm3_z : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm3
      have h2m1_z : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hle_z : (4 * threeCycleCount D : ℤ) ≤ ((2 * m - 1).choose 3 : ℤ) + 4 := by
        exact_mod_cast (by rwa [hm, show 2 * m + 1 - 2 = 2 * m - 1 by omega] at hub)
      have hlb_z : 8 * ((m + 1).choose 3 : ℤ) ≤ (4 * threeCycleCount D : ℤ) := by
        exact_mod_cast (by omega : 8 * (m + 1).choose 3 ≤ 4 * threeCycleCount D)
      rw [h2m1_z] at h1; push_cast at h2; nlinarith
  · obtain ⟨K, hcard⟩ := (isTrivialSingularMaximizer_iff_exists_scc_card_eq_one hmax).mp htriv
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
    obtain ⟨w, hwv⟩ : ∃ w : V, w ≠ v := by
      by_contra! hall
      have : Fintype.card V ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm
      omega
    have hvK : D.toSCC v = K := K.mem_finset.mp (hv ▸ Finset.mem_singleton_self v)
    have hSCC : D.toSCC w = K := by
      rw [← hvK, Digraph.toSCC_eq_iff]; exact ⟨hstrong w v, hstrong v w⟩
    have hwK : w ∈ K.finset := K.mem_finset.mpr hSCC
    rw [hv, Finset.mem_singleton] at hwK; exact hwv hwK

/-- Order-`8` counterexample to the unrevised printed bound in `main.tex`, line 311:
`maxSingularThreeCycleCount 8 = 14`, strictly below both `2 * (8 / 2 + 1).choose 3 = 20` and the
missing-`1/4` expression `(8 - 2).choose 3 + 1 = 21`, witnessed explicitly by
`addSinkVertex (circulantTournament 3)` (an `IsSingularMaximizer` of order `8`). -/
theorem line311_even_bound_counterexample_order8 :
    maxSingularThreeCycleCount 8 = 14 ∧
      14 < 2 * (8 / 2 + 1).choose 3 ∧
      14 < (8 - 2).choose 3 + 1 ∧
      ∃ D : Digraph (Option (Fin 7)),
        Fintype.card (Option (Fin 7)) = 8 ∧
        IsSingularMaximizer D ∧
        threeCycleCount D = 14 ∧
        D = addSinkVertex (circulantTournament 3) := by
  have hmax8 : maxSingularThreeCycleCount 8 = 14 := by
    have h := maxSingularThreeCycleCount_even (n := 8) ⟨4, rfl⟩
    have h83 : (8 : ℕ).choose 3 = 56 := by decide
    omega
  have hC3 : threeCycleCount (circulantTournament 3) = 14 := by
    have hreg := isRegularTournament_circulantTournament 3
    have hT := hreg.isTournament
    have hodd : Odd (Fintype.card (Fin 7)) := ⟨3, Fintype.card_fin 7⟩
    have heq := (four_mul_threeCycleCount_eq_iff_isRegularTournament hT hodd).mpr hreg
    have h83 : (8 : ℕ).choose 3 = 56 := by decide
    rw [Fintype.card_fin] at heq
    rw [show (7 + 1 : ℕ).choose 3 = 56 from h83] at heq
    omega
  have hT_reg := (isRegularTournament_circulantTournament 3).isTournament
  have hD_sing : IsSingularMaximizer (addSinkVertex (circulantTournament 3)) := by
    rw [isSingularMaximizer_iff]
    refine ⟨isTournament_addSinkVertex hT_reg, det_adjMatrix_addSinkVertex (circulantTournament 3),
      ?_⟩
    rw [threeCycleCount_addSinkVertex, hC3, Fintype.card_option, Fintype.card_fin, hmax8]
  refine ⟨hmax8, by decide, by decide, addSinkVertex (circulantTournament 3),
    by simp, hD_sing, ?_, rfl⟩
  rw [threeCycleCount_addSinkVertex, hC3]

end Papers.arxiv_2210_12371
