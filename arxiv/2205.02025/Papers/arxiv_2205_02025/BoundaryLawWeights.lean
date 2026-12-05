module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Khakimov, M. T. Makhammadaliev, U. A.
   Rozikov, "Gibbs measures for HC-model with a countable set of spin values on a Cayley tree",
   arXiv:2205.02025 (v1), https://arxiv.org/abs/2205.02025v1, DOI:
   https://doi.org/10.1007/s11040-023-09453-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02025.CayleyTreeHC

import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Tree Balls, Boundary-Law Configuration Weights, and Subtree Peeling

This module develops finite tree balls $V_n$, boundary-law edge factors, unnormalized finite-volume
weights $W_{l, \Lambda}(\eta)$, and ancestor-closed subtree peeling (`Section 2`, `Definition 1`
of R. M. Khakimov, M. T. Makhammadaliev, and U. A. Rozikov, *Gibbs measures for HC-model with a
countable set of spin values on a Cayley tree*, `arXiv:2205.02025v1`), proved under standard Lean
axioms.

## Main declarations

* `IsCayleyTree.isTree`, `cayleyBallFinset`, `mem_cayleyBallFinset_iff`, `cayleyBallFinset_zero`,
  `cayleyBallFinset_mono`, `cayleyBallFinset_succ`, `cayleyBallFinset_ancestorClosed`: finite
  tree balls $V_n$ and ancestor-closure relative to any contained root.
* `boundaryEdgeFactor`, `boundaryEdgeFactor_zero_spin`, `boundaryEdgeFactor_nonzero_spin`,
  `boundaryEdgeFactor_pos`, `boundaryLawWeight`, `boundaryLawWeight_nonneg`,
  `boundaryLawWeight_peel_ancestorClosed`, `summable_and_pos_boundaryLawWeight_ball`:
  boundary-law edge factors, finite-volume configuration weights $W_{l, \Lambda}(\eta)$,
  ancestor-closed subtree peeling, and partition-function summability on balls.

## Source correspondence

* `RKhM-HardCore-grad-English.tex` (`arXiv:2205.02025v1`):
  * `Section 2` (`lines 241–245`): `cayleyBallFinset`, `cayleyBallFinset_ancestorClosed`.
  * `Section 2`, `Definition 1` (`lines 347–370`): `boundaryEdgeFactor`, `boundaryLawWeight`,
    `boundaryLawWeight_peel_ancestorClosed`, `summable_and_pos_boundaryLawWeight_ball`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_02025

open Filter Finset SimpleGraph Topology
open scoped BigOperators ENNReal NNReal

section BoundaryLawWeights

/-- Extract the underlying tree proof from `IsCayleyTree k Γ` without unfolding. -/
theorem IsCayleyTree.isTree {V : Type*} {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ}
    (hΓ : IsCayleyTree k Γ) : Γ.IsTree := hΓ.1

/-- Finite closed ball $V_n = \{u \in V \mid d(x^0, u) \le n\}$ in a locally finite tree. -/
noncomputable def cayleyBallFinset {V : Type*} {Γ : SimpleGraph V}
    (hTree : Γ.IsTree) [Γ.LocallyFinite] (x₀ : V) (n : ℕ) : Finset V :=
  hTree.ballFinset x₀ n

theorem mem_cayleyBallFinset_iff {V : Type*} {Γ : SimpleGraph V}
    (hTree : Γ.IsTree) [Γ.LocallyFinite] (x₀ u : V) (n : ℕ) :
    u ∈ cayleyBallFinset hTree x₀ n ↔ Γ.dist x₀ u ≤ n := by
  simp [cayleyBallFinset, vertexLength_def]

theorem cayleyBallFinset_zero {V : Type*} {Γ : SimpleGraph V}
    (hTree : Γ.IsTree) [Γ.LocallyFinite] (x₀ : V) :
    cayleyBallFinset hTree x₀ 0 = {x₀} := by
  ext u
  simp [mem_cayleyBallFinset_iff, hTree.connected.dist_eq_zero_iff, eq_comm]

theorem cayleyBallFinset_mono {V : Type*} {Γ : SimpleGraph V}
    (hTree : Γ.IsTree) [Γ.LocallyFinite] (x₀ : V) {n m : ℕ} (hnm : n ≤ m) :
    cayleyBallFinset hTree x₀ n ⊆ cayleyBallFinset hTree x₀ m := by
  intro u hu
  rw [mem_cayleyBallFinset_iff] at hu ⊢
  exact hu.trans hnm

theorem cayleyBallFinset_succ {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    (hTree : Γ.IsTree) [Γ.LocallyFinite] (x₀ : V) (n : ℕ) :
    cayleyBallFinset hTree x₀ (n + 1) =
      cayleyBallFinset hTree x₀ n ∪
        {u ∈ cayleyBallFinset hTree x₀ (n + 1) | Γ.dist x₀ u = n + 1} := by
  ext u
  simp only [mem_cayleyBallFinset_iff, Finset.mem_union, Finset.mem_filter]
  omega

/-- Any closed ball around `x₁` containing `x₀` is closed under taking `x₀`-rooted parents. -/
theorem cayleyBallFinset_ancestorClosed {V : Type*} {Γ : SimpleGraph V}
    (hTree : Γ.IsTree) [Γ.LocallyFinite] (x₀ x₁ : V) (N : ℕ)
    (hx₀ : x₀ ∈ cayleyBallFinset hTree x₁ N) :
    ∀ u ∈ cayleyBallFinset hTree x₁ N, u ≠ x₀ →
      hTree.treeParent x₀ u ∈ cayleyBallFinset hTree x₁ N := by
  intro u hu hux₀
  rw [mem_cayleyBallFinset_iff] at hx₀ hu ⊢
  set p := hTree.treeParent x₀ u
  have hchild0 : hTree.IsChild x₀ p u := hTree.isChild_treeParent hux₀
  rcases (hTree.adj_iff_isChild_or_isChild (o := x₁)).mp hchild0.adj with h1 | h2
  · have hd := (hTree.isChild_iff_adj_and_dist_eq.mp h1).2
    omega
  · have hd1 := (hTree.isChild_iff_adj_and_dist_eq.mp h2).2
    have hd0 := (hTree.isChild_iff_adj_and_dist_eq.mp hchild0).2
    let q1 := hTree.uniquePath x₁ u
    let q2 := hTree.uniquePath u x₀
    have hdisj : List.Disjoint q1.support q2.support.tail := by
      intro z hz1 hz2
      have hz2_mem : z ∈ q2.support := List.mem_of_mem_tail hz2
      have hzu : z ≠ u := by
        intro hzu_eq
        have hnodup : q2.support.Nodup := (hTree.uniquePath_isPath u x₀).support_nodup
        cases hq2 : q2 with
        | nil => simp [hq2] at hz2
        | cons _ w =>
          rw [hq2, Walk.support_cons, List.nodup_cons] at hnodup
          rw [hq2, Walk.support_cons, List.tail_cons, hzu_eq] at hz2
          exact hnodup.1 hz2
      have hz_anc0u : hTree.IsAncestor x₀ z u := by
        rw [IsTree.isAncestor_def, ← hTree.uniquePath_reverse u x₀, Walk.support_reverse,
          List.mem_reverse]
        exact hz2_mem
      have hz_anc0p : hTree.IsAncestor x₀ z p :=
        ((hTree.isAncestor_iff_eq_or_isAncestor_treeParent hux₀).mp hz_anc0u).resolve_left hzu
      have hd_0zp := hTree.isAncestor_iff_dist_add_dist_eq.mp hz_anc0p
      have hd_0zu := hTree.isAncestor_iff_dist_add_dist_eq.mp hz_anc0u
      have hz_anc1p : hTree.IsAncestor x₁ z p :=
        hTree.isAncestor_trans hz1 h2.isAncestor
      have hd_1zu := hTree.isAncestor_iff_dist_add_dist_eq.mp hz1
      have hd_1zp := hTree.isAncestor_iff_dist_add_dist_eq.mp hz_anc1p
      omega
    have hpath_app : (q1.append q2).IsPath := by
      rw [Walk.isPath_def, Walk.support_append]
      exact List.Nodup.append (hTree.uniquePath_isPath x₁ u).support_nodup
        (hTree.uniquePath_isPath u x₀).support_nodup.tail hdisj
    have huniq : q1.append q2 = hTree.uniquePath x₁ x₀ :=
      hTree.uniquePath_eq_of_isPath hpath_app
    have hu_anc : hTree.IsAncestor x₁ u x₀ := by
      rw [IsTree.isAncestor_def, ← huniq, Walk.support_append]
      exact List.mem_append_left _ q1.end_mem_support
    have hd_1ux₀ := hTree.isAncestor_iff_dist_add_dist_eq.mp hu_anc
    have hpos_ux₀ : 0 < Γ.dist u x₀ := hTree.connected.pos_dist_of_ne hux₀
    omega

/-- Boundary-law edge factor $\sum_{j \in \mathbb{Z}} a^G_{ij} l_{wu}(j)$ along an oriented edge
$\langle w, u \rangle$. -/
noncomputable def boundaryEdgeFactor {V : Type*} (l : V → V → ℤ → ℝ) (w u : V) (i : ℤ) : ℝ :=
  ∑' j : ℤ, hcAdjMatrix i j * l w u j

theorem boundaryEdgeFactor_def {V : Type*} (l : V → V → ℤ → ℝ) (w u : V) (i : ℤ) :
    boundaryEdgeFactor l w u i = ∑' j : ℤ, hcAdjMatrix i j * l w u j := rfl

theorem boundaryEdgeFactor_zero_spin {V : Type*} {Γ : SimpleGraph V} {l : V → V → ℤ → ℝ}
    (hnorm : IsNormalizedBoundaryLaw Γ l) {w u : V} (hwu : Γ.Adj w u)
    (hs : Summable (fun j : SpinNonzero ↦ l w u j.1)) :
    boundaryEdgeFactor l w u 0 = 1 + ∑' j : SpinNonzero, l w u j.1 := by
  have hs' : Summable (fun j : SpinNonzero ↦ hcAdjMatrix 0 j.1 * l w u j.1) := by simpa using hs
  rw [boundaryEdgeFactor_def, tsum_int_eq_zero_add_spinNonzero hs']
  simp [hcAdjMatrix_zero_left, hnorm w u hwu]

theorem boundaryEdgeFactor_nonzero_spin {V : Type*} {Γ : SimpleGraph V} {l : V → V → ℤ → ℝ}
    (hnorm : IsNormalizedBoundaryLaw Γ l) {w u : V} (hwu : Γ.Adj w u) {i : ℤ} (hi : i ≠ 0) :
    boundaryEdgeFactor l w u i = 1 := by
  have h0 : (fun j : SpinNonzero ↦ hcAdjMatrix i j.1 * l w u j.1) = 0 := by
    ext j
    simp [hcAdjMatrix_of_ne hi j.2]
  have hs' : Summable (fun j : SpinNonzero ↦ hcAdjMatrix i j.1 * l w u j.1) := by
    rw [h0]
    exact summable_zero
  rw [boundaryEdgeFactor_def, tsum_int_eq_zero_add_spinNonzero hs', h0]
  change hcAdjMatrix i 0 * l w u 0 + ∑' _ : SpinNonzero, (0 : ℝ) = 1
  simp [hcAdjMatrix_zero_right, hnorm w u hwu]

theorem boundaryEdgeFactor_pos {V : Type*} {Γ : SimpleGraph V} {l : V → V → ℤ → ℝ}
    (hpos : ∀ x y : V, Γ.Adj x y → ∀ i : ℤ, 0 < l x y i)
    (hnorm : IsNormalizedBoundaryLaw Γ l) {w u : V} (hwu : Γ.Adj w u)
    (hs : Summable (fun j : SpinNonzero ↦ l w u j.1)) (i : ℤ) :
    0 < boundaryEdgeFactor l w u i := by
  by_cases hi : i = 0
  · subst hi
    rw [boundaryEdgeFactor_zero_spin hnorm hwu hs]
    have hnn : 0 ≤ ∑' j : SpinNonzero, l w u j.1 := tsum_nonneg fun j ↦ (hpos w u hwu j.1).le
    linarith
  · rw [boundaryEdgeFactor_nonzero_spin hnorm hwu hi]
    exact zero_lt_one

/-- Unnormalized finite-volume boundary-law configuration weight $W_{l, \Lambda}(\eta)$ on
$\eta : \Lambda \to \mathbb{Z}$ (`Definition 1`, Georgii Theorem 12.12). -/
noncomputable def boundaryLawWeight {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] (lam : ℤ → ℝ) (l : V → V → ℤ → ℝ) (Λ : Finset V) (η : Λ → ℤ) : ℝ :=
  @ite ℝ (∀ u v : Λ, Γ.Adj u.1 v.1 → hcAdj (η u) (η v))
    (Classical.propDecidable _) 1 0 *
    (∏ u : Λ, lam (η u)) *
    (∏ u : Λ, ∏ w ∈ (Γ.neighborFinset u.1).filter (· ∉ Λ), boundaryEdgeFactor l w u.1 (η u))

theorem boundaryLawWeight_def {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] (lam : ℤ → ℝ) (l : V → V → ℤ → ℝ) (Λ : Finset V) (η : Λ → ℤ) :
    boundaryLawWeight Γ lam l Λ η =
      @ite ℝ (∀ u v : Λ, Γ.Adj u.1 v.1 → hcAdj (η u) (η v))
        (Classical.propDecidable _) 1 0 *
        (∏ u : Λ, lam (η u)) *
        (∏ u : Λ, ∏ w ∈ (Γ.neighborFinset u.1).filter (· ∉ Λ),
          boundaryEdgeFactor l w u.1 (η u)) :=
  rfl

theorem boundaryLawWeight_nonneg {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) {l : V → V → ℤ → ℝ}
    (hpos : ∀ x y : V, Γ.Adj x y → ∀ i : ℤ, 0 < l x y i) (Λ : Finset V) (η : Λ → ℤ) :
    0 ≤ boundaryLawWeight Γ lam l Λ η := by
  classical
  rw [boundaryLawWeight_def]
  refine mul_nonneg (mul_nonneg ?_ (Finset.prod_nonneg fun u _ ↦ (hlam (η u)).le))
    (Finset.prod_nonneg fun u _ ↦ Finset.prod_nonneg fun w _ ↦ ?_)
  · split_ifs <;> norm_num
  · exact tsum_nonneg fun j ↦ mul_nonneg (by rw [hcAdjMatrix_apply]; split_ifs <;> norm_num)
      (by
        by_cases hwu : Γ.Adj w u.1
        · exact (hpos w u.1 hwu j).le
        · have hw_mem : w ∈ Γ.neighborFinset u.1 := (Finset.mem_filter.mp ‹_›).1
          exact (hwu ((mem_neighborFinset Γ u.1 w).mp hw_mem).symm).elim)

private def finsetPiEraseEquiv {V : Type*} [DecidableEq V]
    (Λ : Finset V) {u₀ : V} (hu₀ : u₀ ∈ Λ) :
    (Λ → ℤ) ≃ ℤ × (Λ.erase u₀ → ℤ) where
  toFun η := (η ⟨u₀, hu₀⟩, fun v ↦ η ⟨v.1, Finset.mem_of_mem_erase v.2⟩)
  invFun p v :=
    if h : v.1 = u₀ then p.1 else p.2 ⟨v.1, Finset.mem_erase.mpr ⟨h, v.2⟩⟩
  left_inv η := by
    funext ⟨v, hv⟩
    dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv := by
    rintro ⟨a, η'⟩
    ext
    · simp
    · rename_i v
      have hne : v.1 ≠ u₀ := (Finset.mem_erase.mp v.2).1
      simp [hne]

private lemma boundaryLawWeight_extend_leaf {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) {l : V → V → ℤ → ℝ}
    (hBL : IsBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    {Λ : Finset V} {u₀ p : V} (hu₀ : u₀ ∈ Λ) (hp : p ∈ Λ) (hpu₀ : p ≠ u₀)
    (hadj_up : Γ.Adj u₀ p) (hdeg_p : 1 < (Γ.neighborFinset p).card)
    (hfilt_in : (Γ.neighborFinset u₀).filter (· ∈ Λ) = {p})
    (hfilt_out : (Γ.neighborFinset u₀).filter (· ∉ Λ) = (Γ.neighborFinset u₀).erase p)
    (η' : Λ.erase u₀ → ℤ) :
    let _hp' : p ∈ Λ.erase u₀ := Finset.mem_erase.mpr ⟨hpu₀, hp⟩
    let c := (hBL.2 u₀ p hadj_up).choose
    0 < c ∧
    Summable (fun i : ℤ ↦
      boundaryLawWeight Γ lam l Λ ((finsetPiEraseEquiv Λ hu₀).symm (i, η'))) ∧
    (∑' i : ℤ,
      boundaryLawWeight Γ lam l Λ ((finsetPiEraseEquiv Λ hu₀).symm (i, η'))) =
      c⁻¹ * boundaryLawWeight Γ lam l (Λ.erase u₀) η' := by
  classical
  intro hp' c
  have hc_pos : 0 < c := (hBL.2 u₀ p hadj_up).choose_spec.1
  have hc_spec := (hBL.2 u₀ p hadj_up).choose_spec.2
  let Λ' := Λ.erase u₀
  have hpart : ∀ (f : Λ → ℝ),
      (∏ u : Λ, f u) = f ⟨u₀, hu₀⟩ * ∏ v : Λ', f ⟨v.1, Finset.mem_of_mem_erase v.2⟩ := by
    intro f
    have hattach : (Finset.univ : Finset Λ) = insert ⟨u₀, hu₀⟩
        ((Finset.univ : Finset Λ').map ⟨fun v ↦ ⟨v.1, Finset.mem_of_mem_erase v.2⟩,
          fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩) := by
      ext ⟨v, hv⟩
      simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_map,
        Subtype.mk.injEq, Λ']
      by_cases hvu : v = u₀
      · exact Or.inl hvu
      · exact Or.inr ⟨⟨v, Finset.mem_erase.mpr ⟨hvu, hv⟩⟩, trivial, rfl⟩
    have hnotmem : (⟨u₀, hu₀⟩ : Λ) ∉ (Finset.univ : Finset Λ').map
        ⟨fun v ↦ ⟨v.1, Finset.mem_of_mem_erase v.2⟩,
          fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩ := by
      simp only [Finset.mem_map, Λ']
      rintro ⟨w, _, hw⟩
      exact (Finset.mem_erase.mp w.2).1 (Subtype.mk.inj hw)
    rw [hattach, Finset.prod_insert hnotmem, Finset.prod_map]
    rfl
  have hadm_iff : ∀ i : ℤ,
      (∀ u v : Λ, Γ.Adj u.1 v.1 →
        hcAdj ((finsetPiEraseEquiv Λ hu₀).symm (i, η') u)
          ((finsetPiEraseEquiv Λ hu₀).symm (i, η') v)) ↔
      (hcAdj i (η' ⟨p, hp'⟩) ∧
        ∀ u v : Λ', Γ.Adj u.1 v.1 → hcAdj (η' u) (η' v)) := by
    intro i
    constructor
    · intro h
      refine ⟨?_, fun u v huv ↦ ?_⟩
      · have h1 := h ⟨u₀, hu₀⟩ ⟨p, hp⟩ hadj_up
        simpa [finsetPiEraseEquiv, hpu₀] using h1
      · have hu_ne : u.1 ≠ u₀ := (Finset.mem_erase.mp u.2).1
        have hv_ne : v.1 ≠ u₀ := (Finset.mem_erase.mp v.2).1
        have h1 := h ⟨u.1, Finset.mem_of_mem_erase u.2⟩ ⟨v.1, Finset.mem_of_mem_erase v.2⟩ huv
        simpa [finsetPiEraseEquiv, hu_ne, hv_ne] using h1
    · rintro ⟨hip, hrest⟩ u v huv
      by_cases hu : u.1 = u₀ <;> by_cases hv : v.1 = u₀
      · rw [hu, hv] at huv
        exact (Γ.loopless.irrefl u₀ huv).elim
      · have hvp : v.1 = p := by
          have hv_mem : v.1 ∈ (Γ.neighborFinset u₀).filter (· ∈ Λ) :=
            Finset.mem_filter.mpr ⟨(mem_neighborFinset Γ u₀ v.1).mpr (hu ▸ huv), v.2⟩
          rw [hfilt_in, Finset.mem_singleton] at hv_mem
          exact hv_mem
        dsimp only [finsetPiEraseEquiv, Equiv.symm, Equiv.coe_fn_mk]
        rw [dite_eq_left hu, dite_eq_right hv]
        have heq_p : (⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩ : Λ') = ⟨p, hp'⟩ := Subtype.ext hvp
        rw [heq_p]
        exact hip
      · have hup : u.1 = p := by
          have hu_mem : u.1 ∈ (Γ.neighborFinset u₀).filter (· ∈ Λ) :=
            Finset.mem_filter.mpr ⟨(mem_neighborFinset Γ u₀ u.1).mpr (hv ▸ huv.symm), u.2⟩
          rw [hfilt_in, Finset.mem_singleton] at hu_mem
          exact hu_mem
        dsimp only [finsetPiEraseEquiv, Equiv.symm, Equiv.coe_fn_mk]
        rw [dite_eq_right hu, dite_eq_left hv]
        have heq_p : (⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩ : Λ') = ⟨p, hp'⟩ := Subtype.ext hup
        rw [heq_p, hcAdj_comm]
        exact hip
      · dsimp only [finsetPiEraseEquiv, Equiv.symm, Equiv.coe_fn_mk]
        rw [dite_eq_right hu, dite_eq_right hv]
        exact hrest ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩
          ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩ huv
  have hnbr_p : (Γ.neighborFinset p).filter (· ∉ Λ') =
      insert u₀ ((Γ.neighborFinset p).filter (· ∉ Λ)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, not_and_or, not_not, Λ']
    constructor
    · rintro ⟨hw, hwu | hwΛ⟩
      · exact Or.inl hwu
      · exact Or.inr ⟨hw, hwΛ⟩
    · rintro (hwu | ⟨hw, hwΛ⟩)
      · subst hwu
        exact ⟨(mem_neighborFinset Γ p w).mpr hadj_up.symm, Or.inl rfl⟩
      · exact ⟨hw, Or.inr hwΛ⟩
  have hnbr_other : ∀ v : Λ', v.1 ≠ p →
      (Γ.neighborFinset v.1).filter (· ∉ Λ') = (Γ.neighborFinset v.1).filter (· ∉ Λ) := by
    intro v hvp
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, not_and_or, not_not, Λ']
    refine ⟨fun ⟨hw, h⟩ ↦ ⟨hw, h.elim (fun hwu ↦ ?_) id⟩, fun ⟨hw, hwΛ⟩ ↦ ⟨hw, Or.inr hwΛ⟩⟩
    have hv_mem : v.1 ∈ (Γ.neighborFinset u₀).filter (· ∈ Λ) :=
      Finset.mem_filter.mpr ⟨(mem_neighborFinset Γ u₀ v.1).mpr
        (hwu ▸ ((mem_neighborFinset Γ v.1 w).mp hw).symm), Finset.mem_of_mem_erase v.2⟩
    rw [hfilt_in, Finset.mem_singleton] at hv_mem
    exact (hvp hv_mem).elim
  have hweight_mul : ∀ i : ℤ,
      boundaryLawWeight Γ lam l Λ ((finsetPiEraseEquiv Λ hu₀).symm (i, η')) *
        boundaryEdgeFactor l u₀ p (η' ⟨p, hp'⟩) =
        c⁻¹ * boundaryLawWeight Γ lam l Λ' η' *
          (hcAdjMatrix i (η' ⟨p, hp'⟩) * l u₀ p i) := by
    intro i
    rw [boundaryLawWeight_def, boundaryLawWeight_def]
    rw [hpart (fun u ↦ lam ((finsetPiEraseEquiv Λ hu₀).symm (i, η') u)),
      hpart (fun u ↦ ∏ w ∈ (Γ.neighborFinset u.1).filter (· ∉ Λ),
        boundaryEdgeFactor l w u.1 ((finsetPiEraseEquiv Λ hu₀).symm (i, η') u))]
    have hlam_u0 : lam ((finsetPiEraseEquiv Λ hu₀).symm (i, η') ⟨u₀, hu₀⟩) = lam i := by
      simp [finsetPiEraseEquiv]
    have hlam_rest : (∏ v : Λ',
        lam ((finsetPiEraseEquiv Λ hu₀).symm (i, η') ⟨v.1, Finset.mem_of_mem_erase v.2⟩)) =
        ∏ v : Λ', lam (η' v) := by
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      have hv_ne : v.1 ≠ u₀ := (Finset.mem_erase.mp v.2).1
      simp [finsetPiEraseEquiv, hv_ne]
    have hbd_u0 : (∏ w ∈ (Γ.neighborFinset u₀).filter (· ∉ Λ),
        boundaryEdgeFactor l w u₀ ((finsetPiEraseEquiv Λ hu₀).symm (i, η') ⟨u₀, hu₀⟩)) =
        ∏ w ∈ (Γ.neighborFinset u₀).erase p, boundaryEdgeFactor l w u₀ i := by
      rw [hfilt_out]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      simp [finsetPiEraseEquiv]
    have hbd_rest : (∏ v : Λ', ∏ w ∈ (Γ.neighborFinset v.1).filter (· ∉ Λ),
        boundaryEdgeFactor l w v.1
          ((finsetPiEraseEquiv Λ hu₀).symm (i, η') ⟨v.1, Finset.mem_of_mem_erase v.2⟩)) *
        boundaryEdgeFactor l u₀ p (η' ⟨p, hp'⟩) =
        ∏ v : Λ', ∏ w ∈ (Γ.neighborFinset v.1).filter (· ∉ Λ'),
          boundaryEdgeFactor l w v.1 (η' v) := by
      have h1 : ∀ v : Λ',
          (∏ w ∈ (Γ.neighborFinset v.1).filter (· ∉ Λ),
            boundaryEdgeFactor l w v.1
              ((finsetPiEraseEquiv Λ hu₀).symm (i, η') ⟨v.1, Finset.mem_of_mem_erase v.2⟩)) =
          ∏ w ∈ (Γ.neighborFinset v.1).filter (· ∉ Λ), boundaryEdgeFactor l w v.1 (η' v) := by
        intro v
        have hv_ne : v.1 ≠ u₀ := (Finset.mem_erase.mp v.2).1
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        simp [finsetPiEraseEquiv, hv_ne]
      simp_rw [h1]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨p, hp'⟩),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨p, hp'⟩),
        hnbr_p, Finset.prod_insert (by simp [hu₀])]
      have hother_prod : (∏ v ∈ Finset.univ.erase (⟨p, hp'⟩ : Λ'),
          ∏ w ∈ (Γ.neighborFinset v.1).filter (· ∉ Λ), boundaryEdgeFactor l w v.1 (η' v)) =
          ∏ v ∈ Finset.univ.erase (⟨p, hp'⟩ : Λ'),
            ∏ w ∈ (Γ.neighborFinset v.1).filter (· ∉ Λ'), boundaryEdgeFactor l w v.1 (η' v) := by
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hvp : v.1 ≠ p := fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h)
        rw [hnbr_other v hvp]
      rw [hother_prod]
      ring
    have hbl_i : c * (lam i * ∏ w ∈ (Γ.neighborFinset u₀).erase p,
        boundaryEdgeFactor l w u₀ i) = l u₀ p i := by
      have h := (hc_spec i).2
      simp only [boundaryEdgeFactor_def]
      linarith
    let ind₁ : ℝ := @ite ℝ (∀ u v : Λ, Γ.Adj u.1 v.1 →
        hcAdj ((finsetPiEraseEquiv Λ hu₀).symm (i, η') u)
          ((finsetPiEraseEquiv Λ hu₀).symm (i, η') v))
      (Classical.propDecidable _) 1 0
    let ind₂ : ℝ := @ite ℝ (∀ u v : Λ', Γ.Adj u.1 v.1 → hcAdj (η' u) (η' v))
      (Classical.propDecidable _) 1 0
    have hind : ind₁ = ind₂ * hcAdjMatrix i (η' ⟨p, hp'⟩) := by
      dsimp only [ind₁, ind₂]
      by_cases h1 : hcAdj i (η' ⟨p, hp'⟩) <;>
        by_cases h2 : ∀ u v : Λ', Γ.Adj u.1 v.1 → hcAdj (η' u) (η' v)
      · have htrue : ∀ u v : Λ, Γ.Adj u.1 v.1 →
            hcAdj ((finsetPiEraseEquiv Λ hu₀).symm (i, η') u)
              ((finsetPiEraseEquiv Λ hu₀).symm (i, η') v) := (hadm_iff i).mpr ⟨h1, h2⟩
        have hm1 : hcAdjMatrix i (η' ⟨p, hp'⟩) = 1 := ite_eq_left h1
        rw [ite_eq_left htrue, ite_eq_left h2, hm1, mul_one]
      · have hfalse : ¬ ∀ u v : Λ, Γ.Adj u.1 v.1 →
            hcAdj ((finsetPiEraseEquiv Λ hu₀).symm (i, η') u)
              ((finsetPiEraseEquiv Λ hu₀).symm (i, η') v) := fun h ↦ h2 ((hadm_iff i).mp h).2
        rw [ite_eq_right hfalse, ite_eq_right h2]
        ring
      · have hfalse : ¬ ∀ u v : Λ, Γ.Adj u.1 v.1 →
            hcAdj ((finsetPiEraseEquiv Λ hu₀).symm (i, η') u)
              ((finsetPiEraseEquiv Λ hu₀).symm (i, η') v) := fun h ↦ h1 ((hadm_iff i).mp h).1
        have hm0 : hcAdjMatrix i (η' ⟨p, hp'⟩) = 0 := ite_eq_right h1
        rw [ite_eq_right hfalse, hm0, mul_zero]
      · have hfalse : ¬ ∀ u v : Λ, Γ.Adj u.1 v.1 →
            hcAdj ((finsetPiEraseEquiv Λ hu₀).symm (i, η') u)
              ((finsetPiEraseEquiv Λ hu₀).symm (i, η') v) := fun h ↦ h1 ((hadm_iff i).mp h).1
        rw [ite_eq_right hfalse, ite_eq_right h2]
        ring
    change ind₁ * (lam ((finsetPiEraseEquiv Λ hu₀).symm (i, η') ⟨u₀, hu₀⟩) *
        ∏ v : Λ', lam ((finsetPiEraseEquiv Λ hu₀).symm (i, η')
          ⟨v.1, Finset.mem_of_mem_erase v.2⟩)) *
        ((∏ w ∈ (Γ.neighborFinset u₀).filter (· ∉ Λ),
          boundaryEdgeFactor l w u₀ ((finsetPiEraseEquiv Λ hu₀).symm (i, η') ⟨u₀, hu₀⟩)) *
          ∏ v : Λ', ∏ w ∈ (Γ.neighborFinset v.1).filter (· ∉ Λ),
            boundaryEdgeFactor l w v.1 ((finsetPiEraseEquiv Λ hu₀).symm (i, η')
              ⟨v.1, Finset.mem_of_mem_erase v.2⟩)) *
        boundaryEdgeFactor l u₀ p (η' ⟨p, hp'⟩) =
      c⁻¹ * (ind₂ * (∏ v : Λ', lam (η' v)) *
        ∏ v : Λ', ∏ w ∈ (Γ.neighborFinset v.1).filter (· ∉ Λ'),
          boundaryEdgeFactor l w v.1 (η' v)) *
        (hcAdjMatrix i (η' ⟨p, hp'⟩) * l u₀ p i)
    rw [hlam_u0, hlam_rest, hbd_u0, hind]
    have hfactor : lam i * ∏ w ∈ (Γ.neighborFinset u₀).erase p, boundaryEdgeFactor l w u₀ i =
        c⁻¹ * l u₀ p i := by
      rw [← hbl_i, inv_mul_cancel_left₀ hc_pos.ne']
    calc ind₂ * hcAdjMatrix i (η' ⟨p, hp'⟩) * (lam i * ∏ v : Λ', lam (η' v)) *
          ((∏ w ∈ (Γ.neighborFinset u₀).erase p, boundaryEdgeFactor l w u₀ i) *
            ∏ v : Λ', ∏ w ∈ (Γ.neighborFinset v.1).filter (· ∉ Λ),
              boundaryEdgeFactor l w v.1 ((finsetPiEraseEquiv Λ hu₀).symm (i, η')
                ⟨v.1, Finset.mem_of_mem_erase v.2⟩)) *
          boundaryEdgeFactor l u₀ p (η' ⟨p, hp'⟩)
      _ = ind₂ * (∏ v : Λ', lam (η' v)) *
            ((lam i * ∏ w ∈ (Γ.neighborFinset u₀).erase p, boundaryEdgeFactor l w u₀ i) *
              ((∏ v : Λ', ∏ w ∈ (Γ.neighborFinset v.1).filter (· ∉ Λ),
                boundaryEdgeFactor l w v.1 ((finsetPiEraseEquiv Λ hu₀).symm (i, η')
                  ⟨v.1, Finset.mem_of_mem_erase v.2⟩)) *
                boundaryEdgeFactor l u₀ p (η' ⟨p, hp'⟩))) *
            hcAdjMatrix i (η' ⟨p, hp'⟩) := by ring
      _ = ind₂ * (∏ v : Λ', lam (η' v)) *
            (c⁻¹ * l u₀ p i *
              ∏ v : Λ', ∏ w ∈ (Γ.neighborFinset v.1).filter (· ∉ Λ'),
                boundaryEdgeFactor l w v.1 (η' v)) *
            hcAdjMatrix i (η' ⟨p, hp'⟩) := by rw [hfactor, hbd_rest]
      _ = c⁻¹ * (ind₂ * (∏ v : Λ', lam (η' v)) *
            (∏ v : Λ', ∏ w ∈ (Γ.neighborFinset v.1).filter (· ∉ Λ'),
              boundaryEdgeFactor l w v.1 (η' v))) *
            (hcAdjMatrix i (η' ⟨p, hp'⟩) * l u₀ p i) := by ring
  have hs_edge : Summable (fun i : ℤ ↦ hcAdjMatrix i (η' ⟨p, hp'⟩) * l u₀ p i) := by
    have hcomm : (fun i : ℤ ↦ hcAdjMatrix i (η' ⟨p, hp'⟩) * l u₀ p i) =
        fun i : ℤ ↦ hcAdjMatrix (η' ⟨p, hp'⟩) i * l u₀ p i := by
      ext i
      rw [hcAdjMatrix_apply, hcAdjMatrix_apply]
      simp [or_comm]
    rw [hcomm]
    have hu₀_mem_p : u₀ ∈ Γ.neighborFinset p := (mem_neighborFinset Γ p u₀).mpr hadj_up.symm
    have hcard_erase : 0 < ((Γ.neighborFinset p).erase u₀).card := by
      rw [Finset.card_erase_of_mem hu₀_mem_p]
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_erase
    have hw_mem := Finset.mem_erase.mp hw
    have hpw : Γ.Adj p w := (mem_neighborFinset Γ p w).mp hw_mem.2
    have hu₀_erase_w : u₀ ∈ (Γ.neighborFinset p).erase w :=
      Finset.mem_erase.mpr ⟨hw_mem.1.symm, hu₀_mem_p⟩
    exact ((hBL.2 p w hpw).choose_spec.2 (η' ⟨p, hp'⟩)).1 u₀ hu₀_erase_w
  have htsum_edge : (∑' i : ℤ, hcAdjMatrix i (η' ⟨p, hp'⟩) * l u₀ p i) =
      boundaryEdgeFactor l u₀ p (η' ⟨p, hp'⟩) := by
    rw [boundaryEdgeFactor_def]
    refine tsum_congr fun i ↦ ?_
    rw [hcAdjMatrix_apply, hcAdjMatrix_apply]
    simp [or_comm]
  have hbd_pos : 0 < boundaryEdgeFactor l u₀ p (η' ⟨p, hp'⟩) := by
    refine boundaryEdgeFactor_pos hBL.1 hnorm hadj_up ?_ (η' ⟨p, hp'⟩)
    have hu₀_mem_p : u₀ ∈ Γ.neighborFinset p := (mem_neighborFinset Γ p u₀).mpr hadj_up.symm
    have hcard_erase : 0 < ((Γ.neighborFinset p).erase u₀).card := by
      rw [Finset.card_erase_of_mem hu₀_mem_p]
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_erase
    have hw_mem := Finset.mem_erase.mp hw
    have hpw : Γ.Adj p w := (mem_neighborFinset Γ p w).mp hw_mem.2
    have hu₀_erase_w : u₀ ∈ (Γ.neighborFinset p).erase w :=
      Finset.mem_erase.mpr ⟨hw_mem.1.symm, hu₀_mem_p⟩
    exact (((isBoundaryLaw_hc_iff Γ hlam hnorm).mp hBL).2 p w hpw).1 u₀ hu₀_erase_w
  have hsum_mul : Summable (fun i : ℤ ↦
      boundaryLawWeight Γ lam l Λ ((finsetPiEraseEquiv Λ hu₀).symm (i, η')) *
        boundaryEdgeFactor l u₀ p (η' ⟨p, hp'⟩)) := by
    simp_rw [hweight_mul]
    exact hs_edge.mul_left _
  refine ⟨hc_pos, ?_, ?_⟩
  · simpa [mul_div_cancel_right₀ _ hbd_pos.ne'] using hsum_mul.div_const
      (boundaryEdgeFactor l u₀ p (η' ⟨p, hp'⟩))
  · refine mul_right_cancel₀ hbd_pos.ne' ?_
    rw [← tsum_mul_right]
    simp_rw [hweight_mul]
    rw [tsum_mul_left, htsum_edge]

private lemma boundaryLawWeight_erase_leaf_summable_and_tsum {V : Type*} [DecidableEq V]
    (Γ : SimpleGraph V) [Γ.LocallyFinite] {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    {Λ : Finset V} {u₀ p : V} (hu₀ : u₀ ∈ Λ) (hp : p ∈ Λ) (hpu₀ : p ≠ u₀)
    (hadj_up : Γ.Adj u₀ p) (hdeg_p : 1 < (Γ.neighborFinset p).card)
    (hfilt_in : (Γ.neighborFinset u₀).filter (· ∈ Λ) = {p})
    (hfilt_out : (Γ.neighborFinset u₀).filter (· ∉ Λ) = (Γ.neighborFinset u₀).erase p) :
    ∃ c > 0,
      (Summable (boundaryLawWeight Γ lam l Λ) ↔
        Summable (boundaryLawWeight Γ lam l (Λ.erase u₀))) ∧
      (∀ (pred : (Λ.erase u₀ → ℤ) → Prop) [DecidablePred pred],
        Summable (boundaryLawWeight Γ lam l (Λ.erase u₀)) →
        (∑' η : Λ → ℤ,
          if pred (fun v : Λ.erase u₀ ↦ η ⟨v.1, Finset.mem_of_mem_erase v.2⟩) then
            boundaryLawWeight Γ lam l Λ η
          else 0) =
        c⁻¹ * ∑' η' : Λ.erase u₀ → ℤ,
          if pred η' then boundaryLawWeight Γ lam l (Λ.erase u₀) η' else 0) := by
  classical
  let c := (hBL.2 u₀ p hadj_up).choose
  have hc_pos : 0 < c := (hBL.2 u₀ p hadj_up).choose_spec.1
  let e := (Equiv.prodComm (Λ.erase u₀ → ℤ) ℤ).trans (finsetPiEraseEquiv Λ hu₀).symm
  refine ⟨c, hc_pos, ?_, ?_⟩
  · refine Iff.trans e.summable_iff.symm ?_
    change Summable (fun q : (Λ.erase u₀ → ℤ) × ℤ ↦
      boundaryLawWeight Γ lam l Λ (e q)) ↔ _
    have hnonneg : ∀ q : (Λ.erase u₀ → ℤ) × ℤ,
        0 ≤ boundaryLawWeight Γ lam l Λ (e q) :=
      fun q ↦ boundaryLawWeight_nonneg Γ hlam hBL.1 Λ _
    rw [summable_prod_of_nonneg hnonneg]
    refine ⟨fun ⟨_, h2⟩ ↦ ?_, fun hsum' ↦ ⟨fun η' ↦ ?_, ?_⟩⟩
    · have htsum_eq : ∀ η' : Λ.erase u₀ → ℤ,
          (∑' i : ℤ, boundaryLawWeight Γ lam l Λ (e (η', i))) =
            c⁻¹ * boundaryLawWeight Γ lam l (Λ.erase u₀) η' := fun η' ↦
        (boundaryLawWeight_extend_leaf Γ hlam hBL hnorm hu₀ hp hpu₀ hadj_up hdeg_p hfilt_in
          hfilt_out η').2.2
      simp_rw [htsum_eq] at h2
      have h2' := h2.mul_left c
      simpa [mul_inv_cancel_left₀ hc_pos.ne'] using h2'
    · exact (boundaryLawWeight_extend_leaf Γ hlam hBL hnorm hu₀ hp hpu₀ hadj_up hdeg_p hfilt_in
        hfilt_out η').2.1
    · have htsum_eq : ∀ η' : Λ.erase u₀ → ℤ,
          (∑' i : ℤ, boundaryLawWeight Γ lam l Λ (e (η', i))) =
            c⁻¹ * boundaryLawWeight Γ lam l (Λ.erase u₀) η' := fun η' ↦
        (boundaryLawWeight_extend_leaf Γ hlam hBL hnorm hu₀ hp hpu₀ hadj_up hdeg_p hfilt_in
          hfilt_out η').2.2
      simp_rw [htsum_eq]
      exact hsum'.mul_left c⁻¹
  · intro pred _ hsum'
    let g : (Λ.erase u₀ → ℤ) × ℤ → ℝ := fun q ↦
      if pred q.1 then boundaryLawWeight Γ lam l Λ (e q) else 0
    have hg_nonneg : ∀ q, 0 ≤ g q := fun q ↦ by
      dsimp only [g]
      split_ifs
      · exact boundaryLawWeight_nonneg Γ hlam hBL.1 Λ _
      · exact le_rfl
    have hg_row : ∀ η' : Λ.erase u₀ → ℤ, Summable (fun i : ℤ ↦ g (η', i)) := by
      intro η'
      dsimp only [g]
      by_cases hη' : pred η'
      · simp only [hη', ↓reduceIte]
        exact (boundaryLawWeight_extend_leaf Γ hlam hBL hnorm hu₀ hp hpu₀ hadj_up hdeg_p hfilt_in
          hfilt_out η').2.1
      · simp [hη', summable_zero]
    have hg_sum : Summable g := by
      rw [summable_prod_of_nonneg hg_nonneg]
      refine ⟨hg_row, ?_⟩
      have htsum_g : ∀ η' : Λ.erase u₀ → ℤ,
          (∑' i : ℤ, g (η', i)) =
            c⁻¹ * (if pred η' then boundaryLawWeight Γ lam l (Λ.erase u₀) η' else 0) := by
        intro η'
        dsimp only [g]
        by_cases hη' : pred η'
        · simp only [hη', ↓reduceIte]
          exact (boundaryLawWeight_extend_leaf Γ hlam hBL hnorm hu₀ hp hpu₀ hadj_up hdeg_p
            hfilt_in hfilt_out η').2.2
        · simp [hη']
      rw [show (fun η' ↦ ∑' i : ℤ, g (η', i)) =
          fun η' ↦ c⁻¹ * (if pred η' then boundaryLawWeight Γ lam l (Λ.erase u₀) η' else 0) from
            funext htsum_g]
      refine (hsum'.of_nonneg_of_le (fun η' ↦ ?_) (fun η' ↦ ?_)).mul_left c⁻¹
      · split_ifs
        · exact boundaryLawWeight_nonneg Γ hlam hBL.1 (Λ.erase u₀) η'
        · exact le_rfl
      · split_ifs
        · exact le_rfl
        · exact boundaryLawWeight_nonneg Γ hlam hBL.1 (Λ.erase u₀) η'
    have heq_f : ∀ q : (Λ.erase u₀ → ℤ) × ℤ,
        (if pred (fun v : Λ.erase u₀ ↦ e q ⟨v.1, Finset.mem_of_mem_erase v.2⟩) then
          boundaryLawWeight Γ lam l Λ (e q)
        else 0) = g q := by
      rintro ⟨η', i⟩
      dsimp only [g, e, Equiv.trans_apply, Equiv.prodComm_apply]
      simp only [Prod.swap_prod_mk]
      have hproj : (fun v : Λ.erase u₀ ↦
          (finsetPiEraseEquiv Λ hu₀).symm (i, η') ⟨v.1, Finset.mem_of_mem_erase v.2⟩) = η' := by
        funext v
        have hv_ne : v.1 ≠ u₀ := (Finset.mem_erase.mp v.2).1
        simp [finsetPiEraseEquiv, hv_ne]
      simp only [hproj]
    rw [← e.tsum_eq]
    simp_rw [heq_f]
    rw [hg_sum.tsum_prod' hg_row, ← tsum_mul_left]
    refine tsum_congr fun η' ↦ ?_
    dsimp only [g]
    by_cases hη' : pred η'
    · simp only [hη', ↓reduceIte]
      exact (boundaryLawWeight_extend_leaf Γ hlam hBL hnorm hu₀ hp hpu₀ hadj_up hdeg_p hfilt_in
        hfilt_out η').2.2
    · simp [hη']

/-- General ancestor-closed subtree peeling: if `Λ₀ ⊆ Λ` are finite vertex sets containing `x₀`
and both are closed under taking `x₀`-rooted parents, then summing `boundaryLawWeight` over
fibers above `Λ₀` rescales `boundaryLawWeight` on `Λ₀` by a positive constant `C > 0`. -/
theorem boundaryLawWeight_peel_ancestorClosed {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    (hTree : Γ.IsTree) [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k)
    (hreg : Γ.IsRegularOfDegree (k + 1)) {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    (x₀ : V) {Λ₀ Λ : Finset V} (hx₀ : x₀ ∈ Λ₀) (hsub : Λ₀ ⊆ Λ)
    (hanc0 : ∀ u ∈ Λ₀, u ≠ x₀ → hTree.treeParent x₀ u ∈ Λ₀)
    (hanc : ∀ u ∈ Λ, u ≠ x₀ → hTree.treeParent x₀ u ∈ Λ) :
    ∃ C > 0,
      (Summable (boundaryLawWeight Γ lam l Λ) ↔
        Summable (boundaryLawWeight Γ lam l Λ₀)) ∧
      (∀ (pred : (Λ₀ → ℤ) → Prop) [DecidablePred pred],
        Summable (boundaryLawWeight Γ lam l Λ₀) →
        (∑' η : Λ → ℤ,
          if pred (fun v : Λ₀ ↦ η ⟨v.1, hsub v.2⟩) then
            boundaryLawWeight Γ lam l Λ η
          else 0) =
        C * ∑' η' : Λ₀ → ℤ,
          if pred η' then boundaryLawWeight Γ lam l Λ₀ η' else 0) := by
  classical
  have hrec : ∀ (m : ℕ) (Λ : Finset V) (hsub : Λ₀ ⊆ Λ)
      (hanc : ∀ u ∈ Λ, u ≠ x₀ → hTree.treeParent x₀ u ∈ Λ),
      (Λ \ Λ₀).card = m →
      ∃ C > 0,
        (Summable (boundaryLawWeight Γ lam l Λ) ↔
          Summable (boundaryLawWeight Γ lam l Λ₀)) ∧
        (∀ (pred : (Λ₀ → ℤ) → Prop) [DecidablePred pred],
          Summable (boundaryLawWeight Γ lam l Λ₀) →
          (∑' η : Λ → ℤ,
            if pred (fun v : Λ₀ ↦ η ⟨v.1, hsub v.2⟩) then
              boundaryLawWeight Γ lam l Λ η
            else 0) =
          C * ∑' η' : Λ₀ → ℤ,
            if pred η' then boundaryLawWeight Γ lam l Λ₀ η' else 0) := by
    intro m
    induction m with
    | zero =>
      intro Λ hsub _ hcard
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hcard
      obtain rfl : Λ₀ = Λ := Finset.Subset.antisymm hsub hcard
      exact ⟨1, zero_lt_one, Iff.rfl, fun pred _ _ ↦ by simp⟩
    | succ m ih =>
      intro Λ hsub hanc hcard
      have hne : (Λ \ Λ₀).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u₀, hu₀_sdiff, hmax⟩ := Finset.exists_max_image (Λ \ Λ₀) (fun u ↦ Γ.dist x₀ u) hne
      obtain ⟨hu₀Λ, hu₀Λ₀⟩ := Finset.mem_sdiff.mp hu₀_sdiff
      have hux₀ : u₀ ≠ x₀ := fun h ↦ hu₀Λ₀ (h ▸ hx₀)
      set p := hTree.treeParent x₀ u₀
      have hpΛ : p ∈ Λ := hanc u₀ hu₀Λ hux₀
      have hchild_p : hTree.IsChild x₀ p u₀ := hTree.isChild_treeParent hux₀
      have hadj_up : Γ.Adj u₀ p := hchild_p.adj.symm
      have hpu₀ : p ≠ u₀ := hadj_up.ne'
      have hchild_not_mem : ∀ w ∈ hTree.childrenFinset x₀ u₀, w ∉ Λ := by
        intro w hw hwΛ
        have hcw : hTree.IsChild x₀ u₀ w := hTree.mem_childrenFinset_iff.mp hw
        have hdw : Γ.dist x₀ w = Γ.dist x₀ u₀ + 1 :=
          (hTree.isChild_iff_adj_and_dist_eq.mp hcw).2
        have hwΛ₀ : w ∈ Λ₀ := by
          by_contra hwΛ₀
          have hle := hmax w (Finset.mem_sdiff.mpr ⟨hwΛ, hwΛ₀⟩)
          omega
        have hp_w : hTree.treeParent x₀ w = u₀ := hTree.isAncestor_treeParent_of_isChild hcw
        exact hu₀Λ₀ (hp_w ▸ hanc0 w hwΛ₀ hcw.ne_root)
      have hnbr_eq : Γ.neighborFinset u₀ = insert p (hTree.childrenFinset x₀ u₀) := by
        ext w
        simp only [mem_neighborFinset, Finset.mem_insert, hTree.mem_childrenFinset_iff]
        exact ⟨fun hadj ↦ ((hTree.adj_iff_isChild_or_isChild (o := x₀)).mp hadj).elim Or.inr
          fun hp ↦ Or.inl (hTree.isAncestor_treeParent_of_isChild hp).symm,
          fun h ↦ h.elim (fun h' ↦ h' ▸ hadj_up) IsTree.IsChild.adj⟩
      have hpar_not_child : p ∉ hTree.childrenFinset x₀ u₀ :=
        fun hc ↦ hchild_not_mem p hc hpΛ
      have hfilt_in : (Γ.neighborFinset u₀).filter (· ∈ Λ) = {p} := by
        ext w
        rw [hnbr_eq]
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hw, hwΛ⟩
          · rfl
          · exact (hchild_not_mem w hw hwΛ).elim
        · rintro rfl
          exact ⟨Or.inl rfl, hpΛ⟩
      have hfilt_out : (Γ.neighborFinset u₀).filter (· ∉ Λ) = (Γ.neighborFinset u₀).erase p := by
        ext w
        rw [hnbr_eq]
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | hw, hwΛ⟩
          · exact (hwΛ hpΛ).elim
          · exact ⟨fun hwp ↦ hpar_not_child (hwp ▸ hw), Or.inr hw⟩
        · rintro ⟨hwp, rfl | hw⟩
          · exact (hwp rfl).elim
          · exact ⟨Or.inr hw, hchild_not_mem w hw⟩
      have hdeg_p : 1 < (Γ.neighborFinset p).card := by
        have hdeg := hreg p
        rw [SimpleGraph.degree] at hdeg
        omega
      let Λ' := Λ.erase u₀
      have hsub' : Λ₀ ⊆ Λ' := Finset.subset_erase.mpr ⟨hsub, hu₀Λ₀⟩
      have hanc' : ∀ u ∈ Λ', u ≠ x₀ → hTree.treeParent x₀ u ∈ Λ' := by
        intro u hu hux
        obtain ⟨hu_ne, huΛ⟩ := Finset.mem_erase.mp hu
        refine Finset.mem_erase.mpr ⟨fun hpu ↦ ?_, hanc u huΛ hux⟩
        have hcu : hTree.IsChild x₀ u₀ u := hpu ▸ hTree.isChild_treeParent hux
        exact hchild_not_mem u (hTree.mem_childrenFinset_iff.mpr hcu) huΛ
      have hcard' : (Λ' \ Λ₀).card = m := by
        have heq : Λ' \ Λ₀ = (Λ \ Λ₀).erase u₀ := by
          ext v
          rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_erase, Finset.mem_sdiff]
          tauto
        rw [heq, Finset.card_erase_of_mem hu₀_sdiff, hcard]
        omega
      obtain ⟨c, hc_pos, hsum_step, htsum_step⟩ :=
        boundaryLawWeight_erase_leaf_summable_and_tsum Γ hlam hBL hnorm hu₀Λ hpΛ hpu₀ hadj_up
          hdeg_p hfilt_in hfilt_out
      obtain ⟨C', hC'_pos, hsum_ih, htsum_ih⟩ := ih Λ' hsub' hanc' hcard'
      refine ⟨c⁻¹ * C', mul_pos (inv_pos.mpr hc_pos) hC'_pos, hsum_step.trans hsum_ih, ?_⟩
      intro pred _ hsum0
      have hsum' : Summable (boundaryLawWeight Γ lam l Λ') := hsum_ih.mpr hsum0
      let pred' : (Λ' → ℤ) → Prop := fun η' ↦ pred (fun v : Λ₀ ↦ η' ⟨v.1, hsub' v.2⟩)
      have h1 := htsum_step pred' hsum'
      have h2 := htsum_ih pred hsum0
      change (∑' η : Λ → ℤ,
          if pred (fun v : Λ₀ ↦ η ⟨v.1, hsub v.2⟩) then
            boundaryLawWeight Γ lam l Λ η
          else 0) =
        c⁻¹ * ∑' η' : Λ' → ℤ,
          if pred (fun v : Λ₀ ↦ η' ⟨v.1, hsub' v.2⟩) then
            boundaryLawWeight Γ lam l Λ' η'
          else 0 at h1
      rw [h1, h2, mul_assoc]
  exact hrec (Λ \ Λ₀).card Λ hsub hanc rfl

theorem summable_and_pos_boundaryLawWeight_ball {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam)
    {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l)
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    (x₀ : V) (n : ℕ) :
    Summable (boundaryLawWeight Γ lam l (cayleyBallFinset hΓ.isTree x₀ n)) ∧
      0 < ∑' η : cayleyBallFinset hΓ.isTree x₀ n → ℤ,
        boundaryLawWeight Γ lam l (cayleyBallFinset hΓ.isTree x₀ n) η := by
  induction n with
  | zero =>
    let e0 : (cayleyBallFinset hΓ.isTree x₀ 0 → ℤ) ≃ ℤ :=
      { toFun := fun η ↦ η ⟨x₀, by simp [cayleyBallFinset_zero]⟩
        invFun := fun i _ ↦ i
        left_inv := fun η ↦ by
          funext ⟨u, hu⟩
          simp only [cayleyBallFinset_zero, Finset.mem_singleton] at hu
          subst hu; rfl
        right_inv := fun _ ↦ rfl }
    have hw0 : ∀ i : ℤ,
        boundaryLawWeight Γ lam l (cayleyBallFinset hΓ.isTree x₀ 0) (e0.symm i) =
          lam i * ∏ w ∈ Γ.neighborFinset x₀, boundaryEdgeFactor l w x₀ i := by
      intro i
      classical
      rw [boundaryLawWeight_def]
      dsimp only [e0, Equiv.coe_fn_symm_mk]
      have hadm : ∀ u v : cayleyBallFinset hΓ.isTree x₀ 0, Γ.Adj u.1 v.1 → hcAdj i i := by
        intro u v huv
        have hu : u.1 = x₀ := by simpa [cayleyBallFinset_zero] using u.2
        have hv : v.1 = x₀ := by simpa [cayleyBallFinset_zero] using v.2
        rw [hu, hv] at huv
        exact (Γ.loopless.irrefl x₀ huv).elim
      have hprod_bd : (∏ u : cayleyBallFinset hΓ.isTree x₀ 0,
          ∏ w ∈ (Γ.neighborFinset u.1).filter (· ∉ cayleyBallFinset hΓ.isTree x₀ 0),
            boundaryEdgeFactor l w u.1 i) =
          ∏ w ∈ Γ.neighborFinset x₀, boundaryEdgeFactor l w x₀ i := by
        have huniv : (Finset.univ : Finset (cayleyBallFinset hΓ.isTree x₀ 0)) =
            {⟨x₀, by simp [cayleyBallFinset_zero]⟩} := by
          ext ⟨u, hu⟩
          simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
          simpa [cayleyBallFinset_zero] using hu
        rw [huniv, Finset.prod_singleton]
        congr 1
        ext w
        simp only [cayleyBallFinset_zero, Finset.mem_filter, Finset.mem_singleton,
          and_iff_left_iff_imp]
        intro hw hwx
        rw [hwx] at hw
        exact Γ.loopless.irrefl x₀ ((mem_neighborFinset Γ x₀ x₀).mp hw)
      rw [hprod_bd, ite_eq_left hadm, one_mul]
      congr 1
      have huniv : (Finset.univ : Finset (cayleyBallFinset hΓ.isTree x₀ 0)) =
          {⟨x₀, by simp [cayleyBallFinset_zero]⟩} := by
        ext ⟨u, hu⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        simpa [cayleyBallFinset_zero] using hu
      rw [huniv, Finset.prod_singleton]
    have hsum0 : Summable (fun i : ℤ ↦
        lam i * ∏ w ∈ Γ.neighborFinset x₀, boundaryEdgeFactor l w x₀ i) := hnorm_bl.2 x₀
    have h0_pos : 0 < lam 0 * ∏ w ∈ Γ.neighborFinset x₀, boundaryEdgeFactor l w x₀ 0 := by
      refine mul_pos (hlam 0) (Finset.prod_pos fun w hw ↦ ?_)
      have hwx₀ : Γ.Adj w x₀ := ((mem_neighborFinset Γ x₀ w).mp hw).symm
      refine boundaryEdgeFactor_pos hBL.1 hnorm hwx₀ ?_ 0
      have hcard_pos : 0 < ((Γ.neighborFinset x₀).erase w).card := by
        rw [card_neighborFinset_erase hΓ hwx₀.symm]
        omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard_pos
      have hy_mem := Finset.mem_erase.mp hy
      have hxy : Γ.Adj x₀ y := (mem_neighborFinset Γ x₀ y).mp hy_mem.2
      have hw_erase : w ∈ (Γ.neighborFinset x₀).erase y :=
        Finset.mem_erase.mpr ⟨hy_mem.1.symm, hw⟩
      exact (((isBoundaryLaw_hc_iff Γ hlam hnorm).mp hBL).2 x₀ y hxy).1 w hw_erase
    have hpos_tsum : 0 < ∑' i : ℤ,
        lam i * ∏ w ∈ Γ.neighborFinset x₀, boundaryEdgeFactor l w x₀ i :=
      lt_of_lt_of_le h0_pos (hsum0.le_tsum 0 fun i _ ↦ mul_nonneg (hlam i).le
        (Finset.prod_nonneg fun w _ ↦ tsum_nonneg fun j ↦ mul_nonneg
          (by rw [hcAdjMatrix_apply]; split_ifs <;> norm_num)
          (hBL.1 w x₀ ((mem_neighborFinset Γ x₀ w).mp ‹_›).symm j).le))
    refine ⟨e0.symm.summable_iff.mp ?_, ?_⟩
    · convert hsum0 using 1
      ext i
      exact hw0 i
    · rw [← e0.symm.tsum_eq]
      simpa [hw0] using hpos_tsum
  | succ n ih =>
    have hx₀_n : x₀ ∈ cayleyBallFinset hΓ.isTree x₀ n := by
      rw [mem_cayleyBallFinset_iff, dist_self]; exact Nat.zero_le n
    have hx₀_n1 : x₀ ∈ cayleyBallFinset hΓ.isTree x₀ (n + 1) := by
      rw [mem_cayleyBallFinset_iff, dist_self]; exact Nat.zero_le (n + 1)
    obtain ⟨C, hC_pos, hsum_iff, htsum_eq⟩ :=
      boundaryLawWeight_peel_ancestorClosed hΓ.isTree hk hΓ.2 hlam hBL hnorm x₀ hx₀_n
        (cayleyBallFinset_mono hΓ.isTree x₀ (Nat.le_succ n))
        (cayleyBallFinset_ancestorClosed hΓ.isTree x₀ x₀ n hx₀_n)
        (cayleyBallFinset_ancestorClosed hΓ.isTree x₀ x₀ (n + 1) hx₀_n1)
    refine ⟨hsum_iff.mpr ih.1, ?_⟩
    have h1 := htsum_eq (fun _ ↦ True) ih.1
    simp only [ite_true] at h1
    rw [h1]
    exact mul_pos hC_pos ih.2


end BoundaryLawWeights

end Papers.arxiv_2205_02025
