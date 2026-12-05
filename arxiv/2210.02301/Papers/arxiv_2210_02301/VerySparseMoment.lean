module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Bennett, Ryan Cushman, Andrzej
   Dudek, Elizabeth Sprangel, "A note on non-isomorphic edge-color classes in random graphs",
   arXiv:2210.02301, https://arxiv.org/abs/2210.02301, DOI:
   https://doi.org/10.1007/s00373-024-02861-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Subcritical Component Structure and Second-Moment Estimates in Very Sparse `G(n, p)`

Formalizes the subcritical component-size, acyclicity, and isolated-tree moment estimates in
`G(Fin n, p n)` for `n ^ (-k / (k - 1)) ≪ p ≪ n ^ (-(k + 1) / k)`:

## Main declarations

- `Papers.arxiv_2210_02301.connected_exists_tree_card_eq`: an `r`-vertex connected induced
  subgraph and spanning tree inside any finite connected graph of order `≥ r ≥ 1`.
- `Papers.arxiv_2210_02301.tendsto_forall_connectedComponent_ncard_le_binomialRandom`: a.a.s.
  component order bound `≤ k` when `p = o(n ^ (-(k + 1) / k))` (`k ≥ 2`).
- `Papers.arxiv_2210_02301.tendsto_isAcyclic_binomialRandom`: a.a.s. acyclicity when
  `p = o(n ^ (-(k + 1) / k))` (`k ≥ 2`).
- `Papers.arxiv_2210_02301.isolatedCopyCount`,
  `Papers.arxiv_2210_02301.isolatedCopyCount_def`: count of isolated `H`-copies on `r`-subsets.
- `Papers.arxiv_2210_02301.integral_isolatedCopyCount_eq`,
  `Papers.arxiv_2210_02301.variance_isolatedCopyCount_le`: exact expectation and second-moment
  variance bound for connected `H`.
- `Papers.arxiv_2210_02301.tendsto_chebyshev_isolatedCopyCount`: expectation order
  `Θ(n ^ r * p(n) ^ (r - 1))` and a.a.s. Chebyshev concentration for isolated `r`-vertex trees
  (`2 ≤ r ≤ k`).

## Source correspondence

- `main.tex` (`arXiv:2210.02301`), Section 4.1 (lines 695–701)
  and Section 4.4 (lines 1031–1033).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02301

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped Asymptotics Finset ProbabilityTheory Topology unitInterval

private lemma tendsto_probReal_one_of_compl_zero {p : ℕ → unitInterval}
    (P : ∀ n : ℕ, Set (SimpleGraph (Fin n)))
    (hbad : Tendsto (fun n ↦ (G(Fin n, p n)).real (P n)ᶜ) Filter.atTop (nhds 0)) :
    Tendsto (fun n ↦ (G(Fin n, p n)).real (P n)) Filter.atTop (nhds 1) := by
  have hcompl (n : ℕ) : (G(Fin n, p n)).real (P n) = 1 - (G(Fin n, p n)).real (P n)ᶜ := by
    linarith [probReal_compl_eq_one_sub (μ := G(Fin n, p n)) (Set.toFinite (P n)).measurableSet]
  simp_rw [hcompl]; simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hbad

/-! ### 1. Connected Induced Spanning Trees and Subcritical Component Bounds -/

section SubcriticalComponents

private lemma connected_exists_set_ncard_eq :
    ∀ (d : ℕ) {W : Type*} [Finite W] {C : SimpleGraph W},
      C.Connected → ∀ {r : ℕ}, 1 ≤ r → r + d = Nat.card W →
        ∃ S : Set W, S.ncard = r ∧ (C.induce S).Connected
  | 0, W, _, C, hC, r, _hr1, hrd =>
    ⟨Set.univ, by simpa [Set.ncard_univ] using hrd.symm,
      (SimpleGraph.induceUnivIso C).connected_iff.mpr hC⟩
  | d + 1, W, _, C, hC, r, hr1, hrd => by
    have : Nontrivial W := Finite.one_lt_card_iff_nontrivial.mp (by omega : 1 < Nat.card W)
    obtain ⟨v, hv⟩ := hC.exists_connected_induce_compl_singleton_of_finite_nontrivial
    have hcompl_card : Nat.card ({v}ᶜ : Set W) + 1 = Nat.card W := by
      classical
      have h := Set.ncard_compl_add_ncard ({v} : Set W)
      rwa [Set.ncard_singleton, ← Nat.card_coe_set_eq] at h
    obtain ⟨S', hS'_card, hS'_conn⟩ := connected_exists_set_ncard_eq d hv hr1 (by omega)
    let φ : (C.induce ({v}ᶜ : Set W)).induce S' ≃g C.induce (Subtype.val '' S') :=
      { toEquiv := Equiv.Set.image Subtype.val S' Subtype.val_injective, map_rel_iff' := Iff.rfl }
    exact ⟨Subtype.val '' S', hS'_card ▸ Set.ncard_image_of_injective S' Subtype.val_injective,
      φ.connected_iff.mp hS'_conn⟩

/-- Every finite connected graph `C` on at least `r ≥ 1` vertices contains an `r`-element vertex
subset `S` supporting a spanning tree `T ≤ C.induce S`. -/
theorem connected_exists_tree_card_eq {W : Type*} [Finite W] {C : SimpleGraph W}
    (hC : C.Connected) {r : ℕ} (hr1 : 1 ≤ r) (hrW : r ≤ Nat.card W) :
    ∃ (S : Finset W) (T : SimpleGraph S), S.card = r ∧ T.IsTree ∧ T ≤ C.induce S := by
  classical
  obtain ⟨Sset, hSset_card, hSset_conn⟩ :=
    connected_exists_set_ncard_eq (Nat.card W - r) hC hr1 (Nat.add_sub_of_le hrW)
  let S : Finset W := Sset.toFinite.toFinset
  have hS_coe : (S : Set W) = Sset := Sset.toFinite.coe_toFinset
  obtain ⟨T, hT_le, hT_tree⟩ := (hS_coe.symm ▸ hSset_conn).exists_isTree_le
  exact ⟨S, T, by rw [← Set.ncard_coe_finset, hS_coe, hSset_card], hT_tree, hT_le⟩

private lemma ncard_edgeSet_spanningCoe {V : Type*} {S : Set V} (H₀ : SimpleGraph S) :
    H₀.spanningCoe.edgeSet.ncard = H₀.edgeSet.ncard := by
  rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ (Function.Embedding.injective _)]

private lemma spanningCoe_le_of_le_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    {H₀ : SimpleGraph S} (h : H₀ ≤ G.induce S) : H₀.spanningCoe ≤ G := by
  rintro _ _ huv; rw [SimpleGraph.map_adj] at huv
  rcases huv with ⟨a, b, hab, rfl, rfl⟩; exact h hab

private lemma binomialRandom_real_exists_spanningCoe_le (n r m : ℕ) (p : unitInterval) :
    (G(Fin n, p)).real
        {G : SimpleGraph (Fin n) | ∃ S : Finset (Fin n), S.card = r ∧
          ∃ H₀ : SimpleGraph (S : Set (Fin n)), H₀.edgeSet.ncard = m ∧ H₀.spanningCoe ≤ G} ≤
      (2 ^ (r.choose 2) : ℝ) * (n : ℝ) ^ r * (p : ℝ) ^ m := by
  classical
  let P := (Finset.univ : Finset (Fin n)).powersetCard r
  let F (S : Finset (Fin n)) := (Finset.univ : Finset (SimpleGraph (S : Set (Fin n)))).filter
    fun H₀ ↦ H₀.edgeSet.ncard = m
  have hsub : {G : SimpleGraph (Fin n) | ∃ S : Finset (Fin n), S.card = r ∧
      ∃ H₀ : SimpleGraph (S : Set (Fin n)), H₀.edgeSet.ncard = m ∧ H₀.spanningCoe ≤ G} ⊆
      ⋃ S ∈ P, ⋃ H₀ ∈ F S, {G : SimpleGraph (Fin n) | H₀.spanningCoe ≤ G} := by
    rintro G ⟨S, hS, H₀, hm, hle⟩
    exact Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩)
      (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩) hle)
  have hsingle : ∀ S ∈ P,
      (∑ H₀ ∈ F S, (G(Fin n, p)).real {G : SimpleGraph (Fin n) | H₀.spanningCoe ≤ G}) ≤
        (2 ^ (r.choose 2) : ℝ) * (p : ℝ) ^ m := fun S hS ↦ by
    have hSr : Fintype.card (S : Set (Fin n)) = r := by
      simpa [Fintype.card_coe] using (Finset.mem_powersetCard.mp hS).2
    have hsum_eq : (∑ H₀ ∈ F S, (G(Fin n, p)).real {G | H₀.spanningCoe ≤ G}) =
        ((F S).card : ℝ) * (p : ℝ) ^ m := by
      rw [← nsmul_eq_mul]; refine Finset.sum_eq_card_nsmul fun H₀ hH₀ ↦ ?_
      rw [SimpleGraph.binomialRandom_real_le p (Set.toFinite _), ncard_edgeSet_spanningCoe,
        (Finset.mem_filter.mp hH₀).2]
    have hcard_le : (F S).card ≤ 2 ^ (r.choose 2) := (Finset.card_filter_le _ _).trans_eq <| by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, SimpleGraph.natCard_simpleGraph, hSr]
    exact hsum_eq ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (pow_nonneg p.2.1 m)
  have hP : (P.card : ℝ) ≤ (n : ℝ) ^ r := by
    exact_mod_cast (by simpa [P, Finset.card_powersetCard] using Nat.choose_le_pow n r)
  calc (G(Fin n, p)).real _
      ≤ ∑ S ∈ P, ∑ H₀ ∈ F S, (G(Fin n, p)).real {G | H₀.spanningCoe ≤ G} :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans <|
          (measureReal_biUnion_finset_le P _).trans <|
            Finset.sum_le_sum fun S _ ↦ measureReal_biUnion_finset_le (F S) _
    _ ≤ ∑ _S ∈ P, (2 ^ (r.choose 2) : ℝ) * (p : ℝ) ^ m := Finset.sum_le_sum hsingle
    _ ≤ (n : ℝ) ^ r * ((2 ^ (r.choose 2) : ℝ) * (p : ℝ) ^ m) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hP (mul_nonneg (by positivity) (pow_nonneg p.2.1 m))
    _ = (2 ^ (r.choose 2) : ℝ) * (n : ℝ) ^ r * (p : ℝ) ^ m := by ring

private lemma tendsto_rpow_mul_p_zero {k : ℕ} (hk : 2 ≤ k) {p : ℕ → unitInterval}
    (hp : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-((k + 1 : ℝ) / k)))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (k + 1) * (p n : ℝ) ^ k) Filter.atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop (nhds 0) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((k + 1 : ℝ) / k) * (p n : ℝ))
      Filter.atTop (nhds 0) := by
    refine hp.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    rw [div_eq_mul_inv, ← Real.rpow_neg (by exact_mod_cast (by omega : 0 ≤ n)), neg_neg, mul_comm]
  refine ⟨?_, ?_⟩
  · have hpow := hbase.pow k; rw [zero_pow (by omega : k ≠ 0)] at hpow
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    have hn : (0 : ℝ) ≤ n := by exact_mod_cast (by omega : 0 ≤ n)
    rw [mul_pow, ← Real.rpow_natCast (n : ℝ) (k + 1),
      ← Real.rpow_natCast ((n : ℝ) ^ ((k + 1 : ℝ) / k)) k, ← Real.rpow_mul hn,
      div_mul_cancel₀ _ hk_pos.ne', Nat.cast_add, Nat.cast_one]
  · refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n) (p n).2.1)
      ?_ hbase
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    refine mul_le_mul_of_nonneg_right ?_ (p n).2.1
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hn1 : (1 : ℝ) ≤ n) ((one_le_div hk_pos).mpr (by linarith))

/-- **Subcritical component-size bound**: when `p = o(n ^ (-(k + 1) / k))` (`k ≥ 2`),
asymptotically almost surely every connected component of `G(Fin n, p n)` has at most `k`
vertices. -/
theorem tendsto_forall_connectedComponent_ncard_le_binomialRandom {k : ℕ} (hk : 2 ≤ k)
    {p : ℕ → unitInterval}
    (hp : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-((k + 1 : ℝ) / k)))) :
    Filter.Tendsto
      (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) | ∀ c : G.ConnectedComponent, c.supp.ncard ≤ k})
      Filter.atTop (nhds 1) := by
  refine tendsto_probReal_one_of_compl_zero _ ?_
  have hlim : Tendsto (fun n : ℕ ↦ (2 ^ ((k + 1).choose 2) : ℝ) *
      ((n : ℝ) ^ (k + 1) * (p n : ℝ) ^ k)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 ^ ((k + 1).choose 2) : ℝ))).mul
      (tendsto_rpow_mul_p_zero hk hp).1
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun n ↦ ?_) hlim
  have hsub : ({G : SimpleGraph (Fin n) | ∀ c : G.ConnectedComponent, c.supp.ncard ≤ k} :
        Set (SimpleGraph (Fin n)))ᶜ ⊆
      {G : SimpleGraph (Fin n) | ∃ S : Finset (Fin n), S.card = k + 1 ∧
        ∃ H₀ : SimpleGraph (S : Set (Fin n)), H₀.edgeSet.ncard = k ∧ H₀.spanningCoe ≤ G} := by
    intro G hG; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hG
    obtain ⟨c, hc⟩ := hG
    obtain ⟨S', T', hS', hT', hT'le⟩ := connected_exists_tree_card_eq c.connected_toSimpleGraph
      (r := k + 1) (by omega) (by rw [← c.ncard_supp]; exact Nat.succ_le_of_lt hc)
    classical
    let S : Finset (Fin n) := S'.image Subtype.val
    let f : (S' : Set c) ↪ (S : Set (Fin n)) :=
      ⟨fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ x.2)⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : (S : Set (Fin n)) ↦ z.1) h))⟩
    refine ⟨S, by rw [Finset.card_image_of_injective _ Subtype.val_injective, hS'], T'.map f, ?_,
      spanningCoe_le_of_le_induce ?_⟩
    · have heq := hT'.ncard_edgeSet_add_one
      rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ f.sym2Map.injective]
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, hS'] at heq; omega
    · rintro v w hvw
      obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj f T' v w).mp hvw
      exact (c.toSimpleGraph_adj _ _).mp (hT'le hab)
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (by simpa only [mul_assoc] using binomialRandom_real_exists_spanningCoe_le n (k + 1) k (p n))

/-- **Subcritical acyclicity**: when `p = o(n ^ (-(k + 1) / k))` (`k ≥ 2`), asymptotically almost
surely `G(Fin n, p n)` is acyclic (a forest). -/
theorem tendsto_isAcyclic_binomialRandom {k : ℕ} (hk : 2 ≤ k) {p : ℕ → unitInterval}
    (hp : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-((k + 1 : ℝ) / k)))) :
    Filter.Tendsto
      (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) | G.IsAcyclic})
      Filter.atTop (nhds 1) := by
  refine tendsto_probReal_one_of_compl_zero (fun n ↦ {G : SimpleGraph (Fin n) | G.IsAcyclic}) ?_
  have hcomp_bad : Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
      ({G : SimpleGraph (Fin n) | ∀ c : G.ConnectedComponent, c.supp.ncard ≤ k} :
        Set (SimpleGraph (Fin n)))ᶜ) Filter.atTop (nhds 0) := by
    have h1 := tendsto_forall_connectedComponent_ncard_le_binomialRandom hk hp
    simp_rw [fun n ↦ probReal_compl_eq_one_sub (μ := G(Fin n, p n))
      (s := {G | ∀ c : G.ConnectedComponent, c.supp.ncard ≤ k}) (Set.toFinite _).measurableSet]
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hnp := (tendsto_rpow_mul_p_zero hk hp).2
  have hsum_lim : Tendsto
      (fun n : ℕ ↦ ∑ r ∈ Finset.Icc 3 k, (2 ^ (r.choose 2) : ℝ) * ((n : ℝ) * (p n : ℝ)) ^ r)
      Filter.atTop (nhds 0) := by
    have hterm : ∀ r ∈ Finset.Icc 3 k,
        Tendsto (fun n : ℕ ↦ (2 ^ (r.choose 2) : ℝ) * ((n : ℝ) * (p n : ℝ)) ^ r)
          Filter.atTop (nhds 0) := fun r hr ↦ by
      simpa only [zero_pow (by have := (Finset.mem_Icc.mp hr).1; omega : r ≠ 0), mul_zero] using
        (tendsto_const_nhds (x := (2 ^ (r.choose 2) : ℝ))).mul (hnp.pow r)
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.Icc 3 k) hterm
  have hcyc_small : Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
      {G : SimpleGraph (Fin n) | (∀ c : G.ConnectedComponent, c.supp.ncard ≤ k) ∧ ¬ G.IsAcyclic})
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun n ↦ ?_) hsum_lim
    let E (r : ℕ) : Set (SimpleGraph (Fin n)) :=
      {G : SimpleGraph (Fin n) | ∃ S : Finset (Fin n), S.card = r ∧
        ∃ H₀ : SimpleGraph (S : Set (Fin n)), H₀.edgeSet.ncard = r ∧ H₀.spanningCoe ≤ G}
    have hsub : {G : SimpleGraph (Fin n) |
        (∀ c : G.ConnectedComponent, c.supp.ncard ≤ k) ∧ ¬ G.IsAcyclic} ⊆
        ⋃ r ∈ Finset.Icc 3 k, E r := by
      rintro G ⟨hsize, hnot⟩
      obtain ⟨v, w, hw⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hnot
      let c := G.connectedComponentMk v
      have hc_not_acyc : ¬ c.toSimpleGraph.IsAcyclic := fun hacyc ↦ by
        let w' := w.induce c.supp fun x hx ↦
          (c.mem_supp_iff _).mpr (ConnectedComponent.sound
            (w.reachable_of_mem_support hx w.start_mem_support))
        have hw' : w'.IsCycle := Walk.IsCycle.of_map (f := (Embedding.induce c.supp).toHom)
          (by simpa [w', Walk.map_induce] using hw)
        exact (SimpleGraph.isAcyclic_iff_forall_not_isCycle.mp hacyc) _ hw'
      have hc_card3 : 3 ≤ Nat.card c := by
        have hgt : ¬ ENat.card c ≤ 2 :=
          fun hle ↦ hc_not_acyc (SimpleGraph.IsAcyclic.of_card_le_two hle)
        rw [ENat.card_eq_coe_natCard] at hgt
        exact_mod_cast (ENat.natCast_lt_natCast.mp (lt_of_not_ge hgt))
      have hc_edges : Nat.card c ≤ Nat.card c.toSimpleGraph.edgeSet := by
        have hle1 := c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
        have hne1 : Nat.card c.toSimpleGraph.edgeSet + 1 ≠ Nat.card c := fun heq ↦
          hc_not_acyc (SimpleGraph.isTree_iff_connected_and_card.mpr
            ⟨c.connected_toSimpleGraph, heq⟩).isAcyclic
        omega
      classical
      let S : Finset (Fin n) := c.supp.toFinite.toFinset
      have hS_coe : (S : Set (Fin n)) = c.supp := c.supp.toFinite.coe_toFinset
      have hS_card : S.card = Nat.card c := by rw [← Set.ncard_coe_finset, hS_coe, c.ncard_supp]
      let φ : G.induce (S : Set (Fin n)) ≃g c.toSimpleGraph :=
        { toEquiv := Equiv.subtypeEquivRight fun x ↦ by rw [hS_coe, c.mem_supp_iff]; rfl
          map_rel_iff' := Iff.rfl }
      have hGS_edges : S.card ≤ (G.induce (S : Set (Fin n))).edgeFinset.card := by
        rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card,
          Nat.card_congr φ.mapEdgeSet, hS_card]
        exact hc_edges
      obtain ⟨F, hF_sub, hF_card⟩ := Finset.exists_subset_card_eq hGS_edges
      have hF_disj : Disjoint (F : Set (Sym2 (S : Set (Fin n)))) Sym2.diagSet :=
        Set.disjoint_left.mpr fun _ hx ↦
          (G.induce (S : Set (Fin n))).not_isDiag_of_mem_edgeSet
            (SimpleGraph.mem_edgeFinset.mp (hF_sub hx))
      exact Set.mem_biUnion (Finset.mem_Icc.mpr
          ⟨hS_card ▸ hc_card3, hS_card ▸ (by rw [← c.ncard_supp]; exact hsize c)⟩)
        ⟨S, rfl, SimpleGraph.fromEdgeSet (F : Set (Sym2 _)),
          by simp only [SimpleGraph.edgeSet_fromEdgeSet, hF_disj.sdiff_eq_left,
            Set.ncard_coe_finset, hF_card],
          spanningCoe_le_of_le_induce (by
            rw [← SimpleGraph.edgeSet_subset_edgeSet, SimpleGraph.edgeSet_fromEdgeSet,
              hF_disj.sdiff_eq_left]
            exact fun _ hx ↦ SimpleGraph.mem_edgeFinset.mp (hF_sub hx))⟩
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le (Finset.Icc 3 k) E).trans (Finset.sum_le_sum fun r _ ↦ ?_))
    simpa only [mul_pow, mul_assoc] using binomialRandom_real_exists_spanningCoe_le n r r (p n)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun n ↦ ?_) (by simpa only [add_zero] using hcomp_bad.add hcyc_small)
  exact (measureReal_mono (fun G hG ↦ by
    by_cases h : ∀ c : G.ConnectedComponent, c.supp.ncard ≤ k
    · exact Or.inr ⟨h, hG⟩
    · exact Or.inl h) (measure_ne_top (G(Fin n, p n)) _)).trans (measureReal_union_le _ _)

end SubcriticalComponents

/-! ### 2. Isolated Subgraph Counts, Exact Mean, and Second-Moment Variance Bound -/

section IsolatedCopies

/-- Number of `r`-element subsets `S : Finset V` on which `G` induces a graph isomorphic to `H`
with no edges crossing between `S` and `Sᶜ`. -/
noncomputable def isolatedCopyCount {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (H : SimpleGraph (Fin r)) (G : SimpleGraph V) : ℕ := by
  classical
  exact ((Finset.univ.powersetCard r).filter fun S : Finset V ↦
    Nonempty (G.induce (S : Set V) ≃g H) ∧
      Disjoint ((⊤ : SimpleGraph V).between (S : Set V) ((Sᶜ : Finset V) : Set V)).edgeSet
        G.edgeSet).card

/-- Definitional `Set.ncard` characterization of `isolatedCopyCount`. -/
theorem isolatedCopyCount_def {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (H : SimpleGraph (Fin r)) (G : SimpleGraph V) :
    isolatedCopyCount H G =
      {S : Finset V | S.card = r ∧ Nonempty (G.induce (S : Set V) ≃g H) ∧
        Disjoint ((⊤ : SimpleGraph V).between (S : Set V) (S : Set V)ᶜ).edgeSet
          G.edgeSet}.ncard := by
  classical
  rw [isolatedCopyCount, ← Set.ncard_coe_finset]
  congr 1; ext S; simp [Finset.mem_powersetCard, Finset.coe_compl]

private def isolatedCopyEvent {V : Type*} {r : ℕ} (H : SimpleGraph (Fin r)) (S : Finset V) :
    Set (SimpleGraph V) :=
  {G : SimpleGraph V | Nonempty (G.induce (S : Set V) ≃g H) ∧
    Disjoint ((⊤ : SimpleGraph V).between (S : Set V) (S : Set V)ᶜ).edgeSet G.edgeSet}

private lemma isolatedCopyCount_eq_sum_indicator {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (H : SimpleGraph (Fin r)) (G : SimpleGraph V) :
    (isolatedCopyCount H G : ℝ) =
      ∑ S ∈ (Finset.univ : Finset V).powersetCard r,
        (isolatedCopyEvent H S).indicator (1 : SimpleGraph V → ℝ) G := by
  classical
  rw [isolatedCopyCount, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [isolatedCopyEvent, Set.mem_ofPred_eq, Set.indicator_apply, Pi.one_apply,
    Finset.coe_compl, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private noncomputable def isoGraphFinset (W : Type*) [Fintype W] {r : ℕ}
    (H : SimpleGraph (Fin r)) : Finset (SimpleGraph W) := by
  classical
  exact (Finset.univ : Finset (SimpleGraph W)).filter fun G₀ ↦ Nonempty (G₀ ≃g H)

private lemma mem_isoGraphFinset {W : Type*} [Fintype W] {r : ℕ} (H : SimpleGraph (Fin r))
    (G₀ : SimpleGraph W) : G₀ ∈ isoGraphFinset W H ↔ Nonempty (G₀ ≃g H) := by
  classical
  simp [isoGraphFinset]

private lemma card_isoGraphFinset_eq {W : Type*} [Fintype W] {r : ℕ}
    (H : SimpleGraph (Fin r)) (hW : Fintype.card W = r) :
    (isoGraphFinset W H).card = Nat.card {G₀ : SimpleGraph (Fin r) // Nonempty (G₀ ≃g H)} := by
  classical
  have hcard_r : (isoGraphFinset (Fin r) H).card =
      Nat.card {G₀ : SimpleGraph (Fin r) // Nonempty (G₀ ≃g H)} := by
    have hset : (isoGraphFinset (Fin r) H : Set (SimpleGraph (Fin r))) =
        {G₀ : SimpleGraph (Fin r) | Nonempty (G₀ ≃g H)} := by ext G₀; simp [mem_isoGraphFinset]
    rw [← Set.ncard_coe_finset, hset, ← Nat.card_coe_set_eq]
    exact Nat.card_congr ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← hcard_r]
  let e : W ≃ Fin r := Fintype.equivFinOfCardEq hW
  refine Finset.card_bij (fun G₀ _ ↦ G₀.comap e.symm) ?_ ?_ ?_
  · intro G₀ hG₀; obtain ⟨φ⟩ := (mem_isoGraphFinset H G₀).mp hG₀
    exact (mem_isoGraphFinset H _).mpr ⟨(Iso.comap e.symm G₀).trans φ⟩
  · intro G₁ _ G₂ _ h; ext u v
    simpa only [SimpleGraph.comap_adj, e.symm_apply_apply] using
      iff_of_eq (congr_fun₂ (SimpleGraph.ext_iff.mp h) (e u) (e v))
  · intro G₁ hG₁; obtain ⟨φ⟩ := (mem_isoGraphFinset H G₁).mp hG₁
    refine ⟨G₁.comap e, (mem_isoGraphFinset H _).mpr ⟨(Iso.comap e G₁).trans φ⟩, ?_⟩
    ext u v; simp only [SimpleGraph.comap_adj, e.apply_symm_apply]

private lemma ncard_edgeSet_top_between {V : Type*} {s t : Set V} (hdisj : Disjoint s t) :
    ((⊤ : SimpleGraph V).between s t).edgeSet.ncard = s.ncard * t.ncard := by
  let f : s × t → Sym2 V := fun p ↦ s(p.1.1, p.2.1)
  have hf_inj : Function.Injective f := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; simp only [f, Sym2.eq_iff] at h
    rcases h with ⟨ha, hb⟩ | ⟨hab, _⟩
    · exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    · exact (Set.disjoint_left.mp hdisj a₁.2 (hab ▸ b₂.2)).elim
  have hrange : Set.range f = ((⊤ : SimpleGraph V).between s t).edgeSet := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [Set.mem_range, mem_edgeSet, between_adj, top_adj, Prod.exists, Subtype.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, b, hb, hab⟩
      have hne : a ≠ b := fun h ↦ Set.disjoint_left.mp hdisj ha (h ▸ hb)
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hne, Or.inl ⟨ha, hb⟩⟩
      · exact ⟨hne.symm, Or.inr ⟨hb, ha⟩⟩
    · rintro ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · exact ⟨u, hu, v, hv, rfl⟩
      · exact ⟨v, hv, u, hu, Sym2.eq_swap⟩
  rw [← hrange, Set.ncard_range_of_injective hf_inj, ← Nat.card_coe_set_eq,
    Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq]

private lemma ncard_edgeSet_sdiff_top {W : Type*} [Fintype W] (G₀ : SimpleGraph W) :
    ((⊤ : SimpleGraph W) \ G₀).edgeSet.ncard = (Fintype.card W).choose 2 - G₀.edgeSet.ncard := by
  classical
  have hdisj : Disjoint G₀.edgeSet ((⊤ : SimpleGraph W) \ G₀).edgeSet := by
    rw [SimpleGraph.edgeSet_sdiff]; exact disjoint_sdiff_self_right
  have hunion :
      G₀.edgeSet ∪ ((⊤ : SimpleGraph W) \ G₀).edgeSet = (⊤ : SimpleGraph W).edgeSet := by
    rw [SimpleGraph.edgeSet_sdiff]
    exact Set.union_sdiff_cancel fun e he ↦
      SimpleGraph.edgeSet_top (V := W) ▸ G₀.not_isDiag_of_mem_edgeSet he
  have hsum := Set.ncard_union_eq hdisj (Set.toFinite G₀.edgeSet) (Set.toFinite _)
  rw [hunion, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at hsum; omega

private lemma induce_eq_and_disjoint_between_iff {V : Type*} (S : Set V)
    (G₀ : SimpleGraph S) (G : SimpleGraph V) :
    (G.induce S = G₀ ∧ Disjoint ((⊤ : SimpleGraph V).between S Sᶜ).edgeSet G.edgeSet) ↔
      (G₀.spanningCoe ≤ G ∧
        Disjoint (((⊤ : SimpleGraph S) \ G₀).spanningCoe ⊔
          (⊤ : SimpleGraph V).between S Sᶜ).edgeSet G.edgeSet) := by
  constructor
  · rintro ⟨rfl, hdisj⟩
    refine ⟨SimpleGraph.spanningCoe_induce_le G S, ?_⟩
    rw [SimpleGraph.edgeSet_sup, Set.disjoint_union_left]
    refine ⟨Set.disjoint_left.mpr fun e he_compl heG ↦ ?_, hdisj⟩
    rw [SimpleGraph.edgeSet_map] at he_compl
    rcases he_compl with ⟨e', he', rfl⟩
    induction e' using Sym2.ind with | _ a b =>
    simp only [mem_edgeSet, sdiff_adj, top_adj, induce_adj] at he'; exact he'.2 heG
  · rintro ⟨hle, hdisj⟩
    rw [SimpleGraph.edgeSet_sup, Set.disjoint_union_left] at hdisj
    refine ⟨?_, hdisj.2⟩; ext a b; refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
    · by_contra hnot
      have hmem : s(a.1, b.1) ∈ (((⊤ : SimpleGraph S) \ G₀).spanningCoe).edgeSet :=
        (SimpleGraph.edgeSet_map _ _).symm ▸
          ⟨s(a, b), ⟨(G.induce S).ne_of_adj hadj, hnot⟩, rfl⟩
      exact Set.disjoint_left.mp hdisj.1 hmem hadj
    · exact hle ((SimpleGraph.map_adj _ G₀ _ _).mpr ⟨a, b, hadj, rfl, rfl⟩)

private lemma disjoint_spanningCoe_of_disjoint_sets {V : Type*} {S T : Set V}
    (hdisj : Disjoint S T) (A : SimpleGraph S) (B : SimpleGraph T) :
    Disjoint A.spanningCoe.edgeSet B.spanningCoe.edgeSet := by
  rw [Set.disjoint_left]; intro e heA heB; rw [SimpleGraph.edgeSet_map] at heA heB
  rcases heA with ⟨e₁, _, rfl⟩; rcases heB with ⟨e₂, _, heq⟩
  induction e₁ using Sym2.ind with | _ a b => induction e₂ using Sym2.ind with | _ c d =>
  simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Function.Embedding.coe_subtype,
    Sym2.eq_iff] at heq
  rcases heq with ⟨hac, _⟩ | ⟨_, had⟩
  · exact Set.disjoint_left.mp hdisj a.2 (show (a : V) ∈ T from hac ▸ c.2)
  · exact Set.disjoint_left.mp hdisj a.2 (show (a : V) ∈ T from had ▸ d.2)

private lemma disjoint_spanningCoe_between {V : Type*} {S A : Set V}
    (hSA : S ⊆ A ∨ Disjoint S A) (G₀ : SimpleGraph S) :
    Disjoint G₀.spanningCoe.edgeSet ((⊤ : SimpleGraph V).between A Aᶜ).edgeSet := by
  rw [Set.disjoint_left]; intro e heA heB; rw [SimpleGraph.edgeSet_map] at heA
  rcases heA with ⟨e', _, rfl⟩
  induction e' using Sym2.ind with | _ a b =>
  simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, mem_edgeSet, between_adj] at heB
  rcases hSA with hsub | hdisj
  · rcases heB.2 with ⟨_, hb⟩ | ⟨ha, _⟩ <;> [exact hb (hsub b.2); exact ha (hsub a.2)]
  · rcases heB.2 with ⟨ha, _⟩ | ⟨_, hb⟩ <;>
      [exact Set.disjoint_left.mp hdisj a.2 ha; exact Set.disjoint_left.mp hdisj b.2 hb]

private lemma disjoint_spanningCoe_compl {V : Type*} (S : Set V) (G₀ : SimpleGraph S) :
    Disjoint G₀.spanningCoe.edgeSet
      (((⊤ : SimpleGraph S) \ G₀).spanningCoe ⊔ (⊤ : SimpleGraph V).between S Sᶜ).edgeSet := by
  rw [SimpleGraph.edgeSet_sup, Set.disjoint_union_right]
  refine ⟨Set.disjoint_left.mpr fun e he1 he2 ↦ ?_,
    disjoint_spanningCoe_between (Or.inl Set.Subset.rfl) G₀⟩
  rw [SimpleGraph.edgeSet_map] at he1 he2
  rcases he1 with ⟨e₁, he₁, rfl⟩; rcases he2 with ⟨e₂, he₂, heq⟩
  have he_eq := (Sym2.map.injective (Subtype.val_injective (p := (· ∈ S)))) heq
  subst he_eq; induction e₂ using Sym2.ind with | _ a b => exact he₂.2 he₁

private def exactInduceEvent {V : Type*} (S : Set V) (G₀ : SimpleGraph S) :
    Set (SimpleGraph V) :=
  {G : SimpleGraph V |
    G.induce S = G₀ ∧ Disjoint ((⊤ : SimpleGraph V).between S Sᶜ).edgeSet G.edgeSet}

private lemma binomialRandom_real_isolatedCopyEvent {n r : ℕ} {H : SimpleGraph (Fin r)}
    {p : unitInterval} {S : Finset (Fin n)} (hS : S.card = r) :
    (G(Fin n, p)).real (isolatedCopyEvent H S) =
      (Nat.card {G₀ : SimpleGraph (Fin r) // Nonempty (G₀ ≃g H)} : ℝ) *
        (p : ℝ) ^ H.edgeSet.ncard *
        (1 - (p : ℝ)) ^ (r.choose 2 - H.edgeSet.ncard + r * (n - r)) := by
  classical
  let U : Set (Fin n) := (S : Set (Fin n))
  have heq : isolatedCopyEvent H S = ⋃ G₀ ∈ isoGraphFinset U H, exactInduceEvent U G₀ := by
    ext G; simp only [isolatedCopyEvent, exactInduceEvent, Set.mem_ofPred_eq, Set.mem_iUnion,
      mem_isoGraphFinset, exists_prop, U]
    exact ⟨fun ⟨hiso, hdisj⟩ ↦ ⟨G.induce _, hiso, rfl, hdisj⟩,
      fun ⟨_, hiso, hG, hdisj⟩ ↦ ⟨hG ▸ hiso, hdisj⟩⟩
  have hdisj : Set.PairwiseDisjoint (isoGraphFinset U H : Set (SimpleGraph U))
      (exactInduceEvent U) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hG₁ hG₂ ↦ hne (hG₁.1.symm.trans hG₂.1)
  rw [heq, measureReal_biUnion_finset hdisj (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  have hU_card : Fintype.card U = r := by simpa [U, Fintype.card_coe] using hS
  have hcompl_card : (Uᶜ : Set (Fin n)).ncard = n - r := by
    have h := Set.ncard_compl U; rw [Set.ncard_coe_finset, hS, Nat.card_fin] at h; omega
  have hterm : ∀ G₀ ∈ isoGraphFinset U H,
      (G(Fin n, p)).real (exactInduceEvent U G₀) =
        (p : ℝ) ^ H.edgeSet.ncard *
          (1 - (p : ℝ)) ^ (r.choose 2 - H.edgeSet.ncard + r * (n - r)) := fun G₀ hG₀ ↦ by
    obtain ⟨φ⟩ := (mem_isoGraphFinset H G₀).mp hG₀
    have hG₀_edges : G₀.edgeSet.ncard = H.edgeSet.ncard := by
      rw [← Nat.card_coe_set_eq, Nat.card_congr φ.mapEdgeSet, Nat.card_coe_set_eq]
    have hE_eq : exactInduceEvent U G₀ = {G : SimpleGraph (Fin n) | G₀.spanningCoe ≤ G ∧
        Disjoint (((⊤ : SimpleGraph U) \ G₀).spanningCoe ⊔
          (⊤ : SimpleGraph (Fin n)).between U Uᶜ).edgeSet G.edgeSet} :=
      Set.ext fun G ↦ induce_eq_and_disjoint_between_iff U G₀ G
    rw [hE_eq, SimpleGraph.binomialRandom_real_le_inter_disjoint p (Set.toFinite _)
      (Set.toFinite _) (disjoint_spanningCoe_compl U G₀), ncard_edgeSet_spanningCoe, hG₀_edges]
    congr 2
    rw [SimpleGraph.edgeSet_sup,
      Set.ncard_union_eq (disjoint_spanningCoe_between (Or.inl Set.Subset.rfl) _)
        (Set.toFinite _) (Set.toFinite _), ncard_edgeSet_spanningCoe, ncard_edgeSet_sdiff_top,
      hU_card, hG₀_edges, ncard_edgeSet_top_between disjoint_compl_right, Set.ncard_coe_finset,
      hS, hcompl_card]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    card_isoGraphFinset_eq H hU_card, mul_assoc]

/-- Exact expected number of isolated `H`-copies in `G(Fin n, p)`. -/
theorem integral_isolatedCopyCount_eq (n r : ℕ) (H : SimpleGraph (Fin r)) (p : unitInterval) :
    ∫ G, (isolatedCopyCount H G : ℝ) ∂G(Fin n, p) =
      (n.choose r : ℝ) * (Nat.card {G₀ : SimpleGraph (Fin r) // Nonempty (G₀ ≃g H)} : ℝ) *
        (p : ℝ) ^ H.edgeSet.ncard *
        (1 - (p : ℝ)) ^ (r.choose 2 - H.edgeSet.ncard + r * (n - r)) := by
  classical
  simp_rw [isolatedCopyCount_eq_sum_indicator]
  rw [ProbabilityTheory.integral_sum_indicator_one _ _ _
    (fun _ _ ↦ (Set.toFinite _).measurableSet),
    Finset.sum_congr rfl fun _ hS ↦
      binomialRandom_real_isolatedCopyEvent (Finset.mem_powersetCard.mp hS).2,
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma isolatedCopyEvent_inter_eq_empty_of_not_disjoint {V : Type*} {r : ℕ}
    {H : SimpleGraph (Fin r)} (hH : H.Connected) {S T : Finset V} (hS : S.card = r)
    (hT : T.card = r) (hne : S ≠ T) (hndisj : ¬ Disjoint S T) :
    isolatedCopyEvent H S ∩ isolatedCopyEvent H T = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro G ⟨⟨⟨φS⟩, _⟩, ⟨_, hdisjT⟩⟩
  obtain ⟨x, hxS, hxT⟩ := Finset.not_disjoint_iff.mp hndisj
  have hsub : S ⊆ T := fun y hyS ↦ by
    obtain ⟨w⟩ := (φS.symm.connected_iff.mp hH) ⟨x, hxS⟩ ⟨y, hyS⟩
    have hwalk : ∀ {a b : (S : Set V)} (p : (G.induce (S : Set V)).Walk a b),
        a.1 ∈ T → b.1 ∈ T := fun p haT ↦ by
      induction p with
      | nil => exact haT
      | @cons a z _ hadj _ ih =>
        apply ih; by_contra hzT
        have he_bet : s(a.1, z.1) ∈
            ((⊤ : SimpleGraph V).between (T : Set V) (T : Set V)ᶜ).edgeSet := by
          rw [SimpleGraph.mem_edgeSet, SimpleGraph.between_adj]
          exact ⟨fun h ↦ hzT (h ▸ haT), Or.inl ⟨haT, hzT⟩⟩
        exact Set.disjoint_left.mp hdisjT he_bet hadj
    exact hwalk w hxT
  exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))

private lemma between_compl_inter_between_compl {V : Type*} {S T : Set V}
    (hdisj : Disjoint S T) :
    ((⊤ : SimpleGraph V).between S Sᶜ).edgeSet ∩ ((⊤ : SimpleGraph V).between T Tᶜ).edgeSet =
      ((⊤ : SimpleGraph V).between S T).edgeSet := by
  ext e; induction e using Sym2.ind with | _ u v =>
  simp only [Set.mem_inter_iff, mem_edgeSet, between_adj, top_adj]
  constructor
  · rintro ⟨⟨hne, ⟨huS, hvS⟩ | ⟨huS, hvS⟩⟩, ⟨_, ⟨huT, hvT⟩ | ⟨huT, hvT⟩⟩⟩
    · exact (Set.disjoint_left.mp hdisj huS huT).elim
    · exact ⟨hne, Or.inl ⟨huS, hvT⟩⟩
    · exact ⟨hne, Or.inr ⟨huT, hvS⟩⟩
    · exact (Set.disjoint_left.mp hdisj hvS hvT).elim
  · rintro ⟨hne, ⟨huS, hvT⟩ | ⟨huT, hvS⟩⟩
    · exact ⟨⟨hne, Or.inl ⟨huS, fun hvS ↦ Set.disjoint_left.mp hdisj hvS hvT⟩⟩,
        ⟨hne, Or.inr ⟨fun huT ↦ Set.disjoint_left.mp hdisj huS huT, hvT⟩⟩⟩
    · exact ⟨⟨hne, Or.inr ⟨fun huS ↦ Set.disjoint_left.mp hdisj huS huT, hvS⟩⟩,
        ⟨hne, Or.inl ⟨huT, fun hvT ↦ Set.disjoint_left.mp hdisj hvS hvT⟩⟩⟩

private lemma binomialRandom_real_isolatedCopyEvent_inter_disjoint {n r : ℕ}
    {H : SimpleGraph (Fin r)} {p : unitInterval} (hp : (p : ℝ) < 1)
    {S T : Finset (Fin n)} (hS : S.card = r) (hT : T.card = r) (hdisj : Disjoint S T) :
    (G(Fin n, p)).real (isolatedCopyEvent H S ∩ isolatedCopyEvent H T) =
      (1 - (p : ℝ)) ^ (-(r ^ 2 : ℤ)) *
        (G(Fin n, p)).real (isolatedCopyEvent H S) *
        (G(Fin n, p)).real (isolatedCopyEvent H T) := by
  classical
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp
  let U : Set (Fin n) := (S : Set (Fin n))
  let W : Set (Fin n) := (T : Set (Fin n))
  let P := isoGraphFinset U H ×ˢ isoGraphFinset W H
  have heq : isolatedCopyEvent H S ∩ isolatedCopyEvent H T =
      ⋃ q ∈ P, exactInduceEvent U q.1 ∩ exactInduceEvent W q.2 := by
    ext G; simp only [isolatedCopyEvent, exactInduceEvent, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iUnion, Finset.mem_product, mem_isoGraphFinset, exists_prop, Prod.exists, P, U, W]
    exact ⟨fun ⟨⟨hSi, hSd⟩, ⟨hTi, hTd⟩⟩ ↦ ⟨G.induce _, G.induce _, ⟨hSi, hTi⟩, ⟨rfl, hSd⟩,
        ⟨rfl, hTd⟩⟩,
      fun ⟨_, _, ⟨hSi, hTi⟩, ⟨hG₀, hSd⟩, ⟨hG₁, hTd⟩⟩ ↦ ⟨⟨hG₀ ▸ hSi, hSd⟩, ⟨hG₁ ▸ hTi, hTd⟩⟩⟩
  have hpair_disj : Set.PairwiseDisjoint (P : Set (SimpleGraph U × SimpleGraph W))
      (fun q ↦ exactInduceEvent U q.1 ∩ exactInduceEvent W q.2) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hG₁ hG₂ ↦
      hne (Prod.ext (hG₁.1.1.symm.trans hG₂.1.1) (hG₁.2.1.symm.trans hG₂.2.1))
  rw [heq, measureReal_biUnion_finset hpair_disj (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  have hdisj_set : Disjoint U W := Finset.disjoint_coe.mpr hdisj
  have hU_card : Fintype.card U = r := by simpa [U, Fintype.card_coe] using hS
  have hW_card : Fintype.card W = r := by simpa [W, Fintype.card_coe] using hT
  have hUc : (Uᶜ : Set (Fin n)).ncard = n - r := by
    have h := Set.ncard_compl U; rw [Set.ncard_coe_finset, hS, Nat.card_fin] at h; omega
  have hWc : (Wᶜ : Set (Fin n)).ncard = n - r := by
    have h := Set.ncard_compl W; rw [Set.ncard_coe_finset, hT, Nat.card_fin] at h; omega
  let eH : ℕ := H.edgeSet.ncard
  let target : ℝ := (1 - (p : ℝ)) ^ (-(r ^ 2 : ℤ)) *
    ((p : ℝ) ^ eH * (1 - (p : ℝ)) ^ (r.choose 2 - eH + r * (n - r))) ^ 2
  have hterm : ∀ q ∈ P, (G(Fin n, p)).real (exactInduceEvent U q.1 ∩ exactInduceEvent W q.2) =
      target := by
    rintro ⟨G₀, G₁⟩ hq
    rw [Finset.mem_product, mem_isoGraphFinset, mem_isoGraphFinset] at hq
    obtain ⟨φ₀⟩ := hq.1; obtain ⟨φ₁⟩ := hq.2
    have hG₀_edges : G₀.edgeSet.ncard = eH := by
      rw [← Nat.card_coe_set_eq, Nat.card_congr φ₀.mapEdgeSet, Nat.card_coe_set_eq]
    have hG₁_edges : G₁.edgeSet.ncard = eH := by
      rw [← Nat.card_coe_set_eq, Nat.card_congr φ₁.mapEdgeSet, Nat.card_coe_set_eq]
    let H₁ : SimpleGraph (Fin n) := G₀.spanningCoe ⊔ G₁.spanningCoe
    let A₀ : SimpleGraph (Fin n) := ((⊤ : SimpleGraph U) \ G₀).spanningCoe
    let A₁ : SimpleGraph (Fin n) := ((⊤ : SimpleGraph W) \ G₁).spanningCoe
    let C₀ : SimpleGraph (Fin n) := (⊤ : SimpleGraph (Fin n)).between U Uᶜ
    let C₁ : SimpleGraph (Fin n) := (⊤ : SimpleGraph (Fin n)).between W Wᶜ
    let H₂ : SimpleGraph (Fin n) := (A₀ ⊔ A₁) ⊔ (C₀ ⊔ C₁)
    have hE_eq : exactInduceEvent U G₀ ∩ exactInduceEvent W G₁ =
        {G : SimpleGraph (Fin n) | H₁ ≤ G ∧ Disjoint H₂.edgeSet G.edgeSet} := by
      ext G; simp only [exactInduceEvent, Set.mem_inter_iff, Set.mem_ofPred_eq]
      rw [induce_eq_and_disjoint_between_iff U G₀ G, induce_eq_and_disjoint_between_iff W G₁ G]
      simp only [H₁, H₂, sup_le_iff, SimpleGraph.edgeSet_sup, Set.disjoint_union_left,
        A₀, A₁, C₀, C₁]
      tauto
    have hdisj_H₁H₂ : Disjoint H₁.edgeSet H₂.edgeSet := by
      have hG₀A₀ := (Set.disjoint_union_right.mp
        (SimpleGraph.edgeSet_sup _ _ ▸ disjoint_spanningCoe_compl U G₀)).1
      have hG₁A₁ := (Set.disjoint_union_right.mp
        (SimpleGraph.edgeSet_sup _ _ ▸ disjoint_spanningCoe_compl W G₁)).1
      rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_sup,
        SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_sup]
      exact Set.disjoint_union_left.mpr
        ⟨Set.disjoint_union_right.mpr
          ⟨Set.disjoint_union_right.mpr
            ⟨hG₀A₀, disjoint_spanningCoe_of_disjoint_sets hdisj_set _ _⟩,
           Set.disjoint_union_right.mpr
            ⟨disjoint_spanningCoe_between (Or.inl Set.Subset.rfl) G₀,
             disjoint_spanningCoe_between (Or.inr hdisj_set) G₀⟩⟩,
         Set.disjoint_union_right.mpr
          ⟨Set.disjoint_union_right.mpr
            ⟨(disjoint_spanningCoe_of_disjoint_sets hdisj_set _ _).symm, hG₁A₁⟩,
           Set.disjoint_union_right.mpr
            ⟨disjoint_spanningCoe_between (Or.inr hdisj_set.symm) G₁,
             disjoint_spanningCoe_between (Or.inl Set.Subset.rfl) G₁⟩⟩⟩
    have hH₁_edges : H₁.edgeSet.ncard = 2 * eH := by
      rw [SimpleGraph.edgeSet_sup,
        Set.ncard_union_eq (disjoint_spanningCoe_of_disjoint_sets hdisj_set G₀ G₁)
          (Set.toFinite _) (Set.toFinite _),
        ncard_edgeSet_spanningCoe, ncard_edgeSet_spanningCoe, hG₀_edges, hG₁_edges, two_mul]
    have hC_ncard : (C₀ ⊔ C₁).edgeSet.ncard + r ^ 2 = 2 * (r * (n - r)) := by
      have hC₀ : C₀.edgeSet.ncard = r * (n - r) := by
        simpa [C₀, U, hS, hUc] using ncard_edgeSet_top_between (disjoint_compl_right (a := U))
      have hC₁ : C₁.edgeSet.ncard = r * (n - r) := by
        simpa [C₁, W, hT, hWc] using ncard_edgeSet_top_between (disjoint_compl_right (a := W))
      have hC₀₁ : (C₀.edgeSet ∩ C₁.edgeSet).ncard = r ^ 2 := by
        rw [between_compl_inter_between_compl hdisj_set, ncard_edgeSet_top_between hdisj_set,
          Set.ncard_coe_finset, Set.ncard_coe_finset, hS, hT, sq]
      rw [SimpleGraph.edgeSet_sup, ← hC₀₁,
        Set.ncard_union_add_ncard_inter _ _ (Set.toFinite _) (Set.toFinite _), hC₀, hC₁, two_mul]
    have hA_disj_C : Disjoint (A₀ ⊔ A₁).edgeSet (C₀ ⊔ C₁).edgeSet := by
      rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_sup]
      exact Set.disjoint_union_left.mpr
        ⟨Set.disjoint_union_right.mpr
          ⟨disjoint_spanningCoe_between (Or.inl Set.Subset.rfl) _,
           disjoint_spanningCoe_between (Or.inr hdisj_set) _⟩,
         Set.disjoint_union_right.mpr
          ⟨disjoint_spanningCoe_between (Or.inr hdisj_set.symm) _,
           disjoint_spanningCoe_between (Or.inl Set.Subset.rfl) _⟩⟩
    have hH₂_edges : H₂.edgeSet.ncard + r ^ 2 = 2 * (r.choose 2 - eH + r * (n - r)) := by
      rw [show H₂ = (A₀ ⊔ A₁) ⊔ (C₀ ⊔ C₁) by rfl, SimpleGraph.edgeSet_sup,
        Set.ncard_union_eq hA_disj_C (Set.toFinite _) (Set.toFinite _), SimpleGraph.edgeSet_sup,
        Set.ncard_union_eq (disjoint_spanningCoe_of_disjoint_sets hdisj_set _ _)
          (Set.toFinite _) (Set.toFinite _), ncard_edgeSet_spanningCoe, ncard_edgeSet_spanningCoe,
        ncard_edgeSet_sdiff_top, ncard_edgeSet_sdiff_top, hU_card, hW_card, hG₀_edges, hG₁_edges]
      omega
    rw [hE_eq, SimpleGraph.binomialRandom_real_le_inter_disjoint p (Set.toFinite _)
      (Set.toFinite _) hdisj_H₁H₂, hH₁_edges]
    have hpow_q : (1 - (p : ℝ)) ^ H₂.edgeSet.ncard = (1 - (p : ℝ)) ^ (-(r ^ 2 : ℤ)) *
        (1 - (p : ℝ)) ^ (2 * (r.choose 2 - eH + r * (n - r))) := by
      rw [zpow_neg, ← Nat.cast_pow, zpow_natCast, ← hH₂_edges, pow_add, mul_left_comm,
        inv_mul_cancel₀ (pow_pos h1p_pos _).ne', mul_one]
    rw [hpow_q, pow_mul', pow_mul']; dsimp only [target]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_product,
    card_isoGraphFinset_eq H hU_card, card_isoGraphFinset_eq H hW_card, nsmul_eq_mul,
    Nat.cast_mul, binomialRandom_real_isolatedCopyEvent hS,
    binomialRandom_real_isolatedCopyEvent hT]
  dsimp only [target, eH]; ring

/-- **Second-moment variance bound for isolated connected subgraph counts**: for
`H : SimpleGraph (Fin r)` with `1 ≤ r ≤ n`, `H.Connected`, and `p < 1`,
`Var(N_H) ≤ E[N_H] + ((1 - p) ^ (-(r ^ 2 : ℤ)) - 1) * E[N_H] ^ 2`. -/
theorem variance_isolatedCopyCount_le {r n : ℕ} (hr1 : 1 ≤ r) (_hrn : r ≤ n)
    {H : SimpleGraph (Fin r)} (hH : H.Connected) {p : unitInterval} (hp : (p : ℝ) < 1) :
    let E : ℝ := ∫ G, (isolatedCopyCount H G : ℝ) ∂G(Fin n, p)
    ProbabilityTheory.variance (fun G : SimpleGraph (Fin n) ↦ (isolatedCopyCount H G : ℝ))
      G(Fin n, p) ≤ E + ((1 - (p : ℝ)) ^ (-(r ^ 2 : ℤ)) - 1) * E ^ 2 := by
  classical
  let s := (Finset.univ : Finset (Fin n)).powersetCard r
  have hvar := ProbabilityTheory.variance_sum_indicator_one_le (P := G(Fin n, p)) s
    (A := isolatedCopyEvent H) (fun _ _ ↦ (Set.toFinite _).measurableSet)
  have hfun_eq : (fun G : SimpleGraph (Fin n) ↦ (isolatedCopyCount H G : ℝ)) =
      fun G ↦ ∑ S ∈ s, (isolatedCopyEvent H S).indicator (1 : SimpleGraph (Fin n) → ℝ) G :=
    funext (isolatedCopyCount_eq_sum_indicator H)
  have hE_eq : ∫ G, (isolatedCopyCount H G : ℝ) ∂G(Fin n, p) =
      ∑ S ∈ s, (G(Fin n, p)).real (isolatedCopyEvent H S) :=
    hfun_eq ▸ ProbabilityTheory.integral_sum_indicator_one _ _ _
      (fun _ _ ↦ (Set.toFinite _).measurableSet)
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp
  have hc_nonneg : 0 ≤ (1 - (p : ℝ)) ^ (-(r ^ 2 : ℤ)) - 1 := by
    rw [zpow_neg, ← Nat.cast_pow, zpow_natCast, sub_nonneg, one_le_inv_iff₀]
    exact ⟨pow_pos h1p_pos _,
      (pow_le_of_le_one h1p_pos.le (by linarith [p.2.1]) (pow_ne_zero 2 (by omega))).trans
        (by linarith [p.2.1])⟩
  set c : ℝ := (1 - (p : ℝ)) ^ (-(r ^ 2 : ℤ)) - 1
  have hpair_le : ∀ S ∈ s, ∀ T ∈ s.filter (· ≠ S),
      (G(Fin n, p)).real (isolatedCopyEvent H S ∩ isolatedCopyEvent H T) -
        (G(Fin n, p)).real (isolatedCopyEvent H S) * (G(Fin n, p)).real (isolatedCopyEvent H T) ≤
      c * (G(Fin n, p)).real (isolatedCopyEvent H S) *
        (G(Fin n, p)).real (isolatedCopyEvent H T) := by
    intro S hS T hT
    have hS_card : S.card = r := (Finset.mem_powersetCard.mp hS).2
    have hT_mem := Finset.mem_filter.mp hT
    have hT_card : T.card = r := (Finset.mem_powersetCard.mp hT_mem.1).2
    by_cases hdisj : Disjoint S T
    · rw [binomialRandom_real_isolatedCopyEvent_inter_disjoint hp hS_card hT_card hdisj]
      dsimp only [c]; linarith
    · rw [isolatedCopyEvent_inter_eq_empty_of_not_disjoint hH hS_card hT_card hT_mem.2.symm hdisj,
        measureReal_empty, zero_sub]
      have hprod_nn : 0 ≤ (G(Fin n, p)).real (isolatedCopyEvent H S) *
          (G(Fin n, p)).real (isolatedCopyEvent H T) :=
        mul_nonneg measureReal_nonneg measureReal_nonneg
      linarith [mul_nonneg hc_nonneg hprod_nn]
  have hsum_off :
      (∑ S ∈ s, ∑ T ∈ s with T ≠ S,
        ((G(Fin n, p)).real (isolatedCopyEvent H S ∩ isolatedCopyEvent H T) -
          (G(Fin n, p)).real (isolatedCopyEvent H S) *
            (G(Fin n, p)).real (isolatedCopyEvent H T))) ≤
      c * (∑ S ∈ s, (G(Fin n, p)).real (isolatedCopyEvent H S)) ^ 2 := by
    calc ∑ S ∈ s, ∑ T ∈ s with T ≠ S, _
        ≤ ∑ S ∈ s, ∑ T ∈ s with T ≠ S, c * (G(Fin n, p)).real (isolatedCopyEvent H S) *
            (G(Fin n, p)).real (isolatedCopyEvent H T) :=
          Finset.sum_le_sum fun S hS ↦ Finset.sum_le_sum fun T hT ↦ hpair_le S hS T hT
      _ ≤ ∑ S ∈ s, ∑ T ∈ s, c * (G(Fin n, p)).real (isolatedCopyEvent H S) *
            (G(Fin n, p)).real (isolatedCopyEvent H T) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ ↦
              mul_nonneg (mul_nonneg hc_nonneg measureReal_nonneg) measureReal_nonneg
      _ = c * (∑ S ∈ s, (G(Fin n, p)).real (isolatedCopyEvent H S)) ^ 2 := by
          simp_rw [sq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  have hvar' :
      Var[fun G : SimpleGraph (Fin n) ↦ (isolatedCopyCount H G : ℝ); G(Fin n, p)] ≤
        (∑ S ∈ s, (G(Fin n, p)).real (isolatedCopyEvent H S)) +
          ∑ S ∈ s, ∑ T ∈ s with T ≠ S,
            ((G(Fin n, p)).real (isolatedCopyEvent H S ∩ isolatedCopyEvent H T) -
              (G(Fin n, p)).real (isolatedCopyEvent H S) *
                (G(Fin n, p)).real (isolatedCopyEvent H T)) := by
    rw [hfun_eq]; convert hvar using 2
    exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  dsimp only; rw [hE_eq]; exact hvar'.trans (add_le_add le_rfl hsum_off)

end IsolatedCopies

/-! ### 3. Expectation Sandwich and Chebyshev Concentration for Isolated Trees -/

section ChebyshevConcentration

private lemma choose_ge_pow_div {n r : ℕ} (hn : 2 * r ≤ n) :
    (n : ℝ) ^ r / ((2 : ℝ) ^ r * (r.factorial : ℝ)) ≤ (n.choose r : ℝ) := by
  have hdesc : ∀ m : ℕ, (n - m) ^ m ≤ n.descFactorial m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.descFactorial_succ, pow_succ']
      have h1 : n - (m + 1) ≤ n - m := Nat.sub_le_sub_left (Nat.le_succ m) n
      exact Nat.mul_le_mul h1 ((Nat.pow_le_pow_left h1 m).trans ih)
  have hmul_real : ((n - r : ℕ) : ℝ) ^ r ≤ (n.choose r : ℝ) * (r.factorial : ℝ) := by
    exact_mod_cast show (n - r) ^ r ≤ n.choose r * r.factorial by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact hdesc r
  have hhalf : (n : ℝ) / 2 ≤ ((n - r : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : r ≤ n)]
    have h2r : (2 : ℝ) * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpow : (n : ℝ) ^ r / (2 : ℝ) ^ r ≤ ((n - r : ℕ) : ℝ) ^ r :=
    div_pow (n : ℝ) 2 r ▸ pow_le_pow_left₀ (by positivity) hhalf r
  have hfact_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  rw [div_le_iff₀ (mul_pos (by positivity) hfact_pos)]
  calc (n : ℝ) ^ r = ((n : ℝ) ^ r / (2 : ℝ) ^ r) * (2 : ℝ) ^ r := by
        rw [div_mul_cancel₀ _ (by positivity)]
    _ ≤ ((n.choose r : ℝ) * (r.factorial : ℝ)) * (2 : ℝ) ^ r :=
        mul_le_mul_of_nonneg_right (hpow.trans hmul_real) (by positivity)
    _ = (n.choose r : ℝ) * ((2 : ℝ) ^ r * (r.factorial : ℝ)) := by ring

/-- **Expectation bounds and Chebyshev concentration for isolated trees**: for any tree `H` of
order `2 ≤ r ≤ k` and `n ^ (-k / (k - 1)) ≪ p ≪ n⁻¹`, the expected isolated copy count `E(n)`
has exact order `Θ(n ^ r * p(n) ^ (r - 1))` and `G(Fin n, p n)` concentrates `N_H` within
`[E(n) / 2, 3 * E(n) / 2]` asymptotically almost surely. -/
theorem tendsto_chebyshev_isolatedCopyCount {k r : ℕ} (hr2 : 2 ≤ r) (hrk : r ≤ k)
    {H : SimpleGraph (Fin r)} (hH : H.IsTree) {p : ℕ → unitInterval}
    (hp_lo : (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ)))
    (hp_hi : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹)) :
    let E : ℕ → ℝ := fun n ↦ ∫ G, (isolatedCopyCount H G : ℝ) ∂G(Fin n, p n)
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      c * (n : ℝ) ^ r * (p n : ℝ) ^ (r - 1) ≤ E n ∧
      E n ≤ C * (n : ℝ) ^ r * (p n : ℝ) ^ (r - 1)) ∧
    Filter.Tendsto
      (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) |
          (1 / 2 : ℝ) * E n ≤ (isolatedCopyCount H G : ℝ) ∧
          (isolatedCopyCount H G : ℝ) ≤ (3 / 2 : ℝ) * E n})
      Filter.atTop (nhds 1) := by
  intro E
  have hH_edges : H.edgeSet.ncard = r - 1 := by
    have he := hH.ncard_edgeSet_add_one; rw [Nat.card_eq_fintype_card, Fintype.card_fin] at he
    omega
  have hnp_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop (nhds 0) :=
    hp_hi.tendsto_div_nhds_zero.congr'
      (Eventually.of_forall fun _ ↦ by rw [div_inv_eq_mul, mul_comm])
  have hp_zero : Tendsto (fun n : ℕ ↦ (p n : ℝ)) Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ (p n).2.1) ?_ hnp_zero
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hn1 : (1 : ℝ) ≤ (n : ℝ)) (p n).2.1
  let isoC : ℝ := (Nat.card {G₀ : SimpleGraph (Fin r) // Nonempty (G₀ ≃g H)} : ℝ)
  have hisoC_pos : 0 < isoC := Nat.cast_pos.mpr (by
    rw [← card_isoGraphFinset_eq H (Fintype.card_fin r)]
    exact Finset.card_pos.mpr ⟨H, (mem_isoGraphFinset H H).mpr ⟨Iso.refl⟩⟩)
  have hE_eq (n : ℕ) : E n = (n.choose r : ℝ) * isoC * (p n : ℝ) ^ (r - 1) *
      (1 - (p n : ℝ)) ^ (r.choose 2 - (r - 1) + r * (n - r)) := by
    dsimp only [E, isoC]; rw [integral_isolatedCopyCount_eq, hH_edges]
  let m₀ : ℕ := r.choose 2 - (r - 1)
  have hbern_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (1 / 2 : ℝ) ≤ (1 - (p n : ℝ)) ^ (m₀ + r * (n - r)) := by
    have hlin_zero : Tendsto (fun n : ℕ ↦ ((m₀ : ℝ) + (r : ℝ) * (n : ℝ)) * (p n : ℝ))
        Filter.atTop (nhds 0) := by
      simp_rw [add_mul, mul_assoc]
      simpa only [mul_zero, add_zero] using
        ((tendsto_const_nhds (x := (m₀ : ℝ))).mul hp_zero).add
          ((tendsto_const_nhds (x := (r : ℝ))).mul hnp_zero)
    filter_upwards [(tendsto_order.mp hlin_zero).2 (1 / 2 : ℝ) (by norm_num)] with n hn_lt
    have h1m := one_add_mul_le_pow (a := -(p n : ℝ)) (by linarith [(p n).2.2]) (m₀ + r * (n - r))
    have hcast_le : ((m₀ + r * (n - r) : ℕ) : ℝ) * (p n : ℝ) ≤
        ((m₀ : ℝ) + (r : ℝ) * (n : ℝ)) * (p n : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ (p n).2.1
      push_cast; have : ((n - r : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n r
      nlinarith
    have h1m' : 1 - ((m₀ + r * (n - r) : ℕ) : ℝ) * (p n : ℝ) ≤
        (1 - (p n : ℝ)) ^ (m₀ + r * (n - r)) := by simpa only [sub_eq_add_neg, mul_neg] using h1m
    linarith
  let c : ℝ := isoC / (2 * (2 : ℝ) ^ r * (r.factorial : ℝ))
  let C : ℝ := isoC
  have hc_pos : 0 < c := by positivity
  have hsand : ∀ᶠ n : ℕ in Filter.atTop, c * (n : ℝ) ^ r * (p n : ℝ) ^ (r - 1) ≤ E n ∧
      E n ≤ C * (n : ℝ) ^ r * (p n : ℝ) ^ (r - 1) := by
    filter_upwards [hbern_ev, eventually_ge_atTop (2 * r)] with n hbern hn2r
    rw [hE_eq n]
    have hpow_le : (1 - (p n : ℝ)) ^ (m₀ + r * (n - r)) ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr (p n).2.2) (by linarith [(p n).2.1])
    have hp_pow_nn : 0 ≤ (p n : ℝ) ^ (r - 1) := pow_nonneg (p n).2.1 _
    constructor
    · calc c * (n : ℝ) ^ r * (p n : ℝ) ^ (r - 1)
          = ((n : ℝ) ^ r / ((2 : ℝ) ^ r * (r.factorial : ℝ))) * isoC *
              (p n : ℝ) ^ (r - 1) * (1 / 2) := by dsimp only [c]; ring
        _ ≤ (n.choose r : ℝ) * isoC * (p n : ℝ) ^ (r - 1) *
              (1 - (p n : ℝ)) ^ (m₀ + r * (n - r)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (choose_ge_pow_div hn2r) hisoC_pos.le) hp_pow_nn) hbern (by norm_num) (by positivity)
    · calc (n.choose r : ℝ) * isoC * (p n : ℝ) ^ (r - 1) *
            (1 - (p n : ℝ)) ^ (m₀ + r * (n - r))
          ≤ (n.choose r : ℝ) * isoC * (p n : ℝ) ^ (r - 1) * 1 :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ ≤ C * (n : ℝ) ^ r * (p n : ℝ) ^ (r - 1) := by
            rw [mul_one]
            have hch_hi : (n.choose r : ℝ) ≤ (n : ℝ) ^ r := by
              exact_mod_cast Nat.choose_le_pow n r
            linarith [mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hch_hi hisoC_pos.le) hp_pow_nn]
  have hE_atTop : Tendsto E Filter.atTop Filter.atTop := by
    rw [tendsto_atTop]; intro M
    let M₀ : ℝ := max M 1
    let K : ℝ := max (M₀ / c) 1
    have hK_ge1 : 1 ≤ K := le_max_right _ _
    have hK_pos : 0 < K := by linarith
    have hk_sub1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      linarith
    filter_upwards [hsand, hp_lo.def (inv_pos.mpr hK_pos), eventually_ge_atTop (1 : ℕ)]
      with n ⟨hE_lo, _⟩ hpn hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), Real.norm_of_nonneg (p n).2.1] at hpn
    have hpn_ge : K * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1)) ≤ (p n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hpn hK_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul] at this
    have hn_rpow_ge1 :
        1 ≤ (n : ℝ) ^ ((r : ℝ) + (-(k : ℝ) / ((k : ℝ) - 1)) * ((r - 1 : ℕ) : ℝ)) := by
      refine Real.one_le_rpow hn_ge1 ?_
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      have hnum : 0 ≤ (k : ℝ) - (r : ℝ) := by
        have : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
        linarith
      rw [show (r : ℝ) + (-(k : ℝ) / ((k : ℝ) - 1)) * ((r : ℝ) - 1) =
        ((k : ℝ) - (r : ℝ)) / ((k : ℝ) - 1) by field_simp [hk_sub1_pos.ne']; ring]
      exact div_nonneg hnum hk_sub1_pos.le
    have hprod_eq : (n : ℝ) ^ r * (K * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) ^ (r - 1) =
        K ^ (r - 1) * (n : ℝ) ^ ((r : ℝ) + (-(k : ℝ) / ((k : ℝ) - 1)) * ((r - 1 : ℕ) : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (n : ℝ) r,
        ← Real.rpow_natCast ((n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) (r - 1),
        ← Real.rpow_mul hn_pos.le, mul_left_comm, ← Real.rpow_add hn_pos]
    calc M ≤ M₀ := le_max_left _ _
      _ = c * (M₀ / c) := by field_simp [hc_pos.ne']
      _ ≤ c * K := mul_le_mul_of_nonneg_left (le_max_left _ _) hc_pos.le
      _ ≤ c * K ^ (r - 1) := mul_le_mul_of_nonneg_left
          (le_self_pow₀ hK_ge1 (by omega : r - 1 ≠ 0)) hc_pos.le
      _ ≤ c * (K ^ (r - 1) *
            (n : ℝ) ^ ((r : ℝ) + (-(k : ℝ) / ((k : ℝ) - 1)) * ((r - 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right
            (pow_nonneg hK_pos.le _) hn_rpow_ge1) hc_pos.le
      _ = c * (n : ℝ) ^ r * (K * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) ^ (r - 1) := by
          rw [mul_assoc, ← hprod_eq, ← mul_assoc]
      _ ≤ c * (n : ℝ) ^ r * (p n : ℝ) ^ (r - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hK_pos.le
            (Real.rpow_nonneg hn_pos.le _)) hpn_ge (r - 1)) (by positivity)
      _ ≤ E n := hE_lo
  refine ⟨⟨c, C, hc_pos, hisoC_pos, hsand⟩, tendsto_probReal_one_of_compl_zero _ ?_⟩
  have hE_inv : Tendsto (fun n : ℕ ↦ (E n)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hE_atTop
  have hp_err : Tendsto (fun n : ℕ ↦ (1 - (p n : ℝ)) ^ (-(r ^ 2 : ℤ)) - 1)
      Filter.atTop (nhds 0) := by
    have h1p : Tendsto (fun n : ℕ ↦ 1 - (p n : ℝ)) Filter.atTop (nhds 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp_zero
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (-(r ^ 2 : ℤ))) 1 :=
      continuousAt_zpow₀ _ _ (Or.inl one_ne_zero)
    simpa only [Function.comp_apply, one_zpow, sub_self] using
      (hcont.tendsto.comp h1p).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hlim : Tendsto (fun n : ℕ ↦ 4 * (E n)⁻¹ + 4 * ((1 - (p n : ℝ)) ^ (-(r ^ 2 : ℤ)) - 1))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds (x := (4 : ℝ))).mul hE_inv).add
        ((tendsto_const_nhds (x := (4 : ℝ))).mul hp_err)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
  filter_upwards [(tendsto_atTop.mp hE_atTop) 1, (tendsto_order.mp hp_zero).2 1 one_pos,
    eventually_ge_atTop r] with n hE1 hplt1 hrn
  have hE_pos : 0 < E n := by linarith
  have hsub :
      ({G : SimpleGraph (Fin n) | (1 / 2 : ℝ) * E n ≤ (isolatedCopyCount H G : ℝ) ∧
        (isolatedCopyCount H G : ℝ) ≤ (3 / 2 : ℝ) * E n} : Set (SimpleGraph (Fin n)))ᶜ ⊆
      {G : SimpleGraph (Fin n) | (1 / 2 : ℝ) * E n ≤ |(isolatedCopyCount H G : ℝ) - E n|} := by
    intro G hG; by_contra hlt; rw [Set.mem_ofPred_eq, not_le, abs_lt] at hlt
    exact hG ⟨by linarith, by linarith⟩
  have hmem :
      MemLp (fun G : SimpleGraph (Fin n) ↦ (isolatedCopyCount H G : ℝ)) 2 G(Fin n, p n) := by
    rw [show (fun G : SimpleGraph (Fin n) ↦ (isolatedCopyCount H G : ℝ)) = fun G ↦
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          (isolatedCopyEvent H S).indicator (1 : SimpleGraph (Fin n) → ℝ) G from
      funext (isolatedCopyCount_eq_sum_indicator H)]
    exact memLp_finsetSum _ fun _ _ ↦
      (memLp_const (μ := G(Fin n, p n)) (p := 2) (1 : ℝ)).indicator
        (Set.toFinite _).measurableSet.nullMeasurableSet
  have hcheb : (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | (1 / 2 : ℝ) * E n ≤ |(isolatedCopyCount H G : ℝ) - E n|} ≤
      ProbabilityTheory.variance
        (fun G : SimpleGraph (Fin n) ↦ (isolatedCopyCount H G : ℝ)) G(Fin n, p n) /
        ((1 / 2 : ℝ) * E n) ^ 2 := by
    have hm := ProbabilityTheory.meas_ge_le_variance_div_sq hmem (c := (1 / 2 : ℝ) * E n)
      (by positivity)
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (by positivity)))
  calc (G(Fin n, p n)).real _
      ≤ (G(Fin n, p n)).real
          {G : SimpleGraph (Fin n) | (1 / 2 : ℝ) * E n ≤ |(isolatedCopyCount H G : ℝ) - E n|} :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ProbabilityTheory.variance
          (fun G : SimpleGraph (Fin n) ↦ (isolatedCopyCount H G : ℝ)) G(Fin n, p n) /
          ((1 / 2 : ℝ) * E n) ^ 2 := hcheb
    _ ≤ (E n + ((1 - (p n : ℝ)) ^ (-(r ^ 2 : ℤ)) - 1) * E n ^ 2) / ((1 / 2 : ℝ) * E n) ^ 2 :=
        div_le_div_of_nonneg_right
          (variance_isolatedCopyCount_le (by omega : 1 ≤ r) hrn hH.connected hplt1)
          (by positivity)
    _ = 4 * (E n)⁻¹ + 4 * ((1 - (p n : ℝ)) ^ (-(r ^ 2 : ℤ)) - 1) := by
        field_simp [hE_pos.ne']; ring

end ChebyshevConcentration

end Papers.arxiv_2210_02301
