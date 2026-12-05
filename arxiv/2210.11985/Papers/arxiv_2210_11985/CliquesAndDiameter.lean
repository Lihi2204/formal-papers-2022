module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Walter Fischer, "On sub-graphs of the
   Johnson J(n,k) graph induced by particle systems on simple graphs", arXiv:2210.11985 (v2),
   https://arxiv.org/abs/2210.11985. Original paper copyright (c) 2022 Jens Walter Fischer,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2210_11985.Topology

import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Cliques and Clique-Induced Johnson Subgraphs for Token Graphs

This module formalizes, in Lean with standard Lean axioms, the clique and Johnson-subgraph theory
of $k$-particle graphs `tokenGraph L k`:

1. **Clique-induced Johnson subgraphs**: faithful induced embeddings `johnsonGraph C k' ↪g
   tokenGraph L k` for any $c$-clique `C` and background set `R` disjoint from `C`, injectivity of
   the vertex-set image `(C, R) ↦ canonicalJohnsonVertexImage k' C R` for `1 ≤ k' ≤ c - 1`, exact
   enumeration of canonical `(C, R)`-copies, the equivalence `∃ C, L.IsNClique c C ↔
   johnsonGraph (Fin c) k' ⊑ tokenGraph L k` for `k' ∈ {1, c - 1}`, the interval-universal
   equivalence under endpoint availability, counterexamples, and a literal refutation of
   Theorem 3.4.
2. **Clique enumeration**: exact flower/co-flower classification and cardinality formulas for
   `((tokenGraph L k).cliqueFinset c).card` (`c ≥ 3` and `c = 2`), plus the `c = 2` counterexample
   to the literal formula.
3. **Regular non-complete clique preservation**: every $d$-regular non-complete graph having a
   $c$-clique induces a $c$-clique in `tokenGraph L k` for all `1 ≤ k ≤ Fintype.card V - 1`.

## Main declarations

- **Johnson embeddings and clique copies**:
  `johnsonGraphCliqueEmbedding`, `isContained_johnsonGraph_tokenGraph_of_isNClique`,
  `canonicalJohnsonVertexImage`, `canonicalJohnsonVertexImage_injOn`, `canonicalJohnsonCopies`,
  `card_canonicalJohnsonCopies`, `canonicalJohnsonCopies_eq_empty_of_not_mem_range`,
  `card_eq_of_mem_canonicalJohnsonCopies`, `isContained_johnsonGraph_iff_exists_isNClique`,
  `isContained_johnsonGraph_forall_iff_exists_isNClique`,
  `isContained_johnsonGraph_two_one_iff`, `thm34_counterexample_empty_interval`,
  `thm34_counterexample_count_mismatch`, `octahedronPlusPendant`,
  `thm34_counterexample_k222_pendant`, `not_forall_johnsonGraph_iff_exists_isNClique_and_count`.
- **Clique enumeration and regularity corollary**:
  `card_cliqueFinset_tokenGraph_two`, `card_cliqueFinset_tokenGraph`,
  `thm35_counterexample_c_eq_two`, `two_mul_card_le_of_isRegularOfDegree_ne_top`,
  `exists_isNClique_tokenGraph_of_isRegularOfDegree`.

## Source correspondence

Corresponds to `arXiv:2210.11985v2`:
- Section 3.2, Theorem 3.4 (unlabeled, `chapters/kPG_general_prop.tex:22-31`):
  `johnsonGraphCliqueEmbedding`, `isContained_johnsonGraph_tokenGraph_of_isNClique`,
  `canonicalJohnsonVertexImage`, `canonicalJohnsonCopies`, `card_canonicalJohnsonCopies`,
  `isContained_johnsonGraph_iff_exists_isNClique`,
  `isContained_johnsonGraph_forall_iff_exists_isNClique`,
  `isContained_johnsonGraph_two_one_iff`,
  `not_forall_johnsonGraph_iff_exists_isNClique_and_count`.
- Section 3.2, Theorem 3.5 and Corollary 3.6:
  `card_cliqueFinset_tokenGraph`, `card_cliqueFinset_tokenGraph_two`,
  `exists_isNClique_tokenGraph_of_isRegularOfDegree`.

## Formalization notes

Discrepancies in `arXiv:2210.11985v2` documented in `Papers/arxiv_2210_11985/README.md`:
- Unlabeled Theorem 3.4: empty `ℤ`-interval when `c > n` (`thm34_counterexample_empty_interval`),
  extra co-flower copies (`thm34_counterexample_count_mismatch`), and non-clique copies of
  `J(4, 2)` in `K_{2,2,2} + pendant` (`thm34_counterexample_k222_pendant`), combined into literal
  refutation `not_forall_johnsonGraph_iff_exists_isNClique_and_count`.
- Theorem 3.5: double-counting at `c = 2`
  (`thm35_counterexample_c_eq_two`), repaired by `card_cliqueFinset_tokenGraph_two` (`c = 2`) and
  `card_cliqueFinset_tokenGraph` (`c ≥ 3`).
-/

public section

namespace Papers.arxiv_2210_11985

open Finset Function SimpleGraph

/-! ### 1. Clique-Induced Johnson Subgraphs and Enumeration -/

section JohnsonCopies

private lemma disjoint_map_subtype {V : Type*} {C R : Finset V} (hR : Disjoint R C)
    (S : Finset C) : Disjoint (S.map ⟨Subtype.val, Subtype.val_injective⟩) R :=
  Finset.disjoint_left.mpr fun _ hx hR' ↦
    let ⟨y, _, hy⟩ := Finset.mem_map.mp hx; Finset.disjoint_left.mp hR hR' (hy ▸ y.2)

private lemma card_map_subtype_union {V : Type*} [DecidableEq V] {C R : Finset V} {k k' : ℕ}
    (hk' : k' ≤ k) (hR_disj : Disjoint R C) (hR_card : R.card = k - k')
    (S : {S : Finset C // S.card = k'}) :
    (S.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ R).card = k := by
  rw [Finset.card_union_of_disjoint (disjoint_map_subtype hR_disj S.1), Finset.card_map, S.2,
    hR_card]; omega

/-- Induced graph embedding `johnsonGraph C k' ↪g tokenGraph L k` obtained by pairing each
`k'`-subset of a `c`-clique `C` of `L` with a fixed disjoint `(k - k')`-subset `R`. -/
def johnsonGraphCliqueEmbedding {V : Type*} [DecidableEq V] (L : SimpleGraph V)
    {k c k' : ℕ} {C : Finset V} (hC : L.IsNClique c C) (hk' : k' ≤ k)
    {R : Finset V} (hR_disj : Disjoint R C) (hR_card : R.card = k - k') :
    johnsonGraph C k' ↪g tokenGraph L k where
  toFun S := ⟨S.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ R,
    card_map_subtype_union hk' hR_disj hR_card S⟩
  inj' S₁ S₂ h := by
    have hval := congrArg (· \ R) (congrArg Subtype.val h)
    rw [Finset.union_sdiff_cancel_right (disjoint_map_subtype hR_disj _),
      Finset.union_sdiff_cancel_right (disjoint_map_subtype hR_disj _)] at hval
    exact Subtype.ext (Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ hval)
  map_rel_iff' {S₁ S₂} := by
    change (tokenGraph L k).Adj ⟨S₁.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ R, _⟩
      ⟨S₂.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ R, _⟩ ↔ (johnsonGraph C k').Adj S₁ S₂
    rw [tokenGraph_adj_iff_johnsonGraph, johnsonGraph_adj, johnsonGraph_adj]
    have hcard_inter : ((S₁.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ R) ∩
        (S₂.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ R)).card =
        (S₁.1 ∩ S₂.1).card + R.card := by
      rw [← Finset.inter_union_distrib_right, ← Finset.map_inter,
        Finset.card_union_of_disjoint (disjoint_map_subtype hR_disj _), Finset.card_map]
    constructor
    · rintro ⟨hadj, -⟩; rw [hcard_inter, hR_card] at hadj; omega
    · intro hadj; refine ⟨by rw [hcard_inter, hR_card]; omega, fun v hv w hw ↦ ?_⟩
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_map, Embedding.coeFn_mk] at hv hw
      rcases hv with ⟨⟨a, ha, rfl⟩ | hvR, hnv⟩
      · rcases hw with ⟨⟨b, _, rfl⟩ | hwR, hnw⟩
        · exact hC.isClique a.2 b.2 fun h ↦ hnw (Or.inl ⟨a, ha, h⟩)
        · exact (hnw (Or.inr hwR)).elim
      · exact (hnv (Or.inr hvR)).elim

@[simp, grind =]
theorem johnsonGraphCliqueEmbedding_apply_val {V : Type*} [DecidableEq V] (L : SimpleGraph V)
    {k c k' : ℕ} {C : Finset V} (hC : L.IsNClique c C) (hk' : k' ≤ k)
    {R : Finset V} (hR_disj : Disjoint R C) (hR_card : R.card = k - k')
    (S : {S : Finset C // S.card = k'}) :
    (johnsonGraphCliqueEmbedding L hC hk' hR_disj hR_card S).1 =
      S.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ R := by rfl

/-- If `L` has a `c`-clique `C`, then `johnsonGraph (Fin c) k' ⊑ tokenGraph L k` whenever
`k' ≤ min k (c - 1)` and `k - k' ≤ Fintype.card V - c`. -/
theorem isContained_johnsonGraph_tokenGraph_of_isNClique {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} {k c k' : ℕ} {C : Finset V} (hC : L.IsNClique c C)
    (hk'k : k' ≤ min k (c - 1)) (hk'_diff : k - k' ≤ Fintype.card V - c) :
    johnsonGraph (Fin c) k' ⊑ tokenGraph L k := by
  have hrem : k - k' ≤ (Finset.univ \ C).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hC.card_eq]
    exact hk'_diff
  obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq hrem
  have hR_disj : Disjoint R C := Finset.disjoint_left.mpr fun _ hxR hxC ↦
    (Finset.mem_sdiff.mp (hR_sub hxR)).2 hxC
  have e : C ≃ Fin c := Fintype.equivFinOfCardEq (by simpa using hC.card_eq)
  exact ((johnsonGraphCliqueEmbedding L hC (hk'k.trans (min_le_left _ _)) hR_disj hR_card).comp
    (johnsonGraphIso e k').symm.toEmbedding).isContained

/-- Vertex-set image in `Finset (Finset V)` generated by pairing all `k'`-subsets of `C` with
a background subset `R`. -/
def canonicalJohnsonVertexImage {V : Type*} [DecidableEq V] (k' : ℕ)
    (C R : Finset V) : Finset (Finset V) :=
  (Finset.univ : Finset {S : Finset C // S.card = k'}).image
    fun S ↦ S.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ R

/-- Definitional unfolding of `canonicalJohnsonVertexImage`. -/
theorem canonicalJohnsonVertexImage_def {V : Type*} [DecidableEq V] (k' : ℕ) (C R : Finset V) :
    canonicalJohnsonVertexImage k' C R =
      (Finset.univ : Finset {S : Finset C // S.card = k'}).image
        fun S ↦ S.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ R := by rfl

private lemma exists_subfinset_card_eq {V : Type*} {C T : Finset V} {m : ℕ}
    (hTC : T ⊆ C) (hm : T.card = m) :
    ∃ S : {S : Finset C // S.card = m}, S.1.map ⟨Subtype.val, Subtype.val_injective⟩ = T := by
  classical
  let emb : T ↪ C := ⟨fun y ↦ ⟨y.1, hTC y.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  refine ⟨⟨T.attach.map emb, by simp [hm]⟩, ?_⟩
  ext x; simp only [Finset.mem_map, Embedding.coeFn_mk, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨_, _, ⟨_, hz, hzy⟩, hzx⟩ ↦ hzx ▸ (Subtype.mk.inj hzy) ▸ hz,
    fun hx ↦ ⟨x, hTC hx, ⟨x, hx, rfl⟩, rfl⟩⟩

private lemma canonicalJohnsonVertexImage_nonempty {V : Type*} [DecidableEq V] {k' : ℕ}
    {C R : Finset V} (hk' : k' ≤ C.card) : (canonicalJohnsonVertexImage k' C R).Nonempty :=
  let ⟨_, hTC, hTc⟩ := Finset.exists_subset_card_eq hk'
  let ⟨S, _⟩ := exists_subfinset_card_eq hTC hTc
  ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ S)⟩

private lemma canonicalJohnsonVertexImage_biUnion {V : Type*} [DecidableEq V] {k' : ℕ}
    {C R : Finset V} (hk'1 : 1 ≤ k') (hk'C : k' ≤ C.card) :
    (canonicalJohnsonVertexImage k' C R).biUnion id = C ∪ R := by
  ext x; simp only [canonicalJohnsonVertexImage_def, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_univ, true_and, id_eq, Finset.mem_union]
  constructor
  · rintro ⟨_, ⟨_, rfl⟩, hx⟩
    exact (Finset.mem_union.mp hx).elim
      (fun h ↦ let ⟨a, _, ha⟩ := Finset.mem_map.mp h; Or.inl (ha ▸ a.2)) Or.inr
  · rintro (hxC | hxR)
    · obtain ⟨T, hTs, hTc⟩ := Finset.exists_subset_card_eq
        (show k' - 1 ≤ (C.erase x).card by rw [Finset.card_erase_of_mem hxC]; omega)
      have hxT : x ∉ T := fun h ↦ (Finset.mem_erase.mp (hTs h)).1 rfl
      obtain ⟨S, hS⟩ := exists_subfinset_card_eq (m := k')
        (Finset.insert_subset_iff.mpr ⟨hxC, hTs.trans (Finset.erase_subset _ _)⟩)
        (by rw [Finset.card_insert_of_notMem hxT, hTc]; omega)
      exact ⟨_, ⟨S, rfl⟩, Finset.mem_union_left _ (hS ▸ Finset.mem_insert_self x T)⟩
    · obtain ⟨T, hTC, hTc⟩ := Finset.exists_subset_card_eq hk'C
      obtain ⟨S, _⟩ := exists_subfinset_card_eq hTC hTc
      exact ⟨_, ⟨S, rfl⟩, Finset.mem_union_right _ hxR⟩

private lemma canonicalJohnsonVertexImage_inter {V : Type*} [DecidableEq V] {k' : ℕ}
    {C R : Finset V} (hk' : k' ≤ C.card - 1)
    (hne : (canonicalJohnsonVertexImage k' C R).Nonempty) :
    (canonicalJohnsonVertexImage k' C R).inf' hne id = R := by
  ext x; rw [Finset.mem_inf']; simp only [canonicalJohnsonVertexImage_def, Finset.mem_image,
    Finset.mem_univ, true_and, id_eq, forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨fun hall ↦ ?_, fun hxR _ ↦ Finset.mem_union_right _ hxR⟩
  by_contra hxR
  obtain ⟨T₀, hT₀C, hT₀c⟩ := Finset.exists_subset_card_eq (hk'.trans (Nat.sub_le _ _))
  obtain ⟨S₀, _⟩ := exists_subfinset_card_eq hT₀C hT₀c
  rcases Finset.mem_union.mp (hall S₀) with hxS | hxR'
  · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hxS
    obtain ⟨T, hTs, hTc⟩ := Finset.exists_subset_card_eq
      (show k' ≤ (C.erase a.1).card by rw [Finset.card_erase_of_mem a.2]; exact hk')
    obtain ⟨S, hS⟩ := exists_subfinset_card_eq (hTs.trans (Finset.erase_subset _ _)) hTc
    rcases Finset.mem_union.mp (hall S) with hxS' | hxR'
    · rw [hS] at hxS'; exact (Finset.mem_erase.mp (hTs hxS')).1 rfl
    · exact hxR hxR'
  · exact hxR hxR'

/-- When `1 ≤ k' ≤ c - 1`, the map `(C, R) ↦ canonicalJohnsonVertexImage k' C R` is injective on
pairs with `C.card = c` and `Disjoint R C`. -/
theorem canonicalJohnsonVertexImage_injOn {V : Type*} [DecidableEq V] {k' c : ℕ}
    (hk'1 : 1 ≤ k') (hk'c : k' ≤ c - 1) :
    Set.InjOn (fun p : Finset V × Finset V ↦ canonicalJohnsonVertexImage k' p.1 p.2)
      {p : Finset V × Finset V | p.1.card = c ∧ Disjoint p.2 p.1} := by
  rintro ⟨C₁, R₁⟩ ⟨hC₁, hR₁⟩ ⟨C₂, R₂⟩ ⟨hC₂, hR₂⟩ heq
  dsimp only at hC₁ hR₁ hC₂ hR₂ heq
  have hk'le₁ : k' ≤ C₁.card := by omega
  have hk'le₂ : k' ≤ C₂.card := by omega
  have hR_eq : R₁ = R₂ := by
    ext x
    have hx₁ := canonicalJohnsonVertexImage_inter (hC₁ ▸ hk'c)
      (canonicalJohnsonVertexImage_nonempty (R := R₁) hk'le₁)
    have hx₂ := canonicalJohnsonVertexImage_inter (hC₂ ▸ hk'c)
      (canonicalJohnsonVertexImage_nonempty (R := R₂) hk'le₂)
    rw [← hx₁, ← hx₂, Finset.mem_inf', Finset.mem_inf', heq]
  exact Prod.ext (by rw [← Finset.union_sdiff_cancel_right hR₁.symm,
    ← Finset.union_sdiff_cancel_right hR₂.symm,
    ← canonicalJohnsonVertexImage_biUnion hk'1 hk'le₁,
    ← canonicalJohnsonVertexImage_biUnion hk'1 hk'le₂, heq, hR_eq]) hR_eq

/-- The finite collection of canonical `(C, R)` vertex-set copies of `J(c, k')` inside
`tokenGraph L k`, guarded to `1 ≤ k' ≤ min k (c - 1)` (returning `∅` outside this range). -/
def canonicalJohnsonCopies {V : Type*} [Fintype V] [DecidableEq V] (L : SimpleGraph V)
    [DecidableRel L.Adj] (k c k' : ℕ) : Finset (Finset (Finset V)) :=
  if 1 ≤ k' ∧ k' ≤ k ∧ k' ≤ c - 1 then
    ((L.cliqueFinset c).sigma fun C ↦ (Finset.univ \ C).powersetCard (k - k')).image
      fun p ↦ canonicalJohnsonVertexImage k' p.1 p.2
  else ∅

/-- Definitional unfolding of `canonicalJohnsonCopies`. -/
theorem canonicalJohnsonCopies_def {V : Type*} [Fintype V] [DecidableEq V] (L : SimpleGraph V)
    [DecidableRel L.Adj] (k c k' : ℕ) :
    canonicalJohnsonCopies L k c k' =
      if 1 ≤ k' ∧ k' ≤ k ∧ k' ≤ c - 1 then
        ((L.cliqueFinset c).sigma fun C ↦ (Finset.univ \ C).powersetCard (k - k')).image
          fun p ↦ canonicalJohnsonVertexImage k' p.1 p.2
      else ∅ := by rfl

/-- When `1 ≤ k' ≤ min k (c - 1)`, the number of canonical `(C, R)`-copies of `J(c, k')` in
`tokenGraph L k` equals `(Fintype.card V - c).choose (k - k') * (L.cliqueFinset c).card`. -/
theorem card_canonicalJohnsonCopies {V : Type*} [Fintype V] [DecidableEq V] (L : SimpleGraph V)
    [DecidableRel L.Adj] (k c k' : ℕ) (hk'1 : 1 ≤ k') (hk'k : k' ≤ k) (hk'c : k' ≤ c - 1) :
    (canonicalJohnsonCopies L k c k').card =
      (Fintype.card V - c).choose (k - k') * (L.cliqueFinset c).card := by
  rw [canonicalJohnsonCopies_def,
    ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hk'1, hk'k, hk'c⟩).elim,
    Finset.card_image_of_injOn]
  · rw [Finset.card_sigma, Finset.sum_congr rfl fun C hC ↦ by
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, (mem_cliqueFinset_iff.mp hC).card_eq],
      Finset.sum_const, smul_eq_mul, mul_comm]
  · rintro ⟨C₁, R₁⟩ hp₁ ⟨C₂, R₂⟩ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_sigma, mem_cliqueFinset_iff,
      Finset.mem_powersetCard] at hp₁ hp₂
    have hprod := canonicalJohnsonVertexImage_injOn hk'1 hk'c
      (x₁ := (C₁, R₁)) ⟨hp₁.1.card_eq, Finset.disjoint_left.mpr fun _ hR hC ↦
        (Finset.mem_sdiff.mp (hp₁.2.1 hR)).2 hC⟩
      (x₂ := (C₂, R₂)) ⟨hp₂.1.card_eq, Finset.disjoint_left.mpr fun _ hR hC ↦
        (Finset.mem_sdiff.mp (hp₂.2.1 hR)).2 hC⟩ heq
    cases hprod; rfl

/-- Outside the range `1 ≤ k' ≤ min k (c - 1)`, `canonicalJohnsonCopies L k c k'` is empty. -/
theorem canonicalJohnsonCopies_eq_empty_of_not_mem_range {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (k c k' : ℕ)
    (h : ¬ (1 ≤ k' ∧ k' ≤ k ∧ k' ≤ c - 1)) :
    canonicalJohnsonCopies L k c k' = ∅ := by
  rw [canonicalJohnsonCopies_def, ite_eq_right_iff.mpr fun hc' ↦ (h hc').elim]

/-- Every vertex set `s` in a canonical `(C, R)`-copy `A ∈ canonicalJohnsonCopies L k c k'` has
cardinality `k`. -/
theorem card_eq_of_mem_canonicalJohnsonCopies {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] {k c k' : ℕ} {A : Finset (Finset V)}
    {s : Finset V} (hA : A ∈ canonicalJohnsonCopies L k c k') (hs : s ∈ A) :
    s.card = k := by
  rw [canonicalJohnsonCopies_def] at hA
  split_ifs at hA with hr
  · obtain ⟨⟨C, R⟩, hp, rfl⟩ := Finset.mem_image.mp hA
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_sdiff,
      Finset.subset_univ, true_and] at hp
    rw [canonicalJohnsonVertexImage_def, Finset.mem_image] at hs
    obtain ⟨S, _, rfl⟩ := hs
    exact card_map_subtype_union hr.2.1 hp.2.1 hp.2.2 S
  · exact (Finset.notMem_empty _ hA).elim

example :
    canonicalJohnsonCopies (⊤ : SimpleGraph (Fin 4)) 1 4 2 = ∅ ∧
      (canonicalJohnsonCopies (⊤ : SimpleGraph (Fin 4)) 1 4 2).card = 0 := by
  have h : canonicalJohnsonCopies (⊤ : SimpleGraph (Fin 4)) 1 4 2 = ∅ :=
    canonicalJohnsonCopies_eq_empty_of_not_mem_range (⊤ : SimpleGraph (Fin 4)) 1 4 2 (by omega)
  exact ⟨h, by rw [h, Finset.card_empty]⟩

end JohnsonCopies

/-! ### 2. Clique Enumeration in Token Graphs -/

section CliqueEnumeration

private lemma exists_sdiff_eq_singleton_of_tokenAdj {V : Type*} [DecidableEq V] {L : SimpleGraph V}
    {k : ℕ} {s t : {s : Finset V // s.card = k}} (h : (tokenGraph L k).Adj s t) :
    ∃ v w, s.1 \ t.1 = {v} ∧ t.1 \ s.1 = {w} ∧ L.Adj v w :=
  tokenGraph_adj_iff_sdiff.mp h

private lemma sdiff_eq_singleton_of_tokenAdj_mem {V : Type*} [DecidableEq V] {L : SimpleGraph V}
    {k : ℕ} {a b : {s : Finset V // s.card = k}} (hadj : (tokenGraph L k).Adj a b)
    {y : V} (hya : y ∈ a.1) (hyb : y ∉ b.1) : a.1 \ b.1 = {y} := by
  have hc := (tokenGraph_adj_iff_johnsonGraph.mp hadj).1
  rw [johnsonGraph_adj] at hc
  have hsd : (a.1 \ b.1).card = 1 := by
    have := Finset.card_sdiff_add_card_inter a.1 b.1; rw [a.2] at this; omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hsd
  exact (Finset.mem_singleton.mp (hu ▸ Finset.mem_sdiff.mpr ⟨hya, hyb⟩)) ▸ hu

private lemma erase_subset_of_tokenAdj_mem {V : Type*} [DecidableEq V] {L : SimpleGraph V}
    {k : ℕ} {a b : {s : Finset V // s.card = k}} (hadj : (tokenGraph L k).Adj a b)
    {y : V} (hya : y ∈ a.1) (hyb : y ∉ b.1) : a.1.erase y ⊆ b.1 := by
  have hu := sdiff_eq_singleton_of_tokenAdj_mem hadj hya hyb
  intro z hz; obtain ⟨hzne, hza⟩ := Finset.mem_erase.mp hz
  by_contra hzb; exact hzne (Finset.mem_singleton.mp (hu ▸ Finset.mem_sdiff.mpr ⟨hza, hzb⟩))

private lemma mem_clique_flower_or_coflower {V : Type*} [DecidableEq V] {L : SimpleGraph V}
    {k c : ℕ} {K : Finset {s : Finset V // s.card = k}} (hc : 3 ≤ c) (hk : 1 ≤ k)
    (hK : (tokenGraph L k).IsNClique c K) :
    (∃ C R : Finset V, L.IsNClique c C ∧ Disjoint R C ∧ R.card = k - 1 ∧
      (∀ s ∈ K, ∃ v ∈ C, s.1 = insert v R)) ∨
    (∃ C R : Finset V, c - 1 ≤ k ∧ L.IsNClique c C ∧ Disjoint R C ∧ R.card = k - (c - 1) ∧
      (∀ s ∈ K, ∃ v ∈ C, s.1 = C.erase v ∪ R)) := by
  classical
  obtain ⟨s₀, hs₀, s₁, hs₁, hs₀₁⟩ := Finset.one_lt_card.mp (by rw [hK.card_eq]; omega : 1 < K.card)
  have hK_erase : 0 < ((K.erase s₀).erase s₁).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hs₀₁.symm, hs₁⟩),
      Finset.card_erase_of_mem hs₀, hK.card_eq]; omega
  obtain ⟨s₂, hs₂'⟩ := Finset.card_pos.mp hK_erase
  have hs₂₁ : s₂ ≠ s₁ := (Finset.mem_erase.mp hs₂').1
  have hs₂₀ : s₂ ≠ s₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hs₂').2).1
  have hs₂ : s₂ ∈ K := (Finset.mem_erase.mp (Finset.mem_erase.mp hs₂').2).2
  obtain ⟨a₀, a₁, ha₀s, ha₁s, ha₀₁⟩ :=
    exists_sdiff_eq_singleton_of_tokenAdj (hK.isClique hs₀ hs₁ hs₀₁)
  let I : Finset V := s₀.1 ∩ s₁.1
  have ha₀_in : a₀ ∈ s₀.1 ∧ a₀ ∉ s₁.1 :=
    Finset.mem_sdiff.mp (ha₀s ▸ Finset.mem_singleton_self a₀)
  have ha₁_in : a₁ ∈ s₁.1 ∧ a₁ ∉ s₀.1 :=
    Finset.mem_sdiff.mp (ha₁s ▸ Finset.mem_singleton_self a₁)
  have ha₀I : a₀ ∉ I := fun h ↦ ha₀_in.2 (Finset.mem_inter.mp h).2
  have ha₁I : a₁ ∉ I := fun h ↦ ha₁_in.2 (Finset.mem_inter.mp h).1
  have hI_card : I.card = k - 1 := by
    have h := Finset.card_sdiff_add_card_inter s₀.1 s₁.1
    rw [ha₀s, Finset.card_singleton, s₀.2] at h; change 1 + I.card = k at h; omega
  have ins_eq : ∀ {u : {s : Finset V // s.card = k}} {z : V},
      I ⊆ u.1 → z ∈ u.1 → z ∉ I → u.1 = insert z I := fun {u z} hIu hzu hzI ↦
    (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hzu, hIu⟩)
      (by rw [Finset.card_insert_of_notMem hzI, u.2, hI_card]; omega)).symm
  have hs₀_eq : s₀.1 = insert a₀ I := ins_eq Finset.inter_subset_left ha₀_in.1 ha₀I
  have hs₁_eq : s₁.1 = insert a₁ I := ins_eq Finset.inter_subset_right ha₁_in.1 ha₁I
  by_cases hI_sub : I ⊆ s₂.1
  · left
    have hI_all : ∀ s ∈ K, I ⊆ s.1 := fun s hs ↦ by
      by_cases hss₀ : s = s₀; · exact hss₀ ▸ Finset.inter_subset_left
      by_cases hss₁ : s = s₁; · exact hss₁ ▸ Finset.inter_subset_right
      by_cases hss₂ : s = s₂; · exact hss₂ ▸ hI_sub
      by_contra hnot; obtain ⟨y, hyI, hys⟩ := Finset.not_subset.mp hnot
      have hsub₀ := erase_subset_of_tokenAdj_mem (hK.isClique hs₀ hs (Ne.symm hss₀))
        (Finset.inter_subset_left hyI) hys
      have hsub₁ := erase_subset_of_tokenAdj_mem (hK.isClique hs₁ hs (Ne.symm hss₁))
        (Finset.inter_subset_right hyI) hys
      have hsub₂ := erase_subset_of_tokenAdj_mem (hK.isClique hs₂ hs (Ne.symm hss₂))
        (hI_sub hyI) hys
      have ha₀s' : a₀ ∈ s.1 := hsub₀ (Finset.mem_erase.mpr ⟨fun h ↦ ha₀I (h ▸ hyI), ha₀_in.1⟩)
      have ha₁s' : a₁ ∈ s.1 := hsub₁ (Finset.mem_erase.mpr ⟨fun h ↦ ha₁I (h ▸ hyI), ha₁_in.1⟩)
      obtain ⟨x, hxs₂, hxI⟩ : ∃ x ∈ s₂.1, x ∉ I := by
        by_contra hallI; push Not at hallI
        have hle := Finset.card_le_card hallI; rw [s₂.2, hI_card] at hle; omega
      have hxs : x ∈ s.1 := hsub₂ (Finset.mem_erase.mpr ⟨fun h ↦ hxI (h ▸ hyI), hxs₂⟩)
      have hxa₀ : x ≠ a₀ := fun h ↦ hs₂₀ <| Subtype.ext <|
        (ins_eq hI_sub (h ▸ hxs₂) ha₀I).trans hs₀_eq.symm
      have hxa₁ : x ≠ a₁ := fun h ↦ hs₂₁ <| Subtype.ext <|
        (ins_eq hI_sub (h ▸ hxs₂) ha₁I).trans hs₁_eq.symm
      have h3c : ({a₀, a₁, x} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [L.ne_of_adj ha₀₁, hxa₀.symm]),
          Finset.card_pair hxa₁.symm]
      have hdj : Disjoint ({a₀, a₁, x} : Finset V) (I.erase y) :=
        Finset.disjoint_left.mpr fun z hz hze ↦ by
          have hzI := Finset.mem_of_mem_erase hze
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> contradiction
      have hbig : ({a₀, a₁, x} ∪ I.erase y) ⊆ s.1 := Finset.union_subset
        (by simp [Finset.insert_subset_iff, ha₀s', ha₁s', hxs])
        (fun _ hz ↦ hsub₀ (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1,
          Finset.inter_subset_left (Finset.mem_erase.mp hz).2⟩))
      have hle := Finset.card_le_card hbig
      rw [Finset.card_union_of_disjoint hdj, h3c, Finset.card_erase_of_mem hyI, hI_card, s.2] at hle
      omega
    let C := K.biUnion (fun s ↦ s.1 \ I)
    have hs_uniq : ∀ s ∈ K, ∃! v, v ∉ I ∧ s.1 = insert v I := fun s hs ↦ by
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (show (s.1 \ I).card = 1 by
        rw [Finset.card_sdiff_of_subset (hI_all s hs), s.2, hI_card]; omega)
      have hmem : v ∈ s.1 ∧ v ∉ I := Finset.mem_sdiff.mp (hv ▸ Finset.mem_singleton_self v)
      refine ⟨v, ⟨hmem.2, ins_eq (hI_all s hs) hmem.1 hmem.2⟩, fun w ⟨hwI, hsw⟩ ↦
        Finset.mem_singleton.mp (hv ▸ Finset.mem_sdiff.mpr ⟨hsw ▸ Finset.mem_insert_self w I, hwI⟩)⟩
    have hC_disj : Disjoint I C := Finset.disjoint_left.mpr fun x hxI hxC ↦
      let ⟨_, _, hxs⟩ := Finset.mem_biUnion.mp hxC; (Finset.mem_sdiff.mp hxs).2 hxI
    have hC_mem : ∀ s ∈ K, ∃ v ∈ C, s.1 = insert v I := fun s hs ↦
      let ⟨v, ⟨hvI, hsv⟩, _⟩ := hs_uniq s hs
      ⟨v, Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_sdiff.mpr
        ⟨hsv ▸ Finset.mem_insert_self v I, hvI⟩⟩, hsv⟩
    have hC_card : C.card = c := by
      rw [← hK.card_eq]; symm
      refine Finset.card_bij (fun s hs ↦ (hs_uniq s hs).choose)
        (fun s hs ↦ let hv := (hs_uniq s hs).choose_spec.1; Finset.mem_biUnion.mpr ⟨s, hs,
          Finset.mem_sdiff.mpr ⟨(Finset.ext_iff.mp hv.2 _).mpr (Finset.mem_insert_self _ _), hv.1⟩⟩)
        (fun s hs t ht heq ↦ Subtype.ext <| by
          rw [(hs_uniq s hs).choose_spec.1.2, (hs_uniq t ht).choose_spec.1.2, heq])
        (fun v hv ↦ by
          obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.mp hv
          obtain ⟨hv_in, hvI⟩ := Finset.mem_sdiff.mp hvs
          exact ⟨s, hs, ((Finset.mem_insert.mp
            ((hs_uniq s hs).choose_spec.1.2 ▸ hv_in)).resolve_right hvI).symm⟩)
    refine ⟨C, I, ⟨fun x hx y hy hxy ↦ ?_, hC_card⟩, hC_disj, hI_card, hC_mem⟩
    obtain ⟨sx, hsx, hxs⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨sy, hsy, hys⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨hx_in, hxI⟩ := Finset.mem_sdiff.mp hxs
    obtain ⟨hy_in, hyI⟩ := Finset.mem_sdiff.mp hys
    have hsx_eq := ins_eq (hI_all sx hsx) hx_in hxI
    have hsy_eq := ins_eq (hI_all sy hsy) hy_in hyI
    have hsxy : sx ≠ sy := fun h ↦
      ((Finset.mem_insert.mp (hsy_eq ▸ h ▸ hx_in)).resolve_right hxI) |> hxy
    obtain ⟨v, w, hsv, htw, hadj⟩ :=
      exists_sdiff_eq_singleton_of_tokenAdj (hK.isClique hsx hsy hsxy)
    have hxv : x = v := Finset.mem_singleton.mp (hsv ▸ Finset.mem_sdiff.mpr ⟨hx_in, fun h ↦
      (Finset.mem_insert.mp (hsy_eq ▸ h)).elim hxy hxI⟩)
    have hyw : y = w := Finset.mem_singleton.mp (htw ▸ Finset.mem_sdiff.mpr ⟨hy_in, fun h ↦
      (Finset.mem_insert.mp (hsx_eq ▸ h)).elim hxy.symm hyI⟩)
    exact hxv ▸ hyw ▸ hadj
  · right
    let B : Finset V := s₀.1 ∪ s₁.1
    have hB_card : B.card = k + 1 := by
      have h := Finset.card_union_add_card_inter s₀.1 s₁.1
      rw [s₀.2, s₁.2] at h; change B.card + I.card = k + k at h; omega
    obtain ⟨y, hyI, hy₂⟩ := Finset.not_subset.mp hI_sub
    have ha₁_in_₂ : a₁ ∈ s₂.1 := erase_subset_of_tokenAdj_mem (hK.isClique hs₁ hs₂ hs₂₁.symm)
      (Finset.inter_subset_right hyI) hy₂ (Finset.mem_erase.mpr ⟨fun h ↦ ha₁I (h ▸ hyI), ha₁_in.1⟩)
    have hs₂_sub_B : s₂.1 ⊆ B := fun z hz ↦ by
      by_contra hzB
      have hsd₀ := sdiff_eq_singleton_of_tokenAdj_mem (hK.isClique hs₂ hs₀ hs₂₀) hz
        (fun h ↦ hzB (Finset.mem_union_left _ h))
      have ha₁_sd : a₁ ∈ s₂.1 \ s₀.1 := Finset.mem_sdiff.mpr ⟨ha₁_in_₂, ha₁_in.2⟩
      rw [hsd₀, Finset.mem_singleton] at ha₁_sd
      exact hzB (Finset.mem_union_right _ (ha₁_sd ▸ ha₁_in.1))
    have hB_all : ∀ s ∈ K, s.1 ⊆ B := fun s hs ↦ by
      by_contra hnot; obtain ⟨x, hxs, hxB⟩ := Finset.not_subset.mp hnot
      have hx₀ : x ∉ s₀.1 := fun h ↦ hxB (Finset.mem_union_left _ h)
      have hx₁ : x ∉ s₁.1 := fun h ↦ hxB (Finset.mem_union_right _ h)
      have hss₀ : s ≠ s₀ := fun h ↦ hx₀ (h ▸ hxs)
      have hss₁ : s ≠ s₁ := fun h ↦ hx₁ (h ▸ hxs)
      have hss₂ : s ≠ s₂ := fun h ↦ hxB (hs₂_sub_B (h ▸ hxs))
      have hsd₀ := sdiff_eq_singleton_of_tokenAdj_mem (hK.isClique hs hs₀ hss₀) hxs hx₀
      have hsd₁ := sdiff_eq_singleton_of_tokenAdj_mem (hK.isClique hs hs₁ hss₁) hxs hx₁
      have hs_eq : s.1 = insert x I := Finset.eq_of_subset_of_card_le (fun z hz ↦ by
        rw [Finset.mem_insert]; by_cases hzx : z = x; · exact Or.inl hzx
        refine Or.inr (Finset.mem_inter.mpr ⟨?_, ?_⟩)
        · by_contra hz₀; exact hzx (Finset.mem_singleton.mp (hsd₀ ▸ Finset.mem_sdiff.mpr ⟨hz, hz₀⟩))
        · by_contra hz₁
          exact hzx (Finset.mem_singleton.mp (hsd₁ ▸ Finset.mem_sdiff.mpr ⟨hz, hz₁⟩)))
        (by rw [Finset.card_insert_of_notMem (fun h ↦ hx₀ (Finset.inter_subset_left h)),
          hI_card, s.2]; omega)
      have h2le : 2 ≤ (s.1 \ s₂.1).card := by
        rw [← Finset.card_pair (fun h ↦ hx₀ (h ▸ Finset.inter_subset_left hyI) : x ≠ y)]
        refine Finset.card_le_card fun z hz ↦ ?_
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_sdiff.mpr ⟨hxs, fun h ↦ hxB (hs₂_sub_B h)⟩
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_sdiff.mpr ⟨hs_eq ▸ Finset.mem_insert_of_mem hyI, hy₂⟩
      have hc := (tokenGraph_adj_iff_johnsonGraph.mp (hK.isClique hs hs₂ hss₂)).1
      rw [johnsonGraph_adj] at hc
      have hcard := Finset.card_sdiff_add_card_inter s.1 s₂.1; rw [s.2] at hcard; omega
    let C := K.biUnion (fun s ↦ B \ s.1); let R := B \ C
    have erase_eq : ∀ {u}, u ∈ K → ∀ {z : V}, z ∈ B \ u.1 → u.1 = B.erase z :=
      fun {u} hu {z} hz ↦ Finset.eq_of_subset_of_card_le (fun a ha ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_sdiff.mp hz).2 (h ▸ ha), hB_all u hu ha⟩)
        (by rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mp hz).1, hB_card, u.2]; omega)
    have hs_uniq : ∀ s ∈ K, ∃! v, v ∈ B ∧ s.1 = B.erase v := fun s hs ↦ by
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (show (B \ s.1).card = 1 by
        rw [Finset.card_sdiff_of_subset (hB_all s hs), hB_card, s.2]; omega)
      have hmem : v ∈ B \ s.1 := hv ▸ Finset.mem_singleton_self v
      refine ⟨v, ⟨(Finset.mem_sdiff.mp hmem).1, erase_eq hs hmem⟩, fun w ⟨hwB, hsw⟩ ↦
        Finset.mem_singleton.mp (hv ▸ Finset.mem_sdiff.mpr ⟨hwB, hsw ▸ Finset.notMem_erase w B⟩)⟩
    have hC_sub_B : C ⊆ B := Finset.biUnion_subset.mpr fun _ _ ↦ Finset.sdiff_subset
    have hC_card : C.card = c := by
      rw [← hK.card_eq]; symm
      refine Finset.card_bij (fun s hs ↦ (hs_uniq s hs).choose)
        (fun s hs ↦ let hv := (hs_uniq s hs).choose_spec.1; Finset.mem_biUnion.mpr ⟨s, hs,
          Finset.mem_sdiff.mpr
            ⟨hv.1, (Finset.ext_iff.mp hv.2 _).not.mpr (Finset.notMem_erase _ _)⟩⟩)
        (fun s hs t ht heq ↦ Subtype.ext <| by
          rw [(hs_uniq s hs).choose_spec.1.2, (hs_uniq t ht).choose_spec.1.2, heq])
        (fun v hv ↦ by
          obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.mp hv
          obtain ⟨hvB, hvs'⟩ := Finset.mem_sdiff.mp hvs
          exact ⟨s, hs, by_contra fun hne ↦
            hvs' ((hs_uniq s hs).choose_spec.1.2 ▸ Finset.mem_erase.mpr ⟨Ne.symm hne, hvB⟩)⟩)
    have hck : c - 1 ≤ k := by
      have := Finset.card_le_card hC_sub_B; rw [hC_card, hB_card] at this; omega
    have hR_card : R.card = k - (c - 1) := by
      rw [Finset.card_sdiff_of_subset hC_sub_B, hB_card, hC_card]; omega
    have hC_mem : ∀ s ∈ K, ∃ v ∈ C, s.1 = C.erase v ∪ R := fun s hs ↦ by
      obtain ⟨v, ⟨hvB, hsv⟩, _⟩ := hs_uniq s hs
      have hvC : v ∈ C := Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_sdiff.mpr
        ⟨hvB, hsv ▸ Finset.notMem_erase v B⟩⟩
      refine ⟨v, hvC, ?_⟩
      rw [hsv]; ext x; simp only [R, Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun ⟨hxne, hxB⟩ ↦ if hxC : x ∈ C then Or.inl ⟨hxne, hxC⟩ else Or.inr ⟨hxB, hxC⟩,
        fun h ↦ h.elim (fun ⟨hxne, hxC⟩ ↦ ⟨hxne, hC_sub_B hxC⟩)
          fun ⟨hxB, hxC⟩ ↦ ⟨fun h ↦ hxC (h ▸ hvC), hxB⟩⟩
    refine ⟨C, R, hck, ⟨fun x hx y hy hxy ↦ ?_, hC_card⟩, disjoint_sdiff_self_left, hR_card, hC_mem⟩
    obtain ⟨sx, hsx, hxs⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨sy, hsy, hys⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨hxB, hxs'⟩ := Finset.mem_sdiff.mp hxs; obtain ⟨hyB, hys'⟩ := Finset.mem_sdiff.mp hys
    have hsxy : sx ≠ sy := fun h ↦ hxs' (h ▸ erase_eq hsy hys ▸ Finset.mem_erase.mpr ⟨hxy, hxB⟩)
    obtain ⟨v, w, hsv, htw, hadj⟩ :=
      exists_sdiff_eq_singleton_of_tokenAdj (hK.isClique hsx hsy hsxy)
    have hyv : y = v := Finset.mem_singleton.mp
      (hsv ▸ Finset.mem_sdiff.mpr ⟨erase_eq hsx hxs ▸ Finset.mem_erase.mpr ⟨hxy.symm, hyB⟩, hys'⟩)
    have hxw : x = w := Finset.mem_singleton.mp
      (htw ▸ Finset.mem_sdiff.mpr ⟨erase_eq hsy hys ▸ Finset.mem_erase.mpr ⟨hxy, hxB⟩, hxs'⟩)
    exact (hyv ▸ hxw ▸ hadj).symm

private lemma exists_isNClique_of_isNClique_tokenGraph {V : Type*} [DecidableEq V]
    {L : SimpleGraph V} {k c : ℕ} (hc : 2 ≤ c) (hk : 1 ≤ k)
    {K : Finset {s : Finset V // s.card = k}} (hK : (tokenGraph L k).IsNClique c K) :
    ∃ C, L.IsNClique c C := by
  by_cases hc2 : c = 2
  · subst hc2
    obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.mp (by rw [hK.card_eq]; omega)
    obtain ⟨v, w, -, -, hadj⟩ := exists_sdiff_eq_singleton_of_tokenAdj (hK.isClique hs ht hst)
    exact ⟨{v, w}, by simpa using isClique_pair.mpr (fun _ ↦ hadj),
      Finset.card_pair (L.ne_of_adj hadj)⟩
  · rcases mem_clique_flower_or_coflower (by omega) hk hK with
      ⟨C, _, hC, _, _, _⟩ | ⟨C, _, _, hC, _, _, _⟩ <;> exact ⟨C, hC⟩

/-- When `k' = 1` or `k' = c - 1` lies in the `ℤ`-interval `[max 1 (k - (n - c)), min k (c - 1)]`
with `2 ≤ c ≤ Fintype.card V`, `L` contains a `c`-clique if and only if `tokenGraph L k` contains
`johnsonGraph (Fin c) k'`. -/
theorem isContained_johnsonGraph_iff_exists_isNClique {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} {k c k' : ℕ} (hc2 : 2 ≤ c) (hcn : c ≤ Fintype.card V)
    (hk'1 : 1 ≤ k') (hk'k : k' ≤ min k (c - 1))
    (hk'_low : (k : ℤ) - (Fintype.card V - c : ℤ) ≤ k')
    (hk'_end : k' = 1 ∨ k' = c - 1) :
    (∃ C, L.IsNClique c C) ↔ johnsonGraph (Fin c) k' ⊑ tokenGraph L k := by
  constructor
  · rintro ⟨C, hC⟩
    exact isContained_johnsonGraph_tokenGraph_of_isNClique hC hk'k (by omega)
  · intro hsub
    have htop_iso : Nonempty ((⊤ : SimpleGraph (Fin c)) ≃g johnsonGraph (Fin c) k') := by
      rcases hk'_end with rfl | rfl
      · exact ⟨(johnsonGraphOneIsoTop (Fin c)).symm⟩
      · have hle : c - 1 ≤ Fintype.card (Fin c) := by simp
        have h1 : Fintype.card (Fin c) - (c - 1) = 1 := by simp; omega
        have e₁ := johnsonGraphComplIso hle
        have e₂ : johnsonGraph (Fin c) (Fintype.card (Fin c) - (c - 1)) ≃g
            johnsonGraph (Fin c) 1 :=
          { toEquiv := ⟨fun s ↦ ⟨s.1, s.2.trans h1⟩, fun s ↦ ⟨s.1, s.2.trans h1.symm⟩,
              fun _ ↦ rfl, fun _ ↦ rfl⟩
            map_rel_iff' := fun {a b} ↦ by
              change (a.1 ∩ b.1).card + 1 = 1 ↔
                (a.1 ∩ b.1).card + 1 = Fintype.card (Fin c) - (c - 1)
              simp only [h1] }
        exact ⟨((e₁.trans e₂).trans (johnsonGraphOneIsoTop (Fin c))).symm⟩
    obtain ⟨e⟩ := htop_iso
    have hnot_free : ¬ (tokenGraph L k).CliqueFree c :=
      (not_cliqueFree_iff_top_isContained c).mpr (by simpa using e.isContained.trans hsub)
    rw [CliqueFree] at hnot_free; push Not at hnot_free
    obtain ⟨K, hK⟩ := hnot_free
    exact exists_isNClique_of_isNClique_tokenGraph hc2 (by omega) hK

/-- When `2 ≤ c ≤ Fintype.card V`, `1 ≤ k ≤ Fintype.card V - 1`, and at least one endpoint
`1` or `c - 1` lies in `{max 1 (k - (n - c)), ..., min k (c - 1)}` (i.e., `k ≤ n - c + 1` or
`c - 1 ≤ k`), `L` contains a `c`-clique iff `tokenGraph L k` contains `johnsonGraph (Fin c) k'`
for all `k'` in the interval. -/
theorem isContained_johnsonGraph_forall_iff_exists_isNClique {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} {k c : ℕ} (hc2 : 2 ≤ c) (hcn : c ≤ Fintype.card V)
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1)
    (hend : k ≤ Fintype.card V - c + 1 ∨ c - 1 ≤ k) :
    (∃ C, L.IsNClique c C) ↔
      ∀ k' : ℕ, (k : ℤ) - (Fintype.card V - c : ℤ) ≤ k' → 1 ≤ k' → k' ≤ min k (c - 1) →
        johnsonGraph (Fin c) k' ⊑ tokenGraph L k := by
  constructor
  · rintro ⟨C, hC⟩ k' hk'_low hk'1 hk'k
    exact isContained_johnsonGraph_tokenGraph_of_isNClique hC hk'k (by omega)
  · intro hall
    rcases hend with hlow | hhi
    · exact (isContained_johnsonGraph_iff_exists_isNClique hc2 hcn le_rfl (le_min hk1 (by omega))
        (by omega) (Or.inl rfl)).mpr (hall 1 (by omega) le_rfl (le_min hk1 (by omega)))
    · exact (isContained_johnsonGraph_iff_exists_isNClique hc2 hcn (by omega) (le_min hhi le_rfl)
        (by omega) (Or.inr rfl)).mpr (hall (c - 1) (by omega) (by omega) (le_min hhi le_rfl))

/-- Special case `c = 2`, `k' = 1`: for `1 ≤ k ≤ Fintype.card V - 1`, `L` has an edge iff
`johnsonGraph (Fin 2) 1 ⊑ tokenGraph L k`. -/
theorem isContained_johnsonGraph_two_one_iff {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    (∃ C, L.IsNClique 2 C) ↔ johnsonGraph (Fin 2) 1 ⊑ tokenGraph L k := by
  have hn2 : 2 ≤ Fintype.card V := by omega
  exact isContained_johnsonGraph_iff_exists_isNClique le_rfl hn2 le_rfl
    (le_min hk1 le_rfl) (by omega) (Or.inl rfl)

private def flowerCliqueSet {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (C R : Finset V) : Finset {s : Finset V // s.card = k} :=
  Finset.univ.filter fun s ↦ ∃ v ∈ C, s.1 = insert v R

private def coflowerCliqueSet {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (C R : Finset V) : Finset {s : Finset V // s.card = k} :=
  Finset.univ.filter fun s ↦ ∃ v ∈ C, s.1 = C.erase v ∪ R

private lemma card_insert_disjoint {V : Type*} [DecidableEq V] {k : ℕ} {C R : Finset V} {v : V}
    (hk : 1 ≤ k) (hvC : v ∈ C) (hRC : Disjoint R C) (hR : R.card = k - 1) :
    (insert v R).card = k := by
  rw [Finset.card_insert_of_notMem (Finset.disjoint_right.mp hRC hvC), hR]; omega

private lemma card_erase_union_disjoint {V : Type*} [DecidableEq V] {k c : ℕ} {C R : Finset V}
    {v : V} (hck : c - 1 ≤ k) (hvC : v ∈ C) (hC : C.card = c) (hRC : Disjoint R C)
    (hR : R.card = k - (c - 1)) : (C.erase v ∪ R).card = k := by
  rw [Finset.card_union_of_disjoint (Disjoint.mono_left (Finset.erase_subset v C) hRC.symm),
    Finset.card_erase_of_mem hvC, hC, hR]; omega

private lemma flowerCliqueSet_isNClique {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} {k c : ℕ} {C R : Finset V} (hk : 1 ≤ k) (hC : L.IsNClique c C)
    (hRC : Disjoint R C) (hR_card : R.card = k - 1) :
    (tokenGraph L k).IsNClique c (flowerCliqueSet k C R) := by
  refine ⟨fun s hs t ht hst ↦ ?_, ?_⟩
  · simp only [flowerCliqueSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and] at hs ht
    obtain ⟨v, hvC, hsv⟩ := hs; obtain ⟨w, hwC, htw⟩ := ht
    have hvw : v ≠ w := fun h ↦ hst (Subtype.ext (by rw [hsv, htw, h]))
    have hvR : v ∉ R := Finset.disjoint_right.mp hRC hvC
    have hwR : w ∉ R := Finset.disjoint_right.mp hRC hwC
    refine tokenGraph_adj_iff_sdiff.mpr ⟨v, w, ?_, ?_, hC.isClique hvC hwC hvw⟩ <;>
      · rw [hsv, htw]; ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]; grind
  · rw [← hC.card_eq]; symm
    refine Finset.card_bij (fun v hvC ↦ ⟨insert v R, card_insert_disjoint hk hvC hRC hR_card⟩)
      (fun v hvC ↦ by simpa [flowerCliqueSet] using ⟨v, hvC, rfl⟩)
      (fun v hvC w _ heq ↦ by
        have h : insert v R = insert w R := congrArg Subtype.val heq
        exact (Finset.mem_insert.mp (h ▸ Finset.mem_insert_self v R)).resolve_right
          (Finset.disjoint_right.mp hRC hvC))
      (fun s hs ↦ by
        simp only [flowerCliqueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        obtain ⟨v, hvC, hsv⟩ := hs; exact ⟨v, hvC, Subtype.ext hsv.symm⟩)

private lemma flowerCliqueSet_common {V : Type*} [Fintype V] [DecidableEq V] {k c : ℕ}
    {C R : Finset V} (hc : 2 ≤ c) (hk : 1 ≤ k) (hC_card : C.card = c)
    (hRC : Disjoint R C) (hR_card : R.card = k - 1) :
    Finset.univ.filter (fun x : V ↦ ∀ s ∈ flowerCliqueSet k C R, x ∈ s.1) = R := by
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, flowerCliqueSet]
  refine ⟨fun hall ↦ ?_, fun hxR s ⟨_, _, hsv⟩ ↦ hsv ▸ Finset.mem_insert_of_mem hxR⟩
  obtain ⟨v, hvC, w, hwC, hvw⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
  have hxv := hall ⟨insert v R, card_insert_disjoint hk hvC hRC hR_card⟩ ⟨v, hvC, rfl⟩
  have hxw := hall ⟨insert w R, card_insert_disjoint hk hwC hRC hR_card⟩ ⟨w, hwC, rfl⟩
  simp only [Finset.mem_insert] at hxv hxw
  exact hxv.elim (fun h ↦ hxw.resolve_left (h ▸ hvw)) id

private lemma flowerCliqueSet_biUnion {V : Type*} [Fintype V] [DecidableEq V] {k c : ℕ}
    {C R : Finset V} (hc : 1 ≤ c) (hk : 1 ≤ k) (hC_card : C.card = c)
    (hRC : Disjoint R C) (hR_card : R.card = k - 1) :
    (flowerCliqueSet k C R).biUnion (fun s ↦ s.1) = C ∪ R := by
  ext x; simp only [Finset.mem_biUnion, flowerCliqueSet, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_union]
  refine ⟨fun ⟨_, ⟨v, hvC, hsv⟩, hxs⟩ ↦
      (Finset.mem_insert.mp (hsv ▸ hxs)).elim (fun h ↦ Or.inl (by rw [h]; exact hvC)) Or.inr, ?_⟩
  rintro (hxC | hxR)
  · exact ⟨⟨insert x R, card_insert_disjoint hk hxC hRC hR_card⟩,
      ⟨x, hxC, rfl⟩, Finset.mem_insert_self x R⟩
  · obtain ⟨v, hvC⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    exact ⟨⟨insert v R, card_insert_disjoint hk hvC hRC hR_card⟩,
      ⟨v, hvC, rfl⟩, Finset.mem_insert_of_mem hxR⟩

private lemma flowerCliqueSet_injOn {V : Type*} [Fintype V] [DecidableEq V] {k c : ℕ}
    (hc : 2 ≤ c) (hk : 1 ≤ k) :
    Set.InjOn (fun p : (_ : Finset V) × Finset V ↦ flowerCliqueSet k p.fst p.snd)
      {p : (_ : Finset V) × Finset V |
        p.fst.card = c ∧ Disjoint p.snd p.fst ∧ p.snd.card = k - 1} := by
  rintro ⟨C₁, R₁⟩ ⟨hC₁, hRC₁, hR₁⟩ ⟨C₂, R₂⟩ ⟨hC₂, hRC₂, hR₂⟩ heq
  dsimp only at hC₁ hRC₁ hR₁ hC₂ hRC₂ hR₂ heq
  have hR_eq : R₁ = R₂ := (flowerCliqueSet_common hc hk hC₁ hRC₁ hR₁).symm.trans
    (heq ▸ flowerCliqueSet_common hc hk hC₂ hRC₂ hR₂)
  have hC_eq : C₁ = C₂ := by
    rw [← Finset.union_sdiff_cancel_right hRC₁.symm, ← Finset.union_sdiff_cancel_right hRC₂.symm,
      ← flowerCliqueSet_biUnion (by omega) hk hC₁ hRC₁ hR₁,
      ← flowerCliqueSet_biUnion (by omega) hk hC₂ hRC₂ hR₂, heq, hR_eq]
  subst hC_eq hR_eq; rfl

private lemma coflowerCliqueSet_isNClique {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} {k c : ℕ} {C R : Finset V} (hck : c - 1 ≤ k)
    (hC : L.IsNClique c C) (hRC : Disjoint R C) (hR_card : R.card = k - (c - 1)) :
    (tokenGraph L k).IsNClique c (coflowerCliqueSet k C R) := by
  refine ⟨fun s hs t ht hst ↦ ?_, ?_⟩
  · simp only [coflowerCliqueSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and] at hs ht
    obtain ⟨v, hvC, hsv⟩ := hs; obtain ⟨w, hwC, htw⟩ := ht
    have hvw : v ≠ w := fun h ↦ hst (Subtype.ext (by rw [hsv, htw, h]))
    have hvR : v ∉ R := Finset.disjoint_right.mp hRC hvC
    have hwR : w ∉ R := Finset.disjoint_right.mp hRC hwC
    refine tokenGraph_adj_iff_sdiff.mpr ⟨w, v, ?_, ?_, hC.isClique hwC hvC hvw.symm⟩ <;>
      · rw [hsv, htw]; ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase]; grind
  · rw [← hC.card_eq]; symm
    refine Finset.card_bij
      (fun v hvC ↦ ⟨C.erase v ∪ R, card_erase_union_disjoint hck hvC hC.card_eq hRC hR_card⟩)
      (fun v hvC ↦ by simpa [coflowerCliqueSet] using ⟨v, hvC, rfl⟩)
      (fun v _ w hwC heq ↦ by_contra fun hvw ↦ by
        have h : C.erase v ∪ R = C.erase w ∪ R := congrArg Subtype.val heq
        exact (Finset.mem_union.mp (h ▸ Finset.mem_union_left R
          (Finset.mem_erase.mpr ⟨Ne.symm hvw, hwC⟩))).elim
          (Finset.notMem_erase w C) (Finset.disjoint_right.mp hRC hwC))
      (fun s hs ↦ by
        simp only [coflowerCliqueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        obtain ⟨v, hvC, hsv⟩ := hs; exact ⟨v, hvC, Subtype.ext hsv.symm⟩)

private lemma coflowerCliqueSet_common {V : Type*} [Fintype V] [DecidableEq V] {k c : ℕ}
    {C R : Finset V} (hck : c - 1 ≤ k) (hc : 1 ≤ c) (hC_card : C.card = c)
    (hRC : Disjoint R C) (hR_card : R.card = k - (c - 1)) :
    Finset.univ.filter (fun x : V ↦ ∀ s ∈ coflowerCliqueSet k C R, x ∈ s.1) = R := by
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, coflowerCliqueSet]
  refine ⟨fun hall ↦ ?_, fun hxR s ⟨_, _, hsv⟩ ↦ hsv ▸ Finset.mem_union_right _ hxR⟩
  by_contra hxR
  obtain ⟨v, hvC⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  have hxv := hall ⟨C.erase v ∪ R, card_erase_union_disjoint hck hvC hC_card hRC hR_card⟩
    ⟨v, hvC, rfl⟩
  have hxC : x ∈ C :=
    (Finset.mem_union.mp hxv).elim (fun h ↦ Finset.erase_subset _ _ h) (fun h ↦ (hxR h).elim)
  have hxx := hall ⟨C.erase x ∪ R, card_erase_union_disjoint hck hxC hC_card hRC hR_card⟩
    ⟨x, hxC, rfl⟩
  exact (Finset.mem_union.mp hxx).elim (Finset.notMem_erase x C) hxR

private lemma coflowerCliqueSet_biUnion {V : Type*} [Fintype V] [DecidableEq V] {k c : ℕ}
    {C R : Finset V} (hck : c - 1 ≤ k) (hc : 2 ≤ c) (hC_card : C.card = c)
    (hRC : Disjoint R C) (hR_card : R.card = k - (c - 1)) :
    (coflowerCliqueSet k C R).biUnion (fun s ↦ s.1) = C ∪ R := by
  ext x; simp only [Finset.mem_biUnion, coflowerCliqueSet, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_union]
  refine ⟨fun ⟨_, ⟨_, _, hsv⟩, hxs⟩ ↦ (Finset.mem_union.mp (hsv ▸ hxs)).elim
      (fun h ↦ Or.inl (Finset.erase_subset _ _ h)) Or.inr, ?_⟩
  rintro (hxC | hxR)
  · obtain ⟨a, haC, b, hbC, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
    let v := if a = x then b else a
    have hvC : v ∈ C := by dsimp only [v]; split_ifs <;> assumption
    have hvx : v ≠ x := by dsimp only [v]; split_ifs with h <;> [exact h ▸ hab.symm; exact h]
    exact ⟨⟨C.erase v ∪ R, card_erase_union_disjoint hck hvC hC_card hRC hR_card⟩,
      ⟨v, hvC, rfl⟩, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hvx.symm, hxC⟩)⟩
  · obtain ⟨v, hvC⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    exact ⟨⟨C.erase v ∪ R, card_erase_union_disjoint hck hvC hC_card hRC hR_card⟩,
      ⟨v, hvC, rfl⟩, Finset.mem_union_right _ hxR⟩

private lemma coflowerCliqueSet_injOn {V : Type*} [Fintype V] [DecidableEq V] {k c : ℕ}
    (hck : c - 1 ≤ k) (hc : 2 ≤ c) :
    Set.InjOn (fun p : (_ : Finset V) × Finset V ↦ coflowerCliqueSet k p.fst p.snd)
      {p : (_ : Finset V) × Finset V |
        p.fst.card = c ∧ Disjoint p.snd p.fst ∧ p.snd.card = k - (c - 1)} := by
  rintro ⟨C₁, R₁⟩ ⟨hC₁, hRC₁, hR₁⟩ ⟨C₂, R₂⟩ ⟨hC₂, hRC₂, hR₂⟩ heq
  dsimp only at hC₁ hRC₁ hR₁ hC₂ hRC₂ hR₂ heq
  have hR_eq : R₁ = R₂ := (coflowerCliqueSet_common hck (by omega) hC₁ hRC₁ hR₁).symm.trans
    (heq ▸ coflowerCliqueSet_common hck (by omega) hC₂ hRC₂ hR₂)
  have hC_eq : C₁ = C₂ := by
    rw [← Finset.union_sdiff_cancel_right hRC₁.symm, ← Finset.union_sdiff_cancel_right hRC₂.symm,
      ← coflowerCliqueSet_biUnion hck hc hC₁ hRC₁ hR₁,
      ← coflowerCliqueSet_biUnion hck hc hC₂ hRC₂ hR₂, heq, hR_eq]
  subst hC_eq hR_eq; rfl

private lemma mem_clique_sigma {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (c m : ℕ) (p : (_ : Finset V) × Finset V) :
    p ∈ ((L.cliqueFinset c).sigma fun C ↦ (Finset.univ \ C).powersetCard m) ↔
      L.IsNClique c p.1 ∧ Disjoint p.2 p.1 ∧ p.2.card = m := by
  simp only [Finset.mem_sigma, mem_cliqueFinset_iff, Finset.mem_powersetCard,
    Finset.subset_sdiff, Finset.subset_univ, true_and]

private lemma card_cliqueFinset_sigma {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (c m : ℕ) :
    ((L.cliqueFinset c).sigma fun C ↦ (Finset.univ \ C).powersetCard m).card =
      (Fintype.card V - c).choose m * (L.cliqueFinset c).card := by
  rw [Finset.card_sigma, Finset.sum_congr rfl fun C hC ↦ by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, (mem_cliqueFinset_iff.mp hC).card_eq],
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- Exact `c = 2` clique count in `tokenGraph L k` for all `k ≥ 1`, equal to
`(Fintype.card V - 2).choose (k - 1) * (L.cliqueFinset 2).card`. -/
theorem card_cliqueFinset_tokenGraph_two {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {k : ℕ} (hk : 1 ≤ k) :
    ((tokenGraph L k).cliqueFinset 2).card =
      (Fintype.card V - 2).choose (k - 1) * (L.cliqueFinset 2).card := by
  classical
  let dom := (L.cliqueFinset 2).sigma fun C ↦ (Finset.univ \ C).powersetCard (k - 1)
  have heq : (tokenGraph L k).cliqueFinset 2 = dom.image fun p ↦ flowerCliqueSet k p.1 p.2 := by
    ext K; rw [mem_cliqueFinset_iff, Finset.mem_image]
    constructor
    · intro hK
      obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.mp (by rw [hK.card_eq]; omega)
      obtain ⟨v, w, hsv, htw, hadj⟩ := exists_sdiff_eq_singleton_of_tokenAdj (hK.isClique hs ht hst)
      let C : Finset V := {v, w}; let R : Finset V := s.1 ∩ t.1
      have hC : L.IsNClique 2 C :=
        ⟨by simpa [C] using isClique_pair.mpr fun _ ↦ hadj, Finset.card_pair (L.ne_of_adj hadj)⟩
      have hv_in := Finset.mem_sdiff.mp (hsv ▸ Finset.mem_singleton_self v)
      have hw_in := Finset.mem_sdiff.mp (htw ▸ Finset.mem_singleton_self w)
      have hRC : Disjoint R C := Finset.disjoint_right.mpr fun z hz h ↦ by
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;>
          [exact hv_in.2 (Finset.mem_inter.mp h).2; exact hw_in.2 (Finset.mem_inter.mp h).1]
      have hR_card : R.card = k - 1 := by
        have h := Finset.card_sdiff_add_card_inter s.1 t.1
        change (s.1 \ t.1).card + R.card = s.1.card at h
        rw [hsv, Finset.card_singleton, s.2] at h; omega
      have hKf := flowerCliqueSet_isNClique hk hC hRC hR_card
      have hs_eq : s.1 = insert v R := by
        ext x; simp only [R, Finset.mem_insert, Finset.mem_inter]
        exact ⟨fun hx ↦ if hxt : x ∈ t.1 then Or.inr ⟨hx, hxt⟩ else
          Or.inl (Finset.mem_singleton.mp (hsv ▸ Finset.mem_sdiff.mpr ⟨hx, hxt⟩)),
          fun h ↦ h.elim (· ▸ hv_in.1) And.left⟩
      have ht_eq : t.1 = insert w R := by
        ext x; simp only [R, Finset.mem_insert, Finset.mem_inter]
        exact ⟨fun hx ↦ if hxs : x ∈ s.1 then Or.inr ⟨hxs, hx⟩ else
          Or.inl (Finset.mem_singleton.mp (htw ▸ Finset.mem_sdiff.mpr ⟨hx, hxs⟩)),
          fun h ↦ h.elim (· ▸ hw_in.1) And.right⟩
      have hK_eq : K = {s, t} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hs, Finset.singleton_subset_iff.mpr ht⟩)
        (by rw [Finset.card_pair hst, hK.card_eq])).symm
      have hK_sub : K ⊆ flowerCliqueSet k C R := hK_eq ▸ Finset.insert_subset_iff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, Finset.mem_insert_self v _, hs_eq⟩,
          Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, w, by simp [C], ht_eq⟩)⟩
      exact ⟨⟨C, R⟩, (mem_clique_sigma L 2 (k - 1) ⟨C, R⟩).mpr ⟨hC, hRC, hR_card⟩,
        (Finset.eq_of_subset_of_card_le hK_sub (by rw [hK.card_eq, hKf.card_eq])).symm⟩
    · rintro ⟨⟨C, R⟩, hp, rfl⟩
      obtain ⟨hC, hRC, hR⟩ := (mem_clique_sigma L 2 (k - 1) ⟨C, R⟩).mp hp
      exact flowerCliqueSet_isNClique hk hC hRC hR
  rw [heq, Finset.card_image_of_injOn, card_cliqueFinset_sigma]
  refine (flowerCliqueSet_injOn (c := 2) le_rfl hk).mono fun p hp ↦ ?_
  obtain ⟨hC, hRC, hR⟩ := (mem_clique_sigma L 2 (k - 1) p).mp (Finset.mem_coe.mp hp)
  exact ⟨hC.card_eq, hRC, hR⟩

/-- Exact `c`-clique count in `tokenGraph L k` for all `c ≥ 3` and `k ≥ 1`, guarding negative
lower binomial index via `if c - 1 ≤ k then ... else 0`. -/
theorem card_cliqueFinset_tokenGraph {V : Type*} [Fintype V] [DecidableEq V] (L : SimpleGraph V)
    [DecidableRel L.Adj] {k c : ℕ} (hc : 3 ≤ c) (hk : 1 ≤ k) :
    ((tokenGraph L k).cliqueFinset c).card =
      ((Fintype.card V - c).choose (k - 1) +
        (if c - 1 ≤ k then (Fintype.card V - c).choose (k - (c - 1)) else 0)) *
          (L.cliqueFinset c).card := by
  classical
  let domF := (L.cliqueFinset c).sigma fun C ↦ (Finset.univ \ C).powersetCard (k - 1)
  let domC := (L.cliqueFinset c).sigma fun C ↦ (Finset.univ \ C).powersetCard (k - (c - 1))
  let Fset := domF.image fun p ↦ flowerCliqueSet k p.1 p.2
  let Cset := if c - 1 ≤ k then domC.image fun p ↦ coflowerCliqueSet k p.1 p.2 else ∅
  have hF_card : Fset.card = (Fintype.card V - c).choose (k - 1) * (L.cliqueFinset c).card := by
    rw [← card_cliqueFinset_sigma L c (k - 1)]
    refine Finset.card_image_of_injOn ((flowerCliqueSet_injOn (c := c) (by omega) hk).mono ?_)
    intro p hp; obtain ⟨hC, hRC, hR⟩ := (mem_clique_sigma L c (k - 1) p).mp (Finset.mem_coe.mp hp)
    exact ⟨hC.card_eq, hRC, hR⟩
  have hC_card : Cset.card =
      (if c - 1 ≤ k then (Fintype.card V - c).choose (k - (c - 1)) else 0) *
        (L.cliqueFinset c).card := by
    by_cases hck : c - 1 ≤ k
    · simp only [Cset, hck, ↓reduceIte]; rw [← card_cliqueFinset_sigma L c (k - (c - 1))]
      refine Finset.card_image_of_injOn ((coflowerCliqueSet_injOn (c := c) hck (by omega)).mono
        fun p hp ↦ by
          obtain ⟨hC, hRC, hR⟩ := (mem_clique_sigma L c (k - (c - 1)) p).mp
            (Finset.mem_coe.mp hp)
          exact ⟨hC.card_eq, hRC, hR⟩)
    · simp [Cset, hck]
  have hdisj : Disjoint Fset Cset := Finset.disjoint_left.mpr fun K hKF hKC ↦ by
    by_cases hck : c - 1 ≤ k
    · simp only [Cset, hck, ↓reduceIte, Fset, Finset.mem_image] at hKF hKC
      obtain ⟨⟨C₁, R₁⟩, hp₁, rfl⟩ := hKF; obtain ⟨⟨C₂, R₂⟩, hp₂, heq⟩ := hKC
      obtain ⟨hC₁, hRC₁, hR₁⟩ := (mem_clique_sigma L c (k - 1) ⟨C₁, R₁⟩).mp hp₁
      obtain ⟨hC₂, hRC₂, hR₂⟩ := (mem_clique_sigma L c (k - (c - 1)) ⟨C₂, R₂⟩).mp hp₂
      have hR_eq : R₁ = R₂ :=
        (flowerCliqueSet_common (by omega) hk hC₁.card_eq hRC₁ hR₁).symm.trans
          (heq ▸ coflowerCliqueSet_common hck (by omega) hC₂.card_eq hRC₂ hR₂)
      have := congrArg Finset.card hR_eq; dsimp only at hR₁ hR₂; omega
    · simp [Cset, hck] at hKC
  have heq : (tokenGraph L k).cliqueFinset c = Fset ∪ Cset := by
    ext K; rw [mem_cliqueFinset_iff, Finset.mem_union]
    refine ⟨fun hK ↦ ?_, fun h ↦ h.elim (fun hKF ↦ ?_) (fun hKC ↦ ?_)⟩
    · rcases mem_clique_flower_or_coflower hc hk hK with
        ⟨C, R, hC, hRC, hR_card, hmem⟩ | ⟨C, R, hck, hC, hRC, hR_card, hmem⟩
      · exact Or.inl <| Finset.mem_image.mpr ⟨⟨C, R⟩,
          (mem_clique_sigma L c (k - 1) ⟨C, R⟩).mpr ⟨hC, hRC, hR_card⟩,
          (Finset.eq_of_subset_of_card_le (fun s hs ↦ by simpa [flowerCliqueSet] using hmem s hs)
            (by rw [hK.card_eq, (flowerCliqueSet_isNClique hk hC hRC hR_card).card_eq])).symm⟩
      · refine Or.inr ?_; simp only [Cset, hck, ↓reduceIte, Finset.mem_image]
        exact ⟨⟨C, R⟩, (mem_clique_sigma L c (k - (c - 1)) ⟨C, R⟩).mpr ⟨hC, hRC, hR_card⟩,
          (Finset.eq_of_subset_of_card_le
            (fun s hs ↦ by simpa [coflowerCliqueSet] using hmem s hs)
            (by rw [hK.card_eq,
              (coflowerCliqueSet_isNClique hck hC hRC hR_card).card_eq])).symm⟩
    · obtain ⟨⟨C, R⟩, hp, rfl⟩ := Finset.mem_image.mp hKF
      obtain ⟨hC, hRC, hR⟩ := (mem_clique_sigma L c (k - 1) ⟨C, R⟩).mp hp
      exact flowerCliqueSet_isNClique hk hC hRC hR
    · by_cases hck : c - 1 ≤ k
      · simp only [Cset, hck, ↓reduceIte, Finset.mem_image] at hKC
        obtain ⟨⟨C, R⟩, hp, rfl⟩ := hKC
        obtain ⟨hC, hRC, hR⟩ := (mem_clique_sigma L c (k - (c - 1)) ⟨C, R⟩).mp hp
        exact coflowerCliqueSet_isNClique hck hC hRC hR
      · simp [Cset, hck] at hKC
  rw [heq, Finset.card_union_of_disjoint hdisj, hF_card, hC_card, Nat.add_mul]

/-- Counterexample to the unconstrained `iff` for `c > Fintype.card V`: on `⊤ : SimpleGraph (Fin 4)`
with `k = 2` and `c = 5`, the integer interval `[max 1 (k - (n - c)), min k (c - 1)]` is empty,
so the Johnson-subgraph condition holds vacuously while `⊤` has no `5`-clique. -/
theorem thm34_counterexample_empty_interval :
    (⊤ : SimpleGraph (Fin 4)).Connected ∧
      (∀ k' : ℤ,
        max 1 ((2 : ℤ) - ((Fintype.card (Fin 4) : ℤ) - 5)) ≤ k' →
        k' ≤ min 2 ((5 : ℤ) - 1) →
          johnsonGraph (Fin 5) k'.toNat ⊑ tokenGraph (⊤ : SimpleGraph (Fin 4)) 2) ∧
      ¬ ∃ C, (⊤ : SimpleGraph (Fin 4)).IsNClique 5 C := by
  refine ⟨connected_top, fun k' h1 h2 ↦ by rw [Fintype.card_fin] at h1; omega, fun ⟨C, hC⟩ ↦ ?_⟩
  have hle := Finset.card_le_univ C; rw [hC.card_eq, Fintype.card_fin] at hle; omega

/-- Counterexample to the literal copy-count formula for `(⊤ : SimpleGraph (Fin 4))` with `k = 2`,
`c = 3`, `k' = 1`: `(4 - 3).choose (2 - 1) * Δ_3 = 4`, whereas `tokenGraph ⊤ 2` has `8` triangles
(`johnsonGraph (Fin 3) 1 ≃g ⊤`). -/
theorem thm34_counterexample_count_mismatch :
    (⊤ : SimpleGraph (Fin 4)).Connected ∧
      Nonempty (johnsonGraph (Fin 3) 1 ≃g (⊤ : SimpleGraph (Fin 3))) ∧
      (Fintype.card (Fin 4) - 3).choose (2 - 1) *
        ((⊤ : SimpleGraph (Fin 4)).cliqueFinset 3).card = 4 ∧
      ((tokenGraph (⊤ : SimpleGraph (Fin 4)) 2).cliqueFinset 3).card = 8 := by
  have h3 : ((⊤ : SimpleGraph (Fin 4)).cliqueFinset 3).card = 4 := by decide
  refine ⟨connected_top, ⟨johnsonGraphOneIsoTop (Fin 3)⟩, by rw [h3]; decide, ?_⟩
  rw [card_cliqueFinset_tokenGraph (L := (⊤ : SimpleGraph (Fin 4))) (k := 2) (c := 3)
    le_rfl (by omega), h3]; decide

/-- The $7$-vertex graph obtained by attaching a pendant vertex `6` to vertex `0` of the
octahedron `K_{2,2,2}` on `{0, 1, 2, 3, 4, 5}` (antipodal pairs `{0,1}`, `{2,3}`, `{4,5}`). -/
@[expose] def octahedronPlusPendant : SimpleGraph (Fin 7) where
  Adj x y := x ≠ y ∧
    ((x.val < 6 ∧ y.val < 6 ∧ x.val / 2 ≠ y.val / 2) ∨
      (x.val = 0 ∧ y.val = 6) ∨ (x.val = 6 ∧ y.val = 0))
  symm.symm _ _ h := by rcases h with ⟨hne, h⟩; exact ⟨hne.symm, by tauto⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `octahedronPlusPendant`. -/
theorem octahedronPlusPendant_def :
    octahedronPlusPendant.Adj = fun x y : Fin 7 ↦ x ≠ y ∧
      ((x.val < 6 ∧ y.val < 6 ∧ x.val / 2 ≠ y.val / 2) ∨
        (x.val = 0 ∧ y.val = 6) ∨ (x.val = 6 ∧ y.val = 0)) := rfl

@[simp, grind =]
theorem octahedronPlusPendant_adj (x y : Fin 7) :
    octahedronPlusPendant.Adj x y ↔ x ≠ y ∧
      ((x.val < 6 ∧ y.val < 6 ∧ x.val / 2 ≠ y.val / 2) ∨
        (x.val = 0 ∧ y.val = 6) ∨ (x.val = 6 ∧ y.val = 0)) := Iff.rfl

/-- Decidable adjacency for `octahedronPlusPendant`. -/
scoped instance instDecidableRelOctahedronPlusPendantAdj :
    DecidableRel octahedronPlusPendant.Adj :=
  fun x y ↦ decidable_of_iff _ (octahedronPlusPendant_adj x y).symm

private def octahedronVertex (s : {s : Finset (Fin 4) // s.card = 2}) : Fin 7 :=
  if (0 : Fin 4) ∈ s.1 ∧ (1 : Fin 4) ∈ s.1 then 0
  else if (2 : Fin 4) ∈ s.1 ∧ (3 : Fin 4) ∈ s.1 then 1
  else if (0 : Fin 4) ∈ s.1 ∧ (2 : Fin 4) ∈ s.1 then 2
  else if (1 : Fin 4) ∈ s.1 ∧ (3 : Fin 4) ∈ s.1 then 3
  else if (0 : Fin 4) ∈ s.1 ∧ (3 : Fin 4) ∈ s.1 then 4
  else 5

private def octahedronPair (s : {s : Finset (Fin 4) // s.card = 2}) :
    {t : Finset (Fin 7) // t.card = 2} :=
  ⟨{octahedronVertex s, 6}, by
    have hlt : (octahedronVertex s).val < 6 := by
      dsimp only [octahedronVertex]; split_ifs <;> decide
    exact Finset.card_pair (Fin.ne_of_val_ne (by omega))⟩

private def octahedronEmbedding :
    johnsonGraph (Fin 4) 2 ↪g tokenGraph octahedronPlusPendant 2 where
  toFun := octahedronPair
  inj' := by decide
  map_rel_iff' := by decide

/-- Counterexample at `c = 4, k = 2, k' = 2`: `octahedronPlusPendant` is connected and
`4`-clique-free, yet `tokenGraph octahedronPlusPendant 2` contains `johnsonGraph (Fin 4) 2`. -/
theorem thm34_counterexample_k222_pendant :
    octahedronPlusPendant.Connected ∧
      octahedronPlusPendant.CliqueFree 4 ∧
      (octahedronPlusPendant.cliqueFinset 4).card = 0 ∧
      Nonempty (johnsonGraph (Fin 4) 2 ↪g tokenGraph octahedronPlusPendant 2) ∧
      johnsonGraph (Fin 4) 2 ⊑ tokenGraph octahedronPlusPendant 2 := by
  have h0 : ∀ x : Fin 7, octahedronPlusPendant.Reachable x 0 := fun x ↦ by
    fin_cases x
    · exact Reachable.refl 0
    · exact (Adj.reachable (by decide : octahedronPlusPendant.Adj 1 2)).trans
        (Adj.reachable (by decide : octahedronPlusPendant.Adj 2 0))
    all_goals exact Adj.reachable (by decide)
  have hconn : octahedronPlusPendant.Connected := ⟨fun x y ↦ (h0 x).trans (h0 y).symm⟩
  have hfree : octahedronPlusPendant.CliqueFree 4 := fun C hC ↦ by
    have h6 : (6 : Fin 7) ∉ C := fun hmem ↦ by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
        (by rw [Finset.card_erase_of_mem hmem, hC.card_eq]; omega : 1 < (C.erase 6).card)
      have h0_of : ∀ z ∈ C.erase 6, z.val = 0 := fun z hz ↦ by
        have hadj := hC.isClique (Finset.erase_subset _ _ hz) hmem (Finset.ne_of_mem_erase hz)
        simp only [octahedronPlusPendant_adj] at hadj; omega
      exact hab (Fin.ext ((h0_of a ha).trans (h0_of b hb).symm))
    have hinj : Set.InjOn (fun x : Fin 7 ↦ x.val / 2) C := fun a ha b hb heq ↦
      by_contra fun hab ↦ by
      have hadj := hC.isClique ha hb hab
      simp only [octahedronPlusPendant_adj] at hadj
      rcases hadj.2 with ⟨_, _, hdiv⟩ | ⟨_, hb6⟩ | ⟨ha6, _⟩
      · exact hdiv heq
      · exact h6 ((Fin.ext hb6 : b = 6) ▸ hb)
      · exact h6 ((Fin.ext ha6 : a = 6) ▸ ha)
    have himg : C.image (fun x : Fin 7 ↦ x.val / 2) ⊆ ({0, 1, 2} : Finset ℕ) := fun n hn ↦ by
      obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hn
      have : x ≠ 6 := fun h ↦ h6 (h ▸ hxC)
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hle := Finset.card_le_card himg
    rw [Finset.card_image_of_injOn hinj, hC.card_eq,
      show ({0, 1, 2} : Finset ℕ).card = 3 by decide] at hle; omega
  exact ⟨hconn, hfree, Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun C hC ↦
    hfree C (mem_cliqueFinset_iff.mp hC)), ⟨octahedronEmbedding⟩, ⟨octahedronEmbedding.toCopy⟩⟩

/-- Counterexample to the literal `c = 2` formula on `⊤ : SimpleGraph (Fin 3)` with `k = 2`:
`tokenGraph ⊤ 2` has `3` edges, whereas the literal `c ≥ 3` formula evaluates to `6`. -/
theorem thm35_counterexample_c_eq_two :
    ((tokenGraph (⊤ : SimpleGraph (Fin 3)) 2).cliqueFinset 2).card = 3 ∧
      ((Fintype.card (Fin 3) - 2).choose (2 - 1) +
        (Fintype.card (Fin 3) - 2).choose (2 - (2 - 1))) *
          ((⊤ : SimpleGraph (Fin 3)).cliqueFinset 2).card = 6 := by
  have h2 : ((⊤ : SimpleGraph (Fin 3)).cliqueFinset 2).card = 3 := by decide
  exact ⟨by rw [card_cliqueFinset_tokenGraph_two _ (by omega), h2]; decide, by rw [h2]; decide⟩

end CliqueEnumeration

/-! ### 3. Regular Non-Complete Graphs Preserve Cliques -/

section RegularCliques

/-- Any `c`-clique in a `d`-regular non-complete graph `L` satisfies `2 * c ≤ Fintype.card V`. -/
theorem two_mul_card_le_of_isRegularOfDegree_ne_top {V : Type*} [Fintype V]
    {L : SimpleGraph V} [DecidableRel L.Adj] {d c : ℕ} {C : Finset V}
    (hreg : L.IsRegularOfDegree d) (hne : L ≠ ⊤) (hC : L.IsNClique c C) :
    2 * c ≤ Fintype.card V := by
  classical
  by_cases hc0 : c = 0; · simp [hc0]
  have hd_lt : d < Fintype.card V - 1 := by
    by_contra! hle; apply hne; ext u v; refine ⟨L.ne_of_adj, fun huv ↦ ?_⟩
    have heq := Finset.eq_of_subset_of_card_le (fun w hw ↦
      Finset.mem_erase.mpr ⟨((mem_neighborFinset L u w).mp hw).ne', Finset.mem_univ _⟩) (by
        rw [card_neighborFinset_eq_degree, hreg.degree_eq u,
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; exact hle)
    exact (mem_neighborFinset L u v).mp (heq ▸ Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩)
  have hcn : c < Fintype.card V := by
    by_contra! hge; have heq := Finset.eq_univ_of_card C (by
      have := Finset.card_le_univ C; rw [hC.card_eq] at this ⊢; omega)
    apply hne; ext u v
    exact ⟨L.ne_of_adj, fun huv ↦ hC.isClique (heq ▸ Finset.mem_univ u)
      (heq ▸ Finset.mem_univ v) huv⟩
  have hcut : ∑ v ∈ C, (L.neighborFinset v \ C).card =
      ∑ w ∈ Cᶜ, (L.neighborFinset w ∩ C).card := by
    have hl : ∀ v ∈ C, (L.neighborFinset v \ C).card = ∑ w ∈ Cᶜ, if L.Adj v w then 1 else 0 := by
      intro v _; rw [← Finset.card_filter]; congr 1; ext w
      simp [Finset.mem_sdiff, mem_neighborFinset, and_comm]
    have hr : ∀ w ∈ Cᶜ, (L.neighborFinset w ∩ C).card = ∑ v ∈ C, if L.Adj v w then 1 else 0 := by
      intro w _; rw [← Finset.card_filter]; congr 1; ext v
      simp [Finset.mem_inter, mem_neighborFinset, adj_comm, and_comm]
    rw [Finset.sum_congr rfl hl, Finset.sum_congr rfl hr, Finset.sum_comm]
  have hL : ∑ v ∈ C, (L.neighborFinset v \ C).card + c * (c - 1) = c * d := by
    have hterm : ∀ v ∈ C, (L.neighborFinset v \ C).card + (c - 1) = d := fun v hv ↦ by
      have hinter : L.neighborFinset v ∩ C = C.erase v := by
        ext w; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase]
        exact ⟨fun ⟨hadj, hwC⟩ ↦ ⟨hadj.ne', hwC⟩,
          fun ⟨hwv, hwC⟩ ↦ ⟨hC.isClique hv hwC hwv.symm, hwC⟩⟩
      have hcard := Finset.card_sdiff_add_card_inter (L.neighborFinset v) C
      rwa [hinter, Finset.card_erase_of_mem hv, hC.card_eq, card_neighborFinset_eq_degree,
        hreg.degree_eq v] at hcard
    have hs := Finset.sum_congr rfl hterm
    rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      hC.card_eq] at hs
  have hR_sum : ∑ w ∈ Cᶜ, (L.neighborFinset w \ C).card +
      ∑ w ∈ Cᶜ, (L.neighborFinset w ∩ C).card = (Fintype.card V - c) * d := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun w _ ↦ by
      rw [Finset.card_sdiff_add_card_inter, card_neighborFinset_eq_degree, hreg.degree_eq w],
      Finset.sum_const, Finset.card_compl, hC.card_eq, smul_eq_mul]
  have hR_ub : ∑ w ∈ Cᶜ, (L.neighborFinset w \ C).card ≤
      (Fintype.card V - c) * (Fintype.card V - c - 1) := by
    have hterm : ∀ w ∈ Cᶜ, (L.neighborFinset w \ C).card ≤ Fintype.card V - c - 1 := fun w hw ↦ by
      have hsub : L.neighborFinset w \ C ⊆ Cᶜ.erase w := fun u hu ↦
        let ⟨huN, huC⟩ := Finset.mem_sdiff.mp hu
        Finset.mem_erase.mpr ⟨((mem_neighborFinset L w u).mp huN).ne', Finset.mem_compl.mpr huC⟩
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_erase_of_mem hw, Finset.card_compl, hC.card_eq] at hle
    exact (Finset.sum_le_sum hterm).trans_eq (by
      rw [Finset.sum_const, Finset.card_compl, hC.card_eq, smul_eq_mul])
  have hz : ((Fintype.card V - c : ℕ) : ℤ) * d + c * ((c - 1 : ℕ) : ℤ) ≤
      ((Fintype.card V - c : ℕ) : ℤ) * ((Fintype.card V - c - 1 : ℕ) : ℤ) + c * d := by
    exact_mod_cast (by omega : (Fintype.card V - c) * d + c * (c - 1) ≤
      (Fintype.card V - c) * (Fintype.card V - c - 1) + c * d)
  rw [Int.ofNat_sub (by omega : 1 ≤ Fintype.card V - c), Int.ofNat_sub (by omega : 1 ≤ c),
    Int.ofNat_sub hcn.le] at hz
  push_cast at hz; by_contra! hgt
  have hid : (2 * (c : ℤ) - Fintype.card V) * ((Fintype.card V : ℤ) - 1 - d) =
      ((Fintype.card V : ℤ) - c) * d + c * (c - 1) -
        (((Fintype.card V : ℤ) - c) * ((Fintype.card V : ℤ) - c - 1) + c * d) := by ring
  have hpos := mul_pos (by omega : (0 : ℤ) < 2 * c - Fintype.card V)
    (by omega : (0 : ℤ) < Fintype.card V - 1 - d)
  omega

/-- Every `d`-regular non-complete graph `L` with a `c`-clique yields a `c`-clique in
`tokenGraph L k` for all `1 ≤ k ≤ Fintype.card V - 1`. -/
theorem exists_isNClique_tokenGraph_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] {d c k : ℕ}
    (hreg : L.IsRegularOfDegree d) (hne : L ≠ ⊤) (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1)
    (hC : ∃ C, L.IsNClique c C) : ∃ K, (tokenGraph L k).IsNClique c K := by
  classical
  obtain ⟨C, hC⟩ := hC
  rcases Nat.lt_trichotomy c 2 with hc2 | rfl | hc3
  · rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
    · exact ⟨∅, by simp⟩
    · obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
        (by simpa using le_trans hkn (Nat.sub_le _ _))
      exact ⟨{⟨s, hs⟩}, by simp⟩
  · have hn2 : 2 ≤ Fintype.card V := hC.card_eq ▸ Finset.card_le_univ C
    obtain ⟨K, hK⟩ := Finset.card_pos.mp (by
      rw [card_cliqueFinset_tokenGraph_two L hk1]
      exact Nat.mul_pos (Nat.choose_pos (by omega))
        (Finset.card_pos.mpr ⟨C, mem_cliqueFinset_iff.mpr hC⟩))
    exact ⟨K, mem_cliqueFinset_iff.mp hK⟩
  · have h2c : 2 * c ≤ Fintype.card V := two_mul_card_le_of_isRegularOfDegree_ne_top hreg hne hC
    have hsum_pos : 0 < (Fintype.card V - c).choose (k - 1) +
        (if c - 1 ≤ k then (Fintype.card V - c).choose (k - (c - 1)) else 0) := by
      by_cases hck : c - 1 ≤ k
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hck).elim]
        exact Nat.add_pos_right _ (Nat.choose_pos (by omega))
      · exact Nat.add_pos_left (Nat.choose_pos (by omega)) _
    obtain ⟨K, hK⟩ := Finset.card_pos.mp (by
      rw [card_cliqueFinset_tokenGraph L (c := c) hc3 hk1]
      exact Nat.mul_pos hsum_pos (Finset.card_pos.mpr ⟨C, mem_cliqueFinset_iff.mpr hC⟩))
    exact ⟨K, mem_cliqueFinset_iff.mp hK⟩

end RegularCliques

section Theorem34Refutation

/-- Literal refutation of unlabeled Theorem 3.4 (`chapters/kPG_general_prop.tex:22-31`) under all
standing hypotheses (`L` connected finite simple graph, `1 ≤ k ≤ n - 1`, `c : ℕ`): both the
unconstrained equivalence over `[max 1 (k - (n - c)), min k (c - 1)]` (empty interval at `c > n`,
and non-clique `J(4, 2)` embeddings at `k' = 2` on `octahedronPlusPendant`) and the literal copy
count `((n - c).choose (k - k')) * Δ_c^L` (at `L = ⊤ : SimpleGraph (Fin 4), k = 2, c = 3, k' = 1`,
for both induced-subgraph copies and subgraph copies of `J(3, 1) ≃g K_3`) fail. -/
theorem not_forall_johnsonGraph_iff_exists_isNClique_and_count :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (L : SimpleGraph V) [DecidableRel L.Adj]
        (_ : L.Connected) (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ Fintype.card V - 1) (c : ℕ),
        (∃ C, L.IsNClique c C) ↔
          ∀ k' : ℕ, max 1 ((k : ℤ) - ((Fintype.card V : ℤ) - c)) ≤ k' →
            (k' : ℤ) ≤ min (k : ℤ) ((c : ℤ) - 1) → johnsonGraph (Fin c) k' ⊑ tokenGraph L k) ∧
      ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (L : SimpleGraph V) [DecidableRel L.Adj]
          (_ : L.Connected) (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ Fintype.card V - 1) (c k' : ℕ),
          max 1 ((k : ℤ) - ((Fintype.card V : ℤ) - c)) ≤ k' →
          (k' : ℤ) ≤ min (k : ℤ) ((c : ℤ) - 1) →
          2 ≤ c → c ≤ Fintype.card V →
            ((∃ C, L.IsNClique c C) ↔ johnsonGraph (Fin c) k' ⊑ tokenGraph L k)) ∧
      ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (L : SimpleGraph V) [DecidableRel L.Adj]
          (_ : L.Connected) (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ Fintype.card V - 1) (c k' : ℕ),
          max 1 ((k : ℤ) - ((Fintype.card V : ℤ) - c)) ≤ k' →
          (k' : ℤ) ≤ min (k : ℤ) ((c : ℤ) - 1) →
          2 ≤ c → c ≤ Fintype.card V →
          (tokenGraph L k).inducedSubgraphCopyCount (johnsonGraph (Fin c) k') =
            (Fintype.card V - c).choose (k - k') * (L.cliqueFinset c).card) ∧
      ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (L : SimpleGraph V) [DecidableRel L.Adj]
          (_ : L.Connected) (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ Fintype.card V - 1) (c k' : ℕ),
          max 1 ((k : ℤ) - ((Fintype.card V : ℤ) - c)) ≤ k' →
          (k' : ℤ) ≤ min (k : ℤ) ((c : ℤ) - 1) →
          2 ≤ c → c ≤ Fintype.card V →
          (tokenGraph L k).copyCount (johnsonGraph (Fin c) k') =
            (Fintype.card V - c).choose (k - k') * (L.cliqueFinset c).card) := by
  have hcopy_eq : ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
      [DecidableRel G.Adj] (c : ℕ),
      G.inducedSubgraphCopyCount (⊤ : SimpleGraph (Fin c)) = (G.cliqueFinset c).card := by
    intro W _ _ G _ c
    classical
    rw [SimpleGraph.inducedSubgraphCopyCount_eq_card_finset G (⊤ : SimpleGraph (Fin c))]
    refine Finset.card_bij (fun S _ ↦ S) (fun S hS ↦ ?_) (fun _ _ _ _ h ↦ h) (fun C hC ↦ ?_)
    · rw [Finset.mem_filter] at hS
      obtain ⟨e⟩ := hS.2
      rw [mem_cliqueFinset_iff]
      refine ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
      · have hne : e.symm ⟨x, hx⟩ ≠ e.symm ⟨y, hy⟩ :=
          fun h ↦ hxy (congrArg Subtype.val (e.symm.injective h))
        exact (e.symm.map_rel_iff).mp ((top_adj _ _).mpr hne)
      · simpa [Fintype.card_coe] using Fintype.card_congr e.symm.toEquiv
    · rw [mem_cliqueFinset_iff] at hC
      refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ C, ?_⟩, rfl⟩
      have eqv : Fin c ≃ ↥(C : Set W) := (Fintype.equivFinOfCardEq (by simp [hC.card_eq])).symm
      exact ⟨{ toEquiv := eqv
               map_rel_iff' := fun {a b} ↦ by
                 rw [induce_adj, top_adj]
                 exact ⟨fun h heq ↦ G.ne_of_adj h (congrArg Subtype.val (congrArg eqv heq)),
                   fun h ↦ hC.isClique (eqv a).2 (eqv b).2 fun heq ↦
                     h (eqv.injective (Subtype.ext heq))⟩ }⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hiff := h (Fin 4) (⊤ : SimpleGraph (Fin 4)) connected_top 2 (by omega) (by decide) 5
    have hex := hiff.mpr fun k' h1 h2 ↦
      thm34_counterexample_empty_interval.2.1 k' h1 h2
    exact thm34_counterexample_empty_interval.2.2 hex
  · have hiff := h (Fin 7) octahedronPlusPendant thm34_counterexample_k222_pendant.1 2
      (by omega) (by decide) 4 2 (by decide) (by decide) (by omega) (by decide)
    obtain ⟨C, hC⟩ := hiff.mpr thm34_counterexample_k222_pendant.2.2.2.2
    exact thm34_counterexample_k222_pendant.2.1 C hC
  · have hcnt := h (Fin 4) (⊤ : SimpleGraph (Fin 4)) connected_top 2 (by omega) (by decide) 3 1
      (by decide) (by decide) (by omega) (by decide)
    have hcongr :
        (tokenGraph (⊤ : SimpleGraph (Fin 4)) 2).inducedSubgraphCopyCount (johnsonGraph (Fin 3) 1) =
          (tokenGraph (⊤ : SimpleGraph (Fin 4)) 2).inducedSubgraphCopyCount
            (⊤ : SimpleGraph (Fin 3)) :=
      SimpleGraph.inducedSubgraphCopyCount_congr_right _ (johnsonGraphOneIsoTop (Fin 3))
    rw [hcongr, hcopy_eq, thm34_counterexample_count_mismatch.2.2.2] at hcnt
    have h4 := thm34_counterexample_count_mismatch.2.2.1
    omega
  · have hcnt := h (Fin 4) (⊤ : SimpleGraph (Fin 4)) connected_top 2 (by omega) (by decide) 3 1
      (by decide) (by decide) (by omega) (by decide)
    have heqv :
        (johnsonGraph (Fin 3) 1).Copy (tokenGraph (⊤ : SimpleGraph (Fin 4)) 2) ≃
          (⊤ : SimpleGraph (Fin 3)).Copy (tokenGraph (⊤ : SimpleGraph (Fin 4)) 2) :=
      { toFun := fun c ↦ c.comp (johnsonGraphOneIsoTop (Fin 3)).symm.toCopy
        invFun := fun c ↦ c.comp (johnsonGraphOneIsoTop (Fin 3)).toCopy
        left_inv := fun c ↦ by ext x; simp
        right_inv := fun c ↦ by ext x; simp }
    have hcopy_congr :
        (tokenGraph (⊤ : SimpleGraph (Fin 4)) 2).copyCount (johnsonGraph (Fin 3) 1) =
          (tokenGraph (⊤ : SimpleGraph (Fin 4)) 2).copyCount (⊤ : SimpleGraph (Fin 3)) := by
      have h1 := SimpleGraph.copyCount_mul_card_aut_eq_card_copy
        (tokenGraph (⊤ : SimpleGraph (Fin 4)) 2) (johnsonGraph (Fin 3) 1)
      have h2 := SimpleGraph.copyCount_mul_card_aut_eq_card_copy
        (tokenGraph (⊤ : SimpleGraph (Fin 4)) 2) (⊤ : SimpleGraph (Fin 3))
      have haut : Nat.card (johnsonGraph (Fin 3) 1 ≃g johnsonGraph (Fin 3) 1) =
          Nat.card ((⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3))) := by
        refine Nat.card_congr
          { toFun := fun φ ↦ (johnsonGraphOneIsoTop (Fin 3)).symm.trans
              (φ.trans (johnsonGraphOneIsoTop (Fin 3)))
            invFun := fun ψ ↦ (johnsonGraphOneIsoTop (Fin 3)).trans
              (ψ.trans (johnsonGraphOneIsoTop (Fin 3)).symm)
            left_inv := fun φ ↦ by ext x; simp
            right_inv := fun ψ ↦ by ext x; simp }
      have hfin : Finite ((⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3))) :=
        Finite.of_injective (fun φ : (⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3)) ↦
          (φ : Fin 3 → Fin 3)) DFunLike.coe_injective
      have hpos : 0 < Nat.card ((⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3))) :=
        Nat.card_pos_iff.mpr ⟨⟨SimpleGraph.Iso.refl⟩, hfin⟩
      have hcc := Nat.card_congr heqv
      rw [← h1, ← h2, haut] at hcc
      exact Nat.eq_of_mul_eq_mul_right hpos hcc
    rw [hcopy_congr, ← SimpleGraph.inducedSubgraphCopyCount_top, hcopy_eq,
      thm34_counterexample_count_mismatch.2.2.2] at hcnt
    have h4 := thm34_counterexample_count_mismatch.2.2.1
    omega

/-- Non-vacuity witness for Theorem 3.4 repairs and Theorem 3.5 regular clique preservation:
`(cycleGraph 4)` is connected, `2`-regular, non-complete, and satisfies the endpoint/interval
hypotheses (`2 ≤ 2 ≤ 4`, `1 ≤ 2 ≤ 3`). -/
theorem nonvacuity_cliques_cycleGraph_four :
    (cycleGraph 4).Connected ∧ (cycleGraph 4).IsRegularOfDegree 2 ∧
      (cycleGraph 4) ≠ ⊤ ∧ ∃ C : Finset (Fin 4), (cycleGraph 4).IsNClique 2 C := by
  refine ⟨SimpleGraph.connected_cycleGraph_add_one (n := 3),
    fun _ ↦ SimpleGraph.cycleGraph_degree_three_le (n := 1), ?_, {0, 1}, ?_⟩
  · intro h
    have hadj : (cycleGraph 4).Adj 0 2 := h ▸ (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 2)
    revert hadj; decide
  · refine ⟨?_, by decide⟩
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact (hxy rfl).elim | decide

end Theorem34Refutation

end Papers.arxiv_2210_11985
