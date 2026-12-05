module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simona Boyadzhiyska, Dennis Clemens,
   Pranshu Gupta, Jonathan Rollin, "Ramsey Equivalence for Asymmetric Pairs of Graphs",
   arXiv:2206.03898, https://arxiv.org/abs/2206.03898, DOI: https://doi.org/10.1137/23m1558239.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2206_03898.Defs

import PaperLib.Combinatorics.Ramsey.StarClique

/-!
# Ramsey Equivalence of Star–Clique and Star–Attached-Clique Pairs

This module proves Theorem 1.6(a) (`thm:StarClique`) of Simona Boyadzhiyska, Dennis Clemens,
Pranshu Gupta, and Jonathan Rollin, *Ramsey equivalence for asymmetric pairs of graphs*
(`arXiv:2206.03898`, DOI `10.1137/23m1558239`, CC BY 4.0), under standard Lean axioms:
for all integers `s ≥ 2` and `t ≥ 3`, the pairs `(K_{1, s}, K_t)` and `(K_{1, s}, K_t · K_2)`
are Ramsey equivalent.

## Main declarations

- `Papers.«arxiv-2206.03898».thm_starClique`: Ramsey equivalence
  `AreRamseyEquiv (starGraph (0 : Fin (s + 1))) (⊤ : SimpleGraph (Fin t))`
  `(starGraph (0 : Fin (s + 1))) (cliqueAttachedCliques t 1 2)` for `2 ≤ s` and `3 ≤ t`.

## Source correspondence

- `paper.tex:218`, `paper.tex:462-510` (`\label{thm:StarClique}`): `thm_starClique`.
  The proof uses a maximum-length alternating chain of disjoint blue `t`-cliques; whenever an
  endpoint sends a red edge to a non-tip vertex of a visited clique, an even alternating cycle is
  extracted directly, resolving the stopping-edge edge case in the paper's alternating walk.

-/

public section

namespace Papers.arxiv_2206_03898

open SimpleGraph

/-! ### 1. Attached-Edge Avoidance and Two-Color Partitions -/

section Preliminaries

private lemma not_isContained_kt_k2_iff {V : Type*} {B : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t) :
    ¬ (cliqueAttachedCliques t 1 2 ⊑ B) ↔
      ∀ K : Finset V, B.IsNClique t K → ∀ u ∈ K, ∀ v ∉ K, ¬ B.Adj u v := by
  classical
  constructor
  · intro hfree K hK u hu v hv huv
    refine hfree ?_
    let eqvK : Fin t ≃ K := (Finset.equivFinOfCardEq hK.card_eq).symm
    let zeroFin : Fin t := ⟨0, ht⟩
    let swap0 : Equiv.Perm K := Equiv.swap (eqvK zeroFin) ⟨u, hu⟩
    let fInl : Fin t → V := fun i ↦ (swap0 (eqvK i)).1
    have hfInl_inj : Function.Injective fInl := fun i j h ↦
      eqvK.injective (swap0.injective (Subtype.ext h))
    have hfInl_zero : fInl zeroFin = u := by simp [fInl, swap0]
    have hfInl_mem : ∀ i : Fin t, fInl i ∈ K := fun i ↦ (swap0 (eqvK i)).2
    let f : Fin t ⊕ (Fin 1 × Fin 1) → V
      | .inl i => fInl i
      | .inr _ => v
    have hf_inj : Function.Injective f := by
      rintro (i | ⟨a₁, b₁⟩) (j | ⟨a₂, b₂⟩) h
      · exact congrArg Sum.inl (hfInl_inj h)
      · have heq : fInl i = v := h
        exact (hv (heq ▸ hfInl_mem i)).elim
      · have heq : fInl j = v := h.symm
        exact (hv (heq ▸ hfInl_mem j)).elim
      · simp [Fin.eq_zero a₁, Fin.eq_zero b₁, Fin.eq_zero a₂, Fin.eq_zero b₂]
    refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
    rintro (i | ⟨a₁, b₁⟩) (j | ⟨a₂, b₂⟩) hadj
    · simp only [cliqueAttachedCliques_adj_inl_inl] at hadj
      exact hK.isClique (hfInl_mem i) (hfInl_mem j) (fun h ↦ hadj (hfInl_inj h))
    · simp only [cliqueAttachedCliques_adj_inl_inr] at hadj
      have hi0 : i = zeroFin := Fin.ext (hadj.trans (congrArg Fin.val (Fin.eq_zero a₂)))
      rw [hi0]
      change B.Adj (fInl zeroFin) v
      rwa [hfInl_zero]
    · simp only [cliqueAttachedCliques_adj_inr_inl] at hadj
      have hj0 : j = zeroFin := Fin.ext (hadj.symm.trans (congrArg Fin.val (Fin.eq_zero a₁)))
      rw [hj0]
      change B.Adj v (fInl zeroFin)
      rw [hfInl_zero]
      exact huv.symm
    · simp only [cliqueAttachedCliques_adj_inr_inr, Fin.eq_zero b₁, Fin.eq_zero b₂,
        ne_self_iff_false, and_false] at hadj
  · rintro hno ⟨f⟩
    let K : Finset V := Finset.univ.image (fun i : Fin t ↦ f (.inl i))
    have hK_card : K.card = t := by
      have hfinj : Function.Injective (fun i : Fin t ↦ f (.inl i)) :=
        fun i j h ↦ Sum.inl_injective (f.injective h)
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    have hK_cl : B.IsClique K := by
      intro x hx y hy hxy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      exact f.toHom.map_adj (cliqueAttachedCliques_adj_inl_inl.mpr fun h ↦ hxy (by rw [h]))
    let z0 : Fin t := ⟨0, ht⟩
    have hu : f (.inl z0) ∈ K := Finset.mem_image.mpr ⟨z0, Finset.mem_univ _, rfl⟩
    have hv : f (.inr (0, 0)) ∉ K := by
      intro hmem
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
      exact Sum.inl_ne_inr (f.injective hi)
    have huv : B.Adj (f (.inl z0)) (f (.inr (0, 0))) :=
      f.toHom.map_adj (cliqueAttachedCliques_adj_inl_inr.mpr rfl)
    exact hno K ⟨hK_cl, hK_card⟩ _ hu _ hv huv

private lemma mem_clique_of_adj {V : Type*} {B : SimpleGraph V} {t : ℕ}
    (hno : ∀ K : Finset V, B.IsNClique t K → ∀ u ∈ K, ∀ v ∉ K, ¬ B.Adj u v)
    {K : Finset V} (hK : B.IsNClique t K) {u v : V} (hu : u ∈ K) (huv : B.Adj u v) :
    v ∈ K := by
  by_contra hv
  exact hno K hK u hu v hv huv

private lemma clique_eq_of_mem {V : Type*} {B : SimpleGraph V} {t : ℕ}
    (hno : ∀ K : Finset V, B.IsNClique t K → ∀ u ∈ K, ∀ v ∉ K, ¬ B.Adj u v)
    {K₁ K₂ : Finset V} (hK₁ : B.IsNClique t K₁) (hK₂ : B.IsNClique t K₂)
    {x : V} (hx₁ : x ∈ K₁) (hx₂ : x ∈ K₂) : K₁ = K₂ := by
  ext y
  constructor
  · intro hy
    rcases eq_or_ne x y with rfl | hne
    · exact hx₂
    · exact mem_clique_of_adj hno hK₂ hx₂ (hK₁.isClique hx₁ hy hne)
  · intro hy
    rcases eq_or_ne x y with rfl | hne
    · exact hx₁
    · exact mem_clique_of_adj hno hK₁ hx₁ (hK₂.isClique hx₂ hy hne)

private lemma labelGraph_disjoint {V : Type*} {F : SimpleGraph V} (c : F.EdgeLabeling (Fin 2))
    {u v : V} (hR : (c.labelGraph 0).Adj u v) (hB : (c.labelGraph 1).Adj u v) : False := by
  rw [EdgeLabeling.labelGraph_adj] at hR hB
  obtain ⟨_, h0⟩ := hR
  obtain ⟨_, h1⟩ := hB
  exact zero_ne_one (h0.symm.trans h1)

private def blueCliqueSet {V : Type*} {F : SimpleGraph V} (c : F.EdgeLabeling (Fin 2)) (t : ℕ) :
    Set (Finset V) :=
  {K : Finset V | (c.labelGraph 1).IsNClique t K}

private lemma exists_ne_mem_of_two_le_card {V : Type*} {K : Finset V} {x : V}
    (hcard : 2 ≤ K.card) : ∃ y ∈ K, y ≠ x := by
  classical
  have hpos : 0 < (K.erase x).card := by
    have hle := Finset.pred_card_le_card_erase (s := K) (a := x)
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  exact ⟨y, Finset.mem_of_mem_erase hy, (Finset.mem_erase.mp hy).1⟩

private lemma exists_third_mem_of_three_le_card {V : Type*} {K : Finset V} {x y : V}
    (hcard : 3 ≤ K.card) : ∃ z ∈ K, z ≠ x ∧ z ≠ y := by
  classical
  have hpos : 0 < ((K.erase x).erase y).card := by
    have h1 := Finset.pred_card_le_card_erase (s := K) (a := x)
    have h2 := Finset.pred_card_le_card_erase (s := K.erase x) (a := y)
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  obtain ⟨hzy, hzx⟩ := Finset.mem_erase.mp hz
  obtain ⟨hzx', hzK⟩ := Finset.mem_erase.mp hzx
  exact ⟨z, hzK, hzx', hzy⟩

end Preliminaries

/-! ### 2. Color Switching along Alternating Edge Sets -/

section ColorSwitching

private noncomputable def switchColoring {V : Type*} {F : SimpleGraph V}
    (W : Set (Sym2 V)) (c : F.EdgeLabeling (Fin 2)) : F.EdgeLabeling (Fin 2) := by
  classical
  exact fun e ↦ if e.1 ∈ W then (if c e = 0 then 1 else 0) else c e

private noncomputable def nbS {V : Type*} [Finite V] (S : Set (Sym2 V)) (v : V) : Finset V := by
  classical
  have := Fintype.ofFinite V
  exact Finset.univ.filter (fun u : V ↦ s(v, u) ∈ S)

private lemma mem_nbS {V : Type*} [Finite V] {S : Set (Sym2 V)} {v u : V} :
    u ∈ nbS S v ↔ s(v, u) ∈ S := by
  classical
  simp [nbS]

private lemma switch_red_adj_iff {V : Type*} {F : SimpleGraph V}
    {c : F.EdgeLabeling (Fin 2)} {W_B W_R : Set (Sym2 V)}
    (hWB : W_B ⊆ (c.labelGraph 1).edgeSet) (hWR : W_R ⊆ (c.labelGraph 0).edgeSet) {u v : V} :
    ((switchColoring (W_B ∪ W_R) c).labelGraph 0).Adj u v ↔
      ((c.labelGraph 0).Adj u v ∧ s(u, v) ∉ W_R) ∨ s(u, v) ∈ W_B := by
  classical
  rw [EdgeLabeling.labelGraph_adj]
  constructor
  · rintro ⟨hF, hc⟩
    simp only [switchColoring, Set.mem_union] at hc
    split_ifs at hc with hmem h0
    · exact (one_ne_zero hc).elim
    · rcases hmem with hB | hR
      · exact Or.inr hB
      · have hR_adj : (c.labelGraph 0).Adj u v := (c.labelGraph 0).mem_edgeSet.mp (hWR hR)
        rw [EdgeLabeling.labelGraph_adj] at hR_adj
        exact (h0 hR_adj.2).elim
    · push Not at hmem
      refine Or.inl ⟨?_, hmem.2⟩
      rw [EdgeLabeling.labelGraph_adj]
      exact ⟨hF, hc⟩
  · rintro (⟨hR, hnotR⟩ | hB)
    · have hnotB : s(u, v) ∉ W_B := fun hB ↦
        labelGraph_disjoint c hR ((c.labelGraph 1).mem_edgeSet.mp (hWB hB))
      rw [EdgeLabeling.labelGraph_adj] at hR
      obtain ⟨hF, h0⟩ := hR
      refine ⟨hF, ?_⟩
      simp only [switchColoring, Set.mem_union]
      split_ifs with hmem
      · exact (not_or.mpr ⟨hnotB, hnotR⟩ hmem).elim
      · exact h0
    · have hB_adj : (c.labelGraph 1).Adj u v := (c.labelGraph 1).mem_edgeSet.mp (hWB hB)
      rw [EdgeLabeling.labelGraph_adj] at hB_adj
      obtain ⟨hF, h1⟩ := hB_adj
      refine ⟨hF, ?_⟩
      simp only [switchColoring, Set.mem_union]
      split_ifs with hmem h0
      · exact (zero_ne_one (h0.symm.trans h1)).elim
      · rfl
      · exact (hmem (Or.inl hB)).elim

private lemma switch_blue_adj_iff {V : Type*} {F : SimpleGraph V}
    {c : F.EdgeLabeling (Fin 2)} {W_B W_R : Set (Sym2 V)}
    (hWB : W_B ⊆ (c.labelGraph 1).edgeSet) (hWR : W_R ⊆ (c.labelGraph 0).edgeSet) {u v : V} :
    ((switchColoring (W_B ∪ W_R) c).labelGraph 1).Adj u v ↔
      ((c.labelGraph 1).Adj u v ∧ s(u, v) ∉ W_B) ∨ s(u, v) ∈ W_R := by
  classical
  rw [EdgeLabeling.labelGraph_adj]
  constructor
  · rintro ⟨hF, hc⟩
    simp only [switchColoring, Set.mem_union] at hc
    split_ifs at hc with hmem h0
    · rcases hmem with hB | hR
      · have hB_adj : (c.labelGraph 1).Adj u v := (c.labelGraph 1).mem_edgeSet.mp (hWB hB)
        rw [EdgeLabeling.labelGraph_adj] at hB_adj
        exact (zero_ne_one (h0.symm.trans hB_adj.2)).elim
      · exact Or.inr hR
    · exact (zero_ne_one hc).elim
    · push Not at hmem
      refine Or.inl ⟨?_, hmem.1⟩
      rw [EdgeLabeling.labelGraph_adj]
      exact ⟨hF, hc⟩
  · rintro (⟨hB, hnotB⟩ | hR)
    · have hnotR : s(u, v) ∉ W_R := fun hR ↦
        labelGraph_disjoint c ((c.labelGraph 0).mem_edgeSet.mp (hWR hR)) hB
      rw [EdgeLabeling.labelGraph_adj] at hB
      obtain ⟨hF, h1⟩ := hB
      refine ⟨hF, ?_⟩
      simp only [switchColoring, Set.mem_union]
      rw [ite_eq_right_iff.mpr fun hmem ↦ (not_or.mpr ⟨hnotB, hnotR⟩ hmem).elim]
      exact h1
    · have hR_adj : (c.labelGraph 0).Adj u v := (c.labelGraph 0).mem_edgeSet.mp (hWR hR)
      rw [EdgeLabeling.labelGraph_adj] at hR_adj
      obtain ⟨hF, h0⟩ := hR_adj
      refine ⟨hF, ?_⟩
      simp only [switchColoring, Set.mem_union]
      rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot (Or.inr hR)).elim,
        ite_eq_left_iff.mpr fun hne ↦ (hne h0).elim]

private lemma switch_red_degree_eq {V : Type*} [Fintype V] {F : SimpleGraph V}
    {c : F.EdgeLabeling (Fin 2)} {W_B W_R : Set (Sym2 V)}
    [DecidableRel (c.labelGraph 0).Adj]
    [DecidableRel ((switchColoring (W_B ∪ W_R) c).labelGraph 0).Adj]
    (hWB : W_B ⊆ (c.labelGraph 1).edgeSet) (hWR : W_R ⊆ (c.labelGraph 0).edgeSet) (x : V) :
    ((switchColoring (W_B ∪ W_R) c).labelGraph 0).degree x + (nbS W_R x).card =
      (c.labelGraph 0).degree x + (nbS W_B x).card ∧
      (nbS W_R x).card ≤ (c.labelGraph 0).degree x := by
  classical
  let R := c.labelGraph 0
  let R' := (switchColoring (W_B ∪ W_R) c).labelGraph 0
  have hsub : nbS W_R x ⊆ R.neighborFinset x := fun u hu ↦
    (R.mem_neighborFinset x u).mpr (R.mem_edgeSet.mp (hWR (mem_nbS.mp hu)))
  have hdisj : Disjoint (R.neighborFinset x \ nbS W_R x) (nbS W_B x) :=
    Finset.disjoint_left.mpr fun u hu1 hu2 ↦
      labelGraph_disjoint c ((R.mem_neighborFinset x u).mp (Finset.mem_sdiff.mp hu1).1)
        ((c.labelGraph 1).mem_edgeSet.mp (hWB (mem_nbS.mp hu2)))
  have hnb : R'.neighborFinset x = (R.neighborFinset x \ nbS W_R x) ∪ nbS W_B x := by
    ext u
    simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_sdiff, mem_nbS]
    exact switch_red_adj_iff hWB hWR
  have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hsub
  have hcard_union : (R'.neighborFinset x).card =
      (R.neighborFinset x \ nbS W_R x).card + (nbS W_B x).card := by
    rw [hnb, Finset.card_union_of_disjoint hdisj]
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  change (R'.neighborFinset x).card + (nbS W_R x).card =
      (R.neighborFinset x).card + (nbS W_B x).card ∧
      (nbS W_R x).card ≤ (R.neighborFinset x).card
  omega

private lemma exists_fewer_blueCliques_of_switch {V : Type*} [Finite V] {F : SimpleGraph V}
    {s t : ℕ} (hs : 2 ≤ s) (ht : 3 ≤ t) {c : F.EdgeLabeling (Fin 2)}
    (hnoStar : ¬ (starGraph (0 : Fin (s + 1)) ⊑ c.labelGraph 0))
    (hnoKtk2 : ¬ (cliqueAttachedCliques t 1 2 ⊑ c.labelGraph 1))
    {W_B W_R : Set (Sym2 V)}
    (hWB : W_B ⊆ (c.labelGraph 1).edgeSet)
    (hWR : W_R ⊆ (c.labelGraph 0).edgeSet)
    (hdeg : ∀ x : V, (nbS W_B x).card ≤ (nbS W_R x).card ∨
      ((∀ y : V, ¬ (c.labelGraph 0).Adj x y) ∧ (nbS W_B x).card ≤ 1))
    (hWR_no_tri : ∀ a b c' : V, a ≠ b → b ≠ c' → a ≠ c' →
      s(a, b) ∈ W_R → s(a, c') ∈ W_R → s(b, c') ∉ W_R)
    (hWR_clique_end : ∀ u v : V, s(u, v) ∈ W_R →
      (∃ K : Finset V, (c.labelGraph 1).IsNClique t K ∧ u ∈ K) ∨
      (∃ K : Finset V, (c.labelGraph 1).IsNClique t K ∧ v ∈ K))
    (hWR_no_case3 : ∀ a b c' : V, a ≠ b → b ≠ c' → a ≠ c' →
      s(a, b) ∈ W_R → s(a, c') ∈ W_R → (c.labelGraph 1).Adj b c' → s(b, c') ∈ W_B)
    (hdestroy : ∃ K : Finset V, (c.labelGraph 1).IsNClique t K ∧
      ∃ u ∈ K, ∃ v ∈ K, s(u, v) ∈ W_B)
    (hWR_end_covered : ∀ u v : V, s(u, v) ∈ W_R →
      ∀ K : Finset V, (c.labelGraph 1).IsNClique t K → u ∈ K →
        ∃ x ∈ K, ∃ y ∈ K, s(x, y) ∈ W_B) :
    ∃ c' : F.EdgeLabeling (Fin 2),
      ¬ (starGraph (0 : Fin (s + 1)) ⊑ c'.labelGraph 0) ∧
      ¬ (cliqueAttachedCliques t 1 2 ⊑ c'.labelGraph 1) ∧
      (blueCliqueSet c' t).ncard < (blueCliqueSet c t).ncard := by
  classical
  have := Fintype.ofFinite V
  let R := c.labelGraph 0
  let B := c.labelGraph 1
  let c' := switchColoring (W_B ∪ W_R) c
  let R' := c'.labelGraph 0
  let B' := c'.labelGraph 1
  have hRdeg : ∀ x : V, R.degree x < s := by
    rw [starGraph_isContained_iff_exists_le_degree] at hnoStar
    push Not at hnoStar
    exact hnoStar
  have hno_exit : ∀ K : Finset V, B.IsNClique t K → ∀ u ∈ K, ∀ v ∉ K, ¬ B.Adj u v :=
    (not_isContained_kt_k2_iff (by omega)).mp hnoKtk2
  have hno_star' : ¬ (starGraph (0 : Fin (s + 1)) ⊑ R') := by
    rw [starGraph_isContained_iff_exists_le_degree]
    push Not
    intro x
    obtain ⟨heq, hle⟩ := switch_red_degree_eq hWB hWR x
    change R'.degree x + (nbS W_R x).card = R.degree x + (nbS W_B x).card at heq
    change (nbS W_R x).card ≤ R.degree x at hle
    have hRx := hRdeg x
    rcases hdeg x with hle_nb | ⟨hnoAdj, h1⟩
    · omega
    · have h0 : R.degree x = 0 := (R.degree_eq_zero x).mpr hnoAdj
      omega
  have hno_new : ∀ K : Finset V, B'.IsNClique t K → B.IsNClique t K := by
    intro K hK
    by_contra hnotB
    have hnotcl : ¬ B.IsClique (K : Set V) := fun hcl ↦ hnotB ⟨hcl, hK.card_eq⟩
    simp only [IsClique, Set.Pairwise, Finset.mem_coe, not_forall] at hnotcl
    obtain ⟨p, hp, q, hq, hpq, hnotBp⟩ := hnotcl
    have hB'pq : B'.Adj p q := hK.isClique hp hq hpq
    have hpqWR : s(p, q) ∈ W_R := by
      rcases (switch_blue_adj_iff hWB hWR).mp hB'pq with ⟨hBpq, _⟩ | hWRpq
      · exact (hnotBp hBpq).elim
      · exact hWRpq
    obtain ⟨x, hxK, hxp, hxq⟩ := exists_third_mem_of_three_le_card (x := p) (y := q)
      (by rw [hK.card_eq]; exact ht)
    have hB'px : B'.Adj p x := hK.isClique hp hxK hxp.symm
    have hB'qx : B'.Adj q x := hK.isClique hq hxK hxq.symm
    rcases (switch_blue_adj_iff hWB hWR).mp hB'px with ⟨hBpx, hnotWBpx⟩ | hWRpx <;>
      rcases (switch_blue_adj_iff hWB hWR).mp hB'qx with ⟨hBqx, hnotWBqx⟩ | hWRqx
    · have hRpq : R.Adj p q := R.mem_edgeSet.mp (hWR hpqWR)
      rcases hWR_clique_end p q hpqWR with ⟨K₀, hK₀, hpK₀⟩ | ⟨K₀, hK₀, hqK₀⟩
      · have hxK₀ : x ∈ K₀ := mem_clique_of_adj hno_exit hK₀ hpK₀ hBpx
        have hqK₀ : q ∈ K₀ := mem_clique_of_adj hno_exit hK₀ hxK₀ hBqx.symm
        exact labelGraph_disjoint c hRpq (hK₀.isClique hpK₀ hqK₀ hpq)
      · have hxK₀ : x ∈ K₀ := mem_clique_of_adj hno_exit hK₀ hqK₀ hBqx
        have hpK₀ : p ∈ K₀ := mem_clique_of_adj hno_exit hK₀ hxK₀ hBpx.symm
        exact labelGraph_disjoint c hRpq (hK₀.isClique hpK₀ hqK₀ hpq)
    · exact hnotWBpx (hWR_no_case3 q p x hpq.symm hxp.symm hxq.symm
        (Sym2.eq_swap ▸ hpqWR) hWRqx hBpx)
    · exact hnotWBqx (hWR_no_case3 p q x hpq hxq.symm hxp.symm hpqWR hWRpx hBqx)
    · exact hWR_no_tri p q x hpq hxq.symm hxp.symm hpqWR hWRpx hWRqx
  have hno_k2' : ¬ (cliqueAttachedCliques t 1 2 ⊑ B') := by
    rw [not_isContained_kt_k2_iff (by omega)]
    intro K hK' u hu v hv huv'
    have hK : B.IsNClique t K := hno_new K hK'
    have huvWR : s(u, v) ∈ W_R := by
      rcases (switch_blue_adj_iff hWB hWR).mp huv' with ⟨hBuv, _⟩ | hWRuv
      · exact (hno_exit K hK u hu v hv hBuv).elim
      · exact hWRuv
    obtain ⟨x, hx, y, hy, hxyWB⟩ := hWR_end_covered u v huvWR K hK hu
    have hBxy : B.Adj x y := B.mem_edgeSet.mp (hWB hxyWB)
    have hB'xy : B'.Adj x y := hK'.isClique hx hy hBxy.ne
    rcases (switch_blue_adj_iff hWB hWR).mp hB'xy with ⟨_, hnotWB⟩ | hWRxy
    · exact hnotWB hxyWB
    · exact labelGraph_disjoint c (R.mem_edgeSet.mp (hWR hWRxy)) hBxy
  have hlt : (blueCliqueSet c' t).ncard < (blueCliqueSet c t).ncard := by
    refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩) (Set.toFinite _)
    · intro K hK
      exact hno_new K hK
    · intro heq
      obtain ⟨K₀, hK₀, u, hu, v, hv, huvWB⟩ := hdestroy
      have hK₀' : B'.IsNClique t K₀ := by
        change K₀ ∈ blueCliqueSet c' t
        rw [heq]
        exact hK₀
      have hBuv : B.Adj u v := B.mem_edgeSet.mp (hWB huvWB)
      rcases (switch_blue_adj_iff hWB hWR).mp (hK₀'.isClique hu hv hBuv.ne) with
        ⟨_, hnotWB⟩ | hWRuv
      · exact hnotWB huvWB
      · exact labelGraph_disjoint c (R.mem_edgeSet.mp (hWR hWRuv)) hBuv
  exact ⟨c', hno_star', hno_k2', hlt⟩

end ColorSwitching

/-! ### 3. Alternating Cycles and Maximum-Length Alternating Chains -/

section AlternatingStructures

private structure AltCycle (V : Type*) (R B : SimpleGraph V) (t : ℕ) where
  len : ℕ
  hlen : 2 ≤ len
  C : Fin len → Finset V
  hC_clique : ∀ i, B.IsNClique t (C i)
  hC_inj : Function.Injective C
  a : Fin len → V
  b : Fin len → V
  ha_mem : ∀ i, a i ∈ C i
  hb_mem : ∀ i, b i ∈ C i
  hab_ne : ∀ i, a i ≠ b i
  hR_step : ∀ i : Fin len, R.Adj (b i) (a ⟨(i.1 + 1) % len, Nat.mod_lt _ (by omega)⟩)

private def finNext {L : ℕ} (hL : 0 < L) (i : Fin L) : Fin L :=
  ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩

private def finPrev {L : ℕ} (hL : 0 < L) (i : Fin L) : Fin L :=
  ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL⟩

private lemma finNext_finPrev {L : ℕ} (hL : 0 < L) (i : Fin L) :
    finNext hL (finPrev hL i) = i := by
  ext
  simp only [finNext, finPrev]
  rcases Nat.eq_zero_or_pos i.1 with hi | hi
  · rw [hi, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L), Nat.sub_add_cancel hL,
      Nat.mod_self]
  · have h1 : i.1 + L - 1 = (i.1 - 1) + L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < L),
      Nat.sub_add_cancel hi, Nat.mod_eq_of_lt i.2]

private lemma finNext_injective {L : ℕ} (hL : 0 < L) : Function.Injective (finNext hL) := by
  intro i j h
  have hval : (i.1 + 1) % L = (j.1 + 1) % L := congrArg Fin.val h
  by_cases hi : i.1 + 1 < L <;> by_cases hj : j.1 + 1 < L
  · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval; exact Fin.ext (by omega)
  · have hj' : j.1 + 1 = L := by omega
    rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at hval; omega
  · have hi' : i.1 + 1 = L := by omega
    rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at hval; omega
  · exact Fin.ext (by omega)

private lemma exists_fewer_blueCliques_of_altCycle {V : Type*} [Finite V] {F : SimpleGraph V}
    {s t : ℕ} (hs : 2 ≤ s) (ht : 3 ≤ t) {c : F.EdgeLabeling (Fin 2)}
    (hnoStar : ¬ (starGraph (0 : Fin (s + 1)) ⊑ c.labelGraph 0))
    (hnoKtk2 : ¬ (cliqueAttachedCliques t 1 2 ⊑ c.labelGraph 1))
    (cy : AltCycle V (c.labelGraph 0) (c.labelGraph 1) t) :
    ∃ c' : F.EdgeLabeling (Fin 2),
      ¬ (starGraph (0 : Fin (s + 1)) ⊑ c'.labelGraph 0) ∧
      ¬ (cliqueAttachedCliques t 1 2 ⊑ c'.labelGraph 1) ∧
      (blueCliqueSet c' t).ncard < (blueCliqueSet c t).ncard := by
  classical
  let R := c.labelGraph 0
  let B := c.labelGraph 1
  have hno_exit : ∀ K : Finset V, B.IsNClique t K → ∀ u ∈ K, ∀ v ∉ K, ¬ B.Adj u v :=
    (not_isContained_kt_k2_iff (by omega)).mp hnoKtk2
  have hL : 0 < cy.len := by have := cy.hlen; omega
  have hC_disj : ∀ {i j : Fin cy.len} {x : V}, x ∈ cy.C i → x ∈ cy.C j → i = j :=
    fun hi hj ↦ cy.hC_inj (clique_eq_of_mem hno_exit (cy.hC_clique _) (cy.hC_clique _) hi hj)
  have ha_inj : Function.Injective cy.a := fun i j h ↦
    hC_disj (cy.ha_mem i) (h ▸ cy.ha_mem j)
  have hb_inj : Function.Injective cy.b := fun i j h ↦
    hC_disj (cy.hb_mem i) (h ▸ cy.hb_mem j)
  have hab_disj : ∀ i j : Fin cy.len, cy.a i ≠ cy.b j := fun i j h ↦
    cy.hab_ne i (h.trans (congrArg cy.b (hC_disj (h ▸ cy.ha_mem i) (cy.hb_mem j)).symm))
  let W_B : Set (Sym2 V) := Set.range (fun i : Fin cy.len ↦ s(cy.a i, cy.b i))
  let W_R : Set (Sym2 V) := Set.range (fun i : Fin cy.len ↦ s(cy.b i, cy.a (finNext hL i)))
  have hWB : W_B ⊆ B.edgeSet := by
    rintro _ ⟨i, rfl⟩
    exact B.mem_edgeSet.mpr ((cy.hC_clique i).isClique (cy.ha_mem i) (cy.hb_mem i) (cy.hab_ne i))
  have hWR : W_R ⊆ R.edgeSet := by
    rintro _ ⟨i, rfl⟩
    exact R.mem_edgeSet.mpr (cy.hR_step i)
  have hWR_uniq : ∀ {x y₁ y₂ : V}, s(x, y₁) ∈ W_R → s(x, y₂) ∈ W_R → y₁ = y₂ := by
    rintro x y₁ y₂ ⟨i, hi⟩ ⟨j, hj⟩
    rw [Sym2.eq_iff] at hi hj
    rcases hi with ⟨hbi, hai⟩ | ⟨hbi, hai⟩ <;> rcases hj with ⟨hbj, haj⟩ | ⟨hbj, haj⟩
    · have hij : i = j := hb_inj (hbi.trans hbj.symm)
      rw [← hai, ← haj, hij]
    · exact (hab_disj (finNext hL j) i (haj.trans hbi.symm)).elim
    · exact (hab_disj (finNext hL i) j (hai.trans hbj.symm)).elim
    · have hij : i = j := finNext_injective hL (ha_inj (hai.trans haj.symm))
      rw [← hbi, ← hbj, hij]
  have hdeg : ∀ x : V, (nbS W_B x).card ≤ (nbS W_R x).card ∨
      ((∀ y : V, ¬ R.Adj x y) ∧ (nbS W_B x).card ≤ 1) := by
    intro x
    left
    by_cases hne : (nbS W_B x).Nonempty
    · obtain ⟨y, hy⟩ := hne
      obtain ⟨i, hi⟩ := mem_nbS.mp hy
      have hB1 : (nbS W_B x).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
        obtain ⟨k, hk⟩ := mem_nbS.mp hu
        obtain ⟨l, hl⟩ := mem_nbS.mp hv
        rw [Sym2.eq_iff] at hk hl
        rcases hk with ⟨hak, hbk⟩ | ⟨hak, hbk⟩ <;> rcases hl with ⟨hal, hbl⟩ | ⟨hal, hbl⟩
        · rw [← hbk, ← hbl, ha_inj (hak.trans hal.symm)]
        · exact (hab_disj k l (hak.trans hbl.symm)).elim
        · exact (hab_disj l k (hal.trans hbk.symm)).elim
        · rw [← hak, ← hal, hb_inj (hbk.trans hbl.symm)]
      have hR1 : 1 ≤ (nbS W_R x).card := by
        rw [Sym2.eq_iff] at hi
        rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine Finset.card_pos.mpr ⟨cy.b (finPrev hL i), mem_nbS.mpr ⟨finPrev hL i, ?_⟩⟩
          dsimp only
          rw [finNext_finPrev, Sym2.eq_swap]
        · exact Finset.card_pos.mpr ⟨cy.a (finNext hL i), mem_nbS.mpr ⟨i, rfl⟩⟩
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  refine exists_fewer_blueCliques_of_switch hs ht hnoStar hnoKtk2 hWB hWR hdeg ?_ ?_ ?_ ?_ ?_
  · intro a b c' _ hbc _ hab hac _
    exact hbc (hWR_uniq hab hac)
  · rintro u v ⟨i, hi⟩
    rw [Sym2.eq_iff] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨cy.C i, cy.hC_clique i, cy.hb_mem i⟩
    · exact Or.inl ⟨cy.C (finNext hL i), cy.hC_clique _, cy.ha_mem _⟩
  · intro a b c' _ hbc _ hab hac _
    exact (hbc (hWR_uniq hab hac)).elim
  · exact ⟨cy.C ⟨0, hL⟩, cy.hC_clique _, cy.a ⟨0, hL⟩, cy.ha_mem _, cy.b ⟨0, hL⟩, cy.hb_mem _,
      ⟨⟨0, hL⟩, rfl⟩⟩
  · rintro u v ⟨i, hi⟩ K hK huK
    rw [Sym2.eq_iff] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have heq : K = cy.C i := clique_eq_of_mem hno_exit hK (cy.hC_clique i) huK (cy.hb_mem i)
      subst heq
      exact ⟨cy.a i, cy.ha_mem i, cy.b i, cy.hb_mem i, ⟨i, rfl⟩⟩
    · have heq : K = cy.C (finNext hL i) :=
        clique_eq_of_mem hno_exit hK (cy.hC_clique _) huK (cy.ha_mem _)
      subst heq
      exact ⟨cy.a (finNext hL i), cy.ha_mem _, cy.b (finNext hL i), cy.hb_mem _,
        ⟨finNext hL i, rfl⟩⟩

private structure Chain (V : Type*) (R B : SimpleGraph V) (t : ℕ) where
  len : ℕ
  hlen : 1 ≤ len
  C : Fin len → Finset V
  hC_clique : ∀ i, B.IsNClique t (C i)
  hC_inj : Function.Injective C
  u : Fin len → V
  v : Fin len → V
  hu_mem : ∀ i, u i ∈ C i
  hv_mem : ∀ i, v i ∈ C i
  huv_ne : ∀ i, u i ≠ v i
  hR_step : ∀ (i : Fin len) (h : i.1 + 1 < len), R.Adj (v i) (u ⟨i.1 + 1, h⟩)

private def Chain.appendRight {V : Type*} {R B : SimpleGraph V} {t : ℕ}
    (ch : Chain V R B t) (K : Finset V) (hK : B.IsNClique t K) (hK_new : ∀ i, ch.C i ≠ K)
    {z v_new : V} (hz : z ∈ K) (hv_new : v_new ∈ K) (hne : z ≠ v_new)
    (hRz : R.Adj (ch.v ⟨ch.len - 1, by have := ch.hlen; omega⟩) z) : Chain V R B t where
  len := ch.len + 1
  hlen := by have := ch.hlen; omega
  C i := if h : i.1 < ch.len then ch.C ⟨i.1, h⟩ else K
  hC_clique i := by
    split_ifs with h
    · exact ch.hC_clique ⟨i.1, h⟩
    · exact hK
  hC_inj := by
    intro i j hij
    dsimp only at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (congrArg (Fin.val (n := ch.len)) (ch.hC_inj hij))
    · exact (hK_new ⟨i.1, hi⟩ hij).elim
    · exact (hK_new ⟨j.1, hj⟩ hij.symm).elim
    · exact Fin.ext (by omega)
  u i := if h : i.1 < ch.len then ch.u ⟨i.1, h⟩ else z
  v i := if h : i.1 < ch.len then ch.v ⟨i.1, h⟩ else v_new
  hu_mem i := by
    split_ifs with h
    · exact ch.hu_mem ⟨i.1, h⟩
    · exact hz
  hv_mem i := by
    split_ifs with h
    · exact ch.hv_mem ⟨i.1, h⟩
    · exact hv_new
  huv_ne i := by
    split_ifs with h
    · exact ch.huv_ne ⟨i.1, h⟩
    · exact hne
  hR_step i h := by
    dsimp only
    split_ifs with hi hnext hnext
    · exact ch.hR_step ⟨i.1, hi⟩ hnext
    · have hieq : (⟨i.1, hi⟩ : Fin ch.len) = ⟨ch.len - 1, by have := ch.hlen; omega⟩ :=
        Fin.ext (by change i.1 = ch.len - 1; omega)
      rw [hieq]
      exact hRz
    · omega
    · omega

private def Chain.prependLeft {V : Type*} {R B : SimpleGraph V} {t : ℕ}
    (ch : Chain V R B t) (K : Finset V) (hK : B.IsNClique t K) (hK_new : ∀ i, ch.C i ≠ K)
    {u_new w : V} (hu_new : u_new ∈ K) (hw : w ∈ K) (hne : u_new ≠ w)
    (hRw : R.Adj (ch.u ⟨0, by have := ch.hlen; omega⟩) w) : Chain V R B t where
  len := ch.len + 1
  hlen := by have := ch.hlen; omega
  C i := if h : i.1 = 0 then K else ch.C ⟨i.1 - 1, by omega⟩
  hC_clique i := by
    split_ifs with h
    · exact hK
    · exact ch.hC_clique ⟨i.1 - 1, by omega⟩
  hC_inj := by
    intro i j hij
    dsimp only at hij
    split_ifs at hij with hi hj hj
    · exact Fin.ext (by omega)
    · exact (hK_new ⟨j.1 - 1, by omega⟩ hij.symm).elim
    · exact (hK_new ⟨i.1 - 1, by omega⟩ hij).elim
    · have hval : i.1 - 1 = j.1 - 1 := congrArg Fin.val (ch.hC_inj hij)
      exact Fin.ext (by omega)
  u i := if h : i.1 = 0 then u_new else ch.u ⟨i.1 - 1, by omega⟩
  v i := if h : i.1 = 0 then w else ch.v ⟨i.1 - 1, by omega⟩
  hu_mem i := by
    split_ifs with h
    · exact hu_new
    · exact ch.hu_mem ⟨i.1 - 1, by omega⟩
  hv_mem i := by
    split_ifs with h
    · exact hw
    · exact ch.hv_mem ⟨i.1 - 1, by omega⟩
  huv_ne i := by
    split_ifs with h
    · exact hne
    · exact ch.huv_ne ⟨i.1 - 1, by omega⟩
  hR_step i h := by
    dsimp only
    split_ifs with hi hnext hnext
    · simp at hnext
    · have h0 : (⟨i.1 + 1 - 1, by omega⟩ : Fin ch.len) = ⟨0, by have := ch.hlen; omega⟩ :=
        Fin.ext (by change i.1 + 1 - 1 = 0; omega)
      rw [h0]
      exact hRw.symm
    · simp at hnext
    · have hstep := ch.hR_step ⟨i.1 - 1, by omega⟩ (by change i.1 - 1 + 1 < ch.len; omega)
      have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin ch.len) = ⟨i.1 + 1 - 1, by omega⟩ :=
        Fin.ext (by change i.1 - 1 + 1 = i.1 + 1 - 1; omega)
      rwa [hidx] at hstep

private lemma exists_maximal_chain {V : Type*} [Finite V] {R B : SimpleGraph V} {t : ℕ}
    (ht : 3 ≤ t) (K₀ : Finset V) (hK₀ : B.IsNClique t K₀) :
    ∃ ch : Chain V R B t, ∀ ch' : Chain V R B t, ch'.len ≤ ch.len := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := Finset.one_lt_card.mp (by rw [hK₀.card_eq]; omega)
  let base : Chain V R B t :=
    { len := 1, hlen := le_rfl, C := fun _ ↦ K₀, hC_clique := fun _ ↦ hK₀,
      hC_inj := fun i j _ ↦ Subsingleton.elim i j,
      u := fun _ ↦ u₀, v := fun _ ↦ v₀,
      hu_mem := fun _ ↦ hu₀, hv_mem := fun _ ↦ hv₀, huv_ne := fun _ ↦ huv₀,
      hR_step := fun i h ↦ by omega }
  let S : Finset ℕ := (Finset.range (Fintype.card (Finset V) + 1)).filter
    (fun n ↦ ∃ ch : Chain V R B t, ch.len = n)
  have h1S : 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨base, rfl⟩⟩
    have hpos : 0 < Fintype.card (Finset V) := Fintype.card_pos_iff.mpr ⟨K₀⟩
    omega
  obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image S id ⟨1, h1S⟩
  obtain ⟨ch, rfl⟩ := (Finset.mem_filter.mp hmS).2
  refine ⟨ch, fun ch' ↦ ?_⟩
  have hle_card : ch'.len ≤ Fintype.card (Finset V) := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective ch'.C ch'.hC_inj
  exact hmax ch'.len (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨ch', rfl⟩⟩)

private lemma exists_fewer_blueCliques_of_chain_ends {V : Type*} [Finite V] {F : SimpleGraph V}
    {s t : ℕ} (hs : 2 ≤ s) (ht : 3 ≤ t) {c : F.EdgeLabeling (Fin 2)}
    (hnoStar : ¬ (starGraph (0 : Fin (s + 1)) ⊑ c.labelGraph 0))
    (hnoKtk2 : ¬ (cliqueAttachedCliques t 1 2 ⊑ c.labelGraph 1))
    (ch : Chain V (c.labelGraph 0) (c.labelGraph 1) t)
    (z_R z_L : Option V)
    (hzR_none : z_R = none →
      ∀ y : V, ¬ (c.labelGraph 0).Adj (ch.v ⟨ch.len - 1, by have := ch.hlen; omega⟩) y)
    (hzR_some : ∀ z : V, z_R = some z →
      (c.labelGraph 0).Adj (ch.v ⟨ch.len - 1, by have := ch.hlen; omega⟩) z ∧
        ((∃ j : Fin ch.len, j.1 + 1 < ch.len ∧ z = ch.v j) ∨
          ∀ K : Finset V, (c.labelGraph 1).IsNClique t K → z ∉ K))
    (hzL_none : z_L = none →
      ∀ y : V, ¬ (c.labelGraph 0).Adj (ch.u ⟨0, by have := ch.hlen; omega⟩) y)
    (hzL_some : ∀ w : V, z_L = some w →
      (c.labelGraph 0).Adj (ch.u ⟨0, by have := ch.hlen; omega⟩) w ∧
        ((∃ i : Fin ch.len, 0 < i.1 ∧ w = ch.u i) ∨
          ∀ K : Finset V, (c.labelGraph 1).IsNClique t K → w ∉ K)) :
    ∃ c' : F.EdgeLabeling (Fin 2),
      ¬ (starGraph (0 : Fin (s + 1)) ⊑ c'.labelGraph 0) ∧
      ¬ (cliqueAttachedCliques t 1 2 ⊑ c'.labelGraph 1) ∧
      (blueCliqueSet c' t).ncard < (blueCliqueSet c t).ncard := by
  classical
  let R := c.labelGraph 0
  let B := c.labelGraph 1
  have hno_exit : ∀ K : Finset V, B.IsNClique t K → ∀ u ∈ K, ∀ v ∉ K, ¬ B.Adj u v :=
    (not_isContained_kt_k2_iff (by omega)).mp hnoKtk2
  have hL : 0 < ch.len := by have := ch.hlen; omega
  let i0 : Fin ch.len := ⟨0, hL⟩
  let iLast : Fin ch.len := ⟨ch.len - 1, by omega⟩
  have hC_disj : ∀ {i j : Fin ch.len} {x : V}, x ∈ ch.C i → x ∈ ch.C j → i = j :=
    fun hi hj ↦ ch.hC_inj (clique_eq_of_mem hno_exit (ch.hC_clique _) (ch.hC_clique _) hi hj)
  have hu_inj : Function.Injective ch.u := fun i j h ↦
    hC_disj (ch.hu_mem i) (h ▸ ch.hu_mem j)
  have hv_inj : Function.Injective ch.v := fun i j h ↦
    hC_disj (ch.hv_mem i) (h ▸ ch.hv_mem j)
  have huv_disj : ∀ i j : Fin ch.len, ch.u i ≠ ch.v j := fun i j h ↦
    ch.huv_ne i (h.trans (congrArg ch.v (hC_disj (h ▸ ch.hu_mem i) (ch.hv_mem j)).symm))
  let W_B : Set (Sym2 V) := Set.range (fun i : Fin ch.len ↦ s(ch.u i, ch.v i))
  let W_int : Set (Sym2 V) :=
    {e : Sym2 V | ∃ (k : Fin ch.len) (hk : k.1 + 1 < ch.len), e = s(ch.v k, ch.u ⟨k.1 + 1, hk⟩)}
  let W_eR : Set (Sym2 V) := {e : Sym2 V | ∃ z : V, z_R = some z ∧ e = s(ch.v iLast, z)}
  let W_eL : Set (Sym2 V) := {e : Sym2 V | ∃ w : V, z_L = some w ∧ e = s(ch.u i0, w)}
  let W_R : Set (Sym2 V) := W_int ∪ W_eR ∪ W_eL
  have hWB : W_B ⊆ B.edgeSet := by
    rintro _ ⟨i, rfl⟩
    exact B.mem_edgeSet.mpr ((ch.hC_clique i).isClique (ch.hu_mem i) (ch.hv_mem i) (ch.huv_ne i))
  have hWR : W_R ⊆ R.edgeSet := by
    rintro e ((⟨k, hk, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨w, hw, rfl⟩)
    · exact R.mem_edgeSet.mpr (ch.hR_step k hk)
    · exact R.mem_edgeSet.mpr (hzR_some z hz).1
    · exact R.mem_edgeSet.mpr (hzL_some w hw).1
  have hWint_uniq : ∀ {x y₁ y₂ : V}, s(x, y₁) ∈ W_int → s(x, y₂) ∈ W_int → y₁ = y₂ := by
    rintro x y₁ y₂ ⟨k₁, hk₁, e1⟩ ⟨k₂, hk₂, e2⟩
    rw [Sym2.eq_iff] at e1 e2
    rcases e1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases e2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · have hk : k₁ = k₂ := hv_inj (h1a.symm.trans h2a)
      subst hk; rw [h1b, h2b]
    · exact (huv_disj _ _ (h2a.symm.trans h1a)).elim
    · exact (huv_disj _ _ (h1a.symm.trans h2a)).elim
    · have hkval : k₁.1 + 1 = k₂.1 + 1 := congrArg Fin.val (hu_inj (h1a.symm.trans h2a))
      have hk : k₁ = k₂ := Fin.ext (by omega)
      subst hk; rw [h1b, h2b]
  have hnot_zR_u : ∀ z : V, z_R = some z → ∀ i : Fin ch.len, z ≠ ch.u i := by
    intro z hz i hzu
    rcases (hzR_some z hz).2 with ⟨j, _, rfl⟩ | hnon
    · exact huv_disj i j hzu.symm
    · exact hnon (ch.C i) (ch.hC_clique i) (hzu ▸ ch.hu_mem i)
  have hnot_zL_v : ∀ w : V, z_L = some w → ∀ j : Fin ch.len, w ≠ ch.v j := by
    intro w hw j hwv
    rcases (hzL_some w hw).2 with ⟨i, _, rfl⟩ | hnon
    · exact huv_disj i j hwv
    · exact hnon (ch.C j) (ch.hC_clique j) (hwv ▸ ch.hv_mem j)
  have hdeg : ∀ x : V, (nbS W_B x).card ≤ (nbS W_R x).card ∨
      ((∀ y : V, ¬ R.Adj x y) ∧ (nbS W_B x).card ≤ 1) := by
    intro x
    have hB_le1 : (nbS W_B x).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      obtain ⟨k, hk⟩ := mem_nbS.mp ha
      obtain ⟨l, hl⟩ := mem_nbS.mp hb
      rw [Sym2.eq_iff] at hk hl
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hl with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [← h2, ← h4, hu_inj (h1.trans h3.symm)]
      · exact (huv_disj k l (h1.trans h4.symm)).elim
      · exact (huv_disj l k (h3.trans h2.symm)).elim
      · rw [← h1, ← h3, hv_inj (h2.trans h4.symm)]
    by_cases hne : (nbS W_B x).Nonempty
    · obtain ⟨y, hy⟩ := hne
      obtain ⟨i, hi⟩ := mem_nbS.mp hy
      rw [Sym2.eq_iff] at hi
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases hi0 : i.1 = 0
        · have heq : i = i0 := Fin.ext hi0
          rw [heq] at hB_le1 ⊢
          cases hzLeq : z_L with
          | none => exact Or.inr ⟨hzL_none hzLeq, hB_le1⟩
          | some w =>
            left
            have h1 : 1 ≤ (nbS W_R (ch.u i0)).card := Finset.card_pos.mpr ⟨w, mem_nbS.mpr
              (Or.inr ⟨w, hzLeq, rfl⟩)⟩
            omega
        · left
          have h1 : 1 ≤ (nbS W_R (ch.u i)).card := Finset.card_pos.mpr
            ⟨ch.v ⟨i.1 - 1, by omega⟩, mem_nbS.mpr (Or.inl (Or.inl
              ⟨⟨i.1 - 1, by omega⟩, by change i.1 - 1 + 1 < ch.len; omega, by
                have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin ch.len) = i :=
                  Fin.ext (by change i.1 - 1 + 1 = i.1; omega)
                rw [hidx, Sym2.eq_swap]⟩))⟩
          omega
      · by_cases hil : i.1 + 1 < ch.len
        · left
          have h1 : 1 ≤ (nbS W_R (ch.v i)).card := Finset.card_pos.mpr
            ⟨ch.u ⟨i.1 + 1, hil⟩, mem_nbS.mpr (Or.inl (Or.inl ⟨i, hil, rfl⟩))⟩
          omega
        · have heq : i = iLast := Fin.ext (by change i.1 = ch.len - 1; omega)
          rw [heq] at hB_le1 ⊢
          cases hzReq : z_R with
          | none => exact Or.inr ⟨hzR_none hzReq, hB_le1⟩
          | some z =>
            left
            have h1 : 1 ≤ (nbS W_R (ch.v iLast)).card := Finset.card_pos.mpr ⟨z, mem_nbS.mpr
              (Or.inl (Or.inr ⟨z, hzReq, rfl⟩))⟩
            omega
    · left
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hmem_zRL_of_two : ∀ {x y₁ y₂ : V}, y₁ ≠ y₂ → s(x, y₁) ∈ W_R → s(x, y₂) ∈ W_R →
      z_R = some x ∨ z_L = some x := by
    intro x y₁ y₂ hne h1 h2
    by_contra hnot
    push Not at hnot
    obtain ⟨hnzR, hnzL⟩ := hnot
    have hcases : ∀ {y : V}, s(x, y) ∈ W_R →
        s(x, y) ∈ W_int ∨ (x = ch.v iLast ∧ z_R = some y) ∨ (x = ch.u i0 ∧ z_L = some y) := by
      rintro y ((hint | ⟨z, hz, heq⟩) | ⟨w, hw, heq⟩)
      · exact Or.inl hint
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, hz⟩)
        · exact (hnzR hz).elim
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨rfl, hw⟩)
        · exact (hnzL hw).elim
    have hnot_int_last : ∀ y : V, s(ch.v iLast, y) ∉ W_int := fun y ⟨k, hk, heq⟩ ↦ by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hv, _⟩ | ⟨hu, _⟩
      · have : ch.len - 1 = k.1 := congrArg Fin.val (hv_inj hv)
        omega
      · exact huv_disj _ _ hu.symm
    have hnot_int_zero : ∀ y : V, s(ch.u i0, y) ∉ W_int := fun y ⟨k, hk, heq⟩ ↦ by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hv, _⟩ | ⟨hu, _⟩
      · exact huv_disj _ _ hv
      · have : 0 = k.1 + 1 := congrArg Fin.val (hu_inj hu)
        omega
    rcases hcases h1 with hi1 | ⟨rfl, hr1⟩ | ⟨rfl, hl1⟩ <;>
      rcases hcases h2 with hi2 | ⟨hx2, hr2⟩ | ⟨hx2, hl2⟩
    · exact hne (hWint_uniq hi1 hi2)
    · rw [hx2] at hi1; exact hnot_int_last y₁ hi1
    · rw [hx2] at hi1; exact hnot_int_zero y₁ hi1
    · exact hnot_int_last y₂ hi2
    · exact hne (Option.some.inj (hr1.symm.trans hr2))
    · exact huv_disj i0 iLast hx2.symm
    · exact hnot_int_zero y₂ hi2
    · exact huv_disj i0 iLast hx2
    · exact hne (Option.some.inj (hl1.symm.trans hl2))
  have hWR_no_tri : ∀ a b c' : V, a ≠ b → b ≠ c' → a ≠ c' →
      s(a, b) ∈ W_R → s(a, c') ∈ W_R → s(b, c') ∉ W_R := by
    intro a b c' hab hbc hac h1 h2 h3
    have ha := hmem_zRL_of_two hbc h1 h2
    have hb := hmem_zRL_of_two hac (Sym2.eq_swap ▸ h1) h3
    have hc := hmem_zRL_of_two hab (Sym2.eq_swap ▸ h2) (Sym2.eq_swap ▸ h3)
    rcases ha with haR | haL <;> rcases hb with hbR | hbL <;> rcases hc with hcR | hcL
    · exact hab (Option.some.inj (haR.symm.trans hbR))
    · exact hab (Option.some.inj (haR.symm.trans hbR))
    · exact hac (Option.some.inj (haR.symm.trans hcR))
    · exact hbc (Option.some.inj (hbL.symm.trans hcL))
    · exact hbc (Option.some.inj (hbR.symm.trans hcR))
    · exact hac (Option.some.inj (haL.symm.trans hcL))
    · exact hab (Option.some.inj (haL.symm.trans hbL))
    · exact hab (Option.some.inj (haL.symm.trans hbL))
  have hWR_clique_end : ∀ u v : V, s(u, v) ∈ W_R →
      (∃ K : Finset V, B.IsNClique t K ∧ u ∈ K) ∨
      (∃ K : Finset V, B.IsNClique t K ∧ v ∈ K) := by
    rintro u v ((⟨k, _, heq⟩ | ⟨z, _, heq⟩) | ⟨w, _, heq⟩)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨ch.C k, ch.hC_clique k, ch.hv_mem k⟩
      · exact Or.inr ⟨ch.C k, ch.hC_clique k, ch.hv_mem k⟩
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨ch.C iLast, ch.hC_clique iLast, ch.hv_mem iLast⟩
      · exact Or.inr ⟨ch.C iLast, ch.hC_clique iLast, ch.hv_mem iLast⟩
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨ch.C i0, ch.hC_clique i0, ch.hu_mem i0⟩
      · exact Or.inr ⟨ch.C i0, ch.hC_clique i0, ch.hu_mem i0⟩
  have hWR_no_case3 : ∀ a b c' : V, a ≠ b → b ≠ c' → a ≠ c' →
      s(a, b) ∈ W_R → s(a, c') ∈ W_R → B.Adj b c' → s(b, c') ∈ W_B := by
    intro a b c' _ hbc _ hab hac hBbc
    have ha_end := hmem_zRL_of_two hbc hab hac
    by_cases hnon : ∀ K : Finset V, B.IsNClique t K → a ∉ K
    · have hnb : ∀ {y : V}, s(a, y) ∈ W_R → y = ch.v iLast ∨ y = ch.u i0 := by
        rintro y ((⟨k, hk, heq⟩ | ⟨z, _, heq⟩) | ⟨w, _, heq⟩)
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact (hnon (ch.C k) (ch.hC_clique k) (ch.hv_mem k)).elim
          · exact (hnon (ch.C ⟨k.1 + 1, hk⟩) (ch.hC_clique _) (ch.hu_mem _)).elim
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact (hnon (ch.C iLast) (ch.hC_clique iLast) (ch.hv_mem iLast)).elim
          · exact Or.inl rfl
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact (hnon (ch.C i0) (ch.hC_clique i0) (ch.hu_mem i0)).elim
          · exact Or.inr rfl
      have hpair : s(b, c') = s(ch.u i0, ch.v iLast) := by
        rcases hnb hab with rfl | rfl <;> rcases hnb hac with rfl | rfl
        · exact (hbc rfl).elim
        · exact Sym2.eq_swap
        · rfl
        · exact (hbc rfl).elim
      have hB0L : B.Adj (ch.u i0) (ch.v iLast) := by
        rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hBbc
        · exact hBbc.symm
      have hi0L : i0 = iLast := hC_disj (ch.hu_mem i0)
        (mem_clique_of_adj hno_exit (ch.hC_clique iLast) (ch.hv_mem iLast) hB0L.symm)
      rw [hpair, ← hi0L]
      exact ⟨i0, rfl⟩
    · rcases ha_end with haR | haL
      · rcases (hzR_some a haR).2 with ⟨j, hj, rfl⟩ | hnon'
        · have hnb : ∀ {y : V}, s(ch.v j, y) ∈ W_R →
              y = ch.u ⟨j.1 + 1, hj⟩ ∨ y = ch.v iLast := by
            rintro y ((⟨k, hk, heq⟩ | ⟨z, _, heq⟩) | ⟨w, hw, heq⟩)
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hv, rfl⟩ | ⟨hu, _⟩
              · have hjk : j = k := hv_inj hv
                subst hjk; exact Or.inl rfl
              · exact (huv_disj _ _ hu.symm).elim
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hv, _⟩ | ⟨_, rfl⟩
              · have : j.1 = ch.len - 1 := congrArg Fin.val (hv_inj hv)
                omega
              · exact Or.inr rfl
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hu, _⟩ | ⟨hwv, _⟩
              · exact (huv_disj _ _ hu.symm).elim
              · exact (hnot_zL_v w hw j hwv.symm).elim
          have hpair : s(b, c') = s(ch.u ⟨j.1 + 1, hj⟩, ch.v iLast) := by
            rcases hnb hab with rfl | rfl <;> rcases hnb hac with rfl | rfl
            · exact (hbc rfl).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (hbc rfl).elim
          have hB1 : B.Adj (ch.u ⟨j.1 + 1, hj⟩) (ch.v iLast) := by
            rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hBbc
            · exact hBbc.symm
          have hjeq : (⟨j.1 + 1, hj⟩ : Fin ch.len) = iLast := hC_disj (ch.hu_mem _)
            (mem_clique_of_adj hno_exit (ch.hC_clique iLast) (ch.hv_mem iLast) hB1.symm)
          rw [hpair, hjeq]
          exact ⟨iLast, rfl⟩
        · exact (hnon hnon').elim
      · rcases (hzL_some a haL).2 with ⟨i, hi, rfl⟩ | hnon'
        · have hnb : ∀ {y : V}, s(ch.u i, y) ∈ W_R →
              y = ch.v ⟨i.1 - 1, by omega⟩ ∨ y = ch.u i0 := by
            rintro y ((⟨k, hk, heq⟩ | ⟨z, hz, heq⟩) | ⟨w, _, heq⟩)
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hv, _⟩ | ⟨hu, rfl⟩
              · exact (huv_disj _ _ hv).elim
              · have hkval : i.1 = k.1 + 1 := congrArg Fin.val (hu_inj hu)
                exact Or.inl (congrArg ch.v (Fin.ext (by change k.1 = i.1 - 1; omega)))
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hv, _⟩ | ⟨hzu, _⟩
              · exact (huv_disj _ _ hv).elim
              · exact (hnot_zR_u z hz i hzu.symm).elim
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hu, _⟩ | ⟨_, rfl⟩
              · have : i.1 = 0 := congrArg Fin.val (hu_inj hu)
                omega
              · exact Or.inr rfl
          have hpair : s(b, c') = s(ch.u i0, ch.v ⟨i.1 - 1, by omega⟩) := by
            rcases hnb hab with rfl | rfl <;> rcases hnb hac with rfl | rfl
            · exact (hbc rfl).elim
            · exact Sym2.eq_swap
            · rfl
            · exact (hbc rfl).elim
          have hB1 : B.Adj (ch.u i0) (ch.v ⟨i.1 - 1, by omega⟩) := by
            rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hBbc
            · exact hBbc.symm
          have hieq : i0 = ⟨i.1 - 1, by omega⟩ := hC_disj (ch.hu_mem i0)
            (mem_clique_of_adj hno_exit (ch.hC_clique _) (ch.hv_mem _) hB1.symm)
          rw [hpair, ← hieq]
          exact ⟨i0, rfl⟩
        · exact (hnon hnon').elim
  refine exists_fewer_blueCliques_of_switch hs ht hnoStar hnoKtk2 hWB hWR hdeg
    hWR_no_tri hWR_clique_end hWR_no_case3 ?_ ?_
  · exact ⟨ch.C i0, ch.hC_clique i0, ch.u i0, ch.hu_mem i0, ch.v i0, ch.hv_mem i0, ⟨i0, rfl⟩⟩
  · intro u v huv K hK huK
    have hcov : ∀ k : Fin ch.len, u ∈ ch.C k →
        ∃ x ∈ K, ∃ y ∈ K, s(x, y) ∈ W_B := fun k huk ↦ by
      have heq : K = ch.C k := clique_eq_of_mem hno_exit hK (ch.hC_clique k) huK huk
      subst heq
      exact ⟨ch.u k, ch.hu_mem k, ch.v k, ch.hv_mem k, ⟨k, rfl⟩⟩
    rcases huv with ((⟨k, hk, heq⟩ | ⟨z, hz, heq⟩) | ⟨w, hw, heq⟩)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hcov k (ch.hv_mem k)
      · exact hcov ⟨k.1 + 1, hk⟩ (ch.hu_mem _)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨huz, _⟩
      · exact hcov iLast (ch.hv_mem iLast)
      · rcases (hzR_some z hz).2 with ⟨j, _, rfl⟩ | hnon
        · exact hcov j (huz ▸ ch.hv_mem j)
        · exact (hnon K hK (huz ▸ huK)).elim
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨huw, _⟩
      · exact hcov i0 (ch.hu_mem i0)
      · rcases (hzL_some w hw).2 with ⟨i, _, rfl⟩ | hnon
        · exact hcov i (huw ▸ ch.hu_mem i)
        · exact (hnon K hK (huw ▸ huK)).elim

private lemma exists_fewer_blueCliques {V : Type*} [Finite V] {F : SimpleGraph V}
    {s t : ℕ} (hs : 2 ≤ s) (ht : 3 ≤ t) {c : F.EdgeLabeling (Fin 2)}
    (hnoStar : ¬ (starGraph (0 : Fin (s + 1)) ⊑ c.labelGraph 0))
    (hnoKtk2 : ¬ (cliqueAttachedCliques t 1 2 ⊑ c.labelGraph 1))
    {K₀ : Finset V} (hK₀ : (c.labelGraph 1).IsNClique t K₀) :
    ∃ c' : F.EdgeLabeling (Fin 2),
      ¬ (starGraph (0 : Fin (s + 1)) ⊑ c'.labelGraph 0) ∧
      ¬ (cliqueAttachedCliques t 1 2 ⊑ c'.labelGraph 1) ∧
      (blueCliqueSet c' t).ncard < (blueCliqueSet c t).ncard := by
  classical
  let R := c.labelGraph 0
  let B := c.labelGraph 1
  obtain ⟨ch, hmax⟩ := exists_maximal_chain (R := R) (B := B) ht K₀ hK₀
  have hL : 0 < ch.len := by have := ch.hlen; omega
  let i0 : Fin ch.len := ⟨0, hL⟩
  let iLast : Fin ch.len := ⟨ch.len - 1, by omega⟩
  by_cases hcyR : ∃ (j : Fin ch.len) (z : V), z ∈ ch.C j ∧ z ≠ ch.v j ∧ R.Adj (ch.v iLast) z
  · obtain ⟨j, z, hzC, hzv, hRz⟩ := hcyR
    have hj_lt : j.1 + 1 < ch.len := by
      by_contra hge
      have hjeq : j = iLast := Fin.ext (by change j.1 = ch.len - 1; omega)
      rw [hjeq] at hzC hzv
      exact labelGraph_disjoint c hRz
        ((ch.hC_clique iLast).isClique (ch.hv_mem iLast) hzC hzv.symm)
    let L := ch.len - j.1
    let cy : AltCycle V R B t :=
      { len := L
        hlen := by omega
        C k := ch.C ⟨j.1 + k.1, by omega⟩
        hC_clique k := ch.hC_clique _
        hC_inj k₁ k₂ h := by
          have hval : j.1 + k₁.1 = j.1 + k₂.1 := congrArg Fin.val (ch.hC_inj h)
          exact Fin.ext (by omega)
        a k := if k.1 = 0 then z else ch.u ⟨j.1 + k.1, by omega⟩
        b k := ch.v ⟨j.1 + k.1, by omega⟩
        ha_mem k := by
          split_ifs with hk
          · simpa [hk] using hzC
          · exact ch.hu_mem _
        hb_mem k := ch.hv_mem _
        hab_ne k := by
          split_ifs with hk
          · simpa [hk] using hzv
          · exact ch.huv_ne _
        hR_step k := by
          dsimp only
          split_ifs with hmod
          · have hkL : k.1 + 1 = L := by
              by_contra hne
              have hklt : k.1 + 1 < L := by omega
              rw [Nat.mod_eq_of_lt hklt] at hmod
              omega
            have hidx : (⟨j.1 + k.1, by omega⟩ : Fin ch.len) = iLast :=
              Fin.ext (by change j.1 + k.1 = ch.len - 1; omega)
            rw [hidx]
            exact hRz
          · have hklt : k.1 + 1 < L := by
              by_contra hge
              have hkL : k.1 + 1 = L := by omega
              rw [hkL, Nat.mod_self] at hmod
              exact hmod rfl
            have hstep := ch.hR_step ⟨j.1 + k.1, by omega⟩
              (by change j.1 + k.1 + 1 < ch.len; omega)
            have hmod_eq : (k.1 + 1) % L = k.1 + 1 := Nat.mod_eq_of_lt hklt
            have hidx : (⟨j.1 + k.1 + 1, by omega⟩ : Fin ch.len) =
                ⟨j.1 + (k.1 + 1) % L, by omega⟩ :=
              Fin.ext (by change j.1 + k.1 + 1 = j.1 + (k.1 + 1) % L; rw [hmod_eq]; omega)
            rwa [hidx] at hstep }
    exact exists_fewer_blueCliques_of_altCycle hs ht hnoStar hnoKtk2 cy
  · by_cases hcyL : ∃ (i : Fin ch.len) (w : V), w ∈ ch.C i ∧ w ≠ ch.u i ∧ R.Adj (ch.u i0) w
    · obtain ⟨i, w, hwC, hwu, hRw⟩ := hcyL
      have hi_pos : 0 < i.1 := by
        by_contra h0
        have hieq : i = i0 := Fin.ext (by change i.1 = 0; omega)
        rw [hieq] at hwC hwu
        exact labelGraph_disjoint c hRw
          ((ch.hC_clique i0).isClique (ch.hu_mem i0) hwC hwu.symm)
      let L := i.1 + 1
      let cy : AltCycle V R B t :=
        { len := L
          hlen := by omega
          C k := ch.C ⟨k.1, by omega⟩
          hC_clique k := ch.hC_clique _
          hC_inj k₁ k₂ h := Fin.ext (congrArg (Fin.val (n := ch.len)) (ch.hC_inj h))
          a k := ch.u ⟨k.1, by omega⟩
          b k := if k.1 = i.1 then w else ch.v ⟨k.1, by omega⟩
          ha_mem k := ch.hu_mem _
          hb_mem k := by
            split_ifs with hk
            · have hidx : (⟨k.1, by omega⟩ : Fin ch.len) = i := Fin.ext hk
              rw [hidx]; exact hwC
            · exact ch.hv_mem _
          hab_ne k := by
            split_ifs with hk
            · have hidx : (⟨k.1, by omega⟩ : Fin ch.len) = i := Fin.ext hk
              rw [hidx]; exact hwu.symm
            · exact ch.huv_ne _
          hR_step k := by
            dsimp only
            split_ifs with hk
            · have hmod : (k.1 + 1) % L = 0 := by
                have : k.1 + 1 = L := by omega
                rw [this, Nat.mod_self]
              have hidx : (⟨(k.1 + 1) % L, by omega⟩ : Fin ch.len) = i0 :=
                Fin.ext (by change (k.1 + 1) % L = 0; exact hmod)
              rw [hidx]
              exact hRw.symm
            · have hklt : k.1 + 1 < L := by omega
              have hmod : (k.1 + 1) % L = k.1 + 1 := Nat.mod_eq_of_lt hklt
              have hidx : (⟨(k.1 + 1) % L, by omega⟩ : Fin ch.len) =
                  ⟨k.1 + 1, by omega⟩ := Fin.ext (by change (k.1 + 1) % L = k.1 + 1; exact hmod)
              rw [hidx]
              exact ch.hR_step ⟨k.1, by omega⟩ (by change k.1 + 1 < ch.len; omega) }
      exact exists_fewer_blueCliques_of_altCycle hs ht hnoStar hnoKtk2 cy
    · push Not at hcyR hcyL
      let z_R : Option V := if h : ∃ z : V, R.Adj (ch.v iLast) z then some h.choose else none
      let z_L : Option V := if h : ∃ w : V, R.Adj (ch.u i0) w then some h.choose else none
      refine exists_fewer_blueCliques_of_chain_ends hs ht hnoStar hnoKtk2 ch z_R z_L ?_ ?_ ?_ ?_
      · intro hnone y hy
        dsimp only [z_R] at hnone
        split_ifs at hnone with h
        exact h ⟨y, hy⟩
      · intro z hz
        dsimp only [z_R] at hz
        split_ifs at hz with h
        have hzeq : z = h.choose := (Option.some.inj hz).symm
        subst hzeq
        refine ⟨h.choose_spec, ?_⟩
        by_cases hcl : ∃ K : Finset V, B.IsNClique t K ∧ h.choose ∈ K
        · left
          obtain ⟨K, hK, hmem⟩ := hcl
          by_cases hin : ∃ j : Fin ch.len, ch.C j = K
          · obtain ⟨j, rfl⟩ := hin
            have hzv : h.choose = ch.v j := by
              by_contra hne
              exact hcyR j h.choose hmem hne h.choose_spec
            have hjlt : j.1 + 1 < ch.len := by
              by_contra hge
              have hjeq : j = iLast := Fin.ext (by change j.1 = ch.len - 1; omega)
              rw [hjeq] at hzv
              exact R.loopless.irrefl _ (hzv ▸ h.choose_spec)
            exact ⟨j, hjlt, hzv⟩
          · push Not at hin
            obtain ⟨v_new, hv_new, hne⟩ :=
              exists_ne_mem_of_two_le_card (x := h.choose) (by rw [hK.card_eq]; omega)
            have hle := hmax (ch.appendRight K hK hin hmem hv_new hne.symm h.choose_spec)
            simp only [Chain.appendRight] at hle
            omega
        · right
          push Not at hcl
          exact hcl
      · intro hnone y hy
        dsimp only [z_L] at hnone
        split_ifs at hnone with h
        exact h ⟨y, hy⟩
      · intro w hw
        dsimp only [z_L] at hw
        split_ifs at hw with h
        have hweq : w = h.choose := (Option.some.inj hw).symm
        subst hweq
        refine ⟨h.choose_spec, ?_⟩
        by_cases hcl : ∃ K : Finset V, B.IsNClique t K ∧ h.choose ∈ K
        · left
          obtain ⟨K, hK, hmem⟩ := hcl
          by_cases hin : ∃ i : Fin ch.len, ch.C i = K
          · obtain ⟨i, rfl⟩ := hin
            have hwu : h.choose = ch.u i := by
              by_contra hne
              exact hcyL i h.choose hmem hne h.choose_spec
            have hipos : 0 < i.1 := by
              by_contra h0
              have hieq : i = i0 := Fin.ext (by change i.1 = 0; omega)
              rw [hieq] at hwu
              exact R.loopless.irrefl _ (hwu ▸ h.choose_spec)
            exact ⟨i, hipos, hwu⟩
          · push Not at hin
            obtain ⟨u_new, hu_new, hne⟩ :=
              exists_ne_mem_of_two_le_card (x := h.choose) (by rw [hK.card_eq]; omega)
            have hle := hmax (ch.prependLeft K hK hin hu_new hmem hne h.choose_spec)
            simp only [Chain.prependLeft] at hle
            omega
        · right
          push Not at hcl
          exact hcl

end AlternatingStructures

/-! ### 4. Main Theorem -/

section MainTheorem

private lemma exists_star_clique_free_coloring {V : Type*} [Finite V] {F : SimpleGraph V}
    {s t : ℕ} (hs : 2 ≤ s) (ht : 3 ≤ t) :
    ∀ n : ℕ, ∀ c : F.EdgeLabeling (Fin 2),
      (blueCliqueSet c t).ncard = n →
      ¬ (starGraph (0 : Fin (s + 1)) ⊑ c.labelGraph 0) →
      ¬ (cliqueAttachedCliques t 1 2 ⊑ c.labelGraph 1) →
      ∃ c' : F.EdgeLabeling (Fin 2),
        ¬ (starGraph (0 : Fin (s + 1)) ⊑ c'.labelGraph 0) ∧
        ¬ ((⊤ : SimpleGraph (Fin t)) ⊑ c'.labelGraph 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c hcard hnoStar hnoKtk2
    by_cases hcl : ∃ K : Finset V, (c.labelGraph 1).IsNClique t K
    · obtain ⟨K₀, hK₀⟩ := hcl
      obtain ⟨c', hnoStar', hnoKtk2', hlt⟩ :=
        exists_fewer_blueCliques hs ht hnoStar hnoKtk2 hK₀
      exact ih (blueCliqueSet c' t).ncard (hcard ▸ hlt) c' rfl hnoStar' hnoKtk2'
    · refine ⟨c, hnoStar, ?_⟩
      rw [← not_cliqueFree_iff_top_isContained, not_not]
      intro K hK
      exact hcl ⟨K, hK⟩

/-- For all integers `s ≥ 2` and `t ≥ 3`, the pairs `(K_{1, s}, K_t)` and
`(K_{1, s}, K_t · K_2)` are Ramsey equivalent. -/
theorem thm_starClique {s t : ℕ} (hs : 2 ≤ s) (ht : 3 ≤ t) :
    AreRamseyEquiv (starGraph (0 : Fin (s + 1))) (⊤ : SimpleGraph (Fin t))
      (starGraph (0 : Fin (s + 1))) (cliqueAttachedCliques t 1 2) := by
  rw [areRamseyEquiv_iff]
  intro V _ F
  constructor
  · intro hR
    by_contra hnot
    rw [isEdgeRamsey₂_iff] at hnot
    obtain ⟨c, hc⟩ := not_forall.mp hnot
    obtain ⟨hnoStar, hnoKtk2⟩ := not_or.mp hc
    obtain ⟨c', hnoStar', hnoKt'⟩ := exists_star_clique_free_coloring hs ht
      (blueCliqueSet c t).ncard c rfl hnoStar hnoKtk2
    rcases (isEdgeRamsey₂_iff.mp hR) c' with h0 | h1
    · exact hnoStar' h0
    · exact hnoKt' h1
  · intro hR
    exact hR.mono_target (IsContained.refl _) (top_isContained_cliqueAttachedCliques t 1 2)

end MainTheorem

end Papers.arxiv_2206_03898
