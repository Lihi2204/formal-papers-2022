module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lei Zhang, Yaoping Hou, "Nodal domain theorems of signed hypergraphs", arXiv:2207.02664 (v2),
https://arxiv.org/abs/2207.02664. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_02664.StrongLowerBound

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank-3 Counterexample and Sharpness Witnesses for Strong Nodal Lower Bounds

This module provides explicit finite witnesses complementing Theorem 5.6, Lemma 5.11, and
Lemma 5.12 of Zhang–Hou (`arXiv:2207.02664v2`):

- `SignedHypergraph.strongLowerBound_rank3_counterexample`: on `singleThreeEdgePos` (rank `3`,
  positive degrees), Lemma 5.11, Lemma 5.12, and Theorem 5.6 fail (`2 = S(f) < 3`).
- `SignedHypergraph.strongLowerBound_C4_sharpness_witness`: exact equality on `C₄` (`2`-uniform,
  nowhere zero, simple/multiple eigenvalues).
- `SignedHypergraph.strongLowerBound_P3_sharpness_witness`: exact equality on `P₃` with a Fiedler
  zero-complement vertex `1 ∈ ℱᶜ`.
- `SignedHypergraph.strongLowerBound_star3_sharpness_witness`: exact equality on `K_{1,3}` with both
  `0 ∈ ℱᶜ` and `3 ∈ ℱ` nonempty.

## Source correspondence

- `111.tex` (`arXiv:2207.02664v2`):
  - Theorem 5.6, Lemma 5.11, Lemma 5.12:
    `SignedHypergraph.strongLowerBound_rank3_counterexample`,
    `SignedHypergraph.strongLowerBound_C4_sharpness_witness`,
    `SignedHypergraph.strongLowerBound_P3_sharpness_witness`,
    `SignedHypergraph.strongLowerBound_star3_sharpness_witness`.

## Formalization Notes

Lemma 5.11, Lemma 5.12, and Theorem 5.6 require `2`-uniformity; `singleThreeEdgePos` shows the
general statement in `arXiv:2207.02664v2` fails in rank `3`.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_02664

open scoped BigOperators Finset Matrix

namespace SignedHypergraph

section Witnesses

private lemma degree_eq_card_filter {V : Type*} [DecidableEq V]
    (Γ : SignedHypergraph V) (v : V) :
    Γ.degree v = (Γ.edges.filter (v ∈ ·)).card := by
  rw [degree_def]
  convert rfl

private lemma componentCount_eq_card_of_edges_empty {W : Type*} [Fintype W]
    {H : SignedHypergraph W} (hE : H.edges = ∅) : H.componentCount = Fintype.card W := by
  rw [componentCount_def, Hypergraph.componentCount_def]
  have hcomp_eq : ∀ u : W, H.toHypergraph.componentOf u = {u} := fun u ↦ by
    ext w; simp only [Hypergraph.mem_componentOf_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, _, hr⟩ ↦ ?_, fun h ↦ h ▸ Hypergraph.VertReachable.refl (by simp)⟩
    cases hr with
    | refl => rfl
    | tail _ hadj =>
      obtain ⟨e, he, -⟩ := H.toHypergraph_adj_iff.mp hadj
      simp [hE] at he
  have hcomps : H.toHypergraph.components = Set.range fun u : W ↦ ({u} : Set W) := by
    ext C; simp only [Hypergraph.mem_components_iff, toHypergraph_vertexSet, Set.mem_univ,
      true_and, Set.mem_range]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, (hcomp_eq u).symm.trans hu⟩,
      fun ⟨u, hu⟩ ↦ ⟨u, (hcomp_eq u).trans hu⟩⟩
  rw [hcomps, Set.ncard_range_of_injective fun _ _ hab ↦ Set.singleton_eq_singleton_iff.mp hab,
    Nat.card_eq_fintype_card]

private def mkUnitSignedHypergraph {V : Type*} [DecidableEq V] (E : Finset (Finset V))
    (posPred : V → Finset V → Prop) [DecidableRel posPred] : SignedHypergraph V where
  edges := E
  incidenceSign v e := if e ∈ E ∧ v ∈ e then if posPred v e then 1 else -1 else 0
  incidenceSign_mem e he v hv := by
    simp only [he, hv, and_self, ↓reduceIte]
    split_ifs <;> simp
  incidenceSign_eq_zero_of_notMem _ _ h := by simp [h]

@[local simp]
private lemma mkUnitSignedHypergraph_edges {V : Type*} [DecidableEq V] (E : Finset (Finset V))
    (posPred : V → Finset V → Prop) [DecidableRel posPred] :
    (mkUnitSignedHypergraph E posPred).edges = E := rfl

private lemma mkUnitSignedHypergraph_incidenceSign {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) (posPred : V → Finset V → Prop) [DecidableRel posPred]
    {v : V} {e : Finset V} (he : e ∈ E) (hv : v ∈ e) :
    (mkUnitSignedHypergraph E posPred).incidenceSign v e =
      if posPred v e then 1 else -1 := by
  simp [mkUnitSignedHypergraph, he, hv]

private lemma mkUnitSignedHypergraph_edgeSign_pair {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) (posPred : V → Finset V → Prop) [DecidableRel posPred]
    {a b : V} (hab : a ≠ b) (he : ({a, b} : Finset V) ∈ E)
    (hdiff : posPred a {a, b} ↔ ¬posPred b {a, b}) :
    (mkUnitSignedHypergraph E posPred).edgeSign {a, b} = 1 := by
  rw [SignedHypergraph.edgeSign_pair _ hab he,
    mkUnitSignedHypergraph_incidenceSign E posPred he (by simp),
    mkUnitSignedHypergraph_incidenceSign E posPred he (by simp)]
  by_cases ha : posPred a {a, b}
  · have hb : ¬posPred b {a, b} := hdiff.mp ha
    simp [ha, hb]
  · have hb : posPred b {a, b} := not_not.mp (mt hdiff.mpr ha)
    simp [ha, hb]

private lemma adjMatrix_eq_ite_mem_of_twoUniform_allPos {V : Type*} [DecidableEq V]
    (Γ : SignedHypergraph V) (h2 : ∀ e ∈ Γ.edges, e.card = 2)
    (hsgn : ∀ e ∈ Γ.edges, Γ.edgeSign e = 1) (i j : V) :
    Γ.adjMatrix i j = if i ≠ j ∧ ({i, j} : Finset V) ∈ Γ.edges then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [Γ.adjMatrix_eq_ite_edgeSign_of_twoUniform h2 hij]
    by_cases he : ({i, j} : Finset V) ∈ Γ.edges <;> simp [hij, he, hsgn]

/-- **Rank-3 counterexample for Lemma 5.11, Lemma 5.12, and Theorem 5.6**: on `singleThreeEdgePos`
(`1`-edge `{0, 1, 2}` signed `+1`), `eigenvalues = ![-1, 2, 2]` and `f = ![1, 1, -2]` is a
nowhere-zero eigenfunction for `λ₁ = λ₂ = 2` (`k = 1`, `r = 2`), giving `l' = 0`, `l_+ = 0`,
`|ℱ| = 0`, and `S(f) = 2 < 3 = k + r - l' + l_+ - |ℱ|`. -/
theorem strongLowerBound_rank3_counterexample :
    ∃ (k : Fin (Fintype.card (Fin 3))) (r : ℕ) (f : Fin 3 → ℝ),
      ∃ (_hr : 1 ≤ r) (_hkr : k.1 + r ≤ Fintype.card (Fin 3)),
      singleThreeEdgePos.eigenvalues ⟨k.1 + r - 1, by omega⟩ =
        singleThreeEdgePos.eigenvalues k ∧
      singleThreeEdgePos.normLaplacian *ᵥ f = singleThreeEdgePos.eigenvalues k • f ∧
      (∀ v : Fin 3, f v ≠ 0) ∧
      (singleThreeEdgePos.strongDomainCount f : ℤ) <
        (k.1 + r : ℤ) -
          (singleThreeEdgePos.induceSub (Finset.univ.filter (fun v ↦ f v ≠ 0))).cyclomaticNum +
          (singleThreeEdgePos.strongCyclomaticNum f : ℤ) -
          ((singleThreeEdgePos.fiedlerZeroSet f).ncard : ℤ) := by
  let f : Fin 3 → ℝ := ![1, 1, -2]
  have hdeg : ∀ v : Fin 3, 0 < singleThreeEdgePos.degree v := fun v ↦ by simp
  have hA : ∀ i j : Fin 3, singleThreeEdgePos.adjMatrix i j = if i = j then 0 else 1 :=
    fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · rw [singleThreeEdgePos.adjMatrix_apply_of_ne hij,
          ite_eq_right_iff.mpr (fun h ↦ (hij h).elim)]
        have hfilt : singleThreeEdgePos.edges.filter (fun e ↦ i ∈ e ∧ j ∈ e) = {Finset.univ} := by
          ext e; simp only [singleThreeEdgePos_edges, Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, he ▸ Finset.mem_univ _, he ▸ Finset.mem_univ _⟩⟩
        rw [hfilt, Finset.sum_singleton, singleThreeEdgePos_edgeSign_univ]
  let μ : Fin 3 → ℝ := ![2, 2, -1]
  let vs : Fin 3 → (Fin 3 → ℝ) := ![![1, 1, -2], ![1, -1, 0], ![1, 1, 1]]
  have hμ : Antitone μ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [μ]
  have hEig : ∀ i : Fin 3, singleThreeEdgePos.normLaplacian *ᵥ vs i = μ i • vs i := fun i ↦ by
    ext v; rw [normLaplacian_mulVec_apply]
    fin_cases i <;> fin_cases v <;> simp [vs, μ, Fin.sum_univ_three, hA] <;> norm_num
  have hNZ : ∀ i : Fin 3, 0 < singleThreeEdgePos.weightedInner (vs i) (vs i) := fun i ↦ by
    fin_cases i <;> simp [weightedInner_def, Fin.sum_univ_three, vs] <;> norm_num
  have hOrth : ∀ i j : Fin 3, i ≠ j → singleThreeEdgePos.weightedInner (vs i) (vs j) = 0 :=
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij |
          simp [weightedInner_def, Fin.sum_univ_three, vs]
      all_goals norm_num
  have heig : ∀ i : Fin (Fintype.card (Fin 3)),
      singleThreeEdgePos.eigenvalues i = μ (Fin.cast (Fintype.card_fin 3) i).rev :=
    eigenvalues_eq_of_weighted_orthog_basis singleThreeEdgePos hdeg μ hμ vs hEig hNZ hOrth
  have heig1 : singleThreeEdgePos.eigenvalues 1 = 2 := by
    rw [heig 1, show (Fin.cast (Fintype.card_fin 3) 1).rev = 1 from by ext; simp [Fin.val_rev]]
    norm_num [μ]
  have heig2 : singleThreeEdgePos.eigenvalues 2 = 2 := by
    rw [heig 2, show (Fin.cast (Fintype.card_fin 3) 2).rev = 0 from by ext; simp [Fin.val_rev]]
    norm_num [μ]
  have hf_nz : ∀ v : Fin 3, f v ≠ 0 := fun v ↦ by fin_cases v <;> norm_num [f]
  have hf_eig : singleThreeEdgePos.normLaplacian *ᵥ f = singleThreeEdgePos.eigenvalues 1 • f := by
    rw [heig1]; exact hEig 0
  have hsupp_eq : Finset.univ.filter (fun v : Fin 3 ↦ f v ≠ 0) = Finset.univ := by
    ext v; simp [hf_nz v]
  have hS_empty : (singleThreeEdgePos.supportStrongSubhypergraph f).edges = ∅ := by
    ext e'; simp only [mem_supportStrongSubhypergraph_edges_iff, mem_strongSubhypergraph_edges_iff,
      singleThreeEdgePos_edges, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    intro he' hall
    have hpos := hall 0 (he' ▸ Finset.mem_univ 0) 2 (he' ▸ Finset.mem_univ 2) (by decide)
    rw [he', singleThreeEdgePos_edgeSign_univ] at hpos; norm_num [f] at hpos
  have hnot2 : ∀ x : Fin 3, singleThreeEdgePos.SAdj f 2 x → x = 2 := by
    rintro x ⟨e, he, -, -, hpos⟩
    have heu : e = Finset.univ := Finset.mem_singleton.mp (by simpa using he)
    subst heu; rw [singleThreeEdgePos_edgeSign_univ] at hpos
    fin_cases x
    · dsimp [f] at hpos; norm_num at hpos
    · dsimp [f] at hpos; norm_num at hpos
    · decide
  have hreach_le2 : ∀ {a b : Fin 3}, Relation.ReflTransGen (singleThreeEdgePos.SAdj f) a b →
      (a = 2 ↔ b = 2) := fun hr ↦ by
    induction hr with
    | refl => exact Iff.rfl
    | @tail c d _ hadj ih =>
      refine ih.trans ⟨fun hc2 ↦ hnot2 d (hc2 ▸ hadj), fun hd2 ↦ ?_⟩
      by_contra hc2; exact hc2 (hnot2 c (hd2 ▸ hadj.symm))
  have h01 : singleThreeEdgePos.SAdj f 0 1 := by
    refine ⟨Finset.univ, by simp, Finset.mem_univ _, Finset.mem_univ _, ?_⟩
    rw [singleThreeEdgePos_edgeSign_univ]; norm_num [f]
  have hdom0 : singleThreeEdgePos.strongDomainOf f 0 = {0, 1} := by
    ext x; simp only [mem_strongDomainOf_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ by
      have hne2 : x ≠ 2 := fun h2 ↦ absurd ((hreach_le2 h.2.2).mpr h2) (by decide)
      fin_cases x <;> simp_all, ?_⟩
    rintro (rfl | rfl)
    · exact SPath.refl (hf_nz 0)
    · exact SPath.of_sAdj h01
  have hdom2 : singleThreeEdgePos.strongDomainOf f 2 = {2} := by
    ext x; simp only [mem_strongDomainOf_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ (hreach_le2 h.2.2).mp rfl, fun hx ↦ by subst hx; exact SPath.refl (hf_nz 2)⟩
  have hdoms : singleThreeEdgePos.strongDomains f = {{0, 1}, {2}} := by
    ext D; simp only [mem_strongDomains_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, -, rfl⟩; fin_cases u
      · exact Or.inl hdom0
      · exact Or.inl (((strongDomainOf_eq_iff (hf_nz 1)).mpr (SPath.of_sAdj h01.symm)).trans hdom0)
      · exact Or.inr hdom2
    · rintro (rfl | rfl)
      · exact ⟨0, hf_nz 0, hdom0⟩
      · exact ⟨2, hf_nz 2, hdom2⟩
  have hcount : singleThreeEdgePos.strongDomainCount f = 2 := by
    rw [strongDomainCount_def, hdoms, Set.ncard_pair]
    intro hEq; have : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := hEq ▸ (by simp); simp at this
  have hcc_full : singleThreeEdgePos.componentCount = 1 := by
    rw [componentCount_def, ← Hypergraph.isConnected_iff_componentCount_eq_one,
      Hypergraph.isConnected_def]
    exact ⟨⟨0, by simp [toHypergraph_vertexSet]⟩, fun u _ v _ ↦
      Hypergraph.VertReachable.of_mem_edgeSet
        ((singleThreeEdgePos.coe_mem_toHypergraph_edgeSet_iff Finset.univ).mpr (by simp))
        (Finset.mem_univ u) (Finset.mem_univ v)⟩
  have hl_full : singleThreeEdgePos.cyclomaticNum = 0 := by
    rw [cyclomaticNum_def, singleThreeEdgePos_edges, Finset.sum_singleton, Finset.card_univ,
      Fintype.card_fin, hcc_full]; norm_num
  have hll_ind : (singleThreeEdgePos.induceSub Finset.univ).cyclomaticNum = 0 := by
    let φ : {v : Fin 3 // v ∈ (Finset.univ : Finset (Fin 3))} ≃ Fin 3 :=
      ⟨Subtype.val, fun v ↦ ⟨v, Finset.mem_univ v⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    have hE : singleThreeEdgePos.edges =
        (singleThreeEdgePos.induceSub Finset.univ).edges.image (Finset.image φ) := by
      ext e; simp only [Finset.mem_image, mem_induceSub_edges_iff, induceEdges_def,
        Finset.mem_filter, Finset.inter_univ, singleThreeEdgePos_edges, Finset.mem_singleton]
      refine ⟨fun h ↦ ⟨Finset.univ, ⟨⟨Finset.univ, rfl, by ext x; simp⟩, ⟨⟨0, by simp⟩, by simp⟩⟩,
          by ext x; simp [φ, h]⟩, ?_⟩
      rintro ⟨e', ⟨⟨f₀, rfl, hf₀⟩, -⟩, rfl⟩
      ext x; simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      refine ⟨⟨x, Finset.mem_univ _⟩, ?_, rfl⟩
      have hx : x ∈ e'.image Subtype.val := hf₀ ▸ Finset.mem_univ x
      obtain ⟨w, hw, hwx⟩ := Finset.mem_image.mp hx
      exact (Subtype.ext hwx : w = ⟨x, Finset.mem_univ _⟩) ▸ hw
    exact (cyclomaticNum_eq_of_edgeEquiv φ hE).trans hl_full
  have hl_plus : singleThreeEdgePos.strongCyclomaticNum f = 0 := by
    rw [strongCyclomaticNum_eq_supportStrongSubhypergraph_cyclomaticNum, cyclomaticNum_def,
      hS_empty, Finset.sum_empty]
    have hcardS : Fintype.card {v : Fin 3 // f v ≠ 0} = 3 := by
      rw [Fintype.card_subtype, hsupp_eq, Finset.card_univ, Fintype.card_fin]
    have hccS : (singleThreeEdgePos.supportStrongSubhypergraph f).componentCount = 3 := by
      rw [componentCount_eq_card_of_edges_empty hS_empty, hcardS]
    rw [hccS, hcardS]; norm_num
  have hF0 : singleThreeEdgePos.fiedlerZeroSet f = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ hf_nz v hv.1
  refine ⟨1, 2, f, by decide, by simp, heig2.trans heig1.symm, hf_eig, hf_nz, ?_⟩
  rw [hcount, hsupp_eq, hll_ind, hl_plus, hF0, Set.ncard_empty]
  simp

/-- **Sharpness witness (`C₄`)**: the positive `4`-cycle `C₄` (`2`-uniform, positive degree `2`,
`eigenvalues = ![0, 1, 1, 2]`) with `k = 1`, `r = 2`, `f = ![1, 1, -1, -1]` jointly satisfies all
hypotheses of `twoUniform_strongDomainCount_ge_of_ne_zero` and `twoUniform_strongDomainCount_ge`
with exact equality `S(f) = 2 = (1 + 2) - 1 + 0 - 0`. -/
theorem strongLowerBound_C4_sharpness_witness :
    ∃ (Γ : SignedHypergraph (Fin 4)) (k : Fin (Fintype.card (Fin 4))) (r : ℕ) (f : Fin 4 → ℝ),
      (∀ v : Fin 4, 0 < Γ.degree v) ∧
      (∀ e ∈ Γ.edges, e.card = 2) ∧
      ∃ (_hr : 1 ≤ r) (_hkr : k.1 + r ≤ Fintype.card (Fin 4)),
      Γ.eigenvalues ⟨k.1 + r - 1, by omega⟩ = Γ.eigenvalues k ∧
      (∀ hlt : k.1 + r < Fintype.card (Fin 4),
        Γ.eigenvalues k < Γ.eigenvalues ⟨k.1 + r, hlt⟩) ∧
      Γ.normLaplacian *ᵥ f = Γ.eigenvalues k • f ∧
      (∀ v : Fin 4, f v ≠ 0) ∧
      Γ.cyclomaticNum = 1 ∧
      Γ.strongCyclomaticNum f = 0 ∧
      (Γ.fiedlerZeroSet f).ncard = 0 ∧
      (Γ.strongDomainCount f : ℤ) = (k.1 + r : ℤ) - Γ.cyclomaticNum + Γ.strongCyclomaticNum f -
        ((Γ.fiedlerZeroSet f).ncard : ℤ) := by
  let e01 : Finset (Fin 4) := {0, 1}
  let e12 : Finset (Fin 4) := {1, 2}
  let e23 : Finset (Fin 4) := {2, 3}
  let e30 : Finset (Fin 4) := {3, 0}
  let E : Finset (Finset (Fin 4)) := {e01, e12, e23, e30}
  let Γ : SignedHypergraph (Fin 4) := mkUnitSignedHypergraph E fun v e ↦
    (e = e01 ∧ v = 0) ∨ (e = e12 ∧ v = 1) ∨ (e = e23 ∧ v = 2) ∨ (e = e30 ∧ v = 3)
  have h2 : ∀ e ∈ Γ.edges, e.card = 2 := fun e he ↦ by
    change e ∈ E at he
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide
  have hdeg_E : ∀ v : Fin 4, (E.filter (v ∈ ·)).card = 2 := by decide
  have hdeg : ∀ v : Fin 4, Γ.degree v = 2 := fun v ↦ by
    rw [degree_eq_card_filter]; exact hdeg_E v
  have hdeg_pos : ∀ v : Fin 4, 0 < Γ.degree v := fun v ↦ by rw [hdeg v]; decide
  have hsgn : ∀ e ∈ Γ.edges, Γ.edgeSign e = 1 := fun e he ↦ by
    change e ∈ E at he
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact mkUnitSignedHypergraph_edgeSign_pair E _ (by decide) (by decide) (by decide)
    · exact mkUnitSignedHypergraph_edgeSign_pair E _ (by decide) (by decide) (by decide)
    · exact mkUnitSignedHypergraph_edgeSign_pair E _ (by decide) (by decide) (by decide)
    · exact mkUnitSignedHypergraph_edgeSign_pair E _ (by decide) (by decide) (by decide)
  have hA : ∀ i j : Fin 4, Γ.adjMatrix i j =
      if i ≠ j ∧ ({i, j} : Finset (Fin 4)) ∈ E then 1 else 0 :=
    adjMatrix_eq_ite_mem_of_twoUniform_allPos Γ h2 hsgn
  have hE_mem : ∀ a b : Fin 4, ({a, b} : Finset (Fin 4)) ∈ E ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3) := by decide
  let μ : Fin 4 → ℝ := ![2, 1, 1, 0]
  let vs : Fin 4 → (Fin 4 → ℝ) :=
    ![![1, -1, 1, -1], ![1, -1, -1, 1], ![1, 1, -1, -1], ![1, 1, 1, 1]]
  have hμ : Antitone μ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [μ]
  have hEig : ∀ i : Fin 4, Γ.normLaplacian *ᵥ vs i = μ i • vs i := fun i ↦ by
    ext v; rw [normLaplacian_mulVec_apply]
    fin_cases i <;> fin_cases v <;>
      simp [vs, μ, Fin.sum_univ_four, hdeg, hA, hE_mem] <;> norm_num
  have hNZ : ∀ i : Fin 4, 0 < Γ.weightedInner (vs i) (vs i) := fun i ↦ by
    fin_cases i <;> simp [weightedInner_def, Fin.sum_univ_four, hdeg, vs] <;> norm_num
  have hOrth : ∀ i j : Fin 4, i ≠ j → Γ.weightedInner (vs i) (vs j) = 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij |
        simp [weightedInner_def, Fin.sum_univ_four, hdeg, vs]
  have heig : ∀ i : Fin (Fintype.card (Fin 4)),
      Γ.eigenvalues i = μ (Fin.cast (Fintype.card_fin 4) i).rev :=
    eigenvalues_eq_of_weighted_orthog_basis Γ hdeg_pos μ hμ vs hEig hNZ hOrth
  let f : Fin 4 → ℝ := ![1, 1, -1, -1]
  have hf_nz : ∀ v : Fin 4, f v ≠ 0 := fun v ↦ by fin_cases v <;> norm_num [f]
  have heig1 : Γ.eigenvalues 1 = 1 := by
    rw [heig 1, show (Fin.cast (Fintype.card_fin 4) 1).rev = 2 from by ext; simp [Fin.val_rev]]
    norm_num [μ]
  have heig2 : Γ.eigenvalues 2 = 1 := by
    rw [heig 2, show (Fin.cast (Fintype.card_fin 4) 2).rev = 1 from by ext; simp [Fin.val_rev]]
    norm_num [μ]
  have heig3 : Γ.eigenvalues 3 = 2 := by
    rw [heig 3, show (Fin.cast (Fintype.card_fin 4) 3).rev = 0 from by ext; simp [Fin.val_rev]]
    norm_num [μ]
  have hf_eig : Γ.normLaplacian *ᵥ f = Γ.eigenvalues 1 • f := by rw [heig1]; exact hEig 2
  have hcc : Γ.componentCount = 1 := by
    rw [componentCount_def, ← Hypergraph.isConnected_iff_componentCount_eq_one,
      Hypergraph.isConnected_def]
    have h01 : Γ.toHypergraph.VertReachable 0 1 := Hypergraph.VertReachable.of_mem_edgeSet
      ((Γ.coe_mem_toHypergraph_edgeSet_iff e01).mpr (by simp [Γ, E]))
      (by simp [e01]) (by simp [e01])
    have h12 : Γ.toHypergraph.VertReachable 1 2 := Hypergraph.VertReachable.of_mem_edgeSet
      ((Γ.coe_mem_toHypergraph_edgeSet_iff e12).mpr (by simp [Γ, E]))
      (by simp [e12]) (by simp [e12])
    have h23 : Γ.toHypergraph.VertReachable 2 3 := Hypergraph.VertReachable.of_mem_edgeSet
      ((Γ.coe_mem_toHypergraph_edgeSet_iff e23).mpr (by simp [Γ, E]))
      (by simp [e23]) (by simp [e23])
    have h0x : ∀ x : Fin 4, Γ.toHypergraph.VertReachable 0 x := fun x ↦ by
      fin_cases x
      · exact Hypergraph.VertReachable.refl (by simp)
      · exact h01
      · exact h01.trans h12
      · exact (h01.trans h12).trans h23
    exact ⟨⟨0, by simp⟩, fun u _ v _ ↦ (h0x u).symm.trans (h0x v)⟩
  have hcyc : Γ.cyclomaticNum = 1 := by
    rw [cyclomaticNum_def, Fintype.card_fin, hcc]
    have hsum : ∑ e ∈ Γ.edges, ((e.card : ℤ) - 1) = (Γ.edges.card : ℤ) := by
      have hc : ∀ e ∈ Γ.edges, ((e.card : ℤ) - 1) = 1 := fun e he ↦ by rw [h2 e he]; norm_num
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hEcard : Γ.edges.card = 4 := by decide
    rw [hsum, hEcard]; norm_num
  have hS_edges : (Γ.strongSubhypergraph f).edges = {e01, e23} := by
    ext e; simp only [mem_strongSubhypergraph_edges_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hpos⟩
      change e ∈ E at he
      simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · have h := hpos 1 (by simp [e12]) 2 (by simp [e12]) (by decide)
        rw [hsgn e12 (by simp [Γ, E])] at h; norm_num [f] at h
      · exact Or.inr rfl
      · have h := hpos 3 (by simp [e30]) 0 (by simp [e30]) (by decide)
        rw [hsgn e30 (by simp [Γ, E])] at h; norm_num [f] at h
    · rintro (rfl | rfl)
      · refine ⟨by simp [Γ, E], fun x hx y hy hxy ↦ ?_⟩
        rw [hsgn e01 (by simp [Γ, E])]
        simp only [e01, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact absurd rfl hxy | norm_num [f]
      · refine ⟨by simp [Γ, E], fun x hx y hy hxy ↦ ?_⟩
        rw [hsgn e23 (by simp [Γ, E])]
        simp only [e23, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact absurd rfl hxy | norm_num [f]
  have hs01 : Γ.SAdj f 0 1 := ⟨e01, by simp [Γ, E], by simp [e01], by simp [e01],
    by rw [hsgn e01 (by simp [Γ, E])]; norm_num [f]⟩
  have hs23 : Γ.SAdj f 2 3 := ⟨e23, by simp [Γ, E], by simp [e23], by simp [e23],
    by rw [hsgn e23 (by simp [Γ, E])]; norm_num [f]⟩
  have hS_adj_same : ∀ x y : Fin 4, Γ.SAdj f x y → (x ≤ 1 ↔ y ≤ 1) := by
    rintro x y ⟨e, he, hx, hy, hpos⟩
    by_cases hxy : x = y
    · subst hxy; exact Iff.rfl
    have he' : e ∈ (Γ.strongSubhypergraph f).edges := by
      rw [mem_strongSubhypergraph_edges_iff]
      refine ⟨he, fun a ha b hb hab ↦ ?_⟩
      have he_pair : e = {x, y} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩)
        (by rw [h2 e he, Finset.card_pair hxy])).symm
      rw [he_pair] at ha hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hpos
      · linarith
      · exact absurd rfl hab
    rw [hS_edges] at he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at he'
    rcases he' with rfl | rfl
    · simp only [e01, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
    · simp only [e23, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  have hS_reach_same : ∀ {x y : Fin 4}, Relation.ReflTransGen (Γ.SAdj f) x y → (x ≤ 1 ↔ y ≤ 1) :=
    fun hr ↦ by
      induction hr with
      | refl => exact Iff.rfl
      | @tail b c _ hadj ih => exact ih.trans (hS_adj_same b c hadj)
  have hdom0 : Γ.strongDomainOf f 0 = {0, 1} := by
    ext x; simp only [mem_strongDomainOf_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, ?_⟩
    · have hx : x ≤ 1 := (hS_reach_same h.2.2).mp (by decide)
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hx (by decide)
      · exact absurd hx (by decide)
    · rintro (rfl | rfl)
      · exact SPath.refl (hf_nz 0)
      · exact SPath.of_sAdj hs01
  have hdom2 : Γ.strongDomainOf f 2 = {2, 3} := by
    ext x; simp only [mem_strongDomainOf_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, ?_⟩
    · have hx : ¬ x ≤ 1 := fun hx1 ↦ absurd ((hS_reach_same h.2.2).mpr hx1) (by decide)
      fin_cases x
      · exact absurd (by decide) hx
      · exact absurd (by decide) hx
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact SPath.refl (hf_nz 2)
      · exact SPath.of_sAdj hs23
  have hdoms : Γ.strongDomains f = {{0, 1}, {2, 3}} := by
    ext D; simp only [mem_strongDomains_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, -, rfl⟩; fin_cases u
      · exact Or.inl hdom0
      · exact Or.inl (((strongDomainOf_eq_iff (hf_nz 1)).mpr (SPath.of_sAdj hs01.symm)).trans hdom0)
      · exact Or.inr hdom2
      · exact Or.inr (((strongDomainOf_eq_iff (hf_nz 3)).mpr (SPath.of_sAdj hs23.symm)).trans hdom2)
    · rintro (rfl | rfl)
      · exact ⟨0, hf_nz 0, hdom0⟩
      · exact ⟨2, hf_nz 2, hdom2⟩
  have hcount : Γ.strongDomainCount f = 2 := by
    rw [strongDomainCount_def, hdoms, Set.ncard_pair]
    intro hEq; have : (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := hEq ▸ (by simp); simp at this
  have hccS : (Γ.strongSubhypergraph f).componentCount = 2 := by
    rw [componentCount_def, Hypergraph.componentCount_def]
    have hsub_adj : ∀ {c d : Fin 4},
        (Γ.strongSubhypergraph f).toHypergraph.Adj c d → (c ≤ 1 ↔ d ≤ 1) := by
      rintro c d hadj
      obtain ⟨e, he, hc, hd⟩ := (Γ.strongSubhypergraph f).toHypergraph_adj_iff.mp hadj
      rw [hS_edges] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · simp only [e01, Finset.mem_insert, Finset.mem_singleton] at hc hd
        rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> decide
      · simp only [e23, Finset.mem_insert, Finset.mem_singleton] at hc hd
        rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> decide
    have hsub_reach : ∀ {a b : Fin 4},
        Relation.ReflTransGen (Γ.strongSubhypergraph f).toHypergraph.Adj a b → (a ≤ 1 ↔ b ≤ 1) :=
      fun hr ↦ by
        induction hr with
        | refl => exact Iff.rfl
        | tail _ hadj ih => exact ih.trans (hsub_adj hadj)
    have h01' : (Γ.strongSubhypergraph f).toHypergraph.VertReachable 0 1 :=
      Hypergraph.VertReachable.of_mem_edgeSet
        (((Γ.strongSubhypergraph f).coe_mem_toHypergraph_edgeSet_iff e01).mpr
          (by rw [hS_edges]; simp)) (by simp [e01]) (by simp [e01])
    have h23' : (Γ.strongSubhypergraph f).toHypergraph.VertReachable 2 3 :=
      Hypergraph.VertReachable.of_mem_edgeSet
        (((Γ.strongSubhypergraph f).coe_mem_toHypergraph_edgeSet_iff e23).mpr
          (by rw [hS_edges]; simp)) (by simp [e23]) (by simp [e23])
    have hcomp_eq : ∀ u : Fin 4,
        (Γ.strongSubhypergraph f).toHypergraph.componentOf u =
          if u ≤ 1 then ({0, 1} : Set (Fin 4)) else {2, 3} := fun u ↦ by
      ext w; simp only [Hypergraph.mem_componentOf_iff]
      split_ifs with hu
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun h ↦ ?_, fun hw ↦ ?_⟩
        · have hw : w ≤ 1 := (hsub_reach h.2.2).mp hu
          fin_cases w
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hw (by decide)
          · exact absurd hw (by decide)
        · fin_cases u <;> rcases hw with rfl | rfl
          · exact Hypergraph.VertReachable.refl (by simp)
          · exact h01'
          · exact h01'.symm
          · exact Hypergraph.VertReachable.refl (by simp)
          · exact absurd hu (by decide)
          · exact absurd hu (by decide)
          · exact absurd hu (by decide)
          · exact absurd hu (by decide)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun h ↦ ?_, fun hw ↦ ?_⟩
        · have hw : ¬ w ≤ 1 := fun hw1 ↦ hu ((hsub_reach h.2.2).mpr hw1)
          fin_cases w
          · exact absurd (by decide) hw
          · exact absurd (by decide) hw
          · exact Or.inl rfl
          · exact Or.inr rfl
        · fin_cases u <;> rcases hw with rfl | rfl
          · exact absurd (by decide : (0 : Fin 4) ≤ 1) hu
          · exact absurd (by decide : (0 : Fin 4) ≤ 1) hu
          · exact absurd (by decide : (1 : Fin 4) ≤ 1) hu
          · exact absurd (by decide : (1 : Fin 4) ≤ 1) hu
          · exact Hypergraph.VertReachable.refl (by simp)
          · exact h23'
          · exact h23'.symm
          · exact Hypergraph.VertReachable.refl (by simp)
    have hcomps : (Γ.strongSubhypergraph f).toHypergraph.components = {{0, 1}, {2, 3}} := by
      ext C; simp only [Hypergraph.mem_components_iff, toHypergraph_vertexSet, Set.mem_univ,
        true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, rfl⟩; rw [hcomp_eq u]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
      · rintro (rfl | rfl)
        · exact ⟨0, hcomp_eq 0⟩
        · exact ⟨2, hcomp_eq 2⟩
    rw [hcomps, Set.ncard_pair]
    intro hEq; have : (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := hEq ▸ (by simp); simp at this
  have hl_plus : Γ.strongCyclomaticNum f = 0 := by
    rw [strongCyclomaticNum_def, cyclomaticNum_def, hS_edges]
    have hsum : ∑ e ∈ ({e01, e23} : Finset (Finset (Fin 4))), ((e.card : ℤ) - 1) = 2 := by decide
    rw [hsum, Fintype.card_fin, hccS]; norm_num
  have hF0 : Γ.fiedlerZeroSet f = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ hf_nz v hv.1
  refine ⟨Γ, 1, 2, f, hdeg_pos, h2, by decide, by simp, heig2.trans heig1.symm,
    fun hlt ↦ by
      have h3 : (⟨(1 : Fin (Fintype.card (Fin 4))).1 + 2, hlt⟩ :
          Fin (Fintype.card (Fin 4))) = 3 := by ext; simp
      rw [heig1, h3, heig3]; norm_num,
    hf_eig, hf_nz, hcyc, hl_plus, by rw [hF0, Set.ncard_empty], ?_⟩
  rw [hcount, hcyc, hl_plus, hF0, Set.ncard_empty]; simp

/-- **Sharpness witness (`P₃` with `ℱᶜ`)**: on the positive `3`-vertex path `P₃` (`{0, 1}, {1, 2}`,
`eigenvalues = ![0, 1, 2]`), the `λ₁ = 1` eigenfunction `f = ![1, 0, -1]` has `1 ∈ ℱᶜ` and
`ℱ = ∅`, jointly satisfying all hypotheses of Lemma 5.12 and Theorem 5.6 with equality
`S(f) = 2 = (1 + 1) - 0 + 0 - 0`. -/
theorem strongLowerBound_P3_sharpness_witness :
    ∃ (Γ : SignedHypergraph (Fin 3)) (k : Fin (Fintype.card (Fin 3))) (r : ℕ) (f : Fin 3 → ℝ),
      (∀ v : Fin 3, 0 < Γ.degree v) ∧
      (∀ e ∈ Γ.edges, e.card = 2) ∧
      ∃ (_hr : 1 ≤ r) (_hkr : k.1 + r ≤ Fintype.card (Fin 3)),
      Γ.eigenvalues ⟨k.1 + r - 1, by omega⟩ = Γ.eigenvalues k ∧
      Γ.normLaplacian *ᵥ f = Γ.eigenvalues k • f ∧
      (∀ v : Fin 3, f v = 0 → v ∈ Γ.fiedlerZeroComplement f) ∧
      (1 : Fin 3) ∈ Γ.fiedlerZeroComplement f ∧
      (Γ.strongDomainCount f : ℤ) =
        (k.1 + r : ℤ) - (Γ.induceSub (Finset.univ.filter (fun v ↦ f v ≠ 0))).cyclomaticNum +
          (Γ.strongCyclomaticNum f : ℤ) - ((Γ.fiedlerZeroSet f).ncard : ℤ) := by
  let e01 : Finset (Fin 3) := {0, 1}
  let e12 : Finset (Fin 3) := {1, 2}
  let E : Finset (Finset (Fin 3)) := {e01, e12}
  let Γ : SignedHypergraph (Fin 3) :=
    mkUnitSignedHypergraph E fun v e ↦ (e = e01 ∧ v = 0) ∨ (e = e12 ∧ v = 1)
  have h2 : ∀ e ∈ Γ.edges, e.card = 2 := fun e he ↦ by
    change e ∈ E at he; simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> decide
  have hdeg_E : ∀ v : Fin 3, (E.filter (v ∈ ·)).card = if v = 1 then 2 else 1 := by decide
  have hdeg : ∀ v : Fin 3, Γ.degree v = if v = 1 then 2 else 1 := fun v ↦ by
    rw [degree_eq_card_filter]; exact hdeg_E v
  have hdeg_pos : ∀ v : Fin 3, 0 < Γ.degree v := fun v ↦ by rw [hdeg v]; split_ifs <;> decide
  have hsgn : ∀ e ∈ Γ.edges, Γ.edgeSign e = 1 := fun e he ↦ by
    change e ∈ E at he; simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact mkUnitSignedHypergraph_edgeSign_pair E _ (by decide) (by decide) (by decide)
    · exact mkUnitSignedHypergraph_edgeSign_pair E _ (by decide) (by decide) (by decide)
  have hA : ∀ i j : Fin 3, Γ.adjMatrix i j =
      if i ≠ j ∧ ({i, j} : Finset (Fin 3)) ∈ E then 1 else 0 :=
    adjMatrix_eq_ite_mem_of_twoUniform_allPos Γ h2 hsgn
  have hE_mem : ∀ a b : Fin 3, ({a, b} : Finset (Fin 3)) ∈ E ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by decide
  let μ : Fin 3 → ℝ := ![2, 1, 0]
  let vs : Fin 3 → (Fin 3 → ℝ) := ![![1, -1, 1], ![1, 0, -1], ![1, 1, 1]]
  have hμ : Antitone μ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [μ]
  have hEig : ∀ i : Fin 3, Γ.normLaplacian *ᵥ vs i = μ i • vs i := fun i ↦ by
    ext v; rw [normLaplacian_mulVec_apply]
    fin_cases i <;> fin_cases v <;> simp [vs, μ, Fin.sum_univ_three, hdeg, hA, hE_mem] <;>
      norm_num
  have hNZ : ∀ i : Fin 3, 0 < Γ.weightedInner (vs i) (vs i) := fun i ↦ by
    fin_cases i <;> simp [weightedInner_def, Fin.sum_univ_three, hdeg, vs] <;> norm_num
  have hOrth : ∀ i j : Fin 3, i ≠ j → Γ.weightedInner (vs i) (vs j) = 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij |
        simp [weightedInner_def, Fin.sum_univ_three, hdeg, vs]
    all_goals norm_num
  have heig : ∀ i : Fin (Fintype.card (Fin 3)),
      Γ.eigenvalues i = μ (Fin.cast (Fintype.card_fin 3) i).rev :=
    eigenvalues_eq_of_weighted_orthog_basis Γ hdeg_pos μ hμ vs hEig hNZ hOrth
  let f : Fin 3 → ℝ := ![1, 0, -1]
  have heig1 : Γ.eigenvalues 1 = 1 := by
    rw [heig 1, show (Fin.cast (Fintype.card_fin 3) 1).rev = 1 from by ext; simp [Fin.val_rev]]
    norm_num [μ]
  have hf_eig : Γ.normLaplacian *ᵥ f = Γ.eigenvalues 1 • f := by rw [heig1]; exact hEig 1
  have htree1 : Γ.IsTreeLikeVertex 1 := by
    rw [Γ.isTreeLikeVertex_iff 1]
    refine ⟨fun e he h1 ↦ Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h1, h2 e he]; decide),
      fun e₁ he₁ e₂ he₂ h1₁ h1₂ hne u hu v hv hr ↦ ?_⟩
    have hadj_eq : ∀ a b : Fin 3, (Γ.induceHypergraph (Finset.univ.erase 1)).Adj a b → a = b := by
      rintro a b ⟨_, ⟨e', he', rfl⟩, ha, hb⟩
      rw [induceEdges_def, Finset.mem_filter, Finset.mem_image] at he'
      obtain ⟨⟨e₀, he₀, rfl⟩, -⟩ := he'
      simp only [Finset.mem_coe, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ,
        and_true] at ha hb
      change e₀ ∈ E at he₀
      simp only [E, Finset.mem_insert, Finset.mem_singleton] at he₀
      rcases he₀ with rfl | rfl
      · simp only [e01, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha.1 with rfl | rfl <;> rcases hb.1 with rfl | rfl <;>
          first | rfl | exact absurd rfl ha.2 | exact absurd rfl hb.2
      · simp only [e12, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha.1 with rfl | rfl <;> rcases hb.1 with rfl | rfl <;>
          first | rfl | exact absurd rfl ha.2 | exact absurd rfl hb.2
    have hreach_eq : ∀ {a b : Fin 3},
        (Γ.induceHypergraph (Finset.univ.erase 1)).VertReachable a b → a = b := by
      rintro a b ⟨-, -, hrel⟩
      induction hrel with
      | refl => rfl
      | tail _ hadj ih => exact ih.trans (hadj_eq _ _ hadj)
    rw [← hreach_eq hr] at hv
    have hu1 : u ≠ 1 := (Finset.mem_erase.mp hu).1
    have hu_e1 : u ∈ e₁ := (Finset.mem_erase.mp hu).2
    have hu_e2 : u ∈ e₂ := (Finset.mem_erase.mp hv).2
    change e₁ ∈ E at he₁; change e₂ ∈ E at he₂
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
    · exact hne rfl
    · simp only [e01, e12, Finset.mem_insert, Finset.mem_singleton] at hu_e1 hu_e2
      rcases hu_e1 with rfl | rfl <;> first | exact absurd hu_e2 (by decide) | exact hu1 rfl
    · simp only [e01, e12, Finset.mem_insert, Finset.mem_singleton] at hu_e1 hu_e2
      rcases hu_e1 with rfl | rfl <;> first | exact hu1 rfl | exact absurd hu_e2 (by decide)
    · exact hne rfl
  have hfc1 : (1 : Fin 3) ∈ Γ.fiedlerZeroComplement f :=
    ⟨rfl, htree1, e01, by simp [Γ, E], by simp [e01], 0, by simp [e01], by norm_num [f]⟩
  have hzero : ∀ v : Fin 3, f v = 0 → v ∈ Γ.fiedlerZeroComplement f := fun v hv ↦ by
    fin_cases v
    · norm_num [f] at hv
    · exact hfc1
    · norm_num [f] at hv
  have hF0 : Γ.fiedlerZeroSet f = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦
    Set.disjoint_left.mp (Γ.disjoint_fiedlerZeroSet_compl f) hv (hzero v hv.1)
  have hcyc : Γ.cyclomaticNum = 0 := by
    rw [cyclomaticNum_def, Fintype.card_fin]
    have hsum : ∑ e ∈ Γ.edges, ((e.card : ℤ) - 1) = 2 := by decide
    have hcc : Γ.componentCount = 1 := by
      rw [componentCount_def, ← Hypergraph.isConnected_iff_componentCount_eq_one,
        Hypergraph.isConnected_def]
      have h01 : Γ.toHypergraph.VertReachable 0 1 := Hypergraph.VertReachable.of_mem_edgeSet
        ((Γ.coe_mem_toHypergraph_edgeSet_iff e01).mpr (by simp [Γ, E]))
        (by simp [e01]) (by simp [e01])
      have h12 : Γ.toHypergraph.VertReachable 1 2 := Hypergraph.VertReachable.of_mem_edgeSet
        ((Γ.coe_mem_toHypergraph_edgeSet_iff e12).mpr (by simp [Γ, E]))
        (by simp [e12]) (by simp [e12])
      exact ⟨⟨0, by simp⟩, fun u _ v _ ↦ by
        have h1x : ∀ x : Fin 3, Γ.toHypergraph.VertReachable 1 x := fun x ↦ by
          fin_cases x
          · exact h01.symm
          · exact Hypergraph.VertReachable.refl (by simp)
          · exact h12
        exact (h1x u).symm.trans (h1x v)⟩
    rw [hsum, hcc]; norm_num
  have hcyc_ind : (Γ.induceSub (Finset.univ.filter (fun v ↦ f v ≠ 0))).cyclomaticNum = 0 := by
    rw [Γ.twoUniform_induceSub_cyclomaticNum_eq_of_isTreeLikeVertex_compl h2 _ fun y hy ↦ by
      have hfy : f y = 0 := by simpa using hy
      exact (hzero y hfy).2.1, hcyc]
  have hS_empty : (Γ.strongSubhypergraph f).edges = ∅ := by
    ext e; simp only [mem_strongSubhypergraph_edges_iff, Finset.notMem_empty, iff_false, not_and]
    intro he hall
    change e ∈ E at he; simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · have := hall 0 (by simp [e01]) 1 (by simp [e01]) (by decide); norm_num [f] at this
    · have := hall 1 (by simp [e12]) 2 (by simp [e12]) (by decide); norm_num [f] at this
  have hS_adj_eq : ∀ x y : Fin 3, Γ.SAdj f x y → x = y := by
    rintro x y ⟨e, he, hx, hy, hpos⟩
    by_contra hxy
    rw [hsgn e he] at hpos
    change e ∈ E at he; simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · simp only [e01, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact absurd rfl hxy | norm_num [f] at hpos
    · simp only [e12, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact absurd rfl hxy | norm_num [f] at hpos
  have hS_reach_eq : ∀ {a b : Fin 3}, Relation.ReflTransGen (Γ.SAdj f) a b → a = b := fun hr ↦ by
    induction hr with
    | refl => rfl
    | tail _ hadj ih => exact ih.trans (hS_adj_eq _ _ hadj)
  have hdom0 : Γ.strongDomainOf f 0 = {0} := by
    ext x; simp only [mem_strongDomainOf_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ (hS_reach_eq h.2.2).symm,
      fun h ↦ by subst h; exact SPath.refl (by norm_num [f])⟩
  have hdom2 : Γ.strongDomainOf f 2 = {2} := by
    ext x; simp only [mem_strongDomainOf_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ (hS_reach_eq h.2.2).symm,
      fun h ↦ by subst h; exact SPath.refl (by norm_num [f])⟩
  have hdoms : Γ.strongDomains f = {{0}, {2}} := by
    ext D; simp only [mem_strongDomains_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩; fin_cases u
      · exact Or.inl hdom0
      · exact absurd (by norm_num [f] : f 1 = 0) hu
      · exact Or.inr hdom2
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num [f], hdom0⟩
      · exact ⟨2, by norm_num [f], hdom2⟩
  have hcount : Γ.strongDomainCount f = 2 := by
    rw [strongDomainCount_def, hdoms, Set.ncard_pair]
    intro hEq; have : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := hEq ▸ (by simp); simp at this
  have hccS : (Γ.strongSubhypergraph f).componentCount = 3 := by
    rw [componentCount_eq_card_of_edges_empty hS_empty, Fintype.card_fin]
  have hl_plus : Γ.strongCyclomaticNum f = 0 := by
    rw [strongCyclomaticNum_def, cyclomaticNum_def, hS_empty, Finset.sum_empty, Fintype.card_fin,
      hccS]; norm_num
  refine ⟨Γ, 1, 1, f, hdeg_pos, h2, le_rfl, by simp, congrArg Γ.eigenvalues (by ext; simp),
    hf_eig, hzero, hfc1, ?_⟩
  rw [hcount, hcyc_ind, hl_plus, hF0, Set.ncard_empty]; simp

/-- **Sharpness witness (`K_{1,3}` with both `ℱ` and `ℱᶜ` nonempty)**: on the positive `3`-star
`K_{1,3}` (`{0, 1}, {0, 2}, {0, 3}`, `eigenvalues = ![0, 1, 1, 2]`), the `λ₁ = λ₂ = 1`
eigenfunction `f = ![0, 1, -1, 0]` has `0 ∈ ℱᶜ`, `3 ∈ ℱ`, and `S(f) = 2 = (1 + 2) - 0 + 0 - 1`. -/
theorem strongLowerBound_star3_sharpness_witness :
    ∃ (Γ : SignedHypergraph (Fin 4)) (k : Fin (Fintype.card (Fin 4))) (r : ℕ) (f : Fin 4 → ℝ),
      (∀ v : Fin 4, 0 < Γ.degree v) ∧
      (∀ e ∈ Γ.edges, e.card = 2) ∧
      ∃ (_hr : 1 ≤ r) (_hkr : k.1 + r ≤ Fintype.card (Fin 4)),
      Γ.eigenvalues ⟨k.1 + r - 1, by omega⟩ = Γ.eigenvalues k ∧
      Γ.normLaplacian *ᵥ f = Γ.eigenvalues k • f ∧
      (0 : Fin 4) ∈ Γ.fiedlerZeroComplement f ∧
      (3 : Fin 4) ∈ Γ.fiedlerZeroSet f ∧
      (Γ.strongDomainCount f : ℤ) =
        (k.1 + r : ℤ) - (Γ.induceSub (Finset.univ.filter (fun v ↦ f v ≠ 0))).cyclomaticNum +
          (Γ.strongCyclomaticNum f : ℤ) - ((Γ.fiedlerZeroSet f).ncard : ℤ) := by
  let e01 : Finset (Fin 4) := {0, 1}
  let e02 : Finset (Fin 4) := {0, 2}
  let e03 : Finset (Fin 4) := {0, 3}
  let E : Finset (Finset (Fin 4)) := {e01, e02, e03}
  let Γ : SignedHypergraph (Fin 4) :=
    mkUnitSignedHypergraph E fun v _ ↦ v = 0
  have h2 : ∀ e ∈ Γ.edges, e.card = 2 := fun e he ↦ by
    change e ∈ E at he; simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide
  have hdeg_E : ∀ v : Fin 4, (E.filter (v ∈ ·)).card = if v = 0 then 3 else 1 := by decide
  have hdeg : ∀ v : Fin 4, Γ.degree v = if v = 0 then 3 else 1 := fun v ↦ by
    rw [degree_eq_card_filter]; exact hdeg_E v
  have hdeg_pos : ∀ v : Fin 4, 0 < Γ.degree v := fun v ↦ by rw [hdeg v]; split_ifs <;> decide
  have hsgn : ∀ e ∈ Γ.edges, Γ.edgeSign e = 1 := fun e he ↦ by
    change e ∈ E at he; simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact mkUnitSignedHypergraph_edgeSign_pair E _ (by decide) (by decide) (by decide)
    · exact mkUnitSignedHypergraph_edgeSign_pair E _ (by decide) (by decide) (by decide)
    · exact mkUnitSignedHypergraph_edgeSign_pair E _ (by decide) (by decide) (by decide)
  have hA : ∀ i j : Fin 4, Γ.adjMatrix i j =
      if i ≠ j ∧ ({i, j} : Finset (Fin 4)) ∈ E then 1 else 0 :=
    adjMatrix_eq_ite_mem_of_twoUniform_allPos Γ h2 hsgn
  have hE_mem : ∀ a b : Fin 4, ({a, b} : Finset (Fin 4)) ∈ E ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨
      (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) := by decide
  let μ : Fin 4 → ℝ := ![2, 1, 1, 0]
  let vs : Fin 4 → (Fin 4 → ℝ) := ![![-1, 1, 1, 1], ![0, 1, -1, 0], ![0, 1, 1, -2], ![1, 1, 1, 1]]
  have hμ : Antitone μ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [μ]
  have hEig : ∀ i : Fin 4, Γ.normLaplacian *ᵥ vs i = μ i • vs i := fun i ↦ by
    ext v; rw [normLaplacian_mulVec_apply]
    fin_cases i <;> fin_cases v <;>
      simp [vs, μ, Fin.sum_univ_four, hdeg, hA, hE_mem] <;> norm_num
  have hNZ : ∀ i : Fin 4, 0 < Γ.weightedInner (vs i) (vs i) := fun i ↦ by
    fin_cases i <;> simp [weightedInner_def, Fin.sum_univ_four, hdeg, vs] <;> norm_num
  have hOrth : ∀ i j : Fin 4, i ≠ j → Γ.weightedInner (vs i) (vs j) = 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij |
        simp [weightedInner_def, Fin.sum_univ_four, hdeg, vs]
    all_goals norm_num
  have heig : ∀ i : Fin (Fintype.card (Fin 4)),
      Γ.eigenvalues i = μ (Fin.cast (Fintype.card_fin 4) i).rev :=
    eigenvalues_eq_of_weighted_orthog_basis Γ hdeg_pos μ hμ vs hEig hNZ hOrth
  let f : Fin 4 → ℝ := ![0, 1, -1, 0]
  have heig1 : Γ.eigenvalues 1 = 1 := by
    rw [heig 1, show (Fin.cast (Fintype.card_fin 4) 1).rev = 2 from by ext; simp [Fin.val_rev]]
    norm_num [μ]
  have heig2 : Γ.eigenvalues 2 = 1 := by
    rw [heig 2, show (Fin.cast (Fintype.card_fin 4) 2).rev = 1 from by ext; simp [Fin.val_rev]]
    norm_num [μ]
  have hf_eig : Γ.normLaplacian *ᵥ f = Γ.eigenvalues 1 • f := by rw [heig1]; exact hEig 1
  have htree0 : Γ.IsTreeLikeVertex 0 := by
    rw [Γ.isTreeLikeVertex_iff 0]
    refine ⟨fun e he h0 ↦ Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h0, h2 e he]; decide),
      fun e₁ he₁ e₂ he₂ h0₁ h0₂ hne u hu v hv hr ↦ ?_⟩
    have hadj_eq : ∀ a b : Fin 4, (Γ.induceHypergraph (Finset.univ.erase 0)).Adj a b → a = b := by
      rintro a b ⟨_, ⟨e', he', rfl⟩, ha, hb⟩
      rw [induceEdges_def, Finset.mem_filter, Finset.mem_image] at he'
      obtain ⟨⟨e₀, he₀, rfl⟩, -⟩ := he'
      simp only [Finset.mem_coe, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ,
        and_true] at ha hb
      change e₀ ∈ E at he₀
      simp only [E, Finset.mem_insert, Finset.mem_singleton] at he₀
      rcases he₀ with rfl | rfl | rfl
      · simp only [e01, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha.1 with rfl | rfl <;> rcases hb.1 with rfl | rfl <;>
          first | rfl | exact absurd rfl ha.2 | exact absurd rfl hb.2
      · simp only [e02, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha.1 with rfl | rfl <;> rcases hb.1 with rfl | rfl <;>
          first | rfl | exact absurd rfl ha.2 | exact absurd rfl hb.2
      · simp only [e03, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha.1 with rfl | rfl <;> rcases hb.1 with rfl | rfl <;>
          first | rfl | exact absurd rfl ha.2 | exact absurd rfl hb.2
    have hreach_eq : ∀ {a b : Fin 4},
        (Γ.induceHypergraph (Finset.univ.erase 0)).VertReachable a b → a = b := by
      rintro a b ⟨-, -, hrel⟩
      induction hrel with
      | refl => rfl
      | tail _ hadj ih => exact ih.trans (hadj_eq _ _ hadj)
    rw [← hreach_eq hr] at hv
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    have hu1 : u ∈ e₁ := (Finset.mem_erase.mp hu).2
    have hu2 : u ∈ e₂ := (Finset.mem_erase.mp hv).2
    change e₁ ∈ E at he₁; change e₂ ∈ E at he₂
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl
    · exact hne rfl
    · simp only [e01, e02, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
      rcases hu1 with rfl | rfl <;> first | exact hu0 rfl | exact absurd hu2 (by decide)
    · simp only [e01, e03, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
      rcases hu1 with rfl | rfl <;> first | exact hu0 rfl | exact absurd hu2 (by decide)
    · simp only [e02, e01, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
      rcases hu1 with rfl | rfl <;> first | exact hu0 rfl | exact absurd hu2 (by decide)
    · exact hne rfl
    · simp only [e02, e03, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
      rcases hu1 with rfl | rfl <;> first | exact hu0 rfl | exact absurd hu2 (by decide)
    · simp only [e03, e01, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
      rcases hu1 with rfl | rfl <;> first | exact hu0 rfl | exact absurd hu2 (by decide)
    · simp only [e03, e02, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
      rcases hu1 with rfl | rfl <;> first | exact hu0 rfl | exact absurd hu2 (by decide)
    · exact hne rfl
  have hfc0 : (0 : Fin 4) ∈ Γ.fiedlerZeroComplement f :=
    ⟨rfl, htree0, e01, by simp [Γ, E], by simp [e01], 1, by simp [e01], by norm_num [f]⟩
  have hf3 : (3 : Fin 4) ∈ Γ.fiedlerZeroSet f := by
    refine ⟨by norm_num [f], Or.inl fun e he h3 y hy ↦ ?_⟩
    change e ∈ E at he; simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · simp only [e01, Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with h | h <;> exact absurd h (by decide)
    · simp only [e02, Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with h | h <;> exact absurd h (by decide)
    · simp only [e03, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> norm_num [f]
  have hF : Γ.fiedlerZeroSet f = {3} := by
    ext v; simp only [Set.mem_singleton_iff]
    refine ⟨fun hv ↦ ?_, fun h ↦ h ▸ hf3⟩
    by_contra hv3
    fin_cases v
    · exact Set.disjoint_left.mp (Γ.disjoint_fiedlerZeroSet_compl f) hv hfc0
    · exact absurd hv.1 (by norm_num [f])
    · exact absurd hv.1 (by norm_num [f])
    · exact hv3 rfl
  have hS_empty : (Γ.strongSubhypergraph f).edges = ∅ := by
    ext e; simp only [mem_strongSubhypergraph_edges_iff, Finset.notMem_empty, iff_false, not_and]
    intro he hall
    change e ∈ E at he; simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · have := hall 0 (by simp [e01]) 1 (by simp [e01]) (by decide); norm_num [f] at this
    · have := hall 0 (by simp [e02]) 2 (by simp [e02]) (by decide); norm_num [f] at this
    · have := hall 0 (by simp [e03]) 3 (by simp [e03]) (by decide); norm_num [f] at this
  have hS_adj_eq : ∀ x y : Fin 4, Γ.SAdj f x y → x = y := by
    rintro x y ⟨e, he, hx, hy, hpos⟩
    by_contra hxy
    rw [hsgn e he] at hpos
    change e ∈ E at he; simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · simp only [e01, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact absurd rfl hxy | norm_num [f] at hpos
    · simp only [e02, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact absurd rfl hxy | norm_num [f] at hpos
    · simp only [e03, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact absurd rfl hxy | norm_num [f] at hpos
  have hS_reach_eq : ∀ {a b : Fin 4}, Relation.ReflTransGen (Γ.SAdj f) a b → a = b := fun hr ↦ by
    induction hr with
    | refl => rfl
    | tail _ hadj ih => exact ih.trans (hS_adj_eq _ _ hadj)
  have hdom1 : Γ.strongDomainOf f 1 = {1} := by
    ext x; simp only [mem_strongDomainOf_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ (hS_reach_eq h.2.2).symm,
      fun h ↦ by subst h; exact SPath.refl (by norm_num [f])⟩
  have hdom2 : Γ.strongDomainOf f 2 = {2} := by
    ext x; simp only [mem_strongDomainOf_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ (hS_reach_eq h.2.2).symm,
      fun h ↦ by subst h; exact SPath.refl (by norm_num [f])⟩
  have hdoms : Γ.strongDomains f = {{1}, {2}} := by
    ext D; simp only [mem_strongDomains_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩; fin_cases u
      · exact absurd (by norm_num [f] : f 0 = 0) hu
      · exact Or.inl hdom1
      · exact Or.inr hdom2
      · exact absurd (by norm_num [f] : f 3 = 0) hu
    · rintro (rfl | rfl)
      · exact ⟨1, by norm_num [f], hdom1⟩
      · exact ⟨2, by norm_num [f], hdom2⟩
  have hcount : Γ.strongDomainCount f = 2 := by
    rw [strongDomainCount_def, hdoms, Set.ncard_pair]
    intro hEq; have : (1 : Fin 4) ∈ ({2} : Set (Fin 4)) := hEq ▸ (by simp); simp at this
  have hccS : (Γ.strongSubhypergraph f).componentCount = 4 := by
    rw [componentCount_eq_card_of_edges_empty hS_empty, Fintype.card_fin]
  have hl_plus : Γ.strongCyclomaticNum f = 0 := by
    rw [strongCyclomaticNum_def, cyclomaticNum_def, hS_empty, Finset.sum_empty, Fintype.card_fin,
      hccS]; norm_num
  have hl_ind : (Γ.induceSub (Finset.univ.filter (fun v ↦ f v ≠ 0))).cyclomaticNum = 0 := by
    let Ω := Finset.univ.filter (fun v : Fin 4 ↦ f v ≠ 0)
    rw [Γ.twoUniform_induceSub_cyclomaticNum_eq_strictSub h2 Ω, cyclomaticNum_def]
    have hstrict_empty : (Γ.strictSub Ω).edges = ∅ := by
      ext e'; simp only [mem_strictSub_edges_iff, Finset.notMem_empty, iff_false]
      intro heΓ
      change e'.image Subtype.val ∈ E at heΓ
      simp only [E, Finset.mem_insert, Finset.mem_singleton] at heΓ
      rcases heΓ with h | h | h
      · have h0 : (0 : Fin 4) ∈ e'.image Subtype.val := by rw [h]; simp [e01]
        obtain ⟨u, -, hu⟩ := Finset.mem_image.mp h0
        have hu' := (Finset.mem_filter.mp u.2).2; rw [hu] at hu'; norm_num [f] at hu'
      · have h0 : (0 : Fin 4) ∈ e'.image Subtype.val := by rw [h]; simp [e02]
        obtain ⟨u, -, hu⟩ := Finset.mem_image.mp h0
        have hu' := (Finset.mem_filter.mp u.2).2; rw [hu] at hu'; norm_num [f] at hu'
      · have h0 : (0 : Fin 4) ∈ e'.image Subtype.val := by rw [h]; simp [e03]
        obtain ⟨u, -, hu⟩ := Finset.mem_image.mp h0
        have hu' := (Finset.mem_filter.mp u.2).2; rw [hu] at hu'; norm_num [f] at hu'
    have hcc_ind : (Γ.strictSub Ω).componentCount = Fintype.card {v : Fin 4 // v ∈ Ω} :=
      componentCount_eq_card_of_edges_empty hstrict_empty
    rw [hstrict_empty, Finset.sum_empty, hcc_ind]; ring
  refine ⟨Γ, 1, 2, f, hdeg_pos, h2, by decide, by simp, heig2.trans heig1.symm, hf_eig, hfc0,
    hf3, ?_⟩
  rw [hcount, hl_ind, hl_plus, hF, Set.ncard_singleton]; simp

end Witnesses

end SignedHypergraph

end Papers.arxiv_2207_02664
