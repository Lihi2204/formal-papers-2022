module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Chi, Long-Tu Yuan, "The Turán number
   for the edge blow-up of trees: The missing case", arXiv:2206.05162,
   https://arxiv.org/abs/2206.05162, DOI: https://doi.org/10.1016/j.disc.2023.113370. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05162.LowerBound

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStone
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turán Partition and Structural Extraction Lemmas for `arXiv:2206.05162`

This module formalizes the Erdős–Stone recall and structural matching-elimination lemmas used in
Sections 2–3 of Cheng Chi and Long-Tu Yuan's paper (`arXiv:2206.05162`), proved under standard
Lean axioms:

1. **Erdős–Stone Turán theorem (`erdos_stone_turan`)**: 1-to-1 recall of Theorem 2.2
   (`THM:turan graph`), embedding `turanGraph N (p + 1)` into any sufficiently large dense graph.
2. **Matching-free embedding bounds (`not_cliqueUnion_isContained_induce`)**: excluding large
   matchings (`SimpleGraph.cliqueUnion`) in sets with big common neighborhoods across the
   remaining `p - 1` parts.
3. **Matching elimination and Erdős–Stone Turán extraction (`cliqueUnion_two_mono`,
   `exists_indep_subset_of_not_cliqueUnion`, `exists_bipartite_matching_elim`,
   `exists_turan_indep_parts`)**: extracting large independent sets and sparse bipartite cuts from
   matching-free subgraphs, and extracting `p` large pairwise-complete independent parts from a
   dense `(T.edgeBlowUp (p + 1))`-free graph.
-/

public section

namespace Papers.arxiv_2206_05162

open SimpleGraph
open scoped Finset

/-- Theorem 2.2 (`THM:turan graph`): Erdős–Stone theorem in Turán-graph form. For all `p ≥ 1`,
`N : ℕ` (in particular `N ≥ 1`), and `ε > 0`, every sufficiently large graph on `n` vertices with at
least `t(n, p) + ε * n ^ 2` edges contains `turanGraph N (p + 1)` as a subgraph. -/
theorem erdos_stone_turan {p : ℕ} (N : ℕ) (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      n₀ ≤ Fintype.card V →
      ((turanGraph (Fintype.card V) p).edgeFinset.card : ℝ) +
        ε * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) →
      turanGraph N (p + 1) ⊑ G := by
  obtain ⟨n₀, hn₀⟩ := SimpleGraph.erdos_stone_turanGraph (by omega : 2 ≤ p + 1) N hε
  refine ⟨n₀, fun G _ hcard hE ↦ ?_⟩
  have hsub : turanGraph N (p + 1) ⊑ turanGraph ((p + 1) * N) (p + 1) :=
    (turanGraph_castLE_embedding (by nlinarith : N ≤ (p + 1) * N)).isContained
  exact hsub.trans (hn₀ G hcard hE)

/-- In a `(T.edgeBlowUp (p + 1))`-free graph `G`, a set `S` disjoint from pairwise-complete
parts `B j` (`j ≠ i₀`) such that every `2 * e(T)`-subset of `S` has at least `|V(T)| + e(T)`
common neighbors in each `B j` (`j ≠ i₀`) cannot contain the matching
`cliqueUnion (fun _ : Fin e(T) ↦ 2)`. -/
theorem not_cliqueUnion_isContained_induce
    {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsBipartite) {p : ℕ} (hp : 3 ≤ p)
    {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (T.edgeBlowUp (p + 1)).Free G)
    (S : Finset V) (B : Fin p → Finset V) (i₀ : Fin p)
    (hB_disj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hS_disj : ∀ i, i ≠ i₀ → Disjoint S (B i))
    (hBB : ∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, G.Adj x y)
    (hcommon : ∀ U : Finset V, U ⊆ S → #U = 2 * T.edgeSet.ncard →
      ∀ j : Fin p, j ≠ i₀ →
        Fintype.card W + Nat.card T.edgeSet ≤ #{y ∈ B j | ∀ u ∈ U, G.Adj u y}) :
    ¬ cliqueUnion (fun _ : Fin T.edgeSet.ncard ↦ 2) ⊑ G.induce (S : Set V) := by
  classical
  rintro ⟨f⟩
  let t := T.edgeSet.ncard
  let N := Fintype.card W + Nat.card T.edgeSet
  let U : Finset V := Finset.univ.image (fun x ↦ (f x).1)
  have hU_sub : U ⊆ S := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact (f x).2
  have hU_card : #U = 2 * t := by
    have hinj : Function.Injective (fun x : Σ _ : Fin t, Fin 2 ↦ (f x).1) := fun x₁ x₂ h ↦
      f.injective (Subtype.ext h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sigma]
    simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    omega
  let idx : Fin (p - 1) → Fin p := fun k ↦
    if k.1 < i₀.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩
  have hidx_ne : ∀ k : Fin (p - 1), idx k ≠ i₀ := by
    intro k h
    have hv := congrArg Fin.val h
    dsimp only [idx] at hv
    split_ifs at hv <;> dsimp only at hv <;> omega
  have hidx_inj : Function.Injective idx := by
    intro k₁ k₂ h
    have hv := congrArg Fin.val h
    dsimp only [idx] at hv
    split_ifs at hv <;> dsimp only at hv <;> exact Fin.ext (by omega)
  have hR_ex : ∀ k : Fin (p - 1), ∃ R : Finset V,
      R ⊆ {y ∈ B (idx k) | ∀ u ∈ U, G.Adj u y} ∧ #R = N := fun k ↦
    Finset.exists_subset_card_eq (hcommon U hU_sub hU_card (idx k) (hidx_ne k))
  let R : Fin (p - 1) → Finset V := fun k ↦ Classical.choose (hR_ex k)
  have hR_spec : ∀ k, R k ⊆ {y ∈ B (idx k) | ∀ u ∈ U, G.Adj u y} ∧ #(R k) = N :=
    fun k ↦ Classical.choose_spec (hR_ex k)
  let g_R : ∀ k : Fin (p - 1), Fin N ↪ R k := fun k ↦
    ((Fin.castOrderIso
        ((Fintype.card_coe (R k)).trans (hR_spec k).2).symm).toEquiv.toEmbedding).trans
      (Fintype.equivFin (R k)).symm.toEmbedding
  let isoT := (completeEquipartiteGraph.turanGraph (r := p - 1) (t := N)).symm
  let θ : (Σ _ : Fin t, Fin 2) ⊕ Fin ((p - 1) * N) → V := fun z ↦
    match z with
    | .inl x => (f x).1
    | .inr w =>
      let ku := isoT w
      (g_R ku.1 ku.2).1
  have hθ_inj : Function.Injective θ := by
    intro z₁ z₂ hz
    rcases z₁ with x₁ | w₁ <;> rcases z₂ with x₂ | w₂ <;> dsimp only [θ] at hz
    · exact congrArg Sum.inl (f.injective (Subtype.ext hz))
    · have hyR := Finset.mem_filter.mp
        ((hR_spec (isoT w₂).1).1 (g_R (isoT w₂).1 (isoT w₂).2).2)
      exact False.elim (Finset.disjoint_left.mp (hS_disj (idx (isoT w₂).1) (hidx_ne _))
        (Finset.mem_coe.mp (f x₁).2) (hz ▸ hyR.1))
    · have hyR := Finset.mem_filter.mp
        ((hR_spec (isoT w₁).1).1 (g_R (isoT w₁).1 (isoT w₁).2).2)
      exact False.elim (Finset.disjoint_left.mp (hS_disj (idx (isoT w₁).1) (hidx_ne _))
        (Finset.mem_coe.mp (f x₂).2) (hz.symm ▸ hyR.1))
    · have hk : (isoT w₁).1 = (isoT w₂).1 := by
        by_contra hne
        have hy1 := (Finset.mem_filter.mp ((hR_spec (isoT w₁).1).1
          (g_R (isoT w₁).1 (isoT w₁).2).2)).1
        have hy2 := (Finset.mem_filter.mp ((hR_spec (isoT w₂).1).1
          (g_R (isoT w₂).1 (isoT w₂).2).2)).1
        exact Finset.disjoint_left.mp (hB_disj (hidx_inj.ne hne)) hy1 (hz ▸ hy2)
      have hu : (isoT w₁).2 = (isoT w₂).2 := by
        have h1 : (g_R (isoT w₁).1 (isoT w₁).2).1 = (g_R (isoT w₁).1 (isoT w₂).2).1 := by
          rw [hz]
          exact congrArg (fun k ↦ (g_R k (isoT w₂).2).1) hk.symm
        exact (g_R (isoT w₁).1).injective (Subtype.ext h1)
      exact congrArg Sum.inr (isoT.injective (Prod.ext hk hu))
  have hcopy : Copy
      ((cliqueUnion (fun _ : Fin t ↦ 2)).join (turanGraph ((p - 1) * N) (p - 1))) G :=
    { toHom :=
        { toFun := θ
          map_rel' := by
            intro z₁ z₂ hadj
            rcases z₁ with x₁ | w₁ <;> rcases z₂ with x₂ | w₂
            · rw [join_adj_inl] at hadj
              exact f.toHom.map_rel hadj
            · have hy := Finset.mem_filter.mp ((hR_spec (isoT w₂).1).1
                (g_R (isoT w₂).1 (isoT w₂).2).2)
              exact hy.2 (f x₁).1 (Finset.mem_image_of_mem _ (Finset.mem_univ x₁))
            · have hy := Finset.mem_filter.mp ((hR_spec (isoT w₁).1).1
                (g_R (isoT w₁).1 (isoT w₁).2).2)
              exact (hy.2 (f x₂).1 (Finset.mem_image_of_mem _ (Finset.mem_univ x₂))).symm
            · rw [join_adj_inr] at hadj
              have hadj' : (completeEquipartiteGraph (p - 1) N).Adj (isoT w₁) (isoT w₂) :=
                isoT.map_rel_iff.mpr hadj
              rw [completeEquipartiteGraph_adj] at hadj'
              have hy1 := (Finset.mem_filter.mp ((hR_spec (isoT w₁).1).1
                (g_R (isoT w₁).1 (isoT w₁).2).2)).1
              have hy2 := (Finset.mem_filter.mp ((hR_spec (isoT w₂).1).1
                (g_R (isoT w₂).1 (isoT w₂).2).2)).1
              exact hBB _ _ (hidx_inj.ne hadj') _ hy1 _ hy2 }
      injective' := hθ_inj }
  have hvert : T.edgeBlowUp (p + 1) ⊑
      (T.vertexSplit Set.univ).join (turanGraph ((p - 1) * N) (p - 1)) :=
    edgeBlowUp_isContained_vertexSplit_join_turanGraph_of_le
      T (hT.mono (by omega)) Set.univ le_rfl
  obtain ⟨eM⟩ := nonempty_cliqueUnion_iso_vertexSplit_univ T
  have hcomb : T.edgeBlowUp (p + 1) ⊑ G :=
    hvert.trans ((IsContained.join eM.symm.isContained IsContained.rfl).trans hcopy.isContained)
  exact hfree hcomb

/-- Monotonicity of `cliqueUnion (fun _ : Fin k ↦ 2)` with respect to matching size. -/
theorem cliqueUnion_two_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    cliqueUnion (fun _ : Fin k₁ ↦ 2) ⊑ cliqueUnion (fun _ : Fin k₂ ↦ 2) := by
  let φ : (Σ _ : Fin k₁, Fin 2) → (Σ _ : Fin k₂, Fin 2) :=
    fun x ↦ ⟨Fin.castLE h x.1, x.2⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨i, a⟩ ⟨j, b⟩ heq
    have hij : i = j := Fin.castLE_injective h (congrArg Sigma.fst heq)
    subst hij
    exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.ext_iff.mp heq).2)
  refine ⟨{
    toHom :=
      { toFun := φ
        map_rel' := by
          intro x y hxy
          rw [cliqueUnion_adj] at hxy ⊢
          exact ⟨fun heq ↦ hxy.1 (hφ_inj heq), congrArg (Fin.castLE h) hxy.2⟩ }
    injective' := hφ_inj }⟩

/-- Any vertex subset `S` whose induced subgraph contains no matching of size `t` contains an
independent subset `I ⊆ S` of cardinality at least `#S - 2 * t`. -/
theorem exists_indep_subset_of_not_cliqueUnion {V : Type*}
    (G : SimpleGraph V) (S : Finset V) {t : ℕ}
    (hnot : ¬ cliqueUnion (fun _ : Fin t ↦ 2) ⊑ G.induce (S : Set V)) :
    ∃ I ⊆ S, S.card - 2 * t ≤ I.card ∧ G.IsIndepSet (I : Set V) := by
  classical
  let Ks : Finset ℕ := (Finset.range (S.card + 1)).filter
    (fun k ↦ cliqueUnion (fun _ : Fin k ↦ 2) ⊑ G.induce (S : Set V))
  have hK0 : 0 ∈ Ks := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    let _ : IsEmpty (Σ _ : Fin 0, Fin 2) := ⟨fun x ↦ Fin.elim0 x.1⟩
    exact IsContained.of_isEmpty
  let k_max := Ks.max' ⟨0, hK0⟩
  have hk_mem : k_max ∈ Ks := Finset.max'_mem Ks ⟨0, hK0⟩
  rcases Finset.mem_filter.mp hk_mem with ⟨_, ⟨f⟩⟩
  have hk_lt : k_max < t := by
    by_contra! hle
    exact hnot ((cliqueUnion_two_mono hle).trans f.isContained)
  let M : Finset V := Finset.univ.image (fun x ↦ (f x).1)
  have hM_sub : M ⊆ S := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact (f x).2
  have hM_card : #M ≤ 2 * t := by
    calc
      #M ≤ #(Finset.univ : Finset (Σ _ : Fin k_max, Fin 2)) := Finset.card_image_le
      _ = 2 * k_max := by
        rw [Finset.card_univ, Fintype.card_sigma]
        simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        omega
      _ ≤ 2 * t := by omega
  refine ⟨S \ M, Finset.sdiff_subset, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hM_sub]
    omega
  · intro u hu v hv huv hadj
    have huS : u ∈ S := (Finset.mem_sdiff.mp hu).1
    have huM : u ∉ M := (Finset.mem_sdiff.mp hu).2
    have hvS : v ∈ S := (Finset.mem_sdiff.mp hv).1
    have hvM : v ∉ M := (Finset.mem_sdiff.mp hv).2
    let f' : (Σ _ : Fin (k_max + 1), Fin 2) → S := fun x ↦
      if hx : x.1.1 < k_max then f ⟨⟨x.1.1, hx⟩, x.2⟩
      else if x.2.1 = 0 then ⟨u, huS⟩
      else ⟨v, hvS⟩
    have hf'_inj : Function.Injective f' := by
      rintro ⟨i, a⟩ ⟨j, b⟩ hij
      dsimp only [f'] at hij
      by_cases hi : i.1 < k_max <;> by_cases hj : j.1 < k_max
      · simp only [hi, hj, ↓reduceDIte] at hij
        have heq := f.injective hij
        have hij_val : i = j := Fin.ext (by
          have := congrArg (fun z : Σ _ : Fin k_max, Fin 2 ↦ z.1.1) heq
          simpa using this)
        subst hij_val
        have ha_eq : a = b := eq_of_heq (Sigma.ext_iff.mp heq).2
        subst ha_eq
        rfl
      · simp only [hi, hj, ↓reduceDIte] at hij
        by_cases hb : b.1 = 0 <;> simp only [hb, ↓reduceIte] at hij
        · exact False.elim (huM (Finset.mem_image.mpr
            ⟨⟨⟨i.1, hi⟩, a⟩, Finset.mem_univ _, congrArg Subtype.val hij⟩))
        · exact False.elim (hvM (Finset.mem_image.mpr
            ⟨⟨⟨i.1, hi⟩, a⟩, Finset.mem_univ _, congrArg Subtype.val hij⟩))
      · simp only [hi, hj, ↓reduceDIte] at hij
        by_cases ha : a.1 = 0 <;> simp only [ha, ↓reduceIte] at hij
        · exact False.elim (huM (Finset.mem_image.mpr
            ⟨⟨⟨j.1, hj⟩, b⟩, Finset.mem_univ _, (congrArg Subtype.val hij).symm⟩))
        · exact False.elim (hvM (Finset.mem_image.mpr
            ⟨⟨⟨j.1, hj⟩, b⟩, Finset.mem_univ _, (congrArg Subtype.val hij).symm⟩))
      · simp only [hi, hj, ↓reduceDIte] at hij
        have hij_val : i = j := Fin.ext (by omega)
        subst hij_val
        by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0 <;>
          simp only [ha, hb, ↓reduceIte] at hij
        · exact congrArg (Sigma.mk i) (Fin.ext (by omega))
        · exact False.elim (huv (congrArg Subtype.val hij))
        · exact False.elim (huv (congrArg Subtype.val hij).symm)
        · exact congrArg (Sigma.mk i) (Fin.ext (by omega))
    have hf'_copy :
        Copy (cliqueUnion (fun _ : Fin (k_max + 1) ↦ 2)) (G.induce (S : Set V)) :=
      { toHom :=
          { toFun := f'
            map_rel' := by
              rintro ⟨i, a⟩ ⟨j, b⟩ hij
              rw [cliqueUnion_adj] at hij
              dsimp only [f']
              have hij_fst : i = j := hij.2
              subst hij_fst
              by_cases hi : i.1 < k_max
              · simp only [hi, ↓reduceDIte]
                refine f.toHom.map_rel (cliqueUnion_adj.mpr ⟨fun heq ↦ hij.1 ?_, rfl⟩)
                have ha_eq : a = b := eq_of_heq (Sigma.ext_iff.mp heq).2
                subst ha_eq
                rfl
              · simp only [hi, ↓reduceDIte]
                by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0 <;>
                  simp only [ha, hb, ↓reduceIte]
                · exact False.elim (hij.1 (congrArg (Sigma.mk i) (Fin.ext (by omega))))
                · exact hadj
                · exact hadj.symm
                · exact False.elim (hij.1 (congrArg (Sigma.mk i) (Fin.ext (by omega)))) }
        injective' := hf'_inj }
    have hk_le : k_max + 1 ≤ S.card := by
      have hc := Fintype.card_le_of_injective hf'_copy hf'_copy.injective
      simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
        smul_eq_mul] at hc
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hc
      omega
    have hk1_mem : k_max + 1 ∈ Ks :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hf'_copy.isContained⟩
    have hle := Finset.le_max' Ks (k_max + 1) hk1_mem
    change k_max + 1 ≤ k_max at hle
    omega

/-- Given disjoint sets `A` and `B` whose union contains no `cliqueUnion (fun _ : Fin t ↦ 2)` and
where every `b ∈ B` has at most `m` neighbors in `A`, removing a suitable subset `X' ⊆ A` of size
`t * m` eliminates all edges between `A \ X'` and `B`. -/
theorem exists_bipartite_matching_elim {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (hdisj : Disjoint A B)
    {t m : ℕ}
    (hnot : ¬ cliqueUnion (fun _ : Fin t ↦ 2) ⊑ G.induce ((A ∪ B : Finset V) : Set V))
    (hdeg : ∀ b ∈ B, #(G.neighborFinset b ∩ A) ≤ m) (htm : t * m ≤ #A) :
    ∃ X' ⊆ A, #X' = t * m ∧ ∀ a ∈ A \ X', ∀ b ∈ B, ¬ G.Adj a b := by
  classical
  let BipMatch : ℕ → Prop := fun k ↦
    ∃ (y z : Fin k → V), Function.Injective y ∧ Function.Injective z ∧
      ∀ r, y r ∈ A ∧ z r ∈ B ∧ G.Adj (y r) (z r)
  have hbm_copy : ∀ k, BipMatch k →
      cliqueUnion (fun _ : Fin k ↦ 2) ⊑ G.induce ((A ∪ B : Finset V) : Set V) := by
    rintro k ⟨y, z, hy_inj, hz_inj, hyz⟩
    let φ : (Σ _ : Fin k, Fin 2) → (A ∪ B : Finset V) := fun i ↦
      if i.2.1 = 0 then ⟨y i.1, Finset.mem_union_left _ (hyz _).1⟩
      else ⟨z i.1, Finset.mem_union_right _ (hyz _).2.1⟩
    refine ⟨{
      toHom :=
        { toFun := φ
          map_rel' := by
            rintro ⟨r₁, a₁⟩ ⟨r₂, a₂⟩ hij
            rw [cliqueUnion_adj] at hij
            have hr : r₁ = r₂ := hij.2
            subst hr
            dsimp only [φ]
            by_cases ha₁ : a₁.1 = 0 <;> by_cases ha₂ : a₂.1 = 0 <;>
              simp only [ha₁, ha₂, ↓reduceIte]
            · exact False.elim (hij.1 (congrArg (Sigma.mk r₁) (Fin.ext (by omega))))
            · exact (hyz r₁).2.2
            · exact (hyz r₁).2.2.symm
            · exact False.elim (hij.1 (congrArg (Sigma.mk r₁) (Fin.ext (by omega)))) }
      injective' := by
        rintro ⟨r₁, a₁⟩ ⟨r₂, a₂⟩ hij
        change φ ⟨r₁, a₁⟩ = φ ⟨r₂, a₂⟩ at hij
        dsimp only [φ] at hij
        by_cases ha₁ : a₁.1 = 0 <;> by_cases ha₂ : a₂.1 = 0 <;>
          simp only [ha₁, ha₂, ↓reduceIte] at hij
        · have hr : r₁ = r₂ := hy_inj (congrArg Subtype.val hij)
          subst hr
          exact congrArg (Sigma.mk r₁) (Fin.ext (by omega))
        · have heq : y r₁ = z r₂ := congrArg Subtype.val hij
          exact False.elim (Finset.disjoint_left.mp hdisj (hyz _).1 (heq ▸ (hyz _).2.1))
        · have heq : z r₁ = y r₂ := congrArg Subtype.val hij
          exact False.elim (Finset.disjoint_left.mp hdisj (hyz _).1 (heq.symm ▸ (hyz _).2.1))
        · have hr : r₁ = r₂ := hz_inj (congrArg Subtype.val hij)
          subst hr
          exact congrArg (Sigma.mk r₁) (Fin.ext (by omega)) }⟩
  let Ks : Finset ℕ := (Finset.range (#A + 1)).filter BipMatch
  have hK0 : 0 ∈ Ks := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    ⟨Fin.elim0, Fin.elim0, fun x ↦ Fin.elim0 x, fun x ↦ Fin.elim0 x, fun x ↦ Fin.elim0 x⟩⟩
  let k_max := Ks.max' ⟨0, hK0⟩
  rcases Finset.mem_filter.mp (Finset.max'_mem Ks ⟨0, hK0⟩) with
    ⟨_, y, z, hy_inj, hz_inj, hyz⟩
  have hk_lt : k_max < t := by
    by_contra! hle
    exact hnot ((cliqueUnion_two_mono hle).trans (hbm_copy k_max ⟨y, z, hy_inj, hz_inj, hyz⟩))
  let X : Finset V := A ∩ (Finset.univ.biUnion (fun r : Fin k_max ↦ G.neighborFinset (z r)))
  have hX_sub : X ⊆ A := Finset.inter_subset_left
  have hX_card : #X ≤ t * m := by
    have h1 : X ⊆ Finset.univ.biUnion (fun r ↦ G.neighborFinset (z r) ∩ A) := by
      intro a ha
      rcases Finset.mem_inter.mp ha with ⟨haA, haU⟩
      obtain ⟨r, _, har⟩ := Finset.mem_biUnion.mp haU
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_inter.mpr ⟨har, haA⟩⟩
    calc
      #X ≤ #(Finset.univ.biUnion (fun r ↦ G.neighborFinset (z r) ∩ A)) :=
        Finset.card_le_card h1
      _ ≤ ∑ r : Fin k_max, #(G.neighborFinset (z r) ∩ A) := Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin k_max, m := Finset.sum_le_sum fun r _ ↦ hdeg (z r) (hyz r).2.1
      _ = k_max * m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ t * m := Nat.mul_le_mul_right m hk_lt.le
  have hno_edge : ∀ a ∈ A \ X, ∀ b ∈ B, ¬ G.Adj a b := by
    intro a ha b hb hadj
    have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
    have haX : a ∉ X := (Finset.mem_sdiff.mp ha).2
    have ha_ne_y : ∀ r, y r ≠ a := by
      intro r hr
      apply haX
      refine Finset.mem_inter.mpr ⟨haA, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, ?_⟩⟩
      rw [mem_neighborFinset, ← hr]
      exact (hyz r).2.2.symm
    have hb_ne_z : ∀ r, z r ≠ b := by
      intro r hr
      apply haX
      refine Finset.mem_inter.mpr ⟨haA, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, ?_⟩⟩
      rw [mem_neighborFinset, hr]
      exact hadj.symm
    let y' : Fin (k_max + 1) → V := fun r ↦ if hr : r.1 < k_max then y ⟨r.1, hr⟩ else a
    let z' : Fin (k_max + 1) → V := fun r ↦ if hr : r.1 < k_max then z ⟨r.1, hr⟩ else b
    have hy'_inj : Function.Injective y' := by
      intro r₁ r₂ h
      dsimp only [y'] at h
      by_cases h1 : r₁.1 < k_max <;> by_cases h2 : r₂.1 < k_max <;>
        simp only [h1, h2, ↓reduceDIte] at h
      · exact Fin.ext (by have := congrArg Fin.val (hy_inj h); simpa using this)
      · exact False.elim (ha_ne_y _ h)
      · exact False.elim (ha_ne_y _ h.symm)
      · exact Fin.ext (by omega)
    have hz'_inj : Function.Injective z' := by
      intro r₁ r₂ h
      dsimp only [z'] at h
      by_cases h1 : r₁.1 < k_max <;> by_cases h2 : r₂.1 < k_max <;>
        simp only [h1, h2, ↓reduceDIte] at h
      · exact Fin.ext (by have := congrArg Fin.val (hz_inj h); simpa using this)
      · exact False.elim (hb_ne_z _ h)
      · exact False.elim (hb_ne_z _ h.symm)
      · exact Fin.ext (by omega)
    have hbm' : BipMatch (k_max + 1) := by
      refine ⟨y', z', hy'_inj, hz'_inj, fun r ↦ ?_⟩
      dsimp only [y', z']
      split_ifs with hr
      · exact hyz ⟨r.1, hr⟩
      · exact ⟨haA, hb, hadj⟩
    have hy'_mem : ∀ r, y' r ∈ A := by
      intro r
      dsimp only [y']
      split_ifs with hr
      · exact (hyz _).1
      · exact haA
    have hk1_le : k_max + 1 ≤ #A := by
      simpa using Fintype.card_le_of_injective (fun r ↦ (⟨y' r, hy'_mem r⟩ : A))
        (fun r₁ r₂ h ↦ hy'_inj (congrArg Subtype.val h))
    have hmem : k_max + 1 ∈ Ks := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbm'⟩
    have hle := Finset.le_max' Ks (k_max + 1) hmem
    change k_max + 1 ≤ k_max at hle
    omega
  have hpad_le : t * m - #X ≤ #(A \ X) := by
    rw [Finset.card_sdiff_of_subset hX_sub]
    omega
  obtain ⟨pad, hpad_sub, hpad_card⟩ := Finset.exists_subset_card_eq hpad_le
  have hdisj_pad : Disjoint X pad :=
    Finset.disjoint_left.mpr fun _ hx hp ↦ (Finset.mem_sdiff.mp (hpad_sub hp)).2 hx
  refine ⟨X ∪ pad, Finset.union_subset hX_sub (hpad_sub.trans Finset.sdiff_subset), ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj_pad, hpad_card]
    omega
  · intro a ha b hb
    exact hno_edge a (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ha).1,
      fun haX ↦ (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left _ haX)⟩) b hb

/-- From a sufficiently large `(T.edgeBlowUp (p + 1))`-free graph on `n` vertices with at least
`turanIndepEdgeCount n p q` edges, Erdős–Stone and matching elimination extract `p` pairwise
disjoint independent sets `B₀ i` of size `n₁ - 2 * e(T)` that are pairwise complete. -/
theorem exists_turan_indep_parts {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hT : T.IsBipartite) {p : ℕ} (hp : 3 ≤ p) (n₁ : ℕ)
    (hn₁ : Fintype.card W + T.edgeSet.ncard + 2 * T.edgeSet.ncard ≤ n₁) :
    ∃ n₀ : ℕ, treeBlowUpParamQ T p - 1 + n₁ * p ≤ n₀ ∧
      ∀ {n : ℕ} {L : SimpleGraph (Fin n)} [DecidableRel L.Adj],
        n₀ ≤ n → (T.edgeBlowUp (p + 1)).Free L →
        turanIndepEdgeCount n p (treeBlowUpParamQ T p) ≤ #L.edgeFinset →
        ∃ B₀ : Fin p → Finset (Fin n),
          (∀ i, (B₀ i).card = n₁ - 2 * T.edgeSet.ncard) ∧
          (Pairwise fun i j ↦ Disjoint (B₀ i) (B₀ j)) ∧
          (∀ i, L.IsIndepSet (B₀ i : Set (Fin n))) ∧
          (∀ i j, i ≠ j → ∀ x ∈ B₀ i, ∀ y ∈ B₀ j, L.Adj x y) := by
  let _ : Fintype T.edgeSet := Fintype.ofFinite T.edgeSet
  let q := treeBlowUpParamQ T p
  let t := T.edgeSet.ncard
  let η : ℝ := 1 / (4 * (p : ℝ) * ((p : ℝ) - 1))
  have hη : 0 < η := by
    have hp_real : (3 : ℝ) ≤ p := by exact_mod_cast hp
    have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  obtain ⟨n_es, hn_es⟩ := erdos_stone_turanGraph (by omega : 2 ≤ p) n₁ hη
  let n₀ := max n_es (max (q - 1 + n₁ * p) (max 1 (4 * p * (p - 1) * (q + p))))
  refine ⟨n₀, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro n L _ hn hL_free hL_edges
  have hqn : q - 1 ≤ n := by
    have : q - 1 + n₁ * p ≤ n₀ := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have h1n : 1 ≤ n := by
    have : 1 ≤ n₀ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    omega
  have h4n : 4 * p * (p - 1) * (q + p) ≤ n := by
    have : 4 * p * (p - 1) * (q + p) ≤ n₀ :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    omega
  have hL_dens : ((turanGraph n (p - 1)).edgeFinset.card : ℝ) + η * (n : ℝ) ^ 2 ≤
      (#L.edgeFinset : ℝ) := by
    have ht_low := sub_le_card_edgeFinset_turanGraph_real (n - (q - 1)) p (by omega)
    have ht_up_nat := SimpleGraph.mul_turanNumber_le (n := n) (r := p - 1)
    have hp_real : (3 : ℝ) ≤ p := by exact_mod_cast hp
    have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have ht_up_real : ((turanGraph n (p - 1)).edgeFinset.card : ℝ) ≤
        (1 - 1 / ((p : ℝ) - 1)) * ((n : ℝ) ^ 2 / 2) := by
      have hcast : 2 * ((p : ℝ) - 1) * ((turanGraph n (p - 1)).edgeFinset.card : ℝ) ≤
          ((p : ℝ) - 2) * (n : ℝ) ^ 2 := by
        have h1 : 2 * (p - 1) * (turanGraph n (p - 1)).edgeFinset.card ≤ (p - 2) * n ^ 2 := by
          have hsubp : p - 1 - 1 = p - 2 := by omega
          rw [hsubp] at ht_up_nat
          simpa [turanNumber] using ht_up_nat
        have h2 : ((2 * (p - 1) * (turanGraph n (p - 1)).edgeFinset.card : ℕ) : ℝ) ≤
            (((p - 2) * n ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
        have hpm2 : (((p - 2 : ℕ) : ℝ)) = (p : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        have hpm1 : (((p - 1 : ℕ) : ℝ)) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        push_cast [hpm1, hpm2] at h2
        exact h2
      have hdiv : ((turanGraph n (p - 1)).edgeFinset.card : ℝ) ≤
          ((p : ℝ) - 2) * (n : ℝ) ^ 2 / (2 * ((p : ℝ) - 1)) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      have heq : ((p : ℝ) - 2) * (n : ℝ) ^ 2 / (2 * ((p : ℝ) - 1)) =
          (1 - 1 / ((p : ℝ) - 1)) * ((n : ℝ) ^ 2 / 2) := by
        have h1 : 1 - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
          rw [eq_div_iff (by linarith), sub_mul, one_mul, div_mul_cancel₀ _ (by linarith)]
          ring
        rw [h1, div_mul_div_comm, mul_comm ((p : ℝ) - 1) 2]
      linarith
    have hsub_cast : (((n - (q - 1) : ℕ) : ℝ)) = (n : ℝ) - ((q - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hqn]
    have hcoef_le : 1 - 1 / (p : ℝ) ≤ 1 := by
      have : 0 < 1 / (p : ℝ) := by positivity
      linarith
    have hcoef_nonneg : 0 ≤ 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have hnr_nonneg : 0 ≤ ((q - 1 : ℕ) : ℝ) * (n : ℝ) := by positivity
    have hsq_exp : (1 - 1 / (p : ℝ)) * ((n : ℝ) ^ 2 / 2) - ((q - 1 : ℕ) : ℝ) * (n : ℝ) ≤
        (1 - 1 / (p : ℝ)) * (((n - (q - 1) : ℕ) : ℝ) ^ 2 / 2) := by
      rw [hsub_cast]
      have hexp : ((n : ℝ) - ((q - 1 : ℕ) : ℝ)) ^ 2 / 2 =
          (n : ℝ) ^ 2 / 2 - ((q - 1 : ℕ) : ℝ) * (n : ℝ) + ((q - 1 : ℕ) : ℝ) ^ 2 / 2 := by ring
      rw [hexp, mul_add, mul_sub]
      have h1 : (1 - 1 / (p : ℝ)) * (((q - 1 : ℕ) : ℝ) * (n : ℝ)) ≤
          ((q - 1 : ℕ) : ℝ) * (n : ℝ) := by nlinarith
      have h2 : 0 ≤ (1 - 1 / (p : ℝ)) * (((q - 1 : ℕ) : ℝ) ^ 2 / 2) := by positivity
      linarith
    have hgap : (1 - 1 / (p : ℝ)) * ((n : ℝ) ^ 2 / 2) -
        (1 - 1 / ((p : ℝ) - 1)) * ((n : ℝ) ^ 2 / 2) = 2 * η * (n : ℝ) ^ 2 := by
      have hinv : 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [div_sub_div _ _ (by linarith) (by positivity), one_mul, mul_one,
          mul_comm ((p : ℝ) - 1) (p : ℝ), show (p : ℝ) - ((p : ℝ) - 1) = 1 by ring]
      have hdiff : (1 - 1 / (p : ℝ)) * ((n : ℝ) ^ 2 / 2) -
          (1 - 1 / ((p : ℝ) - 1)) * ((n : ℝ) ^ 2 / 2) =
          (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) * ((n : ℝ) ^ 2 / 2) := by ring
      rw [hdiff, hinv]
      dsimp only [η]
      rw [div_mul_div_comm, one_mul, mul_one_div, div_mul_eq_mul_div,
        div_eq_div_iff (by positivity) (by positivity)]
      ring
    have hη_dom : ((q - 1 : ℕ) : ℝ) * (n : ℝ) + (p : ℝ) / 8 ≤ η * (n : ℝ) ^ 2 := by
      have h4_cast : 4 * (p : ℝ) * ((p : ℝ) - 1) * ((q : ℝ) + (p : ℝ)) ≤ (n : ℝ) := by
        have h' : ((4 * p * (p - 1) * (q + p) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4n
        have hpm1 : (((p - 1 : ℕ) : ℝ)) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        push_cast [hpm1] at h'
        exact h'
      have hmul := mul_le_mul_of_nonneg_right h4_cast (show 0 ≤ η * (n : ℝ) by positivity)
      have hcancel : 4 * (p : ℝ) * ((p : ℝ) - 1) * ((q : ℝ) + (p : ℝ)) * (η * (n : ℝ)) =
          ((q : ℝ) + (p : ℝ)) * (n : ℝ) := by
        dsimp only [η]
        have h1 : 4 * (p : ℝ) * ((p : ℝ) - 1) * (1 / (4 * (p : ℝ) * ((p : ℝ) - 1))) = 1 := by
          rw [mul_one_div, div_self (by positivity)]
        calc
          4 * (p : ℝ) * ((p : ℝ) - 1) * ((q : ℝ) + (p : ℝ)) *
              (1 / (4 * (p : ℝ) * ((p : ℝ) - 1)) * (n : ℝ))
            = (4 * (p : ℝ) * ((p : ℝ) - 1) * (1 / (4 * (p : ℝ) * ((p : ℝ) - 1)))) *
                (((q : ℝ) + (p : ℝ)) * (n : ℝ)) := by ring
          _ = ((q : ℝ) + (p : ℝ)) * (n : ℝ) := by rw [h1, one_mul]
      have hq1_le : (((q - 1 : ℕ) : ℝ)) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
      have h1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1n
      nlinarith
    have hL_low : ((turanGraph (n - (q - 1)) p).edgeFinset.card : ℝ) ≤
        (#L.edgeFinset : ℝ) := by
      have hle : turanNumber (n - (q - 1)) p ≤ #L.edgeFinset := by
        rw [turanIndepEdgeCount_def] at hL_edges
        dsimp only [q]
        omega
      change (turanNumber (n - (q - 1)) p : ℝ) ≤ (#L.edgeFinset : ℝ)
      exact_mod_cast hle
    linarith
  have hturan_sub : turanGraph (p * n₁) p ⊑ L := by
    have hn_le : n_es ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      exact (le_max_left _ _).trans hn
    have hcard_eq : ∀ a b : ℕ, a = b →
        (turanGraph a (p - 1)).edgeFinset.card = (turanGraph b (p - 1)).edgeFinset.card := by
      rintro a _ rfl; rfl
    refine hn_es L hn_le ?_
    rw [hcard_eq _ _ (Fintype.card_fin n), Fintype.card_fin]
    exact hL_dens
  obtain ⟨φ⟩ := (isContained_congr_left completeEquipartiteGraph.turanGraph).mpr hturan_sub
  let Btilde : Fin p → Finset (Fin n) :=
    fun i ↦ Finset.univ.image (fun k : Fin n₁ ↦ φ (i, k))
  have hBt_card : ∀ i, (Btilde i).card = n₁ := by
    intro i
    have hinj : Function.Injective (fun k : Fin n₁ ↦ φ (i, k)) := fun k₁ k₂ h ↦
      (Prod.mk.inj (φ.injective h)).2
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hBt_disj : Pairwise fun i j ↦ Disjoint (Btilde i) (Btilde j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k₂, _, hk2⟩ := Finset.mem_image.mp hy
    exact hij (Prod.mk.inj (φ.injective hk2)).1.symm
  have hBt_adj : ∀ i j, i ≠ j → ∀ x ∈ Btilde i, ∀ y ∈ Btilde j, L.Adj x y := by
    intro i j hij x hx y hy
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hy
    exact φ.toHom.map_rel (completeEquipartiteGraph_adj.mpr hij)
  have hBt_no_match : ∀ i₀,
      ¬ cliqueUnion (fun _ : Fin t ↦ 2) ⊑ L.induce (Btilde i₀ : Set (Fin n)) := by
    intro i₀
    refine not_cliqueUnion_isContained_induce hT hp hL_free (Btilde i₀) Btilde i₀
      hBt_disj (fun i hi ↦ hBt_disj hi.symm) hBt_adj ?_
    intro U hU_sub _ j hj
    have hcard : Fintype.card W + Nat.card T.edgeSet ≤ (Btilde j).card := by
      rw [hBt_card j, Nat.card_coe_set_eq]
      omega
    refine hcard.trans ?_
    apply Finset.card_le_card
    intro y hy
    rw [@Finset.mem_filter _ _ (fun _ ↦ Finset.decidableDforallFinset)]
    exact ⟨hy, fun u hu ↦ hBt_adj i₀ j hj.symm u (hU_sub hu) y hy⟩
  have hI_ex : ∀ i, ∃ I ⊆ Btilde i,
      (I.card = n₁ - 2 * t) ∧ L.IsIndepSet (I : Set (Fin n)) := by
    intro i
    obtain ⟨I₀, hI₀_sub, hI₀_card, hI₀_ind⟩ :=
      exists_indep_subset_of_not_cliqueUnion L (Btilde i) (hBt_no_match i)
    rw [hBt_card i] at hI₀_card
    obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hI₀_card
    exact ⟨I, hI_sub.trans hI₀_sub, hI_card, hI₀_ind.mono (Finset.coe_subset.mpr hI_sub)⟩
  let B₀ : Fin p → Finset (Fin n) := fun i ↦ Classical.choose (hI_ex i)
  have hB₀_spec : ∀ i, B₀ i ⊆ Btilde i ∧ (B₀ i).card = n₁ - 2 * t ∧
      L.IsIndepSet (B₀ i : Set (Fin n)) := fun i ↦ Classical.choose_spec (hI_ex i)
  refine ⟨B₀, fun i ↦ (hB₀_spec i).2.1, ?_, fun i ↦ (hB₀_spec i).2.2, ?_⟩
  · intro i j hij
    exact (hBt_disj hij).mono (hB₀_spec i).1 (hB₀_spec j).1
  · intro i j hij x hx y hy
    exact hBt_adj i j hij x ((hB₀_spec i).1 hx) y ((hB₀_spec j).1 hy)

end Papers.arxiv_2206_05162
