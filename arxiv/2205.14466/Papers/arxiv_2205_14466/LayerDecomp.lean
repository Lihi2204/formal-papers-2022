module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuya Chiba and Michitaka Furuya,
"Ramsey-type problems on induced covers and induced partitions toward the Gyárfás–Sumner
conjecture", arXiv:2205.14466 (v2; Journal of Graph Theory, 2024,
https://doi.org/10.1002/jgt.23124), https://arxiv.org/abs/2205.14466. Original paper copyright (c)
2022–2024 Shuya Chiba and Michitaka Furuya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2205_14466.DominationLemma
public import Papers.arxiv_2205_14466.InducedStar

import Mathlib.Data.Finset.Max

/-!
# Bounded-Eccentricity Star Covers/Partitions and BFS Layer Decomposition (`arXiv:2205.14466`)

Formalization of Proposition 2.4 (`\label{prop-indstar}`) on induced star cover and partition
numbers of bounded-eccentricity and bounded-diameter $\{K_n, S^*_n\}$-free graphs, together with
the Section 3 BFS layer setup, Claim 3.1 (`\label{cl2.1}`), the greedy geodesic path decomposition
`LayerDecomp` (Claims 3.3–3.5: `\label{cl2.3-}`, `\label{cl2.3--}`, `\label{cl2.3}`), and the
induced containment $K_{1, n} \le_{\mathrm{ind}} F^{(3)}_n$ for Chiba–Furuya
(`arXiv:2205.14466v2`).

**Axiom scope**: All declarations in this module—including `c1Bound`,
`prop_indstar_one_of_exists_ecc_le`, and `prop_indstar_one` (via `cChi` / `lem_path_chibounded`
and `SimpleGraph.isChiBoundedFor_subdividedStar`), as well as `c2Bound`,
`prop_indstar_two_of_exists_ecc_le`, `prop_indstar_two`, all BFS layer lemmas, `cl2_1_adj`,
`cl2_1_nonadj`, `LayerDecomp`, `exists_layerDecomp`, `cl2_3_minus`, `cl2_3_partition`,
`cl2_3_disjoint`, `h₀_le_two`, `card_Iset_le`, `sum_card_Iset_le`, and
`optionStarGraph_isIndContained_graphF3`—are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* **Bounded-eccentricity and bounded-diameter star bounds (`\label{prop-indstar}`)**:
  `c1Bound`, `c2Bound`, `c1Bound_mono`, `c2Bound_mono`, `one_le_cChi`,
  `prop_indstar_one_of_exists_ecc_le`, `prop_indstar_two_of_exists_ecc_le`, `prop_indstar_one`,
  `prop_indstar_two`.
* **BFS layers and geodesic layer properties**:
  `bfsLayer`, `bfsEcc`, `bfsLayer_def`, `mem_bfsLayer`, `bfsLayer_disjoint`, `mem_bfsLayer_of_adj`,
  `not_adj_of_mem_bfsLayer`, `dist_le_bfsEcc`, `exists_mem_bfsLayer_bfsEcc`,
  `Walk.IsGeodesic.getVert_mem_bfsLayer`, `Walk.IsGeodesic.eq_getVert_of_mem_support_mem_bfsLayer`,
  `Walk.IsGeodesic.adj_getVert_iff`, `Walk.isGeodesic_of_bfsLayer_length_eq`.
* **Short-detour adjacency and non-adjacency (`\label{cl2.1}`)**:
  `cl2_1_adj`, `cl2_1_adj_getVert`, `cl2_1_nonadj`.
* **Greedy path layer decomposition (`\label{cl2.3-}`, `\label{cl2.3--}`, `\label{cl2.3}`)**:
  `LayerDecomp`, `LayerDecomp.Iset`, `LayerDecomp.Jset`, `LayerDecomp.mset`, `exists_layerDecomp`,
  `LayerDecomp.cl2_3_minus`, `LayerDecomp.cl2_3_partition`, `LayerDecomp.cl2_3_disjoint`,
  `LayerDecomp.h₀_le_two`, `LayerDecomp.card_Iset_le`, `LayerDecomp.sum_card_Iset_le`,
  `LayerDecomp.sum_card_Iset_le_h₀`.
* **Star containment in $F^{(3)}_n$**: `optionStarGraph_isIndContained_graphF3`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2205.14466v2`):
* `\label{prop-indstar}` (L1490–1526): `c1Bound`, `c2Bound`, `one_le_cChi`,
  `prop_indstar_one_of_exists_ecc_le`, `prop_indstar_two_of_exists_ecc_le`, `prop_indstar_one`,
  `prop_indstar_two`.
* `\label{sec3}` BFS setup and `\label{cl2.1}` (L1565–1639): `bfsLayer`, `bfsEcc`, geodesic layer
  lemmas, `cl2_1_adj`, `cl2_1_nonadj`.
* `\label{sec3}` greedy operation, `\label{cl2.3-}`, `\label{cl2.3--}`, and `\label{cl2.3}`
  (L1700–1760, L3174–3328): `LayerDecomp`, `LayerDecomp.Iset`, `LayerDecomp.Jset`,
  `LayerDecomp.mset`, `exists_layerDecomp`, `LayerDecomp.cl2_3_minus`,
  `LayerDecomp.cl2_3_partition`, `LayerDecomp.cl2_3_disjoint`, `LayerDecomp.h₀_le_two`,
  `LayerDecomp.card_Iset_le`, `LayerDecomp.sum_card_Iset_le`.

## Formalization notes

* `prop_indstar_{one,two}_of_exists_ecc_le` provide the bounded-eccentricity variants of
  Proposition 2.4 from which both the diameter-hypothesis statements (`prop_indstar_{one,two}`)
  and Claim 3.2 (`\label{cl2-rev-1}` in `InducedSP.lean`) follow cleanly.
-/

@[expose] public section

namespace Papers.arxiv_2205_14466

open SimpleGraph

/-! ### 1. Bounded-Eccentricity and Bounded-Diameter Star Cover/Partition Bounds -/

section PropIndstar

/-- Uniform bound $c_1(n, l_0) = (R(n, n) \sum_{2 \le h \le l_0} \alpha_{n,h} + 1) c_\chi(n)$ on
the induced star cover number of connected $\{K_n, S^*_n, F^{(1)}_n\}$-free graphs of
eccentricity or diameter at most `l₀`. -/
noncomputable def c1Bound (n l₀ : ℕ) : ℕ :=
  (cliqueRamsey n n * (∑ h ∈ Finset.Icc 2 l₀, alphaFuruya n h) + 1) * cChi n

lemma c1Bound_def (n l₀ : ℕ) :
    c1Bound n l₀ =
      (cliqueRamsey n n * (∑ h ∈ Finset.Icc 2 l₀, alphaFuruya n h) + 1) * cChi n := rfl

lemma c1Bound_mono {n l₁ l₂ : ℕ} (h : l₁ ≤ l₂) : c1Bound n l₁ ≤ c1Bound n l₂ := by
  unfold c1Bound; gcongr

/-- Uniform bound $c_2(n, l_0) = (R(n, n) \sum_{2 \le h \le l_0} \alpha_{n,h} + 1) \xi_{n, n - 2}$
on the induced star partition number of connected $\{K_n, S^*_n, \tilde{S}_n\}$-free graphs of
eccentricity or diameter at most `l₀`. -/
noncomputable def c2Bound (n l₀ : ℕ) : ℕ :=
  (cliqueRamsey n n * (∑ h ∈ Finset.Icc 2 l₀, alphaFuruya n h) + 1) * xiStar n (n - 2)

lemma c2Bound_def (n l₀ : ℕ) :
    c2Bound n l₀ =
      (cliqueRamsey n n * (∑ h ∈ Finset.Icc 2 l₀, alphaFuruya n h) + 1) * xiStar n (n - 2) := rfl

lemma c2Bound_mono {n l₁ l₂ : ℕ} (h : l₁ ≤ l₂) : c2Bound n l₁ ≤ c2Bound n l₂ := by
  unfold c2Bound; gcongr

/-- For `2 ≤ n`, the Chudnovsky–Scott–Seymour chromatic bound `cChi n` is at least `1`. -/
theorem one_le_cChi {n : ℕ} (hn : 2 ≤ n) : 1 ≤ cChi n := by
  have hcf : (⊤ : SimpleGraph (Fin 1)).CliqueFree n := fun s hs ↦ by
    have hcard : s.card ≤ 1 := by simpa using s.card_le_univ
    rw [hs.card_eq] at hcard; omega
  have hF1 : (⊤ : SimpleGraph (Fin 1)).IsInducedSubgraphFree (graphF1 n) := by
    rw [isInducedSubgraphFree_iff]
    refine ⟨fun f ↦ ?_⟩
    have hinj := f.injective (Subsingleton.elim (f (.inl false)) (f (.inl true)))
    simp at hinj
  obtain ⟨c⟩ := lem_path_chibounded (by omega) (Fin 1) ⊤ hcf hF1
  exact Nat.pos_of_ne_zero fun hc ↦ by
    have hfin := c 0; rw [hc] at hfin; exact Fin.elim0 hfin

private lemma exists_domSet_starPartition {V : Type*} [Finite V] {n l₀ : ℕ} (hn : 1 ≤ n)
    {H : SimpleGraph V} (hconn : H.Connected) (hK : H.CliqueFree n)
    (hS : H.IsInducedSubgraphFree (subdividedStarOneGraph n))
    {x₀ : V} (hecc : ∀ y : V, H.dist x₀ y ≤ l₀) :
    ∃ (U : Finset V) (X : V → Set V),
      U.card ≤ cliqueRamsey n n * (∑ h ∈ Finset.Icc 2 l₀, alphaFuruya n h) + 1 ∧
      (∀ x ∈ U, X x ⊆ H.neighborSet x) ∧ (∀ v : V, ∃ x ∈ U, v ∈ insert x (X x)) ∧
      (U : Set V).PairwiseDisjoint (fun x ↦ insert x (X x)) := by
  classical
  have hKstar : H.IsInducedSubgraphFree (pendantCompleteGraph n) :=
    ((isInducedSubgraphFree_top_iff_cliqueFree_fin n).mpr hK).mono_right
      (top_isIndContained_pendantCompleteGraph n)
  obtain ⟨U, hUdom, hUcard⟩ := furuya_domination_le_of_exists_ecc_le hn hconn hKstar hS hecc
  let assign : V → V := fun v ↦ if hv : v ∈ (U : Set V) then v else (hUdom v hv).choose
  let X : V → Set V := fun x ↦ {v : V | v ∉ (U : Set V) ∧ assign v = x}
  refine ⟨U, X, hUcard, ?_, ?_, ?_⟩
  · intro x _ v ⟨hv', hvx⟩
    dsimp only [assign] at hvx; rw [dite_eq_right hv'] at hvx
    exact hvx ▸ (hUdom v hv').choose_spec.2.symm
  · intro v; by_cases hv : v ∈ (U : Set V)
    · exact ⟨v, hv, Set.mem_insert v _⟩
    · refine ⟨assign v, ?_, Set.mem_insert_of_mem _ ⟨hv, rfl⟩⟩
      dsimp only [assign]; rw [dite_eq_right hv]; exact (hUdom v hv).choose_spec.1
  · intro x₁ hx₁ x₂ hx₂ hne; refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    rcases Set.mem_insert_iff.mp hv₁ with rfl | hv₁' <;>
      rcases Set.mem_insert_iff.mp hv₂ with h₂ | hv₂' <;>
      first | exact hne h₂ | exact hv₂'.1 hx₁ | exact hv₁'.1 (h₂ ▸ hx₂) |
        exact hne (hv₁'.2.symm.trans hv₂'.2)

/-- Generalized eccentricity form of the induced star cover bound for finite connected
`{K_n, S^*_n, F^{(1)}_n}`-free graphs (`3 ≤ n`): if some vertex `x₀` has distance at most `l₀`
to every vertex of `H`, then `insc H ≤ c1Bound n l₀`. -/
theorem prop_indstar_one_of_exists_ecc_le {V : Type*} [Finite V] {n l₀ : ℕ} (hn : 3 ≤ n)
    {H : SimpleGraph V} (hconn : H.Connected) (hK : H.CliqueFree n)
    (hS : H.IsInducedSubgraphFree (subdividedStarOneGraph n))
    (hF1 : H.IsInducedSubgraphFree (graphF1 n))
    {x₀ : V} (hecc : ∀ y : V, H.dist x₀ y ≤ l₀) :
    insc H ≤ c1Bound n l₀ := by
  classical
  obtain ⟨U, X, hUcard, hX_nbr, hcov, _⟩ :=
    exists_domSet_starPartition (by omega) hconn hK hS hecc
  have hpiece : ∀ x ∈ U, insc (H.induce (insert x (X x))) ≤ cChi n := by
    intro x hx
    have hK_X : (H.induce (X x)).CliqueFree n := by
      rw [← isInducedSubgraphFree_top_iff_cliqueFree_fin]
      exact ((isInducedSubgraphFree_top_iff_cliqueFree_fin n).mpr hK).induce (X x)
    obtain ⟨col⟩ := lem_path_chibounded (by omega) (↥(X x)) (H.induce (X x)) hK_X (hF1.induce _)
    let T (c : Fin (cChi n)) : Set ↥(insert x (X x)) :=
      {z | z.1 = x ∨ ∃ hz : z.1 ∈ X x, col ⟨z.1, hz⟩ = c}
    let fam : Finset (Set ↥(insert x (X x))) := Finset.univ.image T
    have hcov_x : IsInducedCover (H.induce (insert x (X x))) familyStar fam := by
      rw [isInducedCover_familyStar_iff]
      refine ⟨fun S hSmem ↦ ?_, fun z ↦ ?_⟩
      · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hSmem
        let c₀ : ↥(insert x (X x)) := ⟨x, Set.mem_insert x (X x)⟩
        have : Finite (T c) := Set.toFinite (T c)
        refine isInducedStarSet_of_center (c := c₀) (Or.inl rfl) (fun u hu hune ↦ ?_)
          (fun u hu hune v hv hvne hadj_uv ↦ ?_)
        · rcases hu with hux | ⟨huX, -⟩
          · exact False.elim (hune (Subtype.ext hux))
          · exact hX_nbr x hx huX
        · obtain ⟨hu', hcu⟩ := hu.resolve_left fun h ↦ hune (Subtype.ext h)
          obtain ⟨hv', hcv⟩ := hv.resolve_left fun h ↦ hvne (Subtype.ext h)
          exact col.valid (show (H.induce (X x)).Adj ⟨u.1, hu'⟩ ⟨v.1, hv'⟩ from hadj_uv)
            (hcu.trans hcv.symm)
      · by_cases hzx : z.1 = x
        · exact ⟨T ⟨0, one_le_cChi (by omega)⟩,
            Finset.mem_image_of_mem _ (Finset.mem_univ _), Or.inl hzx⟩
        · have hzX : z.1 ∈ X x := (Set.mem_insert_iff.mp z.2).resolve_left hzx
          exact ⟨T (col ⟨z.1, hzX⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _),
            Or.inr ⟨hzX, rfl⟩⟩
    calc insc (H.induce (insert x (X x)))
        ≤ fam.card := insc_le_of_isInducedCover hcov_x
      _ ≤ (Finset.univ : Finset (Fin (cChi n))).card := Finset.card_image_le
      _ = cChi n := Finset.card_fin _
  calc insc H
      ≤ ∑ x ∈ U, insc (H.induce (insert x (X x))) := insc_le_sum_of_biUnion (G := H) hcov
    _ ≤ ∑ _x ∈ U, cChi n := Finset.sum_le_sum hpiece
    _ = U.card * cChi n := by simp
    _ ≤ c1Bound n l₀ := by rw [c1Bound_def]; exact Nat.mul_le_mul_right _ hUcard

/-- Generalized eccentricity form of the induced star partition bound for finite connected
`{K_n, S^*_n, \tilde{S}_n}`-free graphs (`3 ≤ n`): if some vertex `x₀` has distance at most
`l₀` to every vertex of `H`, then `insp H ≤ c2Bound n l₀`. -/
theorem prop_indstar_two_of_exists_ecc_le {V : Type*} [Finite V] {n l₀ : ℕ} (hn : 3 ≤ n)
    {H : SimpleGraph V} (hconn : H.Connected) (hK : H.CliqueFree n)
    (hS : H.IsInducedSubgraphFree (subdividedStarOneGraph n))
    (hStilde : H.IsInducedSubgraphFree (triangleStarGraph n))
    {x₀ : V} (hecc : ∀ y : V, H.dist x₀ y ≤ l₀) :
    insp H ≤ c2Bound n l₀ := by
  obtain ⟨U, X, hUcard, hX_nbr, hcov, hdisj⟩ :=
    exists_domSet_starPartition (by omega) hconn hK hS hecc
  calc insp H
      ≤ ∑ x ∈ U, insp (H.induce (insert x (X x))) :=
          insp_le_sum_of_disjoint_biUnion (G := H) hcov hdisj
    _ ≤ ∑ _x ∈ U, xiStar n (n - 2) :=
          Finset.sum_le_sum fun x hx ↦ lem_2_indstar hn le_rfl hStilde x (hX_nbr x hx) (by
            rw [← isInducedSubgraphFree_top_iff_cliqueFree_fin]
            exact ((isInducedSubgraphFree_top_iff_cliqueFree_fin n).mpr hK).induce _)
    _ = U.card * xiStar n (n - 2) := by simp
    _ ≤ c2Bound n l₀ := by rw [c2Bound_def]; exact Nat.mul_le_mul_right _ hUcard

/-- Induced star cover bound for finite connected `{K_n, S^*_n, F^{(1)}_n}`-free graphs
(`3 ≤ n`) with `H.diam ≤ l₀`: `insc H ≤ c1Bound n l₀`. -/
theorem prop_indstar_one {V : Type*} [Finite V] {n l₀ : ℕ} (hn : 3 ≤ n)
    {H : SimpleGraph V} (hconn : H.Connected) (hK : H.CliqueFree n)
    (hS : H.IsInducedSubgraphFree (subdividedStarOneGraph n))
    (hF1 : H.IsInducedSubgraphFree (graphF1 n)) (hdiam : H.diam ≤ l₀) :
    insc H ≤ c1Bound n l₀ := by
  have : Nonempty V := hconn.nonempty
  exact prop_indstar_one_of_exists_ecc_le hn hconn hK hS hF1 (x₀ := this.some)
    fun y ↦ (dist_le_diam (connected_iff_ediam_ne_top.mp hconn)).trans hdiam

/-- Induced star partition bound for finite connected `{K_n, S^*_n, \tilde{S}_n}`-free graphs
(`3 ≤ n`) with `H.diam ≤ l₀`: `insp H ≤ c2Bound n l₀`. -/
theorem prop_indstar_two {V : Type*} [Finite V] {n l₀ : ℕ} (hn : 3 ≤ n)
    {H : SimpleGraph V} (hconn : H.Connected) (hK : H.CliqueFree n)
    (hS : H.IsInducedSubgraphFree (subdividedStarOneGraph n))
    (hStilde : H.IsInducedSubgraphFree (triangleStarGraph n)) (hdiam : H.diam ≤ l₀) :
    insp H ≤ c2Bound n l₀ := by
  have : Nonempty V := hconn.nonempty
  exact prop_indstar_two_of_exists_ecc_le hn hconn hK hS hStilde (x₀ := this.some)
    fun y ↦ (dist_le_diam (connected_iff_ediam_ne_top.mp hconn)).trans hdiam

end PropIndstar

/-! ### 2. BFS Layers, Eccentricity, and Geodesic Layer Properties -/

section BFSLayers

/-- The `i`-th BFS layer `X_i = {x | G.dist x₀ x = i}` of `G` rooted at `x₀`. -/
def bfsLayer {V : Type*} (G : SimpleGraph V) (x₀ : V) (i : ℕ) : Set V :=
  {x : V | G.dist x₀ x = i}

lemma bfsLayer_def {V : Type*} (G : SimpleGraph V) (x₀ : V) (i : ℕ) :
    bfsLayer G x₀ i = {x : V | G.dist x₀ x = i} := rfl

@[simp, grind =] lemma mem_bfsLayer {V : Type*} (G : SimpleGraph V) (x₀ x : V) (i : ℕ) :
    x ∈ bfsLayer G x₀ i ↔ G.dist x₀ x = i := Iff.rfl

lemma bfsLayer_disjoint {V : Type*} (G : SimpleGraph V) (x₀ : V) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (bfsLayer G x₀ i) (bfsLayer G x₀ j) :=
  Set.disjoint_left.mpr fun _ hxi hxj ↦ hij (hxi.symm.trans hxj)

lemma self_mem_bfsLayer_zero {V : Type*} (G : SimpleGraph V) (x₀ : V) :
    x₀ ∈ bfsLayer G x₀ 0 := by simp

lemma bfsLayer_zero {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) (x₀ : V) :
    bfsLayer G x₀ 0 = {x₀} := by ext x; simp [hconn.dist_eq_zero_iff, eq_comm]

lemma mem_bfsLayer_one_iff {V : Type*} (G : SimpleGraph V) (x₀ x : V) :
    x ∈ bfsLayer G x₀ 1 ↔ G.Adj x₀ x := by simp [dist_eq_one_iff_adj]

lemma bfsLayer_one {V : Type*} (G : SimpleGraph V) (x₀ : V) :
    bfsLayer G x₀ 1 = G.neighborSet x₀ := by ext x; exact mem_bfsLayer_one_iff G x₀ x

lemma mem_bfsLayer_of_adj {V : Type*} {G : SimpleGraph V} {x₀ x y : V} {i : ℕ}
    (hx : x ∈ bfsLayer G x₀ i) (hadj : G.Adj x y) :
    y ∈ bfsLayer G x₀ (i - 1) ∨ y ∈ bfsLayer G x₀ i ∨ y ∈ bfsLayer G x₀ (i + 1) := by
  have h := hadj.diff_dist_adj (u := x₀); simp only [mem_bfsLayer] at hx ⊢; omega

lemma not_adj_of_mem_bfsLayer {V : Type*} {G : SimpleGraph V} {x₀ x y : V} {i j : ℕ}
    (hx : x ∈ bfsLayer G x₀ i) (hy : y ∈ bfsLayer G x₀ j) (hgap : i + 2 ≤ j ∨ j + 2 ≤ i) :
    ¬ G.Adj x y := fun hadj ↦ by
  rcases mem_bfsLayer_of_adj hx hadj with h | h | h <;> · simp only [mem_bfsLayer] at h hy; omega

/-- The eccentricity `ecc_G(x₀)` of `x₀` in a finite graph `G` as a natural number. -/
noncomputable def bfsEcc {V : Type*} [Finite V] (G : SimpleGraph V) (x₀ : V) : ℕ :=
  let _ : Fintype V := Fintype.ofFinite V; Finset.univ.sup (G.dist x₀)

lemma bfsEcc_def {V : Type*} [Finite V] (G : SimpleGraph V) (x₀ : V) :
    bfsEcc G x₀ = let _ : Fintype V := Fintype.ofFinite V; Finset.univ.sup (G.dist x₀) := rfl

lemma dist_le_bfsEcc {V : Type*} [Finite V] (G : SimpleGraph V) (x₀ y : V) :
    G.dist x₀ y ≤ bfsEcc G x₀ := by
  let _ : Fintype V := Fintype.ofFinite V; exact Finset.le_sup (Finset.mem_univ y)

lemma mem_bfsLayer_dist {V : Type*} [Finite V] (G : SimpleGraph V) (x₀ y : V) :
    y ∈ bfsLayer G x₀ (G.dist x₀ y) ∧ G.dist x₀ y ∈ Finset.Icc 0 (bfsEcc G x₀) :=
  ⟨rfl, Finset.mem_Icc.mpr ⟨Nat.zero_le _, dist_le_bfsEcc G x₀ y⟩⟩

lemma exists_mem_bfsLayer_bfsEcc {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (x₀ : V) : ∃ y : V, y ∈ bfsLayer G x₀ (bfsEcc G x₀) := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨y, -, hy⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (G.dist x₀)
  exact ⟨y, hy.symm⟩

lemma Walk.IsGeodesic.length_eq_of_mem_bfsLayer {V : Type*} {G : SimpleGraph V} {x₀ x : V}
    {k : ℕ} {w : G.Walk x₀ x} (hw : w.IsGeodesic) (hx : x ∈ bfsLayer G x₀ k) :
    w.length = k := (Walk.isGeodesic_iff.mp hw).trans hx

lemma Walk.IsGeodesic.getVert_mem_bfsLayer {V : Type*} {G : SimpleGraph V} {x₀ x : V}
    {w : G.Walk x₀ x} (hw : w.IsGeodesic) {j : ℕ} (hj : j ≤ w.length) :
    w.getVert j ∈ bfsLayer G x₀ j := by
  rw [mem_bfsLayer]; simpa using hw.dist_getVert (Nat.zero_le j) hj

lemma Walk.IsGeodesic.eq_getVert_of_mem_support_mem_bfsLayer {V : Type*} {G : SimpleGraph V}
    {x₀ x z : V} {j : ℕ} {w : G.Walk x₀ x} (hw : w.IsGeodesic)
    (hz : z ∈ w.support) (hzj : z ∈ bfsLayer G x₀ j) : j ≤ w.length ∧ z = w.getVert j := by
  obtain ⟨m, rfl, hm⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hm' := Walk.IsGeodesic.getVert_mem_bfsLayer hw hm; rw [mem_bfsLayer] at hm' hzj
  have hmj : m = j := hm'.symm.trans hzj; subst hmj; exact ⟨hm, rfl⟩

lemma Walk.IsGeodesic.adj_getVert_iff {V : Type*} {G : SimpleGraph V} {x₀ x : V}
    {w : G.Walk x₀ x} (hw : w.IsGeodesic) {i j : ℕ} (hi : i ≤ w.length) (hj : j ≤ w.length) :
    G.Adj (w.getVert i) (w.getVert j) ↔ i + 1 = j ∨ j + 1 = i := by
  constructor
  · intro hadj
    have hdist : G.dist (w.getVert i) (w.getVert j) = 1 := dist_eq_one_iff_adj.mpr hadj
    rcases le_total i j with hij | hji
    · have hd := hw.dist_getVert hij hj; rw [hdist] at hd; exact Or.inl (by omega)
    · have hd := hw.dist_getVert hji hi; rw [dist_comm, hdist] at hd; exact Or.inr (by omega)
  · rintro (rfl | rfl)
    · exact w.adj_getVert_succ (by omega)
    · exact (w.adj_getVert_succ (by omega)).symm

/-- Any walk of length `i' - i` from `X_i` to `X_{i'}` (`i ≤ i'`) in a connected graph is a
geodesic. -/
theorem Walk.isGeodesic_of_bfsLayer_length_eq {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {x₀ x x' : V} {i i' : ℕ} (hii' : i ≤ i')
    (hx : x ∈ bfsLayer G x₀ i) (hx' : x' ∈ bfsLayer G x₀ i')
    {p : G.Walk x x'} (hp : p.length = i' - i) : p.IsGeodesic := by
  rw [Walk.isGeodesic_iff]
  have htri : G.dist x₀ x' ≤ G.dist x₀ x + G.dist x x' := hconn.dist_triangle
  rw [mem_bfsLayer] at hx hx'; have hle : G.dist x x' ≤ p.length := dist_le p; omega

end BFSLayers

/-! ### 3. Claim 3.1: Short-Detour Adjacency and Non-Adjacency Along a Geodesic -/

section Claim31

private lemma false_of_graphF1_parts {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hn : 1 ≤ n) (hF1 : G.IsInducedSubgraphFree (graphF1 n))
    (x₁ x₂ : V) (y z : Fin n → V) (hx_ne : x₁ ≠ x₂) (hx_adj : G.Adj x₁ x₂)
    (hy_inj : Function.Injective y) (hz_inj : Function.Injective z)
    (hy_x : ∀ r, y r ≠ x₁ ∧ y r ≠ x₂) (hz_x : ∀ s, z s ≠ x₁ ∧ z s ≠ x₂)
    (hyz_ne : ∀ r s, y r ≠ z s)
    (hy_adj : ∀ r₁ r₂, G.Adj (y r₁) (y r₂) ↔ r₁.val + 1 = r₂.val ∨ r₂.val + 1 = r₁.val)
    (hz_adj : ∀ s₁ s₂, G.Adj (z s₁) (z s₂) ↔ s₁.val + 1 = s₂.val ∨ s₂.val + 1 = s₁.val)
    (hyz_nadj : ∀ r s, ¬ G.Adj (y r) (z s))
    (hx₁_y0 : G.Adj x₁ (y ⟨0, hn⟩)) (hx₁_z0 : G.Adj x₁ (z ⟨0, hn⟩))
    (hx₁_yn : ∀ r : Fin n, 0 < r.val → ¬ G.Adj x₁ (y r))
    (hx₁_zn : ∀ s : Fin n, 0 < s.val → ¬ G.Adj x₁ (z s))
    (hx₂_yn : ∀ r : Fin n, ¬ G.Adj x₂ (y r)) (hx₂_zn : ∀ s : Fin n, ¬ G.Adj x₂ (z s)) : False := by
  let f : FTwoAttachVert n → V
    | .inl false => x₁ | .inl true => x₂ | .inr (false, r) => y r | .inr (true, s) => z s
  have hinj : Function.Injective f := by
    rintro ((_ | _) | ⟨_ | _, r⟩) ((_ | _) | ⟨_ | _, s⟩) h <;> dsimp only [f] at h <;>
      first | rfl | exact absurd h hx_ne | exact absurd h hx_ne.symm |
        exact absurd h (hy_x r).1 | exact absurd h (hy_x r).2 | exact absurd h (hz_x r).1 |
        exact absurd h (hz_x r).2 | exact absurd h.symm (hy_x s).1 |
        exact absurd h.symm (hy_x s).2 | exact absurd h.symm (hz_x s).1 |
        exact absurd h.symm (hz_x s).2 | exact absurd h (hyz_ne r s) |
        exact absurd h.symm (hyz_ne s r) |
        exact congrArg (fun k : Fin n ↦ (Sum.inr (false, k) : FTwoAttachVert n)) (hy_inj h) |
        exact congrArg (fun k : Fin n ↦ (Sum.inr (true, k) : FTwoAttachVert n)) (hz_inj h)
  have h0 : ∀ {u : Fin n → V}, G.Adj x₁ (u ⟨0, hn⟩) →
      (∀ r : Fin n, 0 < r.val → ¬ G.Adj x₁ (u r)) → ∀ r : Fin n, G.Adj x₁ (u r) ↔ r.val = 0 :=
    fun hu0 hun r ↦ ⟨fun h ↦ by_contra fun hne ↦ hun r (Nat.pos_of_ne_zero hne) h,
      fun h ↦ (show r = ⟨0, hn⟩ from Fin.ext h) ▸ hu0⟩
  have hrel : ∀ {a b : FTwoAttachVert n}, G.Adj (f a) (f b) ↔ (graphF1 n).Adj a b := by
    rintro ((_ | _) | ⟨_ | _, r⟩) ((_ | _) | ⟨_ | _, s⟩) <;> dsimp only [f]
    · exact iff_of_false (G.loopless.irrefl _) (by simp)
    · exact iff_of_true hx_adj (by simp)
    · simpa [Fin.ext_iff] using h0 hx₁_y0 hx₁_yn s
    · simpa [Fin.ext_iff] using h0 hx₁_z0 hx₁_zn s
    · exact iff_of_true hx_adj.symm (by simp)
    · exact iff_of_false (G.loopless.irrefl _) (by simp)
    · exact iff_of_false (hx₂_yn s) (by simp)
    · exact iff_of_false (hx₂_zn s) (by simp)
    · rw [adj_comm]; simpa [Fin.ext_iff] using h0 hx₁_y0 hx₁_yn r
    · rw [adj_comm]; exact iff_of_false (hx₂_yn r) (by simp)
    · simpa [graphF1_adj_inr_inr] using hy_adj r s
    · simpa [graphF1_adj_inr_inr] using hyz_nadj r s
    · rw [adj_comm]; simpa [Fin.ext_iff] using h0 hx₁_z0 hx₁_zn r
    · rw [adj_comm]; exact iff_of_false (hx₂_zn r) (by simp)
    · rw [adj_comm]; simpa [graphF1_adj_inr_inr] using hyz_nadj s r
    · simpa [graphF1_adj_inr_inr] using hz_adj r s
  exact (isInducedSubgraphFree_iff _ _).mp hF1 |>.false ⟨⟨f, hinj⟩, hrel⟩

private lemma false_of_graphF2_parts {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hn : 1 ≤ n) (hF2 : G.IsInducedSubgraphFree (graphF2 n))
    (x : V) (y z : Fin n → V) (hy_inj : Function.Injective y) (hz_inj : Function.Injective z)
    (hy_x : ∀ r, y r ≠ x) (hz_x : ∀ s, z s ≠ x) (hyz_ne : ∀ r s, y r ≠ z s)
    (hy_adj : ∀ r₁ r₂, G.Adj (y r₁) (y r₂) ↔ r₁.val + 1 = r₂.val ∨ r₂.val + 1 = r₁.val)
    (hz_adj : ∀ s₁ s₂, G.Adj (z s₁) (z s₂) ↔ s₁.val + 1 = s₂.val ∨ s₂.val + 1 = s₁.val)
    (hy0_z0 : G.Adj (y ⟨0, hn⟩) (z ⟨0, hn⟩))
    (hyz_nadj : ∀ r s : Fin n, 0 < r.val ∨ 0 < s.val → ¬ G.Adj (y r) (z s))
    (hx_y0 : G.Adj x (y ⟨0, hn⟩)) (hx_z0 : G.Adj x (z ⟨0, hn⟩))
    (hx_yn : ∀ r : Fin n, 0 < r.val → ¬ G.Adj x (y r))
    (hx_zn : ∀ s : Fin n, 0 < s.val → ¬ G.Adj x (z s)) : False := by
  let f : FOneAttachVert n → V | none => x | some (false, r) => y r | some (true, s) => z s
  have hinj : Function.Injective f := by
    rintro (_ | ⟨_ | _, r⟩) (_ | ⟨_ | _, s⟩) h <;> dsimp only [f] at h <;>
      first | rfl | exact absurd h (hy_x r) | exact absurd h (hz_x r) |
        exact absurd h.symm (hy_x s) | exact absurd h.symm (hz_x s) |
        exact absurd h (hyz_ne r s) | exact absurd h.symm (hyz_ne s r) |
        exact congrArg (fun k ↦ some (false, k)) (hy_inj h) |
        exact congrArg (fun k ↦ some (true, k)) (hz_inj h)
  have h0 : ∀ {u : Fin n → V}, G.Adj x (u ⟨0, hn⟩) →
      (∀ r : Fin n, 0 < r.val → ¬ G.Adj x (u r)) → ∀ r : Fin n, G.Adj x (u r) ↔ r.val = 0 :=
    fun hu0 hun r ↦ ⟨fun h ↦ by_contra fun hne ↦ hun r (Nat.pos_of_ne_zero hne) h,
      fun h ↦ (show r = ⟨0, hn⟩ from Fin.ext h) ▸ hu0⟩
  have hrel : ∀ {a b : FOneAttachVert n}, G.Adj (f a) (f b) ↔ (graphF2 n).Adj a b := by
    rintro (_ | ⟨_ | _, r⟩) (_ | ⟨_ | _, s⟩) <;> dsimp only [f]
    · exact iff_of_false (G.loopless.irrefl _) (by simp)
    · simpa [Fin.ext_iff] using h0 hx_y0 hx_yn s
    · simpa [Fin.ext_iff] using h0 hx_z0 hx_zn s
    · rw [adj_comm]; simpa [Fin.ext_iff] using h0 hx_y0 hx_yn r
    · simpa [graphF2_adj_some_some] using hy_adj r s
    · simpa [Fin.ext_iff] using ⟨fun h ↦ by_contra fun hne ↦ hyz_nadj r s (by omega) h,
        fun ⟨hr, hs⟩ ↦ (show r = ⟨0, hn⟩ from Fin.ext hr) ▸
          (show s = ⟨0, hn⟩ from Fin.ext hs) ▸ hy0_z0⟩
    · rw [adj_comm]; simpa [Fin.ext_iff] using h0 hx_z0 hx_zn r
    · rw [adj_comm]; simpa [Fin.ext_iff] using
        ⟨fun h ↦ by_contra fun hne ↦ hyz_nadj s r (by omega) h,
          fun ⟨hr, hs⟩ ↦ (show s = ⟨0, hn⟩ from Fin.ext hs) ▸
            (show r = ⟨0, hn⟩ from Fin.ext hr) ▸ hy0_z0⟩
    · simpa [graphF2_adj_some_some] using hz_adj r s
  exact (isInducedSubgraphFree_iff _ _).mp hF2 |>.false ⟨⟨f, hinj⟩, hrel⟩

private lemma false_of_graphF1_along_geodesic {V : Type*} {G : SimpleGraph V} {n j k : ℕ}
    (hn : 1 ≤ n) (hjn : n ≤ j) (hjk : j + n ≤ k)
    (hF1 : G.IsInducedSubgraphFree (graphF1 n))
    {x₀ x y : V} {Q : G.Walk x₀ x} (hQ : Q.IsGeodesic) (hQlen : Q.length = k)
    (hy_nmem : y ∉ Q.support) (hadj : G.Adj y (Q.getVert j))
    (hother : ∀ m ≤ k, m ≠ j → ¬ G.Adj y (Q.getVert m)) : False := by
  have hget := hQ.isPath.getVert_injOn
  have hdom : ∀ {m : ℕ}, m ≤ k → m ∈ {i : ℕ | i ≤ Q.length} := fun h ↦ hQlen.symm ▸ h
  refine false_of_graphF1_parts hn hF1 (Q.getVert j) y
    (fun r ↦ Q.getVert (j - (r.val + 1))) (fun s ↦ Q.getVert (j + (s.val + 1)))
    (fun h ↦ hy_nmem (h ▸ Q.getVert_mem_support _)) hadj.symm
    (fun r₁ r₂ h ↦ Fin.ext (by have := hget (hdom (by omega)) (hdom (by omega)) h; omega))
    (fun s₁ s₂ h ↦ Fin.ext (by have := hget (hdom (by omega)) (hdom (by omega)) h; omega))
    (fun r ↦ ⟨fun h ↦ by have := hget (hdom (by omega)) (hdom (by omega)) h; omega,
      fun h ↦ hy_nmem (h ▸ Q.getVert_mem_support _)⟩)
    (fun s ↦ ⟨fun h ↦ by have := hget (hdom (by omega)) (hdom (by omega)) h; omega,
      fun h ↦ hy_nmem (h ▸ Q.getVert_mem_support _)⟩)
    (fun r s h ↦ by have := hget (hdom (by omega)) (hdom (by omega)) h; omega)
    (fun r₁ r₂ ↦ by rw [Walk.IsGeodesic.adj_getVert_iff hQ (by omega) (by omega)]; omega)
    (fun s₁ s₂ ↦ by rw [Walk.IsGeodesic.adj_getVert_iff hQ (by omega) (by omega)]; omega)
    (fun r s ↦ by rw [Walk.IsGeodesic.adj_getVert_iff hQ (by omega) (by omega)]; omega)
    ((Walk.IsGeodesic.adj_getVert_iff hQ (by omega) (by omega)).mpr (Or.inr (by dsimp; omega)))
    ((Walk.IsGeodesic.adj_getVert_iff hQ (by omega) (by omega)).mpr (Or.inl rfl))
    (fun r hr ↦ by rw [Walk.IsGeodesic.adj_getVert_iff hQ (by omega) (by omega)]; omega)
    (fun s hs ↦ by rw [Walk.IsGeodesic.adj_getVert_iff hQ (by omega) (by omega)]; omega)
    (fun r ↦ hother _ (by omega) (by omega)) (fun s ↦ hother _ (by omega) (by omega))

private lemma false_of_graphF2_along_geodesic {V : Type*} {G : SimpleGraph V} {n j k : ℕ}
    (hn : 1 ≤ n) (hjn : n - 1 ≤ j) (hjk : j + n ≤ k)
    (hF2 : G.IsInducedSubgraphFree (graphF2 n))
    {x₀ x y : V} {Q : G.Walk x₀ x} (hQ : Q.IsGeodesic) (hQlen : Q.length = k)
    (hy_nmem : y ∉ Q.support) (hadj0 : G.Adj y (Q.getVert j))
    (hadj1 : G.Adj y (Q.getVert (j + 1)))
    (hother : ∀ m ≤ k, m ≠ j → m ≠ j + 1 → ¬ G.Adj y (Q.getVert m)) : False := by
  have hget := hQ.isPath.getVert_injOn
  have hdom : ∀ {m : ℕ}, m ≤ k → m ∈ {i : ℕ | i ≤ Q.length} := fun h ↦ hQlen.symm ▸ h
  refine false_of_graphF2_parts hn hF2 y
    (fun r ↦ Q.getVert (j - r.val)) (fun s ↦ Q.getVert (j + 1 + s.val))
    (fun r₁ r₂ h ↦ Fin.ext (by have := hget (hdom (by omega)) (hdom (by omega)) h; omega))
    (fun s₁ s₂ h ↦ Fin.ext (by have := hget (hdom (by omega)) (hdom (by omega)) h; omega))
    (fun r h ↦ hy_nmem (h ▸ Q.getVert_mem_support _))
    (fun s h ↦ hy_nmem (h ▸ Q.getVert_mem_support _))
    (fun r s h ↦ by have := hget (hdom (by omega)) (hdom (by omega)) h; omega)
    (fun r₁ r₂ ↦ by rw [Walk.IsGeodesic.adj_getVert_iff hQ (by omega) (by omega)]; omega)
    (fun s₁ s₂ ↦ by rw [Walk.IsGeodesic.adj_getVert_iff hQ (by omega) (by omega)]; omega)
    ((Walk.IsGeodesic.adj_getVert_iff hQ (by omega) (by omega)).mpr (Or.inl rfl))
    (fun r s hpos ↦ by rw [Walk.IsGeodesic.adj_getVert_iff hQ (by omega) (by omega)]; omega)
    (by simpa using hadj0) (by simpa using hadj1)
    (fun r hr ↦ hother _ (by omega) (by omega) (by omega))
    (fun s hs ↦ hother _ (by omega) (by omega) (by omega))

/-- Vertex-indexed form of Claim 3.1(1): under `{F^{(1)}_n, F^{(2)}_n}`-freeness, if `y ∈ X_i`
(`n + 1 ≤ i ≤ k - n - 1`) has a neighbor on a geodesic `Q` from `x₀` to `x ∈ X_k`, then `y` is
adjacent to both `Q.getVert (i - 1)` and `Q.getVert (i + 1)`. -/
lemma cl2_1_adj_getVert {V : Type*} {G : SimpleGraph V} {n i k : ℕ} (hn : 1 ≤ n)
    (hi : n + 1 ≤ i) (hik : i + n + 1 ≤ k)
    (hF1 : G.IsInducedSubgraphFree (graphF1 n)) (hF2 : G.IsInducedSubgraphFree (graphF2 n))
    {x₀ x y : V} (hx : x ∈ bfsLayer G x₀ k) {Q : G.Walk x₀ x} (hQ : Q.IsGeodesic)
    (hy : y ∈ bfsLayer G x₀ i) (hnbr : (G.neighborSet y ∩ {z : V | z ∈ Q.support}).Nonempty) :
    G.Adj y (Q.getVert (i - 1)) ∧ G.Adj y (Q.getVert (i + 1)) := by
  have hQlen : Q.length = k := Walk.IsGeodesic.length_eq_of_mem_bfsLayer hQ hx
  by_cases hyQ : y ∈ Q.support
  · obtain ⟨-, rfl⟩ := Walk.IsGeodesic.eq_getVert_of_mem_support_mem_bfsLayer hQ hyQ hy
    refine ⟨?_, Q.adj_getVert_succ (by omega)⟩
    have h1 := Q.adj_getVert_succ (i := i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at h1; exact h1.symm
  · have hband : ∀ m ≤ k, G.Adj y (Q.getVert m) → m = i - 1 ∨ m = i ∨ m = i + 1 :=
      fun m hm hadj ↦ by
        have hm_lay := Walk.IsGeodesic.getVert_mem_bfsLayer hQ (hQlen.symm ▸ hm)
        rcases mem_bfsLayer_of_adj hy hadj with h | h | h <;>
          · rw [mem_bfsLayer] at h hm_lay; omega
    by_contra! hnot
    by_cases hpred : G.Adj y (Q.getVert (i - 1))
    · have hn_succ := hnot hpred
      by_cases hcur : G.Adj y (Q.getVert i)
      · exact false_of_graphF2_along_geodesic hn (by omega) (by omega) hF2 hQ hQlen hyQ hpred
          (by rwa [show i - 1 + 1 = i by omega]) fun m hm hm1 hm2 hadj ↦ by
            rcases hband m hm hadj with rfl | rfl | rfl
            · exact hm1 rfl
            · exact hm2 (by omega)
            · exact hn_succ hadj
      · exact false_of_graphF1_along_geodesic hn (by omega) (by omega) hF1 hQ hQlen hyQ hpred
          fun m hm hm1 hadj ↦ by rcases hband m hm hadj with rfl | rfl | rfl <;> tauto
    · by_cases hsucc : G.Adj y (Q.getVert (i + 1))
      · by_cases hcur : G.Adj y (Q.getVert i)
        · exact false_of_graphF2_along_geodesic hn (by omega) (by omega) hF2 hQ hQlen hyQ hcur
            hsucc fun m hm hm1 hm2 hadj ↦ by rcases hband m hm hadj with rfl | rfl | rfl <;> tauto
        · exact false_of_graphF1_along_geodesic hn (by omega) (by omega) hF1 hQ hQlen hyQ hsucc
            fun m hm hm1 hadj ↦ by rcases hband m hm hadj with rfl | rfl | rfl <;> tauto
      · obtain ⟨z, hzy, hzQ⟩ := hnbr
        obtain ⟨m, rfl, hm⟩ := Walk.mem_support_iff_exists_getVert.mp hzQ
        have hcur : G.Adj y (Q.getVert i) := by
          rcases hband m (hQlen ▸ hm) hzy with rfl | rfl | rfl <;> tauto
        exact false_of_graphF1_along_geodesic hn (by omega) (by omega) hF1 hQ hQlen hyQ hcur
          fun m' hm' hm'i hadj ↦ by rcases hband m' hm' hadj with rfl | rfl | rfl <;> tauto

/-- Under `{F^{(1)}_n, F^{(2)}_n}`-freeness, if `y ∈ X_i` (`n + 1 ≤ i ≤ k - n - 1`) has a neighbor
on a geodesic `Q` from `x₀` to `x ∈ X_k`, then `y` is adjacent to every vertex of
`V(Q) ∩ (X_{i-1} ∪ X_{i+1})`. -/
theorem cl2_1_adj {V : Type*} {G : SimpleGraph V} {n i k : ℕ} (hn : 1 ≤ n)
    (hi : n + 1 ≤ i) (hik : i + n + 1 ≤ k)
    (hF1 : G.IsInducedSubgraphFree (graphF1 n)) (hF2 : G.IsInducedSubgraphFree (graphF2 n))
    {x₀ x y : V} (hx : x ∈ bfsLayer G x₀ k) {Q : G.Walk x₀ x} (hQ : Q.IsGeodesic)
    (hy : y ∈ bfsLayer G x₀ i) (hnbr : (G.neighborSet y ∩ {z : V | z ∈ Q.support}).Nonempty) :
    ∀ z ∈ {z : V | z ∈ Q.support} ∩ (bfsLayer G x₀ (i - 1) ∪ bfsLayer G x₀ (i + 1)),
      G.Adj y z := by
  obtain ⟨hpred, hsucc⟩ := cl2_1_adj_getVert hn hi hik hF1 hF2 hx hQ hy hnbr
  rintro z ⟨hzQ, hzL | hzL⟩
  · exact (Walk.IsGeodesic.eq_getVert_of_mem_support_mem_bfsLayer hQ hzQ hzL).2 ▸ hpred
  · exact (Walk.IsGeodesic.eq_getVert_of_mem_support_mem_bfsLayer hQ hzQ hzL).2 ▸ hsucc

/-- Under `{F^{(1)}_n, F^{(2)}_n}`-freeness, if `y ∈ X_i` has a neighbor on a geodesic `Q` from
`x₀` to `x ∈ X_k` and `y' ∈ X_{i'}` has no neighbor on `Q` (`n + 1 ≤ i, i' ≤ k - n - 1`), then `y`
and `y'` are non-adjacent. -/
theorem cl2_1_nonadj {V : Type*} {G : SimpleGraph V} {n i i' k : ℕ} (hn : 1 ≤ n)
    (hi : n + 1 ≤ i) (hik : i + n + 1 ≤ k) (hi' : n + 1 ≤ i') (hi'k : i' + n + 1 ≤ k)
    (hF1 : G.IsInducedSubgraphFree (graphF1 n)) (hF2 : G.IsInducedSubgraphFree (graphF2 n))
    {x₀ x y y' : V} (hx : x ∈ bfsLayer G x₀ k) {Q : G.Walk x₀ x} (hQ : Q.IsGeodesic)
    (hy : y ∈ bfsLayer G x₀ i) (hnbr : (G.neighborSet y ∩ {z : V | z ∈ Q.support}).Nonempty)
    (hy' : y' ∈ bfsLayer G x₀ i') (hnbr' : G.neighborSet y' ∩ {z : V | z ∈ Q.support} = ∅) :
    ¬ G.Adj y y' := by
  intro hadj_yy'
  have hQlen : Q.length = k := Walk.IsGeodesic.length_eq_of_mem_bfsLayer hQ hx
  obtain ⟨hadj1, hadj2⟩ := cl2_1_adj_getVert hn hi hik hF1 hF2 hx hQ hy hnbr
  let Q' : G.Walk x₀ x :=
    (Q.take (i - 1)).append (.cons hadj1.symm (.cons hadj2 (Q.drop (i + 1))))
  have hQ'len : Q'.length = k := by
    simp only [Q', Walk.length_append, Walk.take_length, Walk.length_cons, Walk.drop_length, hQlen]
    omega
  have hQ'_geo : Q'.IsGeodesic := by rw [Walk.isGeodesic_iff, hQ'len]; exact hx.symm
  have hnbr'_Q' : (G.neighborSet y' ∩ {z : V | z ∈ Q'.support}).Nonempty :=
    ⟨y, hadj_yy'.symm, Walk.support_subset_support_append_right _ _ (by simp)⟩
  obtain ⟨hpred', hsucc'⟩ := cl2_1_adj_getVert hn hi' hi'k hF1 hF2 hx hQ'_geo hy' hnbr'_Q'
  have hQ'_getVert : ∀ {m : ℕ}, m ≤ k → m ≠ i → Q'.getVert m = Q.getVert m := fun {m} hm hmi ↦ by
    simp only [Q', Walk.getVert_append', Walk.take_length, hQlen,
      min_eq_left (by omega : i - 1 ≤ k)]
    by_cases hle : m ≤ i - 1
    · simp [hle]
    · have hsub1 : m - (i - 1) = (m - (i + 1)) + 2 := by omega
      simp only [hle, ↓reduceIte, hsub1, Walk.getVert_cons_succ, Walk.drop_getVert]
      exact congrArg Q.getVert (by omega)
  have hcontra : ∀ {m : ℕ}, m ≤ k → m ≠ i → ¬ G.Adj y' (Q'.getVert m) := fun {m} hm hmi hadj ↦ by
    rw [hQ'_getVert hm hmi] at hadj
    have hmem : Q.getVert m ∈ G.neighborSet y' ∩ {z : V | z ∈ Q.support} :=
      ⟨hadj, Q.getVert_mem_support m⟩
    rw [hnbr'] at hmem; exact Set.notMem_empty _ hmem
  by_cases hpred_eq : i' - 1 = i
  · exact hcontra (by omega) (by omega) hsucc'
  · exact hcontra (by omega) hpred_eq hpred'

end Claim31

/-! ### 4. Greedy Path Layer Decomposition (`LayerDecomp`, `cl2.3-`, `cl2.3--`, `cl2.3`) -/

section GreedyDecomp

/-- Greedy geodesic path decomposition of a connected finite graph `G` rooted at `x₀`:
paths `Q 1, ..., Q h₀` from `x₀` to `w 1, ..., w h₀` in strictly decreasing BFS layers
`k 1 > ... > k h₀ > k (h₀ + 1) = 2 * n`, pairwise internally disjoint with no cross-edges off `x₀`,
such that every vertex in a gap layer `k (h + 1) + 1 ≤ i ≤ k h - n - 1` has a neighbor on some
`Q l` (`1 ≤ l ≤ h`). -/
structure LayerDecomp {V : Type*} [Finite V] (G : SimpleGraph V) (x₀ : V) (n : ℕ) where
  /-- Parameter lower bound `2 ≤ n`. -/
  two_le_n : 2 ≤ n
  /-- Number `h₀` of geodesic paths in the decomposition (`1 ≤ h₀ ≤ 2`). -/
  h₀ : ℕ
  /-- Terminal BFS layer index `k h` (`1 ≤ h ≤ h₀`), with `k (h₀ + 1) = 2 * n`. -/
  k : ℕ → ℕ
  /-- Endpoint `w h` of the `h`-th geodesic path `Q h`. -/
  w : ℕ → V
  /-- Geodesic path `Q h` from `x₀` to `w h` (`1 ≤ h ≤ h₀`). -/
  Q : ∀ h : ℕ, G.Walk x₀ (w h)
  /-- At least one geodesic path is constructed. -/
  one_le_h₀ : 1 ≤ h₀
  /-- At most `2` geodesic paths are constructed (`F^{(1)}_n`-freeness, Claim 3.5(2)). -/
  h₀_le : h₀ ≤ 2
  /-- The first path reaches the maximum BFS layer `bfsEcc G x₀`. -/
  k_one : k 1 = bfsEcc G x₀
  /-- Terminal boundary value `k (h₀ + 1) = 2 * n`. -/
  k_last : k (h₀ + 1) = 2 * n
  /-- Every active path reaches at least layer `2 * n + 1`. -/
  le_k : ∀ ⦃h : ℕ⦄, 1 ≤ h → h ≤ h₀ → 2 * n + 1 ≤ k h
  /-- Layer heights drop by at least `n + 1` at each step. -/
  k_succ_le : ∀ ⦃h : ℕ⦄, 1 ≤ h → h < h₀ → k (h + 1) ≤ k h - n - 1
  /-- Each `Q h` (`1 ≤ h ≤ h₀`) is a geodesic walk in `G`. -/
  Q_isGeodesic : ∀ ⦃h : ℕ⦄, 1 ≤ h → h ≤ h₀ → (Q h).IsGeodesic
  /-- Each endpoint `w h` (`1 ≤ h ≤ h₀`) lies in BFS layer `k h`. -/
  w_mem_bfsLayer : ∀ ⦃h : ℕ⦄, 1 ≤ h → h ≤ h₀ → w h ∈ bfsLayer G x₀ (k h)
  /-- Distinct paths `Q h` and `Q h'` (`1 ≤ h < h' ≤ h₀`) intersect only at `x₀`. -/
  support_inter : ∀ ⦃h h' : ℕ⦄, 1 ≤ h → h < h' → h' ≤ h₀ →
    {z : V | z ∈ (Q h).support} ∩ {z : V | z ∈ (Q h').support} = {x₀}
  /-- There are no cross-edges between `V(Q h) \ {x₀}` and `V(Q h') \ {x₀}` for `h < h'`. -/
  no_cross_edges : ∀ ⦃h h' : ℕ⦄, 1 ≤ h → h < h' → h' ≤ h₀ →
    ∀ u ∈ (Q h).support, u ≠ x₀ → ∀ v ∈ (Q h').support, v ≠ x₀ → ¬ G.Adj u v
  /-- Every vertex in a gap layer `k (h + 1) + 1 ≤ i ≤ k h - n - 1` has a neighbor on some
  `Q l` (`1 ≤ l ≤ h`). -/
  J_cov : ∀ ⦃h i : ℕ⦄, 1 ≤ h → h ≤ h₀ →
    i ∈ Finset.Icc (k (h + 1) + 1) (k h - n - 1) →
    ∀ y ∈ bfsLayer G x₀ i,
      ∃ l ∈ Finset.Icc 1 h, (G.neighborSet y ∩ {z : V | z ∈ (Q l).support}).Nonempty

namespace LayerDecomp

section Intervals

variable {V : Type*} [Finite V] {G : SimpleGraph V} {x₀ : V} {n : ℕ}
  (d : LayerDecomp G x₀ n)

/-- Layer index interval `I_h` (`1 ≤ h ≤ d.h₀ + 1`) around endpoint `k h`. -/
def Iset (h : ℕ) : Finset ℕ :=
  if 1 ≤ h ∧ h < d.h₀ then Finset.Icc (d.k h - n) (d.k h)
  else if h = d.h₀ then Finset.Icc (max (2 * n + 1) (d.k d.h₀ - n)) (d.k d.h₀)
  else if h = d.h₀ + 1 then Finset.Icc 0 (2 * n)
  else ∅

/-- Gap layer index interval `J_h = [k (h + 1) + 1, k h - n - 1]` (`1 ≤ h ≤ d.h₀`). -/
def Jset (h : ℕ) : Finset ℕ :=
  if 1 ≤ h ∧ h ≤ d.h₀ then Finset.Icc (d.k (h + 1) + 1) (d.k h - n - 1) else ∅

/-- Minimum layer index `m_h = min I_h` for `1 ≤ h ≤ d.h₀`. -/
def mset (h : ℕ) : ℕ :=
  if h = d.h₀ then max (2 * n + 1) (d.k d.h₀ - n) else d.k h - n

lemma Iset_def (h : ℕ) :
    d.Iset h = if 1 ≤ h ∧ h < d.h₀ then Finset.Icc (d.k h - n) (d.k h)
      else if h = d.h₀ then Finset.Icc (max (2 * n + 1) (d.k d.h₀ - n)) (d.k d.h₀)
      else if h = d.h₀ + 1 then Finset.Icc 0 (2 * n) else ∅ := rfl

lemma Jset_def (h : ℕ) :
    d.Jset h = if 1 ≤ h ∧ h ≤ d.h₀ then Finset.Icc (d.k (h + 1) + 1) (d.k h - n - 1) else ∅ := rfl

lemma mset_def (h : ℕ) :
    d.mset h = if h = d.h₀ then max (2 * n + 1) (d.k d.h₀ - n) else d.k h - n := rfl

lemma k_le_of_le {l h : ℕ} (hl : 1 ≤ l) (hlh : l ≤ h) (hh : h ≤ d.h₀) :
    d.k h ≤ d.k l := by
  induction h with
  | zero => omega
  | succ h ih =>
    rcases eq_or_lt_of_le hlh with rfl | hlt
    · exact le_rfl
    · exact (d.k_succ_le (by omega) (by omega)).trans (by have := ih (by omega) (by omega); omega)

lemma k_le_sub_of_lt {l h : ℕ} (hl : 1 ≤ l) (hlh : l < h) (hh : h ≤ d.h₀) :
    d.k h ≤ d.k l - n - 1 :=
  (d.k_le_of_le (l := l + 1) (by omega) hlh hh).trans (d.k_succ_le hl (by omega))

lemma k_succ_lt {h : ℕ} (hh1 : 1 ≤ h) (hh : h ≤ d.h₀) : d.k (h + 1) < d.k h := by
  rcases lt_or_eq_of_le hh with hlt | rfl
  · have := d.k_succ_le hh1 hlt; have := d.le_k (by omega : 1 ≤ h + 1) (by omega); omega
  · rw [d.k_last]; have := d.le_k hh1 le_rfl; omega

lemma Iset_of_lt {h : ℕ} (hh1 : 1 ≤ h) (hh : h < d.h₀) :
    d.Iset h = Finset.Icc (d.k h - n) (d.k h) := by simp [Iset, hh1, hh]

lemma Iset_h₀ :
    d.Iset d.h₀ = Finset.Icc (max (2 * n + 1) (d.k d.h₀ - n)) (d.k d.h₀) := by
  simp [Iset, d.one_le_h₀]

lemma Iset_h₀_succ : d.Iset (d.h₀ + 1) = Finset.Icc 0 (2 * n) := by simp [Iset]

lemma Jset_of_mem {h : ℕ} (hh1 : 1 ≤ h) (hh : h ≤ d.h₀) :
    d.Jset h = Finset.Icc (d.k (h + 1) + 1) (d.k h - n - 1) := by simp [Jset, hh1, hh]

lemma two_mul_n_add_one_le_mset {h : ℕ} (hh1 : 1 ≤ h) (hh : h ≤ d.h₀) :
    2 * n + 1 ≤ d.mset h := by
  rw [mset_def]; split_ifs with heq
  · exact le_max_left _ _
  · have := d.le_k (by omega : 1 ≤ h + 1) (by omega)
    have := d.k_succ_le hh1 (lt_of_le_of_ne hh heq); omega

lemma k_sub_le_mset (h : ℕ) : d.k h - n ≤ d.mset h := by
  rw [mset_def]; split_ifs with heq
  · rw [heq]; exact le_max_right _ _
  · exact le_rfl

lemma mset_le_k (h : ℕ) : d.mset h ≤ d.k h := by
  rw [mset_def]; split_ifs with heq
  · rw [heq]; exact max_le (d.le_k d.one_le_h₀ le_rfl) (Nat.sub_le _ _)
  · exact Nat.sub_le _ _

lemma k_succ_lt_mset {h : ℕ} (hh1 : 1 ≤ h) (hh : h ≤ d.h₀) : d.k (h + 1) < d.mset h := by
  rw [mset_def]; split_ifs with heq
  · rw [heq, d.k_last]; exact lt_of_lt_of_le (by omega) (le_max_left _ _)
  · have := d.k_succ_le hh1 (lt_of_le_of_ne hh heq)
    have := d.le_k (by omega : 1 ≤ h + 1) (by omega); omega

lemma Iset_eq_Icc_mset {h : ℕ} (hh1 : 1 ≤ h) (hh : h ≤ d.h₀) :
    d.Iset h = Finset.Icc (d.mset h) (d.k h) := by
  rcases lt_or_eq_of_le hh with hlt | rfl
  · rw [d.Iset_of_lt hh1 hlt, mset_def, ite_eq_right hlt.ne]
  · rw [d.Iset_h₀, mset_def, ite_eq_left rfl]

lemma Jset_eq_Icc_mset {h : ℕ} (hh1 : 1 ≤ h) (hh : h ≤ d.h₀) :
    d.Jset h = Finset.Icc (d.k (h + 1) + 1) (d.mset h - 1) := by
  rw [d.Jset_of_mem hh1 hh, mset_def]; split_ifs with heq
  · subst heq; rw [d.k_last]; ext i; simp only [Finset.mem_Icc]; omega
  · have := d.k_succ_le hh1 (lt_of_le_of_ne hh heq)
    have := d.le_k (by omega : 1 ≤ h + 1) (by omega)
    have : 1 ≤ d.k h - n := by omega
    rfl

lemma Iset_nonempty {h : ℕ} (hh1 : 1 ≤ h) (hh : h ≤ d.h₀ + 1) : (d.Iset h).Nonempty := by
  rcases le_or_gt h d.h₀ with hle | hgt
  · rw [d.Iset_eq_Icc_mset hh1 hle]
    exact ⟨d.mset h, Finset.mem_Icc.mpr ⟨le_rfl, d.mset_le_k h⟩⟩
  · rw [show h = d.h₀ + 1 by omega, d.Iset_h₀_succ]
    exact ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩

lemma mem_Jset_mset_sub_one {h : ℕ} (hh1 : 1 ≤ h) (hh : h ≤ d.h₀) (hne : (d.Jset h).Nonempty) :
    d.mset h - 1 ∈ d.Jset h := by
  rw [d.Jset_eq_Icc_mset hh1 hh] at hne ⊢
  obtain ⟨i, hi⟩ := hne; simp only [Finset.mem_Icc] at hi ⊢; omega

lemma Iset_union_Jset {h : ℕ} (hh1 : 1 ≤ h) (hh : h ≤ d.h₀) :
    d.Iset h ∪ d.Jset h = Finset.Icc (d.k (h + 1) + 1) (d.k h) := by
  rw [d.Iset_eq_Icc_mset hh1 hh, d.Jset_eq_Icc_mset hh1 hh]
  have := d.k_succ_lt_mset hh1 hh; have := d.mset_le_k h
  ext i; simp only [Finset.mem_union, Finset.mem_Icc]; omega

lemma disjoint_Iset_Jset_self {h : ℕ} (hh1 : 1 ≤ h) (hh : h ≤ d.h₀) :
    Disjoint (d.Iset h) (d.Jset h) := by
  rw [d.Iset_eq_Icc_mset hh1 hh, d.Jset_eq_Icc_mset hh1 hh]
  refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ ?_
  simp only [Finset.mem_Icc] at hi1 hi2; omega

/-- Claim 3.3 (`\label{cl2.3-}`): every vertex in a gap layer `i ∈ J_h` (`1 ≤ h ≤ h₀`) has a
neighbor on at least one of the paths `Q_1, ..., Q_h`. -/
theorem cl2_3_minus {h i : ℕ} (hh1 : 1 ≤ h) (hh : h ≤ d.h₀) (hi : i ∈ d.Jset h)
    {y : V} (hy : y ∈ bfsLayer G x₀ i) :
    ∃ l ∈ Finset.Icc 1 h, (G.neighborSet y ∩ {z : V | z ∈ (d.Q l).support}).Nonempty := by
  rw [d.Jset_of_mem hh1 hh] at hi; exact d.J_cov hh1 hh hi y hy

private lemma Iset_sub_block {h : ℕ} (hh1 : 1 ≤ h) (hh : h ≤ d.h₀) :
    d.Iset h ⊆ Finset.Icc (d.k (h + 1) + 1) (d.k h) :=
  d.Iset_union_Jset hh1 hh ▸ Finset.subset_union_left

private lemma Jset_sub_block {h : ℕ} (hh1 : 1 ≤ h) (hh : h ≤ d.h₀) :
    d.Jset h ⊆ Finset.Icc (d.k (h + 1) + 1) (d.k h) :=
  d.Iset_union_Jset hh1 hh ▸ Finset.subset_union_right

private lemma block_disjoint_of_lt {a b : ℕ} (ha1 : 1 ≤ a) (hab : a < b) (hb : b ≤ d.h₀) :
    Disjoint (Finset.Icc (d.k (a + 1) + 1) (d.k a)) (Finset.Icc (d.k (b + 1) + 1) (d.k b)) := by
  have := d.k_le_of_le (l := a + 1) (by omega) hab hb
  exact Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega

private lemma block_disjoint_last {a : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ d.h₀) :
    Disjoint (Finset.Icc (d.k (a + 1) + 1) (d.k a)) (Finset.Icc 0 (2 * n)) := by
  have hle : d.k (d.h₀ + 1) ≤ d.k (a + 1) := by
    rcases lt_or_eq_of_le ha with hlt | rfl
    · have := d.k_le_of_le (l := a + 1) (by omega) hlt le_rfl
      have := d.k_succ_lt d.one_le_h₀ le_rfl; omega
    · exact le_rfl
  rw [d.k_last] at hle
  exact Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega

private lemma Iset_disjoint_of_lt {a b : ℕ} (ha1 : 1 ≤ a) (hab : a < b) (hb : b ≤ d.h₀ + 1) :
    Disjoint (d.Iset a) (d.Iset b) := by
  rcases le_or_gt b d.h₀ with hb_le | hb_gt
  · exact (d.block_disjoint_of_lt ha1 hab hb_le).mono
      (d.Iset_sub_block ha1 (hab.le.trans hb_le)) (d.Iset_sub_block (by omega) hb_le)
  · rw [show b = d.h₀ + 1 by omega, d.Iset_h₀_succ]
    exact (d.block_disjoint_last ha1 (by omega)).mono_left (d.Iset_sub_block ha1 (by omega))

/-- Claim 3.4 (`\label{cl2.3--}`): `{0, ..., bfsEcc G x₀}` is the disjoint union of
`I_h` (`1 ≤ h ≤ h₀ + 1`) and `J_h` (`1 ≤ h ≤ h₀`). -/
theorem cl2_3_partition :
    (Finset.Icc 0 (bfsEcc G x₀) =
      (Finset.Icc 1 (d.h₀ + 1)).biUnion d.Iset ∪ (Finset.Icc 1 d.h₀).biUnion d.Jset) ∧
    ((Finset.Icc 1 (d.h₀ + 1) : Set ℕ).PairwiseDisjoint d.Iset) ∧
    ((Finset.Icc 1 d.h₀ : Set ℕ).PairwiseDisjoint d.Jset) ∧
    (∀ h ∈ Finset.Icc 1 (d.h₀ + 1), ∀ l ∈ Finset.Icc 1 d.h₀, Disjoint (d.Iset h) (d.Jset l)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hi0, hi_ecc⟩; rw [← d.k_one] at hi_ecc
      by_cases hi2n : i ≤ 2 * n
      · exact Or.inl ⟨d.h₀ + 1, ⟨by omega, le_rfl⟩, d.Iset_h₀_succ ▸ Finset.mem_Icc.mpr ⟨hi0, hi2n⟩⟩
      · let S := (Finset.Icc 1 d.h₀).filter fun h ↦ i ≤ d.k h
        have hSne : S.Nonempty :=
          ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, d.one_le_h₀⟩, hi_ecc⟩⟩
        let h := S.max' hSne
        have hhmem := Finset.mem_filter.mp (S.max'_mem hSne)
        have hhIcc := Finset.mem_Icc.mp hhmem.1
        have hlow : d.k (h + 1) + 1 ≤ i := by
          by_contra! hlt
          have hne : h ≠ d.h₀ := fun heq ↦ by rw [heq, d.k_last] at hlt; omega
          have hmax := S.le_max' (h + 1) (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          omega
        have hiU : i ∈ d.Iset h ∪ d.Jset h := by
          rw [d.Iset_union_Jset hhIcc.1 hhIcc.2, Finset.mem_Icc]; exact ⟨hlow, hhmem.2⟩
        rcases Finset.mem_union.mp hiU with hiI | hiJ
        · exact Or.inl ⟨h, ⟨hhIcc.1, by omega⟩, hiI⟩
        · exact Or.inr ⟨h, hhIcc, hiJ⟩
    · rintro (⟨h, hh, hiI⟩ | ⟨h, hh, hiJ⟩)
      · rcases eq_or_lt_of_le hh.2 with rfl | hlt
        · rw [d.Iset_h₀_succ, Finset.mem_Icc] at hiI
          have hle : 2 * n ≤ bfsEcc G x₀ := by
            rw [← d.k_last, ← d.k_one]
            exact (d.k_succ_lt d.one_le_h₀ le_rfl).le.trans (d.k_le_of_le le_rfl d.one_le_h₀ le_rfl)
          exact ⟨hiI.1, hiI.2.trans hle⟩
        · have hiB := Finset.mem_Icc.mp (d.Iset_sub_block hh.1 (by omega) hiI)
          exact ⟨Nat.zero_le _, hiB.2.trans (d.k_one ▸ d.k_le_of_le le_rfl hh.1 (by omega))⟩
      · have hiB := Finset.mem_Icc.mp (d.Jset_sub_block hh.1 hh.2 hiJ)
        exact ⟨Nat.zero_le _, hiB.2.trans (d.k_one ▸ d.k_le_of_le le_rfl hh.1 hh.2)⟩
  · intro a ha b hb hab; simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact d.Iset_disjoint_of_lt ha.1 hlt hb.2
    · exact (d.Iset_disjoint_of_lt hb.1 hlt ha.2).symm
  · intro a ha b hb hab; simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact (d.block_disjoint_of_lt ha.1 hlt hb.2).mono
        (d.Jset_sub_block ha.1 ha.2) (d.Jset_sub_block hb.1 hb.2)
    · exact (d.block_disjoint_of_lt hb.1 hlt ha.2).symm.mono
        (d.Jset_sub_block ha.1 ha.2) (d.Jset_sub_block hb.1 hb.2)
  · intro h hh l hl; rw [Finset.mem_Icc] at hh hl
    rcases eq_or_lt_of_le hh.2 with rfl | hh_lt
    · rw [d.Iset_h₀_succ]
      exact (d.block_disjoint_last hl.1 hl.2).symm.mono_right (d.Jset_sub_block hl.1 hl.2)
    · rcases lt_trichotomy h l with hlt | rfl | hgt
      · exact (d.block_disjoint_of_lt hh.1 hlt hl.2).mono
          (d.Iset_sub_block hh.1 (by omega)) (d.Jset_sub_block hl.1 hl.2)
      · exact d.disjoint_Iset_Jset_self hl.1 hl.2
      · exact (d.block_disjoint_of_lt hl.1 hgt (by omega)).symm.mono
          (d.Iset_sub_block hh.1 (by omega)) (d.Jset_sub_block hl.1 hl.2)

/-- Claim 3.5(1) (`\label{cl2.3}` (1)): for `1 ≤ h < h' ≤ d.h₀`, `Q h` and `Q h'` intersect
only at `x₀` and have no cross-edges off `x₀`. -/
theorem cl2_3_disjoint {h h' : ℕ} (hh : 1 ≤ h) (hh' : h < h') (hh₀ : h' ≤ d.h₀) :
    {z : V | z ∈ (d.Q h).support} ∩ {z : V | z ∈ (d.Q h').support} = {x₀} ∧
    (∀ u ∈ (d.Q h).support, u ≠ x₀ → ∀ v ∈ (d.Q h').support, v ≠ x₀ → ¬ G.Adj u v) :=
  ⟨d.support_inter hh hh' hh₀, d.no_cross_edges hh hh' hh₀⟩

/-- Claim 3.5(2) (`\label{cl2.3}` (2)): `d.h₀ ≤ 2`. -/
theorem h₀_le_two : d.h₀ ≤ 2 := d.h₀_le

/-- Claim 3.5(3) (`\label{cl2.3}` (3)): for `1 ≤ h ≤ d.h₀`, `(d.Iset h).card ≤ n + 1`. -/
theorem card_Iset_le {h : ℕ} (hh1 : 1 ≤ h) (hh : h ≤ d.h₀) : (d.Iset h).card ≤ n + 1 := by
  rw [d.Iset_eq_Icc_mset hh1 hh, Nat.card_Icc]
  have := d.k_sub_le_mset h; have := d.mset_le_k h; have := d.le_k hh1 hh; omega

/-- Sum of `|I_h|` over `1 ≤ h ≤ d.h₀` is at most `2 * (n + 1)`. -/
theorem sum_card_Iset_le_h₀ : ∑ h ∈ Finset.Icc 1 d.h₀, (d.Iset h).card ≤ 2 * (n + 1) := by
  calc ∑ h ∈ Finset.Icc 1 d.h₀, (d.Iset h).card
      ≤ ∑ _h ∈ Finset.Icc 1 d.h₀, (n + 1) :=
          Finset.sum_le_sum fun h hh ↦
            d.card_Iset_le (Finset.mem_Icc.mp hh).1 (Finset.mem_Icc.mp hh).2
    _ = d.h₀ * (n + 1) := by simp [Nat.card_Icc]
    _ ≤ 2 * (n + 1) := Nat.mul_le_mul_right _ d.h₀_le

/-- Claim 3.5(4) (`\label{cl2.3}` (4)): `∑ h ∈ Finset.Icc 1 (d.h₀ + 1), |I_h| ≤ 4 * n + 3`. -/
theorem sum_card_Iset_le :
    ∑ h ∈ Finset.Icc 1 (d.h₀ + 1), (d.Iset h).card ≤ 4 * n + 3 := by
  have hIcc : Finset.Icc 1 (d.h₀ + 1) = insert (d.h₀ + 1) (Finset.Icc 1 d.h₀) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), d.Iset_h₀_succ, Nat.card_Icc]
  have hsum := d.sum_card_Iset_le_h₀
  omega

end Intervals

end LayerDecomp

private structure PathChain {V : Type*} [Finite V] (G : SimpleGraph V) (x₀ : V) (n : ℕ) where
  len : ℕ
  k : ℕ → ℕ
  w : ℕ → V
  Q : ∀ h : ℕ, G.Walk x₀ (w h)
  one_le_len : 1 ≤ len
  k_one : k 1 = bfsEcc G x₀
  le_k : ∀ ⦃h : ℕ⦄, 1 ≤ h → h ≤ len → 2 * n + 1 ≤ k h
  k_succ_le : ∀ ⦃h : ℕ⦄, 1 ≤ h → h < len → k (h + 1) ≤ k h - n - 1
  Q_isGeodesic : ∀ ⦃h : ℕ⦄, 1 ≤ h → h ≤ len → (Q h).IsGeodesic
  w_mem_bfsLayer : ∀ ⦃h : ℕ⦄, 1 ≤ h → h ≤ len → w h ∈ bfsLayer G x₀ (k h)
  w_not_mem_support : ∀ ⦃h h' : ℕ⦄, 1 ≤ h → h < h' → h' ≤ len → w h' ∉ (Q h).support
  w_disjoint_nbr : ∀ ⦃h h' : ℕ⦄, 1 ≤ h → h < h' → h' ≤ len →
    G.neighborSet (w h') ∩ {z : V | z ∈ (Q h).support} = ∅
  J_cov : ∀ ⦃h i : ℕ⦄, 1 ≤ h → h < len →
    i ∈ Finset.Icc (k (h + 1) + 1) (k h - n - 1) →
    ∀ y ∈ bfsLayer G x₀ i,
      ∃ l ∈ Finset.Icc 1 h, (G.neighborSet y ∩ {z : V | z ∈ (Q l).support}).Nonempty

private lemma pathChain_k_le_of_le {V : Type*} [Finite V] {G : SimpleGraph V} {x₀ : V} {n : ℕ}
    (C : PathChain G x₀ n) {l h : ℕ} (hl : 1 ≤ l) (hlh : l ≤ h) (hh : h ≤ C.len) :
    C.k h ≤ C.k l := by
  induction h with
  | zero => omega
  | succ h ih =>
    rcases eq_or_lt_of_le hlh with rfl | hlt
    · exact le_rfl
    · exact (C.k_succ_le (by omega) (by omega)).trans (by have := ih (by omega) (by omega); omega)

private lemma pathChain_k_le_sub_of_lt {V : Type*} [Finite V] {G : SimpleGraph V} {x₀ : V}
    {n : ℕ} (C : PathChain G x₀ n) {l h : ℕ} (hl : 1 ≤ l) (hlh : l < h) (hh : h ≤ C.len) :
    C.k h ≤ C.k l - n - 1 :=
  (pathChain_k_le_of_le C (l := l + 1) (by omega) hlh hh).trans (C.k_succ_le hl (by omega))

private lemma false_of_graphF1_two_paths {V : Type*} {G : SimpleGraph V} {n p q kh kh' : ℕ}
    (hn : 1 ≤ n) (hp : p + n - 1 ≤ kh') (hq1 : 1 ≤ q) (hqn : q + n ≤ kh)
    (hF1 : G.IsInducedSubgraphFree (graphF1 n))
    {x₀ wh wh' : V} {Qh : G.Walk x₀ wh} {Qh' : G.Walk x₀ wh'}
    (hQh : Qh.IsGeodesic) (hQh_len : Qh.length = kh)
    (hQh' : Qh'.IsGeodesic) (hQh'_len : Qh'.length = kh')
    (hdisj_supp : ∀ m, p ≤ m → m ≤ p + n - 1 → Qh'.getVert m ∉ Qh.support)
    (hdisj_nbr : ∀ m, p < m → m ≤ p + n - 1 →
      G.neighborSet (Qh'.getVert m) ∩ {z : V | z ∈ Qh.support} = ∅)
    (hadj_pq : G.Adj (Qh'.getVert p) (Qh.getVert q))
    (hnadj_pred : ¬ G.Adj (Qh'.getVert p) (Qh.getVert (q - 1)))
    (hq_max : ∀ r ≤ kh, q < r → ¬ G.Adj (Qh'.getVert p) (Qh.getVert r)) : False := by
  have hgeth := hQh.isPath.getVert_injOn; have hgeth' := hQh'.isPath.getVert_injOn
  have hdomh : ∀ {m : ℕ}, m ≤ kh → m ∈ {i : ℕ | i ≤ Qh.length} := fun h ↦ hQh_len.symm ▸ h
  have hdomh' : ∀ {m : ℕ}, m ≤ kh' → m ∈ {i : ℕ | i ≤ Qh'.length} := fun h ↦ hQh'_len.symm ▸ h
  have hno_gt : ∀ (r : Fin n) z, 0 < r.val → z ∈ Qh.support → ¬ G.Adj (Qh'.getVert (p + r.val)) z :=
    fun r z hr hz hadj ↦ by
      have hm : z ∈ G.neighborSet (Qh'.getVert (p + r.val)) ∩ {z : V | z ∈ Qh.support} := ⟨hadj, hz⟩
      rw [hdisj_nbr (p + r.val) (by omega) (by omega)] at hm; exact Set.notMem_empty z hm
  refine false_of_graphF1_parts hn hF1 (Qh.getVert q) (Qh.getVert (q - 1))
    (fun r ↦ Qh'.getVert (p + r.val)) (fun s ↦ Qh.getVert (q + 1 + s.val))
    (fun h ↦ by have := hgeth (hdomh (by omega)) (hdomh (by omega)) h; omega)
    ((Walk.IsGeodesic.adj_getVert_iff hQh (by omega) (by omega)).mpr (Or.inr (by omega)))
    (fun r₁ r₂ h ↦ Fin.ext (by have := hgeth' (hdomh' (by omega)) (hdomh' (by omega)) h; omega))
    (fun s₁ s₂ h ↦ Fin.ext (by have := hgeth (hdomh (by omega)) (hdomh (by omega)) h; omega))
    (fun r ↦ ⟨fun h ↦ hdisj_supp _ (by omega) (by omega) (h ▸ Qh.getVert_mem_support _),
      fun h ↦ hdisj_supp _ (by omega) (by omega) (h ▸ Qh.getVert_mem_support _)⟩)
    (fun s ↦ ⟨fun h ↦ by have := hgeth (hdomh (by omega)) (hdomh (by omega)) h; omega,
      fun h ↦ by have := hgeth (hdomh (by omega)) (hdomh (by omega)) h; omega⟩)
    (fun r s h ↦ hdisj_supp _ (by omega) (by omega) (h ▸ Qh.getVert_mem_support _))
    (fun r₁ r₂ ↦ by rw [Walk.IsGeodesic.adj_getVert_iff hQh' (by omega) (by omega)]; omega)
    (fun s₁ s₂ ↦ by rw [Walk.IsGeodesic.adj_getVert_iff hQh (by omega) (by omega)]; omega)
    (fun r s ↦ if hr : r.val = 0 then (show p = p + r.val by omega) ▸ hq_max _ (by omega) (by omega)
      else hno_gt r _ (Nat.pos_of_ne_zero hr) (Qh.getVert_mem_support _))
    (by simpa using hadj_pq.symm)
    ((Walk.IsGeodesic.adj_getVert_iff hQh (by omega) (by omega)).mpr (Or.inl rfl))
    (fun r hr ↦ by rw [adj_comm]; exact hno_gt r _ hr (Qh.getVert_mem_support _))
    (fun s hs ↦ by rw [Walk.IsGeodesic.adj_getVert_iff hQh (by omega) (by omega)]; omega)
    (fun r ↦ by
      rw [adj_comm]; exact if h : r.val = 0 then (show p = p + r.val by omega) ▸ hnadj_pred
      else hno_gt r _ (Nat.pos_of_ne_zero h) (Qh.getVert_mem_support _))
    (fun s ↦ by rw [Walk.IsGeodesic.adj_getVert_iff hQh (by omega) (by omega)]; omega)

private lemma false_of_graphF2_two_paths {V : Type*} {G : SimpleGraph V} {n p q kh kh' : ℕ}
    (hn : 1 ≤ n) (hp : p + n - 1 ≤ kh') (hq1 : 1 ≤ q) (hqn : q + n ≤ kh)
    (hF2 : G.IsInducedSubgraphFree (graphF2 n))
    {x₀ wh wh' : V} {Qh : G.Walk x₀ wh} {Qh' : G.Walk x₀ wh'}
    (hQh : Qh.IsGeodesic) (hQh_len : Qh.length = kh)
    (hQh' : Qh'.IsGeodesic) (hQh'_len : Qh'.length = kh')
    (hdisj_supp : ∀ m, p ≤ m → m ≤ p + n - 1 → Qh'.getVert m ∉ Qh.support)
    (hdisj_nbr : ∀ m, p < m → m ≤ p + n - 1 →
      G.neighborSet (Qh'.getVert m) ∩ {z : V | z ∈ Qh.support} = ∅)
    (hadj_pq : G.Adj (Qh'.getVert p) (Qh.getVert q))
    (hadj_pred : G.Adj (Qh'.getVert p) (Qh.getVert (q - 1)))
    (hq_max : ∀ r ≤ kh, q < r → ¬ G.Adj (Qh'.getVert p) (Qh.getVert r)) : False := by
  have hgeth := hQh.isPath.getVert_injOn; have hgeth' := hQh'.isPath.getVert_injOn
  have hdomh : ∀ {m : ℕ}, m ≤ kh → m ∈ {i : ℕ | i ≤ Qh.length} := fun h ↦ hQh_len.symm ▸ h
  have hdomh' : ∀ {m : ℕ}, m ≤ kh' → m ∈ {i : ℕ | i ≤ Qh'.length} := fun h ↦ hQh'_len.symm ▸ h
  have hno_gt : ∀ (r : Fin n) z, 0 < r.val → z ∈ Qh.support → ¬ G.Adj (Qh'.getVert (p + r.val)) z :=
    fun r z hr hz hadj ↦ by
      have hm : z ∈ G.neighborSet (Qh'.getVert (p + r.val)) ∩ {z : V | z ∈ Qh.support} := ⟨hadj, hz⟩
      rw [hdisj_nbr (p + r.val) (by omega) (by omega)] at hm; exact Set.notMem_empty z hm
  refine false_of_graphF2_parts hn hF2 (Qh.getVert (q - 1))
    (fun r ↦ Qh'.getVert (p + r.val)) (fun s ↦ Qh.getVert (q + s.val))
    (fun r₁ r₂ h ↦ Fin.ext (by have := hgeth' (hdomh' (by omega)) (hdomh' (by omega)) h; omega))
    (fun s₁ s₂ h ↦ Fin.ext (by have := hgeth (hdomh (by omega)) (hdomh (by omega)) h; omega))
    (fun r h ↦ hdisj_supp _ (by omega) (by omega) (h ▸ Qh.getVert_mem_support _))
    (fun s h ↦ by have := hgeth (hdomh (by omega)) (hdomh (by omega)) h; omega)
    (fun r s h ↦ hdisj_supp _ (by omega) (by omega) (h ▸ Qh.getVert_mem_support _))
    (fun r₁ r₂ ↦ by rw [Walk.IsGeodesic.adj_getVert_iff hQh' (by omega) (by omega)]; omega)
    (fun s₁ s₂ ↦ by rw [Walk.IsGeodesic.adj_getVert_iff hQh (by omega) (by omega)]; omega)
    (by simpa using hadj_pq)
    (fun r s _ ↦
      if h : r.val = 0 then (show p = p + r.val by omega) ▸ hq_max _ (by omega) (by omega)
      else hno_gt r _ (Nat.pos_of_ne_zero h) (Qh.getVert_mem_support _))
    (by simpa using hadj_pred.symm)
    ((Walk.IsGeodesic.adj_getVert_iff hQh (by omega) (by omega)).mpr (Or.inl (by dsimp; omega)))
    (fun r hr ↦ by rw [adj_comm]; exact hno_gt r _ hr (Qh.getVert_mem_support _))
    (fun s hs ↦ by rw [Walk.IsGeodesic.adj_getVert_iff hQh (by omega) (by omega)]; omega)

private lemma pathChain_cl2_3_disjoint {V : Type*} [Finite V] {G : SimpleGraph V} {x₀ : V}
    {n : ℕ} (hn : 1 ≤ n)
    (hF1 : G.IsInducedSubgraphFree (graphF1 n)) (hF2 : G.IsInducedSubgraphFree (graphF2 n))
    (C : PathChain G x₀ n) {h h' : ℕ} (hh : 1 ≤ h) (hh' : h < h') (hh₀ : h' ≤ C.len) :
    {z : V | z ∈ (C.Q h).support} ∩ {z : V | z ∈ (C.Q h').support} = {x₀} ∧
    (∀ u ∈ (C.Q h).support, u ≠ x₀ → ∀ v ∈ (C.Q h').support, v ≠ x₀ → ¬ G.Adj u v) := by
  classical
  have hQh := C.Q_isGeodesic hh (hh'.le.trans hh₀)
  have hQh' := C.Q_isGeodesic (by omega) hh₀
  have hwh := C.w_mem_bfsLayer hh (hh'.le.trans hh₀)
  have hwh' := C.w_mem_bfsLayer (by omega) hh₀
  have hlenh : (C.Q h).length = C.k h := Walk.IsGeodesic.length_eq_of_mem_bfsLayer hQh hwh
  have hlenh' : (C.Q h').length = C.k h' := Walk.IsGeodesic.length_eq_of_mem_bfsLayer hQh' hwh'
  have hk_h' : 2 * n + 1 ≤ C.k h' := C.le_k (by omega) hh₀
  have hk_gap : C.k h' ≤ C.k h - n - 1 := pathChain_k_le_sub_of_lt C hh hh' hh₀
  let Sp : Finset ℕ := (Finset.Icc 1 (C.k h')).filter fun i ↦
    (G.neighborSet ((C.Q h').getVert i) ∩ {z : V | z ∈ (C.Q h).support}).Nonempty
  have h1Sp : 1 ∈ Sp := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
    ⟨x₀, by simpa [Walk.getVert_zero] using ((C.Q h').adj_getVert_succ (i := 0) (by omega)).symm,
      (C.Q h).start_mem_support⟩⟩
  let p : ℕ := Sp.max' ⟨1, h1Sp⟩
  have hp_mem := Finset.mem_filter.mp (Sp.max'_mem ⟨1, h1Sp⟩)
  have hp_Icc := Finset.mem_Icc.mp hp_mem.1
  have hp_nbr := hp_mem.2
  have hp_lt : p < C.k h' := lt_of_le_of_ne hp_Icc.2 fun heq ↦ by
    have hlast : (C.Q h').getVert p = C.w h' := by rw [heq, ← hlenh', Walk.getVert_length]
    rw [hlast, C.w_disjoint_nbr hh hh' hh₀] at hp_nbr; exact Set.not_nonempty_empty hp_nbr
  have hp_nmem : ∀ i, p ≤ i → i ≤ C.k h' → (C.Q h').getVert i ∉ (C.Q h).support :=
    fun i hpi hik hi_supp ↦ by
      rcases eq_or_lt_of_le hik with rfl | hilt
      · rw [← hlenh', Walk.getVert_length] at hi_supp
        exact C.w_not_mem_support hh hh' hh₀ hi_supp
      · have hle := Sp.le_max' (i + 1) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨by omega, by omega⟩,
          ⟨(C.Q h').getVert i, ((C.Q h').adj_getVert_succ (by omega)).symm, hi_supp⟩⟩)
        omega
  have hp_nbr_empty : ∀ i, p < i → i ≤ C.k h' →
      G.neighborSet ((C.Q h').getVert i) ∩ {z : V | z ∈ (C.Q h).support} = ∅ := fun i hpi hik ↦ by
    rw [Set.eq_empty_iff_forall_notMem]; intro z hz
    have hle := Sp.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hik⟩, ⟨z, hz⟩⟩)
    omega
  have hp_le_n : p ≤ n := by
    by_contra! hgt
    exact cl2_1_nonadj hn hgt (by omega) (by omega) (by omega) hF1 hF2 hwh hQh
      (Walk.IsGeodesic.getVert_mem_bfsLayer hQh' (by omega)) hp_nbr
      (Walk.IsGeodesic.getVert_mem_bfsLayer hQh' (by omega))
      (hp_nbr_empty (p + 1) (by omega) (by omega)) ((C.Q h').adj_getVert_succ (by omega))
  let Sq : Finset ℕ := (Finset.Icc 0 (C.k h)).filter fun j ↦
    G.Adj ((C.Q h').getVert p) ((C.Q h).getVert j)
  have hSq_ne : Sq.Nonempty := by
    obtain ⟨z, hzp, hzQ⟩ := hp_nbr
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hzQ
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, hzp⟩⟩
  let q : ℕ := Sq.max' hSq_ne
  have hq_mem := Finset.mem_filter.mp (Sq.max'_mem hSq_ne)
  have hq_adj : G.Adj ((C.Q h').getVert p) ((C.Q h).getVert q) := hq_mem.2
  have hq_band : q = p - 1 ∨ q = p ∨ q = p + 1 := by
    have hp_lay := Walk.IsGeodesic.getVert_mem_bfsLayer hQh' (by omega : p ≤ (C.Q h').length)
    have hq_lay := Walk.IsGeodesic.getVert_mem_bfsLayer hQh
      (by have := (Finset.mem_Icc.mp hq_mem.1).2; omega : q ≤ (C.Q h).length)
    rcases mem_bfsLayer_of_adj hp_lay hq_adj with h1 | h1 | h1 <;>
      · rw [mem_bfsLayer] at h1 hq_lay; omega
  have hq_zero : q = 0 := by
    by_contra! hq_pos
    have hq_max : ∀ r ≤ C.k h, q < r → ¬ G.Adj ((C.Q h').getVert p) ((C.Q h).getVert r) :=
      fun r hr hqr hadj ↦ by
        have hle := Sq.le_max' r
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hr⟩, hadj⟩)
        omega
    by_cases hpred : G.Adj ((C.Q h').getVert p) ((C.Q h).getVert (q - 1))
    · exact false_of_graphF2_two_paths hn (by omega) (Nat.pos_of_ne_zero hq_pos) (by omega) hF2
        hQh hlenh hQh' hlenh' (fun m hm1 hm2 ↦ hp_nmem m hm1 (by omega))
        (fun m hm1 hm2 ↦ hp_nbr_empty m hm1 (by omega)) hq_adj hpred hq_max
    · exact false_of_graphF1_two_paths hn (by omega) (Nat.pos_of_ne_zero hq_pos) (by omega) hF1
        hQh hlenh hQh' hlenh' (fun m hm1 hm2 ↦ hp_nmem m hm1 (by omega))
        (fun m hm1 hm2 ↦ hp_nbr_empty m hm1 (by omega)) hq_adj hpred hq_max
  have hp_one : p = 1 := by rcases hq_band with h | h | h <;> omega
  refine ⟨?_, ?_⟩
  · ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzh, hzh'⟩
      obtain ⟨m, rfl, hm⟩ := Walk.mem_support_iff_exists_getVert.mp hzh'
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exact Walk.getVert_zero _
      · exact False.elim (hp_nmem m (by omega) (by omega) hzh)
    · rintro rfl; exact ⟨(C.Q h).start_mem_support, (C.Q h').start_mem_support⟩
  · intro u hu hux₀ v hv hvx₀ hadj
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hu
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero fun h0 ↦ hvx₀ (by subst h0; exact Walk.getVert_zero _)
    have hi_le : i ≤ p := Sp.le_max' i (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hi_pos, by omega⟩, ⟨(C.Q h).getVert j, hadj.symm, hu⟩⟩)
    have hi_one : i = 1 := by omega
    subst hi_one
    have hj_le : j ≤ q := Sq.le_max' j (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, by simpa [hp_one] using hadj.symm⟩)
    have hj_zero : j = 0 := by omega
    subst hj_zero; exact hux₀ (Walk.getVert_zero _)

private lemma pathChain_len_le {V : Type*} [Finite V] {G : SimpleGraph V} {x₀ : V} {n : ℕ}
    (hn : 1 ≤ n)
    (hF1 : G.IsInducedSubgraphFree (graphF1 n)) (hF2 : G.IsInducedSubgraphFree (graphF2 n))
    (C : PathChain G x₀ n) : C.len ≤ 2 := by
  by_contra! hgt
  have h3 : 3 ≤ C.len := by omega
  have hQgeo : ∀ {h : ℕ}, 1 ≤ h → h ≤ 3 → (C.Q h).IsGeodesic :=
    fun hh1 hh3 ↦ C.Q_isGeodesic hh1 (by omega)
  have hlen_ge : ∀ {h : ℕ}, 1 ≤ h → h ≤ 3 → n ≤ (C.Q h).length := fun {h} hh1 hh3 ↦ by
    rw [Walk.IsGeodesic.length_eq_of_mem_bfsLayer (hQgeo hh1 hh3)
      (C.w_mem_bfsLayer hh1 (by omega))]
    have := C.le_k hh1 (by omega); omega
  have hdisj : ∀ {a b : ℕ}, 1 ≤ a → a < b → b ≤ 3 →
      {z : V | z ∈ (C.Q a).support} ∩ {z : V | z ∈ (C.Q b).support} = {x₀} ∧
      (∀ u ∈ (C.Q a).support, u ≠ x₀ → ∀ v ∈ (C.Q b).support, v ≠ x₀ → ¬ G.Adj u v) :=
    fun ha hab hb ↦ pathChain_cl2_3_disjoint hn hF1 hF2 C ha hab (by omega)
  have hlay : ∀ {h m : ℕ}, 1 ≤ h → h ≤ 3 → m ≤ n →
      (C.Q h).getVert m ∈ bfsLayer G x₀ m := fun {h m} hh1 hh3 hm ↦
    Walk.IsGeodesic.getVert_mem_bfsLayer (hQgeo hh1 hh3) (hm.trans (hlen_ge hh1 hh3))
  have hne_x₀ : ∀ {h m : ℕ}, 1 ≤ h → h ≤ 3 → 1 ≤ m → m ≤ n →
      (C.Q h).getVert m ≠ x₀ := fun {h m} hh1 hh3 hm1 hm heq ↦ by
    have hl := hlay hh1 hh3 hm
    rw [heq, mem_bfsLayer, SimpleGraph.dist_self] at hl; omega
  have hdiff_ne : ∀ {a b ma mb : ℕ}, 1 ≤ a → a ≤ 3 → 1 ≤ b → b ≤ 3 → a ≠ b →
      1 ≤ ma → ma ≤ n → 1 ≤ mb → mb ≤ n → (C.Q a).getVert ma ≠ (C.Q b).getVert mb :=
    fun {a b ma mb} ha1 ha3 hb1 hb3 hab hma1 hma hmb1 hmb heq ↦ by
      wlog hlt : a < b generalizing a b ma mb
      · exact this hb1 hb3 ha1 ha3 hab.symm hmb1 hmb hma1 hma heq.symm
          (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
      · have hm : (C.Q a).getVert ma ∈ {z : V | z ∈ (C.Q a).support} ∩
            {z : V | z ∈ (C.Q b).support} :=
          ⟨Walk.getVert_mem_support _ _, heq ▸ Walk.getVert_mem_support _ _⟩
        rw [(hdisj ha1 hlt hb3).1] at hm; exact hne_x₀ ha1 ha3 hma1 hma hm
  have hdiff_nadj : ∀ {a b ma mb : ℕ}, 1 ≤ a → a ≤ 3 → 1 ≤ b → b ≤ 3 → a ≠ b →
      1 ≤ ma → ma ≤ n → 1 ≤ mb → mb ≤ n → ¬ G.Adj ((C.Q a).getVert ma) ((C.Q b).getVert mb) :=
    fun ha1 ha3 hb1 hb3 hab hma1 hma hmb1 hmb hadj ↦ by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact (hdisj ha1 hlt hb3).2 _ (Walk.getVert_mem_support _ _) (hne_x₀ ha1 ha3 hma1 hma)
          _ (Walk.getVert_mem_support _ _) (hne_x₀ hb1 hb3 hmb1 hmb) hadj
      · exact (hdisj hb1 hgt ha3).2 _ (Walk.getVert_mem_support _ _) (hne_x₀ hb1 hb3 hmb1 hmb)
          _ (Walk.getVert_mem_support _ _) (hne_x₀ ha1 ha3 hma1 hma) hadj.symm
  have hsame_inj : ∀ {h ma mb : ℕ}, 1 ≤ h → h ≤ 3 → ma ≤ n → mb ≤ n →
      (C.Q h).getVert ma = (C.Q h).getVert mb → ma = mb := fun hh1 hh3 hma hmb heq ↦ by
    have ha := hlay hh1 hh3 hma; have hb := hlay hh1 hh3 hmb
    rw [heq, mem_bfsLayer] at ha; rw [mem_bfsLayer] at hb; exact ha.symm.trans hb
  let qIdx : Bool → ℕ | false => 1 | true => 3
  have hq1 : ∀ b, 1 ≤ qIdx b := by rintro (_ | _) <;> decide
  have hq3 : ∀ b, qIdx b ≤ 3 := by rintro (_ | _) <;> decide
  have hq2 : ∀ b, 2 ≠ qIdx b := by rintro (_ | _) <;> decide
  have hqne : ∀ {b₁ b₂}, b₁ ≠ b₂ → qIdx b₁ ≠ qIdx b₂ := by
    rintro (_ | _) (_ | _) h <;> simp [qIdx] at h ⊢
  let f : FTwoAttachVert n → V
    | .inl false => x₀
    | .inl true => (C.Q 2).getVert 1
    | .inr (b, k) => (C.Q (qIdx b)).getVert (k.val + 1)
  have hinj : Function.Injective f := by
    rintro ((_ | _) | ⟨b₁, k₁⟩) ((_ | _) | ⟨b₂, k₂⟩) h <;> dsimp only [f] at h
    · rfl
    · exact False.elim (hne_x₀ (by omega) (by omega) le_rfl hn h.symm)
    · exact False.elim (hne_x₀ (hq1 b₂) (hq3 b₂) (by omega) k₂.isLt h.symm)
    · exact False.elim (hne_x₀ (by omega) (by omega) le_rfl hn h)
    · rfl
    · exact False.elim (hdiff_ne (by omega) (by omega) (hq1 b₂) (hq3 b₂) (hq2 b₂)
        le_rfl hn (by omega) k₂.isLt h)
    · exact False.elim (hne_x₀ (hq1 b₁) (hq3 b₁) (by omega) k₁.isLt h)
    · exact False.elim (hdiff_ne (hq1 b₁) (hq3 b₁) (by omega) (by omega) (hq2 b₁).symm
        (by omega) k₁.isLt le_rfl hn h)
    · rcases eq_or_ne b₁ b₂ with rfl | hbne
      · have hk := hsame_inj (hq1 b₁) (hq3 b₁) k₁.isLt k₂.isLt h
        exact congrArg (fun k ↦ Sum.inr (b₁, k)) (Fin.ext (by omega))
      · exact False.elim (hdiff_ne (hq1 b₁) (hq3 b₁) (hq1 b₂) (hq3 b₂) (hqne hbne)
          (by omega) k₁.isLt (by omega) k₂.isLt h)
  have hadj_x₀ : ∀ {h : ℕ} (hh1 : 1 ≤ h) (hh3 : h ≤ 3) (k : Fin n),
      G.Adj x₀ ((C.Q h).getVert (k.val + 1)) ↔ k.val = 0 := fun {h} hh1 hh3 k ↦ by
    have h0 := (Walk.IsGeodesic.adj_getVert_iff (hQgeo hh1 hh3) (Nat.zero_le _)
      (by have := hlen_ge hh1 hh3; omega : k.val + 1 ≤ (C.Q h).length))
    rw [Walk.getVert_zero] at h0; rw [h0]; omega
  have hrel : ∀ {u v : FTwoAttachVert n}, G.Adj (f u) (f v) ↔ (graphF1 n).Adj u v := by
    rintro ((_ | _) | ⟨b₁, k₁⟩) ((_ | _) | ⟨b₂, k₂⟩) <;> dsimp only [f]
    · exact iff_of_false (G.loopless.irrefl _) (by simp)
    · exact iff_of_true ((mem_bfsLayer_one_iff G x₀ _).mp
        (hlay (by omega) (by omega) hn)) (by simp)
    · rw [graphF1_adj_inl_inr]; simp only [true_and]
      exact hadj_x₀ (hq1 b₂) (hq3 b₂) k₂
    · exact iff_of_true ((mem_bfsLayer_one_iff G x₀ _).mp
        (hlay (by omega) (by omega) hn)).symm (by simp)
    · exact iff_of_false (G.loopless.irrefl _) (by simp)
    · exact iff_of_false (hdiff_nadj (by omega) (by omega) (hq1 b₂) (hq3 b₂) (hq2 b₂)
        le_rfl hn (by omega) k₂.isLt) (by simp)
    · rw [adj_comm, graphF1_adj_inr_inl]; simp only [true_and]
      exact hadj_x₀ (hq1 b₁) (hq3 b₁) k₁
    · exact iff_of_false (hdiff_nadj (hq1 b₁) (hq3 b₁) (by omega) (by omega) (hq2 b₁).symm
        (by omega) k₁.isLt le_rfl hn) (by simp)
    · rw [graphF1_adj_inr_inr]
      rcases eq_or_ne b₁ b₂ with rfl | hbne
      · have hlen := hlen_ge (hq1 b₁) (hq3 b₁)
        rw [Walk.IsGeodesic.adj_getVert_iff (hQgeo (hq1 b₁) (hq3 b₁)) (by omega) (by omega)]
        simp only [true_and]; omega
      · exact iff_of_false (hdiff_nadj (hq1 b₁) (hq3 b₁) (hq1 b₂) (hq3 b₂) (hqne hbne)
          (by omega) k₁.isLt (by omega) k₂.isLt) (by simp [hbne])
  exact (isInducedSubgraphFree_iff _ _).mp hF1 |>.false ⟨⟨f, hinj⟩, hrel⟩

private lemma isGeodesic_copy {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    {w : G.Walk u v} (hw : w.IsGeodesic) (hu : u = u') (hv : v = v') :
    (w.copy hu hv).IsGeodesic := by subst hu hv; simpa [Walk.isGeodesic_iff] using hw

private lemma pathChain_extend {V : Type*} [Finite V] {G : SimpleGraph V} {x₀ : V} {n : ℕ}
    (hn : 4 ≤ n) (hconn : G.Connected) (C : PathChain G x₀ n) :
    (C.k C.len ≤ 3 * n + 1 ∨
      ∀ i ∈ Finset.Icc (2 * n + 1) (C.k C.len - n - 1), ∀ y ∈ bfsLayer G x₀ i,
        ∃ l ∈ Finset.Icc 1 C.len, (G.neighborSet y ∩ {z : V | z ∈ (C.Q l).support}).Nonempty) ∨
    ∃ C' : PathChain G x₀ n, C'.len = C.len + 1 := by
  classical
  by_cases hk : C.k C.len ≤ 3 * n + 1
  · exact Or.inl (Or.inl hk)
  · let S : Finset ℕ := (Finset.Icc (2 * n + 1) (C.k C.len - n - 1)).filter fun i ↦
      ∃ y ∈ bfsLayer G x₀ i, ∀ l ∈ Finset.Icc 1 C.len,
        G.neighborSet y ∩ {z : V | z ∈ (C.Q l).support} = ∅
    rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
    · refine Or.inl (Or.inr fun i hi y hy ↦ ?_); by_contra! hno
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨hi, y, hy, hno⟩
      rw [hS_empty] at hiS; exact Finset.notMem_empty i hiS
    · let kNew : ℕ := S.max' hS_ne
      have hkNew_mem := Finset.mem_filter.mp (S.max'_mem hS_ne)
      have hkNew_Icc := Finset.mem_Icc.mp hkNew_mem.1
      let wNew : V := hkNew_mem.2.choose
      have hwNew_spec := hkNew_mem.2.choose_spec
      obtain ⟨QNew, hQNew⟩ := hconn.exists_walk_length_eq_dist x₀ wNew
      let w' : ℕ → V := fun h ↦ if h = C.len + 1 then wNew else C.w h
      let Q' : ∀ h : ℕ, G.Walk x₀ (w' h) := fun h ↦
        if hh : h = C.len + 1 then QNew.copy rfl (ite_eq_left hh).symm
        else (C.Q h).copy rfl (ite_eq_right hh).symm
      have hwNew_nmem : ∀ l ∈ Finset.Icc 1 C.len, wNew ∉ (C.Q l).support := fun l hl hmem ↦ by
        have hlIcc := Finset.mem_Icc.mp hl
        have hQl := C.Q_isGeodesic hlIcc.1 hlIcc.2; have hwl := C.w_mem_bfsLayer hlIcc.1 hlIcc.2
        obtain ⟨-, hw_eq⟩ :=
          Walk.IsGeodesic.eq_getVert_of_mem_support_mem_bfsLayer hQl hmem hwNew_spec.1
        have hkl_ge := pathChain_k_le_of_le C hlIcc.1 hlIcc.2 le_rfl
        have hkNew_lt : kNew < (C.Q l).length := by
          rw [Walk.IsGeodesic.length_eq_of_mem_bfsLayer hQl hwl]; omega
        have h1 := (C.Q l).adj_getVert_succ (i := kNew - 1) (by omega)
        rw [show kNew - 1 + 1 = kNew by omega] at h1
        have hmem_nbr : (C.Q l).getVert (kNew - 1) ∈
            G.neighborSet ((C.Q l).getVert kNew) ∩ {z : V | z ∈ (C.Q l).support} :=
          ⟨h1.symm, (C.Q l).getVert_mem_support (kNew - 1)⟩
        have hdisj_w : G.neighborSet wNew ∩ {z : V | z ∈ (C.Q l).support} = ∅ := hwNew_spec.2 l hl
        rw [hw_eq] at hdisj_w; rw [hdisj_w] at hmem_nbr; exact Set.notMem_empty _ hmem_nbr
      have hQ'_supp : ∀ {l : ℕ}, l ≤ C.len → (Q' l).support = (C.Q l).support := fun {l} hl ↦ by
        simp only [Q', dite_eq_right (show l ≠ C.len + 1 by omega), Walk.support_copy]
      refine Or.inr ⟨⟨C.len + 1, fun h ↦ if h = C.len + 1 then kNew else C.k h, w', Q',
        by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
      · rw [ite_eq_right (by have := C.one_le_len; omega), C.k_one]
      · intro h hh1 hh; rcases eq_or_lt_of_le hh with rfl | hlt
        · rw [ite_eq_left rfl]; exact hkNew_Icc.1
        · rw [ite_eq_right hlt.ne]; exact C.le_k hh1 (Nat.lt_succ_iff.mp hlt)
      · intro h hh1 hlt; rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt'
        · rw [ite_eq_left rfl, ite_eq_right (by omega)]; exact hkNew_Icc.2
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact C.k_succ_le hh1 hlt'
      · intro h hh1 hh; dsimp only [Q']; rcases eq_or_lt_of_le hh with rfl | hlt
        · rw [dite_eq_left rfl]; exact isGeodesic_copy hQNew rfl _
        · rw [dite_eq_right hlt.ne]
          exact isGeodesic_copy (C.Q_isGeodesic hh1 (Nat.lt_succ_iff.mp hlt)) rfl _
      · intro h hh1 hh; rcases eq_or_lt_of_le hh with rfl | hlt
        · simp only [w', ite_eq_left rfl]; exact hwNew_spec.1
        · simp only [w', ite_eq_right hlt.ne]; exact C.w_mem_bfsLayer hh1 (Nat.lt_succ_iff.mp hlt)
      · intro h h' hh1 hh' hh₀; rw [hQ'_supp (by omega)]
        rcases eq_or_lt_of_le hh₀ with rfl | hlt'
        · simp only [w', ite_eq_left rfl]
          exact hwNew_nmem h (Finset.mem_Icc.mpr ⟨hh1, Nat.lt_succ_iff.mp hh'⟩)
        · simp only [w', ite_eq_right hlt'.ne]; exact C.w_not_mem_support hh1 hh' (by omega)
      · intro h h' hh1 hh' hh₀; rw [hQ'_supp (by omega)]
        rcases eq_or_lt_of_le hh₀ with rfl | hlt'
        · simp only [w', ite_eq_left rfl]
          exact hwNew_spec.2 h (Finset.mem_Icc.mpr ⟨hh1, Nat.lt_succ_iff.mp hh'⟩)
        · simp only [w', ite_eq_right hlt'.ne]; exact C.w_disjoint_nbr hh1 hh' (by omega)
      · intro h i hh1 hh hi y hy
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hh) with rfl | hlt
        · rw [ite_eq_left rfl, ite_eq_right (by omega)] at hi
          have hi_Icc : i ∈ Finset.Icc (2 * n + 1) (C.k C.len - n - 1) := by
            simp only [Finset.mem_Icc] at hi ⊢; omega
          have hi_nmem : i ∉ S := fun hiS ↦ by
            have := S.le_max' i hiS; change i ≤ kNew at this
            simp only [Finset.mem_Icc] at hi; omega
          simp only [S, Finset.mem_filter, hi_Icc, true_and, not_exists, not_and] at hi_nmem
          have hno := hi_nmem y hy; push Not at hno; obtain ⟨l, hl, hne⟩ := hno
          exact ⟨l, hl, (hQ'_supp (Finset.mem_Icc.mp hl).2).symm ▸ hne⟩
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hi
          obtain ⟨l, hl, hne⟩ := C.J_cov hh1 hlt hi y hy
          exact ⟨l, hl, (hQ'_supp ((Finset.mem_Icc.mp hl).2.trans hlt.le)).symm ▸ hne⟩

/-- Existence of the Section 3 greedy geodesic path decomposition `LayerDecomp G x₀ n` for any
finite connected `{F^{(1)}_n, F^{(2)}_n}`-free graph `G` (`4 ≤ n`) with a root `x₀` of
eccentricity at least `4 * n + 3`. -/
theorem exists_layerDecomp {V : Type*} [Finite V] {G : SimpleGraph V} {x₀ : V} {n : ℕ}
    (hn : 4 ≤ n) (hconn : G.Connected)
    (hF1 : G.IsInducedSubgraphFree (graphF1 n)) (hF2 : G.IsInducedSubgraphFree (graphF2 n))
    (hd : 4 * n + 3 ≤ bfsEcc G x₀) : Nonempty (LayerDecomp G x₀ n) := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨w₁, hw₁⟩ := exists_mem_bfsLayer_bfsEcc G x₀
  obtain ⟨Q₁, hQ₁⟩ := hconn.exists_walk_length_eq_dist x₀ w₁
  let base : PathChain G x₀ n :=
    { len := 1, k := fun _ ↦ bfsEcc G x₀, w := fun _ ↦ w₁, Q := fun _ ↦ Q₁
      one_le_len := le_rfl, k_one := rfl, le_k := fun _ _ _ ↦ by omega
      k_succ_le := fun _ _ _ ↦ by omega, Q_isGeodesic := fun _ _ _ ↦ hQ₁
      w_mem_bfsLayer := fun _ _ _ ↦ hw₁, w_not_mem_support := fun _ _ _ _ _ ↦ by omega
      w_disjoint_nbr := fun _ _ _ _ _ ↦ by omega, J_cov := fun _ _ _ _ ↦ by omega }
  let L : Set ℕ := {m : ℕ | ∃ C : PathChain G x₀ n, C.len = m}
  have hL_ne : L.Nonempty := ⟨1, base, rfl⟩
  have hL_bdd : BddAbove L := ⟨2, fun m ⟨C, hC⟩ ↦ hC ▸ pathChain_len_le (by omega) hF1 hF2 C⟩
  obtain ⟨C, hCmax⟩ := Nat.sSup_mem hL_ne hL_bdd
  rcases pathChain_extend hn hconn C with hterm | ⟨C', hC'⟩
  · refine ⟨{
      two_le_n := by omega
      h₀ := C.len, k := fun h ↦ if h = C.len + 1 then 2 * n else C.k h, w := C.w, Q := C.Q
      one_le_h₀ := C.one_le_len, h₀_le := pathChain_len_le (by omega) hF1 hF2 C
      k_one := by rw [ite_eq_right (by have := C.one_le_len; omega), C.k_one]
      k_last := ite_eq_left rfl
      le_k := fun h hh1 hh ↦ by rw [ite_eq_right (by omega)]; exact C.le_k hh1 hh
      k_succ_le := fun h hh1 hh ↦ by
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact C.k_succ_le hh1 hh
      Q_isGeodesic := C.Q_isGeodesic
      w_mem_bfsLayer := fun h hh1 hh ↦ by
        rw [ite_eq_right (by omega)]; exact C.w_mem_bfsLayer hh1 hh
      support_inter := fun h h' hh hh' hh₀ ↦
        (pathChain_cl2_3_disjoint (by omega) hF1 hF2 C hh hh' hh₀).1
      no_cross_edges := fun h h' hh hh' hh₀ ↦
        (pathChain_cl2_3_disjoint (by omega) hF1 hF2 C hh hh' hh₀).2
      J_cov := fun h i hh1 hh hi y hy ↦ by
        rcases eq_or_lt_of_le hh with rfl | hlt
        · rw [ite_eq_left rfl, ite_eq_right (by omega)] at hi
          rcases hterm with hle | hcov
          · simp only [Finset.mem_Icc] at hi; omega
          · exact hcov i hi y hy
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hi
          exact C.J_cov hh1 hlt hi y hy }⟩
  · exfalso; have hle : C'.len ≤ C.len := hCmax ▸ le_csSup hL_bdd ⟨C', rfl⟩; omega

end GreedyDecomp

/-! ### 5. Induced Star Containment in $F^{(3)}_n$ -/

section GraphF3Star

/-- For `1 ≤ n`, the star $K_{1,n}$ (`optionStarGraph n`) embeds as an induced subgraph of
$F^{(3)}_n$ (`graphF3 n`) by mapping the center to `y_1` and the `n` leaves to `x_1, ..., x_n`. -/
theorem optionStarGraph_isIndContained_graphF3 {n : ℕ} (hn : 1 ≤ n) :
    optionStarGraph n ⊴ graphF3 n := by
  let f : Option (Fin n) → FNBranchVert n
    | none => .inr (false, ⟨0, hn⟩) | some k => .inl k
  have hinj : Function.Injective f := by rintro (_ | k₁) (_ | k₂) h <;> simp_all [f]
  refine ⟨⟨⟨f, hinj⟩, fun {u v} ↦ ?_⟩⟩
  rcases u with _ | k₁ <;> rcases v with _ | k₂ <;> dsimp only [f] <;>
    simp [graphF3_adj_inr_inl, graphF3_adj_inl_inr, not_graphF3_adj_inl_inl]

end GraphF3Star

end Papers.arxiv_2205_14466
