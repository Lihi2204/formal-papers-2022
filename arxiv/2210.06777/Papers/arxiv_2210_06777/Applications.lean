module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan-Li Qin, Binzhou Xia, Sanming Zhou,
   "Stability of graph pairs involving vertex-transitive graphs", arXiv:2210.06777,
   https://arxiv.org/abs/2210.06777. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PairStability.Basic
public import PaperLib.Combinatorics.SimpleGraph.PairStability.BipartiteStability
public import PaperLib.Combinatorics.SimpleGraph.PairStability.BoxProductRefinement
public import PaperLib.Combinatorics.SimpleGraph.PairStability.CartesianSkeleton
public import PaperLib.Combinatorics.SimpleGraph.PairStability.ProductCvn
public import PaperLib.Combinatorics.SimpleGraph.PairStability.ProductStability
public import PaperLib.Combinatorics.SimpleGraph.PairStability.SigmaAut
public import PaperLib.Combinatorics.SimpleGraph.PairStability.SymmGraph
public import Papers.arxiv_2210_06777.Preliminaries

/-!
# Applications: Stability of Graph Pairs with Complete Graphs and Cycles

Formalization of Section 4 of Yan-Li Qin, Binzhou Xia, and
Sanming Zhou, *"Stability of graph pairs involving vertex-transitive graphs"*
(`arXiv:2210.06777v1`, `main.tex`), built over
`PaperLib.Combinatorics.SimpleGraph.PairStability` and
`Papers.arxiv_2210_06777.Preliminaries` under standard Lean axioms.

## Main declarations

- **Complete-graph pairs (Proposition 4.1)**:
  - `Papers.arxiv_2210_06777.pairStability_K_m_a`: if `m ≥ 3` and `G` is finite, connected,
    twin-free, and `k`-regular with `Nat.Coprime k (m - 1)` and nontrivial automorphism group,
    then `(G, completeGraph (Fin m))` is pair-stable.
  - `Papers.arxiv_2210_06777.pairStability_K_m_b`: if `m ≥ 3` and `G` is finite and `k`-regular
    with `Nat.Coprime k (m - 1)`, nontrivial automorphism group, and disconnected or not twin-free,
    then `(G, completeGraph (Fin m))` is trivially unstable.
  - `Papers.arxiv_2210_06777.pairStability_K_m_nonCoprime_remark`: for `m ≥ 3`,
    `K_m.tensorProd K_2` is connected, twin-free, and `(m - 1)`-regular with nontrivial
    automorphism group, yet not coprime to `K_m` and trivially unstable with `K_m`.
  - `Papers.arxiv_2210_06777.pairStability_K_2_sharpness_general`: any finite regular
    nontrivially unstable graph `G` with nontrivial automorphism group satisfies every hypothesis of
    Proposition 4.1 for `m = 2`, yet `(G, completeGraph (Fin 2))` is neither pair-stable nor
    trivially unstable.
  - `Papers.arxiv_2210_06777.pairStability_K_2_sharpness`: `fin12Circulant` witnesses sharpness
    of `m ≥ 3` (connected, twin-free, `5`-regular with `Nat.Coprime 5 (2 - 1)` and nontrivial
    automorphism group, yet unstable with `completeGraph (Fin 2)`).
- **Complete-graph pair-stability conjecture (Conjecture 4.2, in
  `namespace Papers.arxiv_2210_06777`)**:
  - `CompleteGraphPairStabilityConjectureFor`,
    `completeGraphPairStabilityConjectureFor_def`,
    `completeGraphPairStabilityConjectureFor_iff`,
    `CompleteGraphPairStabilityConjecture`,
    `completeGraphPairStabilityConjecture_def`,
    `completeGraphPairStabilityConjecture_iff`,
    `CompleteGraphPairStabilityConjecture.completeGraphPairStabilityConjectureFor`,
    `completeGraphPairStabilityConjectureFor_of_not_isBipartite`:
    canonical open conjecture and its unconditional non-bipartite partial case.
- **Cycle-graph pairs (Proposition 4.3)**:
  - `Papers.arxiv_2210_06777.pairStability_C_m_a`: stability of `(G, cycleGraph m)` for odd
    `m ≥ 3` and odd regular valency `k`.
  - `Papers.arxiv_2210_06777.pairStability_C_m_b`: trivial instability of `(G, cycleGraph 4)`.
  - `Papers.arxiv_2210_06777.pairStability_C_m_c`: for even `m ≥ 6` and connected twin-free `G`
    of odd regular valency with nontrivial automorphism group, equivalence of pair stability,
    nontrivial instability, and trivial instability of `(G, cycleGraph m)` with those of `G`.
- **Joint witnesses**:
  - `Papers.arxiv_2210_06777.pairStability_K_m_joint_witness`,
    `Papers.arxiv_2210_06777.pairStability_C_m_joint_witnesses`,
    `Papers.arxiv_2210_06777.pairStability_K_m_bipartite_and_trivially_unstable_witnesses`:
    explicit joint witnesses across the stable (both non-bipartite and bipartite), nontrivially
    unstable, and trivially unstable regimes.

## Source correspondence

Anchored to Section 4 of `main.tex` (`arXiv:2210.06777v1`,
lines 354–415):

- Proposition 4.1: `Papers.arxiv_2210_06777.pairStability_K_m_a`,
  `Papers.arxiv_2210_06777.pairStability_K_m_b`.
- Sharpness remarks after Proposition 4.1 (lines 369–370):
  `Papers.arxiv_2210_06777.pairStability_K_m_nonCoprime_remark`,
  `Papers.arxiv_2210_06777.pairStability_K_2_sharpness_general`,
  `Papers.arxiv_2210_06777.pairStability_K_2_sharpness`.
- Conjecture 4.2 and line 380 partial proof:
  `Papers.arxiv_2210_06777.CompleteGraphPairStabilityConjectureFor`,
  `Papers.arxiv_2210_06777.CompleteGraphPairStabilityConjecture`,
  `Papers.arxiv_2210_06777.completeGraphPairStabilityConjectureFor_of_not_isBipartite`.
- Proposition 4.3: `Papers.arxiv_2210_06777.pairStability_C_m_a`,
  `Papers.arxiv_2210_06777.pairStability_C_m_b`, `Papers.arxiv_2210_06777.pairStability_C_m_c`.

See `Papers/arxiv_2210_06777/README.md` (Formalization Notes) for mathematical notes on the source
paper.
-/

public section

namespace Papers.arxiv_2210_06777

open SimpleGraph
open PaperLib.SimpleGraph
open scoped PaperLib.SimpleGraph.SymmGraph

/-! ### 1. Complete-Graph Pairs (`K_m`) and Sharpness Remarks -/

section CompleteGraphApplications

private lemma nontrivial_of_nontrivial_aut {V : Type*} {G : SimpleGraph V}
    (hG : Nontrivial (G ≃g G)) : Nontrivial V := by
  obtain ⟨φ₁, φ₂, hne⟩ := hG
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  exact hne (RelIso.ext fun x ↦ Subsingleton.elim _ _)

private lemma completeGraph_isRegularOfDegree (m : ℕ) :
    (completeGraph (Fin m)).IsRegularOfDegree (m - 1) := by
  intro v
  rw [complete_graph_degree, Fintype.card_fin]

private lemma isStable_completeGraph_fin {m : ℕ} (hm : 3 ≤ m) :
    IsGraphStable (completeGraph (Fin m)) :=
  isStable_completeGraph (Fin m)
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
      by simp [Fin.ext_iff], by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩

private lemma isRegularOfDegree_tensorProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] [(G.tensorProd H).LocallyFinite] {k l : ℕ}
    (hG : G.IsRegularOfDegree k) (hH : H.IsRegularOfDegree l) :
    (G.tensorProd H).IsRegularOfDegree (k * l) := fun ⟨u, w⟩ ↦ by
  have hset : (G.tensorProd H).neighborSet (u, w) = G.neighborSet u ×ˢ H.neighborSet w := by
    ext ⟨a, b⟩
    simp [mem_neighborSet]
  rw [← (G.tensorProd H).ncard_neighborSet, hset, Set.ncard_prod,
    G.ncard_neighborSet, H.ncard_neighborSet, hG u, hH w]

/-- If `3 ≤ m` and `G` is a finite connected twin-free `k`-regular graph with
`Nat.Coprime k (m - 1)` and nontrivial automorphism group, then `(G, completeGraph (Fin m))` is
pair-stable. -/
theorem pairStability_K_m_a {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {m k : ℕ} (hm : 3 ≤ m) (hGk : G.IsRegularOfDegree k) (hcop : Nat.Coprime k (m - 1))
    (hAut : Nontrivial (G ≃g G)) (hGc : G.Connected) (hGtf : G.IsTwinFree) :
    IsPairStable G (completeGraph (Fin m)) := by
  have : NeZero m := ⟨by omega⟩
  have hVnt : Nontrivial V := nontrivial_of_nontrivial_aut hAut
  have hmnt : Nontrivial (Fin m) :=
    nontrivial_of_nontrivial_aut (nontrivial_aut_completeGraph (by omega))
  have hKm_reg : (completeGraph (Fin m)).IsRegularOfDegree (m - 1) :=
    completeGraph_isRegularOfDegree m
  have hKm_conn : (completeGraph (Fin m)).Connected := connected_top
  have hKm_tf : (completeGraph (Fin m)).IsTwinFree := isTwinFree_completeGraph (Fin m)
  have hKm_nb : ¬ (completeGraph (Fin m)).IsBipartite := not_isBipartite_completeGraph hm
  have hKm_stab : IsGraphStable (completeGraph (Fin m)) := isStable_completeGraph_fin hm
  by_cases hGbip : G.IsBipartite
  · have hiff := isPairStable_iff_isStable_of_isRegularOfDegree_coprime_isBipartite
      hKm_reg hGk hcop.symm hKm_conn hGc hKm_tf hGtf hKm_nb hGbip
    exact (isPairStable_comm G (completeGraph (Fin m))).mpr (hiff.mpr hKm_stab)
  · have hAre : G.AreCoprime (completeGraph (Fin m)) :=
      areCoprime_of_isRegularOfDegree_coprime hGk hKm_reg hcop hGc hKm_conn (Or.inl hGbip)
    have hprod_conn : (G.tensorProd (completeGraph (Fin m))).Connected :=
      tensorProd_connected_of_not_isBipartite hGc hKm_conn (Or.inl hGbip)
    have hprod_nb : ¬ (G.tensorProd (completeGraph (Fin m))).IsBipartite :=
      (tensorProd_not_isBipartite_iff G (completeGraph (Fin m))).mpr ⟨hGbip, hKm_nb⟩
    have hprod_tf : (G.tensorProd (completeGraph (Fin m))).IsTwinFree :=
      tensorProd_isTwinFree_of_isTwinFree hGtf hKm_tf
        hGc.neighborSet_nonempty hKm_conn.neighborSet_nonempty
    exact isPairStable_of_connected_not_isBipartite_isTwinFree hAre hprod_conn hprod_nb hprod_tf

/-- If `3 ≤ m` and `G` is a finite `k`-regular graph with `Nat.Coprime k (m - 1)` and nontrivial
automorphism group that is disconnected or not twin-free, then `(G, completeGraph (Fin m))` is
trivially unstable. -/
theorem pairStability_K_m_b {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {m k : ℕ} (hm : 3 ≤ m) (hGk : G.IsRegularOfDegree k) (hcop : Nat.Coprime k (m - 1))
    (hAut : Nontrivial (G ≃g G)) (hbad : ¬ G.Connected ∨ ¬ G.IsTwinFree) :
    IsTriviallyUnstable G (completeGraph (Fin m)) := by
  have hKmAut : Nontrivial (completeGraph (Fin m) ≃g completeGraph (Fin m)) :=
    nontrivial_aut_completeGraph (by omega)
  have : Nontrivial (Fin m) := nontrivial_of_nontrivial_aut hKmAut
  have hns : ¬ IsPairStable G (completeGraph (Fin m)) := fun hstab ↦ by
    rcases hbad with hnc | hntf
    · exact hnc (connected_of_isPairStable hstab hAut hKmAut).1
    · exact hntf (isTwinFree_left_of_isPairStable hstab)
  have hnnu : ¬ IsNontriviallyUnstable G (completeGraph (Fin m)) :=
    not_isNontriviallyUnstable_of_not_isBipartite_or_isStable hGk
      (completeGraph_isRegularOfDegree m) hcop
      (Or.inr (Or.inr (not_isBipartite_completeGraph hm)))
      (Or.inr (isStable_completeGraph_fin hm))
  exact isTriviallyUnstable_iff.mpr ⟨hns, hnnu⟩

/-- Sharpness of the coprime-valency hypothesis for `completeGraph (Fin m)`: for every `m ≥ 3`,
`G := (completeGraph (Fin m)).tensorProd (completeGraph (Fin 2))` is connected, twin-free, and
`(m - 1)`-regular with nontrivial automorphism group, yet not coprime to `completeGraph (Fin m)`
and trivially unstable with `completeGraph (Fin m)`. -/
theorem pairStability_K_m_nonCoprime_remark {m : ℕ} (hm : 3 ≤ m) :
    let G := (completeGraph (Fin m)).tensorProd (completeGraph (Fin 2))
    G.Connected ∧ G.IsTwinFree ∧ G.IsRegularOfDegree (m - 1) ∧ Nontrivial (G ≃g G) ∧
      ¬ G.AreCoprime (completeGraph (Fin m)) ∧
      IsTriviallyUnstable G (completeGraph (Fin m)) := by
  dsimp only
  have : NeZero m := ⟨by omega⟩
  have hmnt : Nontrivial (Fin m) :=
    nontrivial_of_nontrivial_aut (nontrivial_aut_completeGraph (by omega))
  have hKm_conn : (completeGraph (Fin m)).Connected := connected_top
  have hK2_conn : (completeGraph (Fin 2)).Connected := connected_top
  have hGc : ((completeGraph (Fin m)).tensorProd (completeGraph (Fin 2))).Connected :=
    tensorProd_connected_of_not_isBipartite hKm_conn hK2_conn
      (Or.inl (not_isBipartite_completeGraph hm))
  have hGtf : ((completeGraph (Fin m)).tensorProd (completeGraph (Fin 2))).IsTwinFree :=
    tensorProd_isTwinFree_of_isTwinFree (isTwinFree_completeGraph (Fin m))
      (isTwinFree_completeGraph (Fin 2))
      hKm_conn.neighborSet_nonempty hK2_conn.neighborSet_nonempty
  have hGreg :
      ((completeGraph (Fin m)).tensorProd (completeGraph (Fin 2))).IsRegularOfDegree (m - 1) := by
    simpa using isRegularOfDegree_tensorProd
      (completeGraph_isRegularOfDegree m) (completeGraph_isRegularOfDegree 2)
  have hGaut :
      Nontrivial (((completeGraph (Fin m)).tensorProd (completeGraph (Fin 2))) ≃g
        ((completeGraph (Fin m)).tensorProd (completeGraph (Fin 2)))) := by
    refine ⟨Iso.tensorProdCongr (1 : completeGraph (Fin m) ≃g _)
      (Iso.completeGraph (Equiv.swap (0 : Fin 2) 1)), 1, fun h ↦ ?_⟩
    have h0 : Equiv.swap (0 : Fin 2) 1 0 = 0 :=
      congrArg Prod.snd (DFunLike.congr_fun h (⟨0, by omega⟩, (0 : Fin 2)))
    exact absurd h0 (by decide)
  have hncop :
      ¬ ((completeGraph (Fin m)).tensorProd (completeGraph (Fin 2))).AreCoprime
          (completeGraph (Fin m)) := by
    have eG :
        ofSimpleGraph ((completeGraph (Fin m)).tensorProd (completeGraph (Fin 2))) ≃sg
          (ofSimpleGraph (completeGraph (Fin 2))).tensorProd
            (ofSimpleGraph (completeGraph (Fin m))) := by
      rw [← ofSimpleGraph_tensorProd]
      exact isoOfSimpleGraphIso Iso.tensorProdComm
    have eH :
        ofSimpleGraph (completeGraph (Fin m)) ≃sg
          SymmGraph.unitLoop.tensorProd (ofSimpleGraph (completeGraph (Fin m))) :=
      (SymmGraph.unitLoopTensorProdIso (ofSimpleGraph (completeGraph (Fin m)))).symm
    exact not_areCoprime_of_factor eG eH
  have hGtu :
      IsTriviallyUnstable ((completeGraph (Fin m)).tensorProd (completeGraph (Fin 2)))
        (completeGraph (Fin m)) := by
    have hns :
        ¬ IsPairStable ((completeGraph (Fin m)).tensorProd (completeGraph (Fin 2)))
            (completeGraph (Fin m)) := fun hstab ↦
      hncop (areCoprime_of_isPairStable hstab)
    have hnnu :
        ¬ IsNontriviallyUnstable ((completeGraph (Fin m)).tensorProd (completeGraph (Fin 2)))
            (completeGraph (Fin m)) := fun hnu ↦
      hncop ((isNontriviallyUnstable_iff).mp hnu).2.2.2.1
    exact isTriviallyUnstable_iff.mpr ⟨hns, hnnu⟩
  exact ⟨hGc, hGtf, hGreg, hGaut, hncop, hGtu⟩

/-- General sharpness of the `3 ≤ m` hypothesis for complete-graph pair stability: any
nontrivially unstable graph `G` with nontrivial automorphism group satisfies every hypothesis of
Proposition 4.1 when `m = 2`, yet `(G, completeGraph (Fin 2))` is neither pair-stable nor
trivially unstable. -/
theorem pairStability_K_2_sharpness_general {V : Type*} {G : SimpleGraph V}
    (hAut : Nontrivial (G ≃g G)) (hnu : IsGraphNontriviallyUnstable G) :
    (∀ k : ℕ, Nat.Coprime k (2 - 1)) ∧ G.Connected ∧ G.IsTwinFree ∧ Nontrivial (G ≃g G) ∧
      ¬ IsPairStable G (completeGraph (Fin 2)) ∧
      ¬ IsTriviallyUnstable G (completeGraph (Fin 2)) := by
  obtain ⟨hns, hGc, hGtf, _⟩ := isGraphNontriviallyUnstable_iff.mp hnu
  have hpair_ns : ¬ IsPairStable G (completeGraph (Fin 2)) := fun hstab ↦
    hns ((pairStability_graph_iff_k2 G).mpr hstab)
  have hpair_nu : IsNontriviallyUnstable G (completeGraph (Fin 2)) :=
    (pairStability_nontrivial_trivial_k2_iff G).1.mpr hnu
  have hpair_ntu : ¬ IsTriviallyUnstable G (completeGraph (Fin 2)) := fun htu ↦
    (isTriviallyUnstable_iff.mp htu).2 hpair_nu
  exact ⟨Nat.coprime_one_right, hGc, hGtf, hAut, hpair_ns, hpair_ntu⟩

/-- Sharpness of the `3 ≤ m` hypothesis for complete-graph pair stability: `fin12Circulant` is
connected, twin-free, and `5`-regular with `Nat.Coprime 5 (2 - 1)` and nontrivial automorphism
group, yet `(fin12Circulant, completeGraph (Fin 2))` is not pair-stable. -/
theorem pairStability_K_2_sharpness :
    fin12Circulant.Connected ∧ fin12Circulant.IsTwinFree ∧
      fin12Circulant.IsRegularOfDegree 5 ∧ Nat.Coprime 5 (2 - 1) ∧
      Nontrivial (fin12Circulant ≃g fin12Circulant) ∧
      ¬ IsPairStable fin12Circulant (completeGraph (Fin 2)) := by
  obtain ⟨hcop, hc, htf, haut, hns, _⟩ :=
    pairStability_K_2_sharpness_general fin12Circulant_nontrivial_aut
      fin12Circulant_isGraphNontriviallyUnstable
  exact ⟨hc, htf, fin12Circulant_isRegularOfDegree, hcop 5, haut, hns⟩

end CompleteGraphApplications

/-! ### 2. Complete-Graph Pair-Stability Conjecture -/

section CompleteGraphConjecture

/-- Object-wise complete-graph pair-stability conjecture predicate for `m : ℕ` and graph `G`: if
`3 ≤ m`, `G` is coprime to `completeGraph (Fin m)`, `Aut(G)` is nontrivial, and `G` is connected
and twin-free, then `(G, completeGraph (Fin m))` is pair-stable. -/
@[expose] public def CompleteGraphPairStabilityConjectureFor (m : ℕ) {V : Type*}
    (G : SimpleGraph V) : Prop :=
  3 ≤ m → G.AreCoprime (completeGraph (Fin m)) → Nontrivial (G ≃g G) →
    G.Connected → G.IsTwinFree → IsPairStable G (completeGraph (Fin m))

/-- Definitional unfolding of `CompleteGraphPairStabilityConjectureFor`. -/
lemma completeGraphPairStabilityConjectureFor_def (m : ℕ) {V : Type*}
    (G : SimpleGraph V) :
    CompleteGraphPairStabilityConjectureFor m G =
      (3 ≤ m → G.AreCoprime (completeGraph (Fin m)) → Nontrivial (G ≃g G) →
        G.Connected → G.IsTwinFree → IsPairStable G (completeGraph (Fin m))) := rfl

/-- Characterization of `CompleteGraphPairStabilityConjectureFor`. -/
@[simp, grind =]
theorem completeGraphPairStabilityConjectureFor_iff {m : ℕ} {V : Type*}
    {G : SimpleGraph V} :
    CompleteGraphPairStabilityConjectureFor m G ↔
      (3 ≤ m → G.AreCoprime (completeGraph (Fin m)) → Nontrivial (G ≃g G) →
        G.Connected → G.IsTwinFree → IsPairStable G (completeGraph (Fin m))) := Iff.rfl

/-- Global complete-graph pair-stability conjecture: `CompleteGraphPairStabilityConjectureFor m G`
holds for every `m, n : ℕ` and every finite simple graph `G : SimpleGraph (Fin n)`. -/
@[expose] public def CompleteGraphPairStabilityConjecture : Prop :=
  ∀ (m n : ℕ) (G : SimpleGraph (Fin n)), CompleteGraphPairStabilityConjectureFor m G

/-- Definitional unfolding of `CompleteGraphPairStabilityConjecture`. -/
lemma completeGraphPairStabilityConjecture_def :
    CompleteGraphPairStabilityConjecture =
      ∀ (m n : ℕ) (G : SimpleGraph (Fin n)), CompleteGraphPairStabilityConjectureFor m G := rfl

/-- Characterization of `CompleteGraphPairStabilityConjecture`. -/
@[simp, grind =]
theorem completeGraphPairStabilityConjecture_iff :
    CompleteGraphPairStabilityConjecture ↔
      ∀ (m n : ℕ) (G : SimpleGraph (Fin n)), CompleteGraphPairStabilityConjectureFor m G := Iff.rfl

/-- Transfer of `CompleteGraphPairStabilityConjecture` from `SimpleGraph (Fin n)` to any
finite simple graph `G : SimpleGraph V`. -/
theorem CompleteGraphPairStabilityConjecture.completeGraphPairStabilityConjectureFor
    (hconj : CompleteGraphPairStabilityConjecture) {m : ℕ} {V : Type*} [Finite V]
    (G : SimpleGraph V) : CompleteGraphPairStabilityConjectureFor m G := by
  intro hm hcop hAut hGc hGtf
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  let iso : G ≃g G' := (Iso.comap e.symm G).symm
  have hAut' : Nontrivial (G' ≃g G') := by
    obtain ⟨φ₁, φ₂, hne⟩ := hAut
    refine ⟨(iso.symm.trans φ₁).trans iso, (iso.symm.trans φ₂).trans iso, fun h ↦ hne ?_⟩
    ext v
    have hv := DFunLike.congr_fun h (iso v)
    exact iso.injective (by simpa [iso] using hv)
  have hstab' : IsPairStable G' (completeGraph (Fin m)) :=
    hconj m n G' hm ((PaperLib.SimpleGraph.Iso.areCoprime_iff iso Iso.refl).mp hcop) hAut'
      (iso.connected_iff.mp hGc) (iso.isTwinFree_iff.mp hGtf)
  exact (iso.isPairStable_iff Iso.refl).mpr hstab'

/-- Unconditional non-bipartite case of the complete-graph pair-stability conjecture: any finite
non-bipartite graph `G` satisfies `CompleteGraphPairStabilityConjectureFor m G`. -/
theorem completeGraphPairStabilityConjectureFor_of_not_isBipartite {V : Type*} [Finite V]
    {m : ℕ} {G : SimpleGraph V} (hnb : ¬ G.IsBipartite) :
    CompleteGraphPairStabilityConjectureFor m G := by
  intro hm hcop _ hGc hGtf
  have : NeZero m := ⟨by omega⟩
  exact isPairStable_of_factors_not_isBipartite hcop hGc connected_top hGtf
    (isTwinFree_completeGraph (Fin m)) hnb (not_isBipartite_completeGraph hm)

end CompleteGraphConjecture

/-! ### 3. Cycle-Graph Pairs (`C_m`) -/

section CycleGraphApplications

private lemma connected_cycleGraph_of_one_le {m : ℕ} (hm : 1 ≤ m) :
    (cycleGraph m).Connected := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact connected_cycleGraph_add_one

private lemma pairStability_C_m {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {m k : ℕ} (hm : 3 ≤ m) (hGk : G.IsRegularOfDegree k) (hkodd : Odd k)
    (hGc : G.Connected) (hGtf : G.IsTwinFree) (hAut : Nontrivial (G ≃g G)) :
    (Odd m → IsPairStable G (cycleGraph m)) ∧
      (m = 4 → IsTriviallyUnstable G (cycleGraph 4)) ∧
      (6 ≤ m → Even m →
        (IsPairStable G (cycleGraph m) ↔ IsGraphStable G) ∧
          (IsNontriviallyUnstable G (cycleGraph m) ↔ IsGraphNontriviallyUnstable G) ∧
          (IsTriviallyUnstable G (cycleGraph m) ↔ IsGraphTriviallyUnstable G)) := by
  have hVnt : Nontrivial V := nontrivial_of_nontrivial_aut hAut
  have hmnt : Nontrivial (Fin m) :=
    nontrivial_of_nontrivial_aut (nontrivial_aut_cycleGraph hm)
  have hCm_reg : (cycleGraph m).IsRegularOfDegree 2 := isRegularOfDegree_cycleGraph hm
  have hCm_conn : (cycleGraph m).Connected := connected_cycleGraph_of_one_le (by omega)
  have hcop : Nat.Coprime k 2 := Nat.coprime_two_right.mpr hkodd
  refine ⟨fun hmodd ↦ ?_, fun hm4 ↦ ?_, fun hm6 hmeven ↦ ?_⟩
  · have hm4 : m ≠ 4 := fun h4 ↦ by subst h4; exact Nat.not_odd_iff_even.mpr (by decide) hmodd
    have hCm_tf : (cycleGraph m).IsTwinFree := (isTwinFree_cycleGraph_iff hm).mpr hm4
    have hCm_nb : ¬ (cycleGraph m).IsBipartite := fun hb ↦
      Nat.not_even_iff_odd.mpr hmodd ((isBipartite_cycleGraph_iff hm).mp hb)
    have hCm_stab : IsGraphStable (cycleGraph m) := isStable_cycleGraph_odd hm hmodd
    by_cases hGbip : G.IsBipartite
    · have hiff := isPairStable_iff_isStable_of_isRegularOfDegree_coprime_isBipartite
        hCm_reg hGk hcop.symm hCm_conn hGc hCm_tf hGtf hCm_nb hGbip
      exact (isPairStable_comm G (cycleGraph m)).mpr (hiff.mpr hCm_stab)
    · have hAre : G.AreCoprime (cycleGraph m) :=
        areCoprime_of_isRegularOfDegree_coprime hGk hCm_reg hcop hGc hCm_conn (Or.inl hGbip)
      have hprod_conn : (G.tensorProd (cycleGraph m)).Connected :=
        tensorProd_connected_of_not_isBipartite hGc hCm_conn (Or.inl hGbip)
      have hprod_nb : ¬ (G.tensorProd (cycleGraph m)).IsBipartite :=
        (tensorProd_not_isBipartite_iff G (cycleGraph m)).mpr ⟨hGbip, hCm_nb⟩
      have hprod_tf : (G.tensorProd (cycleGraph m)).IsTwinFree :=
        tensorProd_isTwinFree_of_isTwinFree hGtf hCm_tf
          hGc.neighborSet_nonempty hCm_conn.neighborSet_nonempty
      exact isPairStable_of_connected_not_isBipartite_isTwinFree hAre hprod_conn hprod_nb hprod_tf
  · have hC4ntf : ¬ (cycleGraph 4).IsTwinFree := fun htf ↦
      (isTwinFree_cycleGraph_iff (by decide)).mp htf rfl
    have hns : ¬ IsPairStable G (cycleGraph 4) := fun hstab ↦
      hC4ntf (isTwinFree_right_of_isPairStable hstab)
    have hnnu : ¬ IsNontriviallyUnstable G (cycleGraph 4) := fun hnu ↦
      hC4ntf ((isNontriviallyUnstable_iff).mp hnu).2.2.2.2.2.1
    exact isTriviallyUnstable_iff.mpr ⟨hns, hnnu⟩
  · have hCm_tf : (cycleGraph m).IsTwinFree := (isTwinFree_cycleGraph_iff hm).mpr (by omega)
    have hCm_bip : (cycleGraph m).IsBipartite := (isBipartite_cycleGraph_iff hm).mpr hmeven
    have hnu_iff : IsNontriviallyUnstable G (cycleGraph m) ↔ IsGraphNontriviallyUnstable G :=
      isNontriviallyUnstable_iff_of_isBipartite hGk hCm_reg hcop hCm_conn hCm_tf hCm_bip
    have hstab_iff : IsPairStable G (cycleGraph m) ↔ IsGraphStable G := by
      by_cases hGbip : G.IsBipartite
      · have hnot_pair : ¬ IsPairStable G (cycleGraph m) := fun hpair ↦ by
          rcases not_isBipartite_of_isPairStable hpair hAut (nontrivial_aut_cycleGraph hm) with
            hnb | hnb
          · exact hnb hGbip
          · exact hnb hCm_bip
        have hnot_stab : ¬ IsGraphStable G := fun hstab ↦
          (not_subsingleton_iff_nontrivial.mpr hAut)
            (subsingleton_aut_of_isStable_of_isBipartite hGbip hstab)
        exact iff_of_false hnot_pair hnot_stab
      · exact isPairStable_iff_isStable_of_isRegularOfDegree_coprime_isBipartite
          hGk hCm_reg hcop hGc hCm_conn hGtf hCm_tf hGbip hCm_bip
    refine ⟨hstab_iff, hnu_iff, ?_⟩
    rw [isTriviallyUnstable_iff, isGraphTriviallyUnstable_iff, hstab_iff, hnu_iff]

/-- For odd `m ≥ 3` and finite connected twin-free `G` of odd regular valency `k` with nontrivial
automorphism group, `(G, cycleGraph m)` is pair-stable. -/
theorem pairStability_C_m_a {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {m k : ℕ} (hm : 3 ≤ m) (hmodd : Odd m) (hGk : G.IsRegularOfDegree k) (hkodd : Odd k)
    (hGc : G.Connected) (hGtf : G.IsTwinFree) (hAut : Nontrivial (G ≃g G)) :
    IsPairStable G (cycleGraph m) :=
  (pairStability_C_m hm hGk hkodd hGc hGtf hAut).1 hmodd

/-- For any finite connected twin-free `G` of odd regular valency `k` with nontrivial automorphism
group, `(G, cycleGraph 4)` is trivially unstable. -/
theorem pairStability_C_m_b {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hGk : G.IsRegularOfDegree k) (hkodd : Odd k) (hGc : G.Connected)
    (hGtf : G.IsTwinFree) (hAut : Nontrivial (G ≃g G)) :
    IsTriviallyUnstable G (cycleGraph 4) :=
  (pairStability_C_m (by decide) hGk hkodd hGc hGtf hAut).2.1 rfl

/-- For even `m ≥ 6` and finite connected twin-free `G` of odd regular valency `k` with
nontrivial automorphism group, `(G, cycleGraph m)` is pair-stable (respectively nontrivially
unstable, trivially unstable) if and only if `G` is stable (respectively nontrivially unstable,
trivially unstable). -/
theorem pairStability_C_m_c {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {m k : ℕ} (hm : 6 ≤ m) (hmeven : Even m) (hGk : G.IsRegularOfDegree k) (hkodd : Odd k)
    (hGc : G.Connected) (hGtf : G.IsTwinFree) (hAut : Nontrivial (G ≃g G)) :
    (IsPairStable G (cycleGraph m) ↔ IsGraphStable G) ∧
      (IsNontriviallyUnstable G (cycleGraph m) ↔ IsGraphNontriviallyUnstable G) ∧
      (IsTriviallyUnstable G (cycleGraph m) ↔ IsGraphTriviallyUnstable G) :=
  (pairStability_C_m (by omega) hGk hkodd hGc hGtf hAut).2.2 hm hmeven

end CycleGraphApplications

/-! ### 4. Joint Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Joint non-vacuity witness for `pairStability_K_m_a` on `(completeGraph (Fin 4),
completeGraph (Fin 3))` (`m = 3, k = 3`), certifying all hypotheses and pair stability. -/
theorem pairStability_K_m_joint_witness :
    (completeGraph (Fin 4)).IsRegularOfDegree 3 ∧
      Nat.Coprime 3 (3 - 1) ∧
      Nontrivial (completeGraph (Fin 4) ≃g completeGraph (Fin 4)) ∧
      (completeGraph (Fin 4)).Connected ∧
      (completeGraph (Fin 4)).IsTwinFree ∧
      IsPairStable (completeGraph (Fin 4)) (completeGraph (Fin 3)) := by
  have hreg : (completeGraph (Fin 4)).IsRegularOfDegree 3 := completeGraph_isRegularOfDegree 4
  have hcop : Nat.Coprime 3 (3 - 1) := by decide
  have hAut : Nontrivial (completeGraph (Fin 4) ≃g completeGraph (Fin 4)) :=
    nontrivial_aut_completeGraph (by decide)
  have hconn : (completeGraph (Fin 4)).Connected := connected_top
  have htf : (completeGraph (Fin 4)).IsTwinFree := isTwinFree_completeGraph (Fin 4)
  exact ⟨hreg, hcop, hAut, hconn, htf,
    pairStability_K_m_a (by decide) hreg hcop hAut hconn htf⟩

/-- Joint non-vacuity witnesses for `pairStability_C_m_a`, `pairStability_C_m_b`, and both the
unstable and stable regimes of `pairStability_C_m_c`, via `(fin12Circulant, cycleGraph 5)`,
`(fin12Circulant, cycleGraph 4)`, `(fin12Circulant, cycleGraph 6)`, and
`(completeGraph (Fin 4), cycleGraph 6)`. -/
theorem pairStability_C_m_joint_witnesses :
    (fin12Circulant.IsRegularOfDegree 5 ∧ Odd 5 ∧ fin12Circulant.Connected ∧
      fin12Circulant.IsTwinFree ∧ Nontrivial (fin12Circulant ≃g fin12Circulant) ∧
      IsPairStable fin12Circulant (cycleGraph 5) ∧
      IsTriviallyUnstable fin12Circulant (cycleGraph 4) ∧
      IsNontriviallyUnstable fin12Circulant (cycleGraph 6) ∧
      IsGraphNontriviallyUnstable fin12Circulant) ∧
    ((completeGraph (Fin 4)).IsRegularOfDegree 3 ∧ Odd 3 ∧
      (completeGraph (Fin 4)).Connected ∧ (completeGraph (Fin 4)).IsTwinFree ∧
      Nontrivial (completeGraph (Fin 4) ≃g completeGraph (Fin 4)) ∧
      IsPairStable (completeGraph (Fin 4)) (cycleGraph 6) ∧
      IsGraphStable (completeGraph (Fin 4))) := by
  have h12_reg := fin12Circulant_isRegularOfDegree
  have h12_conn := fin12Circulant_connected
  have h12_tf := fin12Circulant_isTwinFree
  have h12_aut := fin12Circulant_nontrivial_aut
  have h12_nu := fin12Circulant_isGraphNontriviallyUnstable
  have h12_c5 := pairStability_C_m_a (by decide) (by decide : Odd 5) h12_reg (by decide : Odd 5)
    h12_conn h12_tf h12_aut
  have h12_c4 := pairStability_C_m_b h12_reg (by decide : Odd 5) h12_conn h12_tf h12_aut
  have h12_c6_eqv := pairStability_C_m_c (by decide : 6 ≤ 6) (by decide : Even 6)
    h12_reg (by decide : Odd 5) h12_conn h12_tf h12_aut
  have h4_reg : (completeGraph (Fin 4)).IsRegularOfDegree 3 := completeGraph_isRegularOfDegree 4
  have h4_conn : (completeGraph (Fin 4)).Connected := connected_top
  have h4_tf : (completeGraph (Fin 4)).IsTwinFree := isTwinFree_completeGraph (Fin 4)
  have h4_aut : Nontrivial (completeGraph (Fin 4) ≃g completeGraph (Fin 4)) :=
    nontrivial_aut_completeGraph (by decide)
  have h4_c6_eqv := pairStability_C_m_c (by decide : 6 ≤ 6) (by decide : Even 6)
    h4_reg (by decide : Odd 3) h4_conn h4_tf h4_aut
  exact ⟨⟨h12_reg, by decide, h12_conn, h12_tf, h12_aut, h12_c5, h12_c4,
      h12_c6_eqv.2.1.mpr h12_nu, h12_nu⟩,
    ⟨h4_reg, by decide, h4_conn, h4_tf, h4_aut,
      h4_c6_eqv.1.mpr isStable_completeGraph_fin_four, isStable_completeGraph_fin_four⟩⟩

/-- Bipartite and trivially-unstable joint witnesses:
`(completeGraph (Fin 2), completeGraph (Fin 3))` exercises the bipartite branch of
`pairStability_K_m_a`, `(cycleGraph 4, completeGraph (Fin 4))` exercises the `R`-thick branch of
`pairStability_K_m_b`, and `(completeGraph (Fin 2), cycleGraph 6)` exercises the bipartite
trivially-unstable regime of `pairStability_C_m_c`. -/
theorem pairStability_K_m_bipartite_and_trivially_unstable_witnesses :
    ((completeGraph (Fin 2)).IsBipartite ∧
      (completeGraph (Fin 2)).IsRegularOfDegree 1 ∧
      Nat.Coprime 1 (3 - 1) ∧
      Nontrivial (completeGraph (Fin 2) ≃g completeGraph (Fin 2)) ∧
      (completeGraph (Fin 2)).Connected ∧
      (completeGraph (Fin 2)).IsTwinFree ∧
      IsPairStable (completeGraph (Fin 2)) (completeGraph (Fin 3))) ∧
    ((cycleGraph 4).IsRegularOfDegree 2 ∧
      Nat.Coprime 2 (4 - 1) ∧
      Nontrivial (cycleGraph 4 ≃g cycleGraph 4) ∧
      ¬ (cycleGraph 4).IsTwinFree ∧
      IsTriviallyUnstable (cycleGraph 4) (completeGraph (Fin 4))) ∧
    (IsTriviallyUnstable (completeGraph (Fin 2)) (cycleGraph 6) ∧
      IsGraphTriviallyUnstable (completeGraph (Fin 2))) := by
  have hK2_bip : (completeGraph (Fin 2)).IsBipartite := ⟨Coloring.mk id fun h ↦ h⟩
  have hK2_reg : (completeGraph (Fin 2)).IsRegularOfDegree 1 := completeGraph_isRegularOfDegree 2
  have hK2_aut : Nontrivial (completeGraph (Fin 2) ≃g completeGraph (Fin 2)) :=
    nontrivial_aut_completeGraph le_rfl
  have hK2_conn : (completeGraph (Fin 2)).Connected := connected_top
  have hK2_tf : (completeGraph (Fin 2)).IsTwinFree := isTwinFree_completeGraph (Fin 2)
  have hK2_K3 := pairStability_K_m_a (m := 3) (by decide) hK2_reg (by decide)
    hK2_aut hK2_conn hK2_tf
  have hC4_reg : (cycleGraph 4).IsRegularOfDegree 2 := isRegularOfDegree_cycleGraph (by decide)
  have hC4_aut : Nontrivial (cycleGraph 4 ≃g cycleGraph 4) := nontrivial_aut_cycleGraph (by decide)
  have hC4_ntf : ¬ (cycleGraph 4).IsTwinFree := fun htf ↦
    (isTwinFree_cycleGraph_iff (by decide)).mp htf rfl
  have hC4_K4 := pairStability_K_m_b (m := 4) (by decide) hC4_reg (by decide)
    hC4_aut (Or.inr hC4_ntf)
  have hK2_C6_eqv := pairStability_C_m_c (by decide : 6 ≤ 6) (by decide : Even 6)
    hK2_reg (by decide : Odd 1) hK2_conn hK2_tf hK2_aut
  have hK2_gtu : IsGraphTriviallyUnstable (completeGraph (Fin 2)) :=
    isGraphTriviallyUnstable_iff.mpr
      ⟨not_isStable_completeGraph_fin_two, fun hnu ↦
        (isGraphNontriviallyUnstable_iff.mp hnu).2.2.2 hK2_bip⟩
  exact ⟨⟨hK2_bip, hK2_reg, by decide, hK2_aut, hK2_conn, hK2_tf, hK2_K3⟩,
    ⟨hC4_reg, by decide, hC4_aut, hC4_ntf, hC4_K4⟩,
    ⟨hK2_C6_eqv.2.2.mpr hK2_gtu, hK2_gtu⟩⟩

end Witnesses

end Papers.arxiv_2210_06777
