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

public import Papers.arxiv_2205_14466.InducedSP
public import Papers.arxiv_2205_14466.LowerBoundsComplete
public import Papers.arxiv_2205_14466.LowerBoundsPath

/-!
# Main Characterization Theorems (`arXiv:2205.14466`)

Formalization of Section 5 (`\label{sec-proof}`) and the main results of Chiba–Furuya
(`arXiv:2205.14466v2`):

* **Theorem 1.1 (`\label{mainthm}`)**: `mainthm_i`, `mainthm_ii`, `mainthm` — characterization of
  finite connected forbidden families satisfying `(P-inspc)` and `(P-inspp)`.
* **Theorem 5.1 (`\label{mainthm-cor}`)**: `mainthm_cor_i`, `mainthm_cor_ii`, `mainthm_cor_iii`,
  `mainthm_cor_iv`, `mainthm_cor` — characterizations of `(P-insc)`, `(P-insp)`, `(P-inpc)`, and
  `(P-inpp)`.
* **Theorem 5.2 (`\label{mainthm-3}`)**: `mainthm_3_i`, `mainthm_3_ii`, `mainthm_3` —
  characterizations of `(P-ispc)` and `(P-ispp)`.
* **Intended-domain non-vacuity and historical v1 note**: `nonvacuity_k33_all_free`,
  `nonvacuity_n4_families`, and `errata_diam_gt_bfsEcc_path3`.

**Axiom scope**: All declarations in this module—including the cover-number characterizations
`mainthm_i`, `mainthm_cor_i`, `mainthm_cor_iii`, `mainthm_3_i` (via
`SimpleGraph.isChiBoundedFor_subdividedStar`), the partition-number characterizations `mainthm_ii`,
`mainthm_cor_ii`, `mainthm_cor_iv`, `mainthm_3_ii`, the bundled theorems `mainthm`, `mainthm_cor`,
`mainthm_3`, and the witnesses `nonvacuity_k33_all_free`, `nonvacuity_n4_families`, and
`errata_diam_gt_bfsEcc_path3`—are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `mainthm_i`, `mainthm_ii`, `mainthm`
* `mainthm_cor_i`, `mainthm_cor_ii`, `mainthm_cor_iii`, `mainthm_cor_iv`, `mainthm_cor`
* `mainthm_3_i`, `mainthm_3_ii`, `mainthm_3`
* `nonvacuity_k33_all_free`, `nonvacuity_n4_families`, `errata_diam_gt_bfsEcc_path3`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2205.14466v2`):
* `\label{mainthm}`: `mainthm_i`, `mainthm_ii`, `mainthm`.
* `\label{mainthm-cor}`: `mainthm_cor_i`–`mainthm_cor_iv`, `mainthm_cor`.
* `\label{mainthm-3}`: `mainthm_3_i`, `mainthm_3_ii`, `mainthm_3`.

## Formalization notes

* `errata_diam_gt_bfsEcc_path3` verifies on `pathGraph 3` that the proof-step inequality
  `diam(H) ≤ ecc_H(x₀)` stated in `arXiv:2205.14466v1` (resolved in `arXiv:2205.14466v2` via Claim
  3.2) does not hold in general (`bfsEcc (pathGraph 3) 1 = 1 < 2 ≤ (pathGraph 3).diam`). The main
  results are unaffected; `DominationLemma.furuya_domination_le_of_exists_ecc_le` and
  `LayerDecomp.prop_indstar_{one,two}_of_exists_ecc_le` hold directly under bounded eccentricity.
-/

@[expose] public section

namespace Papers.arxiv_2205_14466

open SimpleGraph

/-! ### 1. Necessity Helpers (`"Only If"` Direction) -/

section NecessityHelpers

private lemma exists_mem_isIndContained_of_lt_bound
    {μ : ∀ {V : Type}, [Finite V] → SimpleGraph V → ℕ} {ℋ : Set FinGraph} {c : ℕ}
    (hc : ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.Connected → IsFamilyFree G ℋ → μ G ≤ c)
    {W : Type} [Finite W] {G : SimpleGraph W} (hGconn : G.Connected) (hμ : c + 1 ≤ μ G) :
    ∃ H ∈ ℋ, H.2 ⊴ G := by
  by_cases hfree : IsFamilyFree G ℋ
  · exact absurd (hc W G hGconn hfree) (by omega)
  · simp only [isFamilyFree_iff, not_forall] at hfree
    obtain ⟨H, hH, hnot⟩ := hfree
    rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at hnot
    exact ⟨H, hH, hnot⟩

private lemma exists_mem_isIndContained_complete {ℋ : Set FinGraph} {c n : ℕ}
    {μ : ∀ {V : Type}, [Finite V] → SimpleGraph V → ℕ}
    (hc : ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.Connected → IsFamilyFree G ℋ → μ G ≤ c)
    (hμ : ∀ (V : Type) [Finite V] (G : SimpleGraph V), inspc G ≤ μ G)
    (hn : 4 ≤ n) (hcn : 2 * c + 1 ≤ n) :
    ∃ H ∈ ℋ, H.2 ⊴ (FinGraph.complete n).2 := by
  have hge : c + 1 ≤ μ (⊤ : SimpleGraph (Fin n)) := by
    have h1 := inspc_complete (n := n) (by omega)
    have h2 := hμ (Fin n) ⊤
    omega
  exact exists_mem_isIndContained_of_lt_bound hc (FinGraph.connected_complete (by omega)) hge

private lemma exists_mem_isIndContained_subdividedStarOne {ℋ : Set FinGraph} {c n : ℕ}
    {μ : ∀ {V : Type}, [Finite V] → SimpleGraph V → ℕ}
    (hc : ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.Connected → IsFamilyFree G ℋ → μ G ≤ c)
    (hμ : ∀ (V : Type) [Finite V] (G : SimpleGraph V), inspc G ≤ μ G)
    (hn : 4 ≤ n) (hcn : 2 * c + 1 ≤ n) :
    ∃ H ∈ ℋ, H.2 ⊴ (FinGraph.subdividedStarOne n).2 := by
  have hge : c + 1 ≤ μ (subdividedStarOneGraph n) := by
    have h1 := inspc_subdividedStarOneGraph (n := n) (by omega)
    have h2 := hμ _ (subdividedStarOneGraph n)
    omega
  obtain ⟨H, hH, hsub⟩ :=
    exists_mem_isIndContained_of_lt_bound hc (connected_subdividedStarOneGraph n) hge
  exact ⟨H, hH, hsub.trans ⟨(FinGraph.isoSubdividedStarOne n).symm.toEmbedding⟩⟩

private lemma exists_mem_isIndContained_triangleStar {ℋ : Set FinGraph} {c n : ℕ}
    {μ : ∀ {V : Type}, [Finite V] → SimpleGraph V → ℕ}
    (hc : ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.Connected → IsFamilyFree G ℋ → μ G ≤ c)
    (hμ : ∀ (V : Type) [Finite V] (G : SimpleGraph V), inspp G ≤ μ G)
    (hn : 4 ≤ n) (hcn : c ≤ n) :
    ∃ H ∈ ℋ, H.2 ⊴ (FinGraph.triangleStar n).2 := by
  have hge : c + 1 ≤ μ (triangleStarGraph n) := by
    have h1 := inspp_triangleStarGraph (n := n) (by omega)
    have h2 := hμ _ (triangleStarGraph n)
    omega
  obtain ⟨H, hH, hsub⟩ :=
    exists_mem_isIndContained_of_lt_bound hc (connected_triangleStarGraph n) hge
  exact ⟨H, hH, hsub.trans ⟨(FinGraph.isoTriangleStar n).symm.toEmbedding⟩⟩

private lemma exists_mem_isIndContained_star {ℋ : Set FinGraph} {c n : ℕ}
    {μ : ∀ {V : Type}, [Finite V] → SimpleGraph V → ℕ}
    (hc : ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.Connected → IsFamilyFree G ℋ → μ G ≤ c)
    (hμ : ∀ (V : Type) [Finite V] (G : SimpleGraph V), inpc G ≤ μ G)
    (hn : 4 ≤ n) (hcn : 2 * c + 1 ≤ n) :
    ∃ H ∈ ℋ, H.2 ⊴ (FinGraph.star n).2 := by
  have hge : c + 1 ≤ μ (optionStarGraph n) := by
    have h1 := inpc_optionStarGraph (n := n) (by omega)
    have h2 := hμ _ (optionStarGraph n)
    omega
  obtain ⟨H, hH, hsub⟩ :=
    exists_mem_isIndContained_of_lt_bound hc
      ((FinGraph.starIsoOptionStarGraph n).connected_iff.mp (FinGraph.connected_star n)) hge
  exact ⟨H, hH, hsub.trans ⟨(FinGraph.starIsoOptionStarGraph n).symm.toEmbedding⟩⟩

private lemma exists_mem_isIndContained_path {ℋ : Set FinGraph} {c n : ℕ}
    {μ : ∀ {V : Type}, [Finite V] → SimpleGraph V → ℕ}
    (hc : ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.Connected → IsFamilyFree G ℋ → μ G ≤ c)
    (hμ : ∀ (V : Type) [Finite V] (G : SimpleGraph V), insc G ≤ μ G)
    (hn : 4 ≤ n) (hcn : 3 * c + 1 ≤ n) :
    ∃ H ∈ ℋ, H.2 ⊴ (FinGraph.path n).2 := by
  have hge : c + 1 ≤ μ (pathGraph n) := by
    have h1 := insc_pathGraph (n := n) (by omega)
    have h2 := hμ _ (pathGraph n)
    omega
  exact exists_mem_isIndContained_of_lt_bound hc (FinGraph.connected_path (by omega)) hge

private lemma exists_mem_isIndContained_graphF1 {ℋ : Set FinGraph} {c n : ℕ}
    {μ : ∀ {V : Type}, [Finite V] → SimpleGraph V → ℕ}
    (hconn : ∀ H ∈ ℋ, H.Connected) (hord : ∀ H ∈ ℋ, H.order ≤ n)
    (hc : ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.Connected → IsFamilyFree G ℋ → μ G ≤ c)
    (hμ : ∀ (V : Type) [Finite V] (G : SimpleGraph V), inspc G ≤ μ G)
    (hn : 4 ≤ n) (hcn : 2 * c + 1 ≤ n) :
    ∃ H ∈ ℋ, H.2 ⊴ (FinGraph.graphF1 n).2 := by
  have hge : c + 1 ≤ μ (graphH1 n n) := by
    have h1 := inspc_graphH1_ge (m := n) (n := n) (by omega) (by omega)
    have h2 := hμ _ (graphH1 n n)
    omega
  obtain ⟨H, hH, hsub⟩ :=
    exists_mem_isIndContained_of_lt_bound hc (connected_graphH1 (by omega) (by omega)) hge
  have hF := isIndContained_graphF1_of_isIndContained_graphH1 (by omega) (hconn H hH)
    ((Nat.card_fin H.1).symm ▸ FinGraph.order_eq H ▸ hord H hH) hsub
  exact ⟨H, hH, hF.trans ⟨(FinGraph.isoGraphF1 n).symm.toEmbedding⟩⟩

private lemma exists_mem_isIndContained_graphF2 {ℋ : Set FinGraph} {c n : ℕ}
    {μ : ∀ {V : Type}, [Finite V] → SimpleGraph V → ℕ}
    (hconn : ∀ H ∈ ℋ, H.Connected) (hord : ∀ H ∈ ℋ, H.order ≤ n)
    (hc : ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.Connected → IsFamilyFree G ℋ → μ G ≤ c)
    (hμ : ∀ (V : Type) [Finite V] (G : SimpleGraph V), inspc G ≤ μ G)
    (hn : 4 ≤ n) (hcn : 2 * c + 1 ≤ n) :
    ∃ H ∈ ℋ, H.2 ⊴ (FinGraph.graphF2 n).2 := by
  have hge : c + 1 ≤ μ (graphH2 n n) := by
    have h1 := inspc_graphH2_ge (m := n) (n := n) (by omega) (by omega)
    have h2 := hμ _ (graphH2 n n)
    omega
  obtain ⟨H, hH, hsub⟩ :=
    exists_mem_isIndContained_of_lt_bound hc (connected_graphH2 (by omega) (by omega)) hge
  have hF := isIndContained_graphF2_of_isIndContained_graphH2 (by omega) (hconn H hH)
    ((Nat.card_fin H.1).symm ▸ FinGraph.order_eq H ▸ hord H hH) hsub
  exact ⟨H, hH, hF.trans ⟨(FinGraph.isoGraphF2 n).symm.toEmbedding⟩⟩

private lemma exists_mem_isIndContained_graphF3 {ℋ : Set FinGraph} {c n : ℕ}
    {μ : ∀ {V : Type}, [Finite V] → SimpleGraph V → ℕ}
    (hconn : ∀ H ∈ ℋ, H.Connected) (hord : ∀ H ∈ ℋ, H.order ≤ n)
    (hc : ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.Connected → IsFamilyFree G ℋ → μ G ≤ c)
    (hμ : ∀ (V : Type) [Finite V] (G : SimpleGraph V), inspc G ≤ μ G)
    (hn : 4 ≤ n) (hcn : c + 1 ≤ n) :
    ∃ H ∈ ℋ, H.2 ⊴ (FinGraph.graphF3 n).2 := by
  have hge : c + 1 ≤ μ (graphH3 n n) := by
    have h1 := inspc_graphH3_ge (m := n) (n := n) (by omega) (by omega)
    have h2 := hμ _ (graphH3 n n)
    omega
  obtain ⟨H, hH, hsub⟩ :=
    exists_mem_isIndContained_of_lt_bound hc (connected_graphH3 (by omega) (by omega)) hge
  have hF := isIndContained_graphF3_of_isIndContained_graphH3 (by omega) (hconn H hH)
    ((Nat.card_fin H.1).symm ▸ FinGraph.order_eq H ▸ hord H hH) hsub
  exact ⟨H, hH, hF.trans ⟨(FinGraph.isoGraphF3 n).symm.toEmbedding⟩⟩

private lemma exists_mem_isIndContained_graphF4 {ℋ : Set FinGraph} {c n : ℕ}
    {μ : ∀ {V : Type}, [Finite V] → SimpleGraph V → ℕ}
    (hconn : ∀ H ∈ ℋ, H.Connected) (hord : ∀ H ∈ ℋ, H.order ≤ n)
    (hc : ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.Connected → IsFamilyFree G ℋ → μ G ≤ c)
    (hμ : ∀ (V : Type) [Finite V] (G : SimpleGraph V), inspp G ≤ μ G)
    (hn : 4 ≤ n) (hcn : c + 1 ≤ n) :
    ∃ H ∈ ℋ, H.2 ⊴ (FinGraph.graphF4 n).2 := by
  have hge : c + 1 ≤ μ (graphH4 n n) := by
    have h1 := inspp_graphH4_ge (m := n) (n := n) (by omega) (by omega)
    have h2 := hμ _ (graphH4 n n)
    omega
  obtain ⟨H, hH, hsub⟩ :=
    exists_mem_isIndContained_of_lt_bound hc (connected_graphH4 (by omega) (by omega)) hge
  have hF := isIndContained_graphF4_of_isIndContained_graphH4 (by omega) (hconn H hH)
    ((Nat.card_fin H.1).symm ▸ FinGraph.order_eq H ▸ hord H hH) hsub
  exact ⟨H, hH, hF.trans ⟨(FinGraph.isoGraphF4 n).symm.toEmbedding⟩⟩

private lemma exists_mem_isIndContained_graphF5 {ℋ : Set FinGraph} {c n : ℕ}
    {μ : ∀ {V : Type}, [Finite V] → SimpleGraph V → ℕ}
    (hconn : ∀ H ∈ ℋ, H.Connected) (hord : ∀ H ∈ ℋ, H.order ≤ n)
    (hc : ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.Connected → IsFamilyFree G ℋ → μ G ≤ c)
    (hμ : ∀ (V : Type) [Finite V] (G : SimpleGraph V), inspp G ≤ μ G)
    (hn : 4 ≤ n) (hcn : c + 1 ≤ n) :
    ∃ H ∈ ℋ, H.2 ⊴ (FinGraph.graphF5 n).2 := by
  have hge : c + 1 ≤ μ (graphH5 n n) := by
    have h1 := inspp_graphH5_ge (m := n) (n := n) (by omega) (by omega)
    have h2 := hμ _ (graphH5 n n)
    omega
  obtain ⟨H, hH, hsub⟩ :=
    exists_mem_isIndContained_of_lt_bound hc (connected_graphH5 (by omega) (by omega)) hge
  have hF := isIndContained_graphF5_of_isIndContained_graphH5 (by omega) (hconn H hH)
    ((Nat.card_fin H.1).symm ▸ FinGraph.order_eq H ▸ hord H hH) hsub
  exact ⟨H, hH, hF.trans ⟨(FinGraph.isoGraphF5 n).symm.toEmbedding⟩⟩

private lemma exists_order_le_witness {ℋ : Set FinGraph} (hfin : ℋ.Finite) (c : ℕ) :
    ∃ n : ℕ, 4 ≤ n ∧ 2 * c + 1 ≤ n ∧ ∀ H ∈ ℋ, H.order ≤ n := by
  classical
  let p : ℕ := hfin.toFinset.sup FinGraph.order
  refine ⟨max p (max (2 * c + 1) 4), le_trans (le_max_right _ _) (le_max_right _ _),
    le_trans (le_max_left _ _) (le_max_right _ _), fun H hH ↦ ?_⟩
  exact (Finset.le_sup (f := FinGraph.order) (hfin.mem_toFinset.mpr hH)).trans (le_max_left _ _)

end NecessityHelpers

/-! ### 2. Theorem 1 (`\label{mainthm}`) -/

section MainTheorem

/-- Theorem 1(i) (`\label{mainthm}` (i)): a finite family `ℋ` of connected graphs satisfies
`(P-inspc)` if and only if `ℋ ≤ {K_n, S^*_n, F^{(1)}_n, F^{(2)}_n, F^{(3)}_n}` for some
integer `n ≥ 4`. -/
theorem mainthm_i (ℋ : Set FinGraph) (hfin : ℋ.Finite) (hconn : ∀ H ∈ ℋ, H.Connected) :
    IsRamseyBoundedFor (fun G ↦ inspc G) ℋ ↔
      ∃ n : ℕ, 4 ≤ n ∧ GraphFamilyLE ℋ
        {FinGraph.complete n, FinGraph.subdividedStarOne n,
          FinGraph.graphF1 n, FinGraph.graphF2 n, FinGraph.graphF3 n} := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨n, hn4, hcn, hord⟩ := exists_order_le_witness hfin c
    refine ⟨n, hn4, fun H₂ hH₂ ↦ ?_⟩
    rcases hH₂ with rfl | rfl | rfl | rfl | rfl
    · exact exists_mem_isIndContained_complete hc (fun _ _ _ ↦ le_rfl) hn4 hcn
    · exact exists_mem_isIndContained_subdividedStarOne hc (fun _ _ _ ↦ le_rfl) hn4 hcn
    · exact exists_mem_isIndContained_graphF1 hconn hord hc (fun _ _ _ ↦ le_rfl) hn4 hcn
    · exact exists_mem_isIndContained_graphF2 hconn hord hc (fun _ _ _ ↦ le_rfl) hn4 hcn
    · exact exists_mem_isIndContained_graphF3 hconn hord hc (fun _ _ _ ↦ le_rfl) hn4 (by omega)
  · rintro ⟨n, hn, hle⟩
    refine IsRamseyBoundedFor.anti_graphFamilyLE hle ⟨cInspc n, fun V _ G hGconn hfree ↦ ?_⟩
    simp only [isFamilyFree_insert, isFamilyFree_singleton,
      isInducedSubgraphFree_finGraph_complete_iff,
      isInducedSubgraphFree_finGraph_subdividedStarOne_iff,
      isInducedSubgraphFree_finGraph_graphF1_iff, isInducedSubgraphFree_finGraph_graphF2_iff,
      isInducedSubgraphFree_finGraph_graphF3_iff] at hfree
    exact mainthm_2_i hn hGconn hfree.1 hfree.2.1 hfree.2.2.1 hfree.2.2.2.1 hfree.2.2.2.2

/-- Theorem 1(ii) (`\label{mainthm}` (ii)): a finite family `ℋ` of connected graphs satisfies
`(P-inspp)` if and only if
`ℋ ≤ {K_n, S^*_n, \tilde{S}_n, F^{(1)}_n, F^{(2)}_n, F^{(4)}_n, F^{(5)}_n}` for some integer
`n ≥ 4` (proved strictly under standard Lean axioms). -/
theorem mainthm_ii (ℋ : Set FinGraph) (hfin : ℋ.Finite) (hconn : ∀ H ∈ ℋ, H.Connected) :
    IsRamseyBoundedFor (fun G ↦ inspp G) ℋ ↔
      ∃ n : ℕ, 4 ≤ n ∧ GraphFamilyLE ℋ
        {FinGraph.complete n, FinGraph.subdividedStarOne n, FinGraph.triangleStar n,
          FinGraph.graphF1 n, FinGraph.graphF2 n, FinGraph.graphF4 n, FinGraph.graphF5 n} := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨n, hn4, hcn, hord⟩ := exists_order_le_witness hfin c
    refine ⟨n, hn4, fun H₂ hH₂ ↦ ?_⟩
    rcases hH₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exists_mem_isIndContained_complete hc (fun _ _ ↦ inspc_le_inspp) hn4 hcn
    · exact exists_mem_isIndContained_subdividedStarOne hc (fun _ _ ↦ inspc_le_inspp) hn4 hcn
    · exact exists_mem_isIndContained_triangleStar hc (fun _ _ _ ↦ le_rfl) hn4 (by omega)
    · exact exists_mem_isIndContained_graphF1 hconn hord hc (fun _ _ ↦ inspc_le_inspp) hn4 hcn
    · exact exists_mem_isIndContained_graphF2 hconn hord hc (fun _ _ ↦ inspc_le_inspp) hn4 hcn
    · exact exists_mem_isIndContained_graphF4 hconn hord hc (fun _ _ _ ↦ le_rfl) hn4 (by omega)
    · exact exists_mem_isIndContained_graphF5 hconn hord hc (fun _ _ _ ↦ le_rfl) hn4 (by omega)
  · rintro ⟨n, hn, hle⟩
    refine IsRamseyBoundedFor.anti_graphFamilyLE hle ⟨cInspp n, fun V _ G hGconn hfree ↦ ?_⟩
    simp only [isFamilyFree_insert, isFamilyFree_singleton,
      isInducedSubgraphFree_finGraph_complete_iff,
      isInducedSubgraphFree_finGraph_subdividedStarOne_iff,
      isInducedSubgraphFree_finGraph_triangleStar_iff,
      isInducedSubgraphFree_finGraph_graphF1_iff, isInducedSubgraphFree_finGraph_graphF2_iff,
      isInducedSubgraphFree_finGraph_graphF4_iff,
      isInducedSubgraphFree_finGraph_graphF5_iff] at hfree
    exact mainthm_2_ii hn hGconn hfree.1 hfree.2.1 hfree.2.2.1 hfree.2.2.2.1
      hfree.2.2.2.2.1 hfree.2.2.2.2.2.1 hfree.2.2.2.2.2.2

/-- Theorem 1 (`\label{mainthm}`): characterization of `(P-inspc)` and `(P-inspp)` for
finite families of connected graphs. -/
theorem mainthm (ℋ : Set FinGraph) (hfin : ℋ.Finite) (hconn : ∀ H ∈ ℋ, H.Connected) :
    (IsRamseyBoundedFor (fun G ↦ inspc G) ℋ ↔
      ∃ n : ℕ, 4 ≤ n ∧ GraphFamilyLE ℋ
        {FinGraph.complete n, FinGraph.subdividedStarOne n,
          FinGraph.graphF1 n, FinGraph.graphF2 n, FinGraph.graphF3 n}) ∧
    (IsRamseyBoundedFor (fun G ↦ inspp G) ℋ ↔
      ∃ n : ℕ, 4 ≤ n ∧ GraphFamilyLE ℋ
        {FinGraph.complete n, FinGraph.subdividedStarOne n, FinGraph.triangleStar n,
          FinGraph.graphF1 n, FinGraph.graphF2 n, FinGraph.graphF4 n, FinGraph.graphF5 n}) :=
  ⟨mainthm_i ℋ hfin hconn, mainthm_ii ℋ hfin hconn⟩

end MainTheorem

/-! ### 3. Theorem 5.1 (`\label{mainthm-cor}`) -/

section Theorem51

/-- Theorem 5.1(i) (`\label{mainthm-cor}` (i)): `(P-insc)` iff `ℋ ≤ {K_n, S^*_n, P_n}` (`4 ≤ n`).
Generalizes the paper statement by not requiring `ℋ` to be finite or its members to be
connected. -/
theorem mainthm_cor_i (ℋ : Set FinGraph) :
    IsRamseyBoundedFor (fun G ↦ insc G) ℋ ↔
      ∃ n : ℕ, 4 ≤ n ∧ GraphFamilyLE ℋ
        {FinGraph.complete n, FinGraph.subdividedStarOne n, FinGraph.path n} := by
  constructor
  · rintro ⟨c, hc⟩
    let n : ℕ := max (3 * c + 1) 4
    have hn4 : 4 ≤ n := le_max_right _ _
    have hcn3 : 3 * c + 1 ≤ n := le_max_left _ _
    have hcn2 : 2 * c + 1 ≤ n := by omega
    refine ⟨n, hn4, fun H₂ hH₂ ↦ ?_⟩
    rcases hH₂ with rfl | rfl | rfl
    · exact exists_mem_isIndContained_complete hc (fun _ _ ↦ inspc_le_insc) hn4 hcn2
    · exact exists_mem_isIndContained_subdividedStarOne hc (fun _ _ ↦ inspc_le_insc) hn4 hcn2
    · exact exists_mem_isIndContained_path hc (fun _ _ _ ↦ le_rfl) hn4 hcn3
  · rintro ⟨n, hn, hle⟩
    refine IsRamseyBoundedFor.anti_graphFamilyLE hle ⟨cInsc n, fun V _ G hGconn hfree ↦ ?_⟩
    simp only [isFamilyFree_insert, isFamilyFree_singleton,
      isInducedSubgraphFree_finGraph_complete_iff,
      isInducedSubgraphFree_finGraph_subdividedStarOne_iff,
      isInducedSubgraphFree_finGraph_path_iff] at hfree
    exact mainthm_star_path_i hn hGconn hfree.1 hfree.2.1 hfree.2.2

/-- Theorem 5.1(ii) (`\label{mainthm-cor}` (ii)): `(P-insp)` iff
`ℋ ≤ {K_n, S^*_n, \tilde{S}_n, P_n}` (`4 ≤ n`), proved strictly under standard Lean axioms.
Generalizes the paper statement by not requiring `ℋ` to be finite or its members to be
connected. -/
theorem mainthm_cor_ii (ℋ : Set FinGraph) :
    IsRamseyBoundedFor (fun G ↦ insp G) ℋ ↔
      ∃ n : ℕ, 4 ≤ n ∧ GraphFamilyLE ℋ
        {FinGraph.complete n, FinGraph.subdividedStarOne n,
          FinGraph.triangleStar n, FinGraph.path n} := by
  constructor
  · rintro ⟨c, hc⟩
    let n : ℕ := max (3 * c + 1) 4
    have hn4 : 4 ≤ n := le_max_right _ _
    have hcn3 : 3 * c + 1 ≤ n := le_max_left _ _
    have hcn2 : 2 * c + 1 ≤ n := by omega
    refine ⟨n, hn4, fun H₂ hH₂ ↦ ?_⟩
    rcases hH₂ with rfl | rfl | rfl | rfl
    · exact exists_mem_isIndContained_complete hc
        (fun _ _ G ↦ (inspc_le_insc G).trans (insc_le_insp G)) hn4 hcn2
    · exact exists_mem_isIndContained_subdividedStarOne hc
        (fun _ _ G ↦ (inspc_le_insc G).trans (insc_le_insp G)) hn4 hcn2
    · exact exists_mem_isIndContained_triangleStar hc (fun _ _ ↦ inspp_le_insp) hn4 (by omega)
    · exact exists_mem_isIndContained_path hc (fun _ _ ↦ insc_le_insp) hn4 hcn3
  · rintro ⟨n, hn, hle⟩
    refine IsRamseyBoundedFor.anti_graphFamilyLE hle ⟨cInsp n, fun V _ G hGconn hfree ↦ ?_⟩
    simp only [isFamilyFree_insert, isFamilyFree_singleton,
      isInducedSubgraphFree_finGraph_complete_iff,
      isInducedSubgraphFree_finGraph_subdividedStarOne_iff,
      isInducedSubgraphFree_finGraph_triangleStar_iff,
      isInducedSubgraphFree_finGraph_path_iff] at hfree
    exact mainthm_star_path_ii hn hGconn hfree.1 hfree.2.1 hfree.2.2.1 hfree.2.2.2

/-- Theorem 5.1(iii) (`\label{mainthm-cor}` (iii)): `(P-inpc)` iff
`ℋ ≤ {K_n, K_{1,n}, F^{(1)}_n, F^{(2)}_n}` (`4 ≤ n`). -/
theorem mainthm_cor_iii (ℋ : Set FinGraph) (hfin : ℋ.Finite) (hconn : ∀ H ∈ ℋ, H.Connected) :
    IsRamseyBoundedFor (fun G ↦ inpc G) ℋ ↔
      ∃ n : ℕ, 4 ≤ n ∧ GraphFamilyLE ℋ
        {FinGraph.complete n, FinGraph.star n, FinGraph.graphF1 n, FinGraph.graphF2 n} := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨n, hn4, hcn, hord⟩ := exists_order_le_witness hfin c
    refine ⟨n, hn4, fun H₂ hH₂ ↦ ?_⟩
    rcases hH₂ with rfl | rfl | rfl | rfl
    · exact exists_mem_isIndContained_complete hc (fun _ _ ↦ inspc_le_inpc) hn4 hcn
    · exact exists_mem_isIndContained_star hc (fun _ _ _ ↦ le_rfl) hn4 hcn
    · exact exists_mem_isIndContained_graphF1 hconn hord hc (fun _ _ ↦ inspc_le_inpc) hn4 hcn
    · exact exists_mem_isIndContained_graphF2 hconn hord hc (fun _ _ ↦ inspc_le_inpc) hn4 hcn
  · rintro ⟨n, hn, hle⟩
    refine IsRamseyBoundedFor.anti_graphFamilyLE hle ⟨cInpc n, fun V _ G hGconn hfree ↦ ?_⟩
    simp only [isFamilyFree_insert, isFamilyFree_singleton,
      isInducedSubgraphFree_finGraph_complete_iff, isInducedSubgraphFree_finGraph_star_iff,
      isInducedSubgraphFree_finGraph_graphF1_iff,
      isInducedSubgraphFree_finGraph_graphF2_iff] at hfree
    exact mainthm_star_path_iii hn hGconn hfree.1 hfree.2.1 hfree.2.2.1 hfree.2.2.2

/-- Theorem 5.1(iv) (`\label{mainthm-cor}` (iv)): `(P-inpp)` iff
`ℋ ≤ {K_n, K_{1,n}, F^{(1)}_n, F^{(2)}_n, F^{(4)}_n, F^{(5)}_n}` (`4 ≤ n`), proved strictly
under standard Lean axioms. -/
theorem mainthm_cor_iv (ℋ : Set FinGraph) (hfin : ℋ.Finite) (hconn : ∀ H ∈ ℋ, H.Connected) :
    IsRamseyBoundedFor (fun G ↦ inpp G) ℋ ↔
      ∃ n : ℕ, 4 ≤ n ∧ GraphFamilyLE ℋ
        {FinGraph.complete n, FinGraph.star n,
          FinGraph.graphF1 n, FinGraph.graphF2 n, FinGraph.graphF4 n, FinGraph.graphF5 n} := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨n, hn4, hcn, hord⟩ := exists_order_le_witness hfin c
    refine ⟨n, hn4, fun H₂ hH₂ ↦ ?_⟩
    rcases hH₂ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact exists_mem_isIndContained_complete hc
        (fun _ _ G ↦ (inspc_le_inpc G).trans (inpc_le_inpp G)) hn4 hcn
    · exact exists_mem_isIndContained_star hc (fun _ _ ↦ inpc_le_inpp) hn4 hcn
    · exact exists_mem_isIndContained_graphF1 hconn hord hc
        (fun _ _ G ↦ (inspc_le_inpc G).trans (inpc_le_inpp G)) hn4 hcn
    · exact exists_mem_isIndContained_graphF2 hconn hord hc
        (fun _ _ G ↦ (inspc_le_inpc G).trans (inpc_le_inpp G)) hn4 hcn
    · exact exists_mem_isIndContained_graphF4 hconn hord hc (fun _ _ ↦ inspp_le_inpp) hn4
        (by omega)
    · exact exists_mem_isIndContained_graphF5 hconn hord hc (fun _ _ ↦ inspp_le_inpp) hn4
        (by omega)
  · rintro ⟨n, hn, hle⟩
    refine IsRamseyBoundedFor.anti_graphFamilyLE hle ⟨cInpp n, fun V _ G hGconn hfree ↦ ?_⟩
    simp only [isFamilyFree_insert, isFamilyFree_singleton,
      isInducedSubgraphFree_finGraph_complete_iff, isInducedSubgraphFree_finGraph_star_iff,
      isInducedSubgraphFree_finGraph_graphF1_iff, isInducedSubgraphFree_finGraph_graphF2_iff,
      isInducedSubgraphFree_finGraph_graphF4_iff,
      isInducedSubgraphFree_finGraph_graphF5_iff] at hfree
    exact mainthm_star_path_iv hn hGconn hfree.1 hfree.2.1 hfree.2.2.1
      hfree.2.2.2.1 hfree.2.2.2.2.1 hfree.2.2.2.2.2

/-- Theorem 5.1 (`\label{mainthm-cor}`): characterizations of `(P-insc)`, `(P-insp)`, `(P-inpc)`,
and `(P-inpp)` for finite families of connected graphs. -/
theorem mainthm_cor (ℋ : Set FinGraph) (hfin : ℋ.Finite) (hconn : ∀ H ∈ ℋ, H.Connected) :
    (IsRamseyBoundedFor (fun G ↦ insc G) ℋ ↔
      ∃ n : ℕ, 4 ≤ n ∧ GraphFamilyLE ℋ
        {FinGraph.complete n, FinGraph.subdividedStarOne n, FinGraph.path n}) ∧
    (IsRamseyBoundedFor (fun G ↦ insp G) ℋ ↔
      ∃ n : ℕ, 4 ≤ n ∧ GraphFamilyLE ℋ
        {FinGraph.complete n, FinGraph.subdividedStarOne n,
          FinGraph.triangleStar n, FinGraph.path n}) ∧
    (IsRamseyBoundedFor (fun G ↦ inpc G) ℋ ↔
      ∃ n : ℕ, 4 ≤ n ∧ GraphFamilyLE ℋ
        {FinGraph.complete n, FinGraph.star n, FinGraph.graphF1 n, FinGraph.graphF2 n}) ∧
    (IsRamseyBoundedFor (fun G ↦ inpp G) ℋ ↔
      ∃ n : ℕ, 4 ≤ n ∧ GraphFamilyLE ℋ
        {FinGraph.complete n, FinGraph.star n,
          FinGraph.graphF1 n, FinGraph.graphF2 n, FinGraph.graphF4 n, FinGraph.graphF5 n}) :=
  ⟨mainthm_cor_i ℋ, mainthm_cor_ii ℋ, mainthm_cor_iii ℋ hfin hconn, mainthm_cor_iv ℋ hfin hconn⟩

end Theorem51

/-! ### 4. Theorem 5.2 (`\label{mainthm-3}`) -/

section Theorem52

/-- Theorem 5.2(i) (`\label{mainthm-3}` (i)): `(P-ispc)` iff
`ℋ ≤ {K_n, K_{1,n}, F^{(1)}_n, F^{(2)}_n}` (`4 ≤ n`). -/
theorem mainthm_3_i (ℋ : Set FinGraph) (hfin : ℋ.Finite) (hconn : ∀ H ∈ ℋ, H.Connected) :
    IsRamseyBoundedFor (fun G ↦ ispc G) ℋ ↔
      ∃ n : ℕ, 4 ≤ n ∧ GraphFamilyLE ℋ
        {FinGraph.complete n, FinGraph.star n, FinGraph.graphF1 n, FinGraph.graphF2 n} := by
  constructor
  · intro h
    exact (mainthm_cor_iii ℋ hfin hconn).mp (h.mono_invariant fun _ _ G ↦ inpc_le_ispc G)
  · rintro ⟨n, hn, hle⟩
    refine IsRamseyBoundedFor.anti_graphFamilyLE hle ⟨cIspc n, fun V _ G hGconn hfree ↦ ?_⟩
    simp only [isFamilyFree_insert, isFamilyFree_singleton,
      isInducedSubgraphFree_finGraph_complete_iff, isInducedSubgraphFree_finGraph_star_iff,
      isInducedSubgraphFree_finGraph_graphF1_iff,
      isInducedSubgraphFree_finGraph_graphF2_iff] at hfree
    exact mainthm_isometric_i hn hGconn hfree.1 hfree.2.1 hfree.2.2.1 hfree.2.2.2

/-- Theorem 5.2(ii) (`\label{mainthm-3}` (ii)): `(P-ispp)` iff
`ℋ ≤ {K_n, K_{1,n}, F^{(1)}_n, F^{(2)}_n, F^{(4)}_n, F^{(5)}_n}` (`4 ≤ n`), proved strictly
under standard Lean axioms. -/
theorem mainthm_3_ii (ℋ : Set FinGraph) (hfin : ℋ.Finite) (hconn : ∀ H ∈ ℋ, H.Connected) :
    IsRamseyBoundedFor (fun G ↦ ispp G) ℋ ↔
      ∃ n : ℕ, 4 ≤ n ∧ GraphFamilyLE ℋ
        {FinGraph.complete n, FinGraph.star n,
          FinGraph.graphF1 n, FinGraph.graphF2 n, FinGraph.graphF4 n, FinGraph.graphF5 n} := by
  constructor
  · intro h
    exact (mainthm_cor_iv ℋ hfin hconn).mp (h.mono_invariant fun _ _ G ↦ inpp_le_ispp G)
  · rintro ⟨n, hn, hle⟩
    refine IsRamseyBoundedFor.anti_graphFamilyLE hle ⟨cIspp n, fun V _ G hGconn hfree ↦ ?_⟩
    simp only [isFamilyFree_insert, isFamilyFree_singleton,
      isInducedSubgraphFree_finGraph_complete_iff, isInducedSubgraphFree_finGraph_star_iff,
      isInducedSubgraphFree_finGraph_graphF1_iff, isInducedSubgraphFree_finGraph_graphF2_iff,
      isInducedSubgraphFree_finGraph_graphF4_iff,
      isInducedSubgraphFree_finGraph_graphF5_iff] at hfree
    exact mainthm_isometric_ii hn hGconn hfree.1 hfree.2.1 hfree.2.2.1
      hfree.2.2.2.1 hfree.2.2.2.2.1 hfree.2.2.2.2.2

/-- Theorem 5.2 (`\label{mainthm-3}`): characterizations of `(P-ispc)` and `(P-ispp)` for finite
families of connected graphs. -/
theorem mainthm_3 (ℋ : Set FinGraph) (hfin : ℋ.Finite) (hconn : ∀ H ∈ ℋ, H.Connected) :
    (IsRamseyBoundedFor (fun G ↦ ispc G) ℋ ↔
      ∃ n : ℕ, 4 ≤ n ∧ GraphFamilyLE ℋ
        {FinGraph.complete n, FinGraph.star n, FinGraph.graphF1 n, FinGraph.graphF2 n}) ∧
    (IsRamseyBoundedFor (fun G ↦ ispp G) ℋ ↔
      ∃ n : ℕ, 4 ≤ n ∧ GraphFamilyLE ℋ
        {FinGraph.complete n, FinGraph.star n,
          FinGraph.graphF1 n, FinGraph.graphF2 n, FinGraph.graphF4 n, FinGraph.graphF5 n}) :=
  ⟨mainthm_3_i ℋ hfin hconn, mainthm_3_ii ℋ hfin hconn⟩

end Theorem52

/-! ### 5. Non-Vacuity Witnesses and Source Discrepancies Verification -/

section NonVacuityAndErrata

private lemma free_of_card_lt {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hlt : Fintype.card V < Fintype.card W) :
    G.IsInducedSubgraphFree H := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have hle := Fintype.card_le_of_injective f f.injective
  omega

/-- Concrete intended-domain witness: the complete bipartite graph $K_{3,3}$ is finite, connected,
and simultaneously `{K_4, S^*_4, \tilde{S}_4, K_{1,4}, P_4, F^{(1)}_4, ..., F^{(5)}_4}`-free. -/
theorem nonvacuity_k33_all_free :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Connected ∧
    IsFamilyFree (completeBipartiteGraph (Fin 3) (Fin 3))
      {FinGraph.complete 4, FinGraph.subdividedStarOne 4, FinGraph.triangleStar 4,
        FinGraph.star 4, FinGraph.path 4, FinGraph.graphF1 4, FinGraph.graphF2 4,
        FinGraph.graphF3 4, FinGraph.graphF4 4, FinGraph.graphF5 4} := by
  let K33 := completeBipartiteGraph (Fin 3) (Fin 3)
  have hconnK33 : K33.Connected := by
    have hreach : ∀ u : Fin 3 ⊕ Fin 3, K33.Reachable (.inl 0) u := by
      rintro (i | j)
      · exact (Adj.reachable (by simp [K33] : K33.Adj (.inl 0) (.inr 0))).trans
          (Adj.reachable (by simp [K33] : K33.Adj (.inr 0) (.inl i)))
      · exact Adj.reachable (by simp [K33])
    exact Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)
  refine ⟨hconnK33, ?_⟩
  simp only [isFamilyFree_insert, isFamilyFree_singleton,
    isInducedSubgraphFree_finGraph_complete_iff,
    isInducedSubgraphFree_finGraph_subdividedStarOne_iff,
    isInducedSubgraphFree_finGraph_triangleStar_iff, isInducedSubgraphFree_finGraph_star_iff,
    isInducedSubgraphFree_finGraph_path_iff, isInducedSubgraphFree_finGraph_graphF1_iff,
    isInducedSubgraphFree_finGraph_graphF2_iff, isInducedSubgraphFree_finGraph_graphF3_iff,
    isInducedSubgraphFree_finGraph_graphF4_iff, isInducedSubgraphFree_finGraph_graphF5_iff]
  have hK4 : K33.CliqueFree 4 := by
    rw [← isInducedSubgraphFree_top_iff_cliqueFree_fin, isInducedSubgraphFree_iff]
    refine ⟨fun f ↦ ?_⟩
    have h01 : K33.Adj (f 0) (f 1) :=
      f.map_rel_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
    have h02 : K33.Adj (f 0) (f 2) :=
      f.map_rel_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 2)
    have h12 : K33.Adj (f 1) (f 2) :=
      f.map_rel_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 2)
    rcases h0 : f 0 with a | a <;> rcases h1 : f 1 with b | b <;> rcases h2 : f 2 with c | c <;>
      simp_all [K33, completeBipartiteGraph]
  have hStar4 : K33.IsInducedSubgraphFree (optionStarGraph 4) := by
    rw [isInducedSubgraphFree_iff]
    refine ⟨fun f ↦ ?_⟩
    have hadj : ∀ i : Fin 4, K33.Adj (f none) (f (some i)) :=
      fun i ↦ f.map_rel_iff.mpr (optionStarGraph_adj_none_some 4 i)
    have hinj : Function.Injective (fun i : Fin 4 ↦ f (some i)) :=
      fun _ _ h ↦ Option.some.inj (f.injective h)
    cases hnone : f none with
    | inl a =>
      let g : Fin 4 → Fin 3 := fun i ↦ match f (some i) with
        | .inl _ => 0
        | .inr b => b
      have hginj : Function.Injective g := fun i j hij ↦ by
        apply hinj
        have hi := hadj i; have hj := hadj j; rw [hnone] at hi hj
        cases hfi : f (some i) with
        | inl x => rw [hfi] at hi; exact False.elim (by simp [K33] at hi)
        | inr bi =>
          cases hfj : f (some j) with
          | inl y => rw [hfj] at hj; exact False.elim (by simp [K33] at hj)
          | inr bj =>
            dsimp only [g] at hij; dsimp only; rw [hfi, hfj] at hij ⊢; exact congrArg Sum.inr hij
      have := Fintype.card_le_of_injective g hginj
      simp at this
    | inr a =>
      let g : Fin 4 → Fin 3 := fun i ↦ match f (some i) with
        | .inl b => b
        | .inr _ => 0
      have hginj : Function.Injective g := fun i j hij ↦ by
        apply hinj
        have hi := hadj i; have hj := hadj j; rw [hnone] at hi hj
        cases hfi : f (some i) with
        | inr x => rw [hfi] at hi; exact False.elim (by simp [K33] at hi)
        | inl bi =>
          cases hfj : f (some j) with
          | inr y => rw [hfj] at hj; exact False.elim (by simp [K33] at hj)
          | inl bj =>
            dsimp only [g] at hij; dsimp only; rw [hfi, hfj] at hij ⊢; exact congrArg Sum.inl hij
      have := Fintype.card_le_of_injective g hginj
      simp at this
  have hP4 : K33.IsInducedSubgraphFree (pathGraph 4) := by
    rw [isInducedSubgraphFree_iff]
    refine ⟨fun f ↦ ?_⟩
    have h01 : K33.Adj (f 0) (f 1) := f.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))
    have h12 : K33.Adj (f 1) (f 2) := f.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))
    have h23 : K33.Adj (f 2) (f 3) := f.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))
    have hn03 : ¬ K33.Adj (f 0) (f 3) := fun h ↦ by
      have := f.map_rel_iff.mp h; simp [pathGraph_adj] at this
    rcases h0 : f 0 with a₀ | a₀ <;> rcases h1 : f 1 with a₁ | a₁ <;>
      rcases h2 : f 2 with a₂ | a₂ <;> rcases h3 : f 3 with a₃ | a₃ <;>
      simp_all [K33, completeBipartiteGraph]
  have hS4 : K33.IsInducedSubgraphFree (subdividedStarOneGraph 4) :=
    free_of_card_lt (by decide : Fintype.card (Fin 3 ⊕ Fin 3) <
      Fintype.card (Option (Fin 4 × Bool)))
  have hT4 : K33.IsInducedSubgraphFree (triangleStarGraph 4) :=
    free_of_card_lt (by decide : Fintype.card (Fin 3 ⊕ Fin 3) <
      Fintype.card (Option (Fin 4 × Bool)))
  have hF1 : K33.IsInducedSubgraphFree (graphF1 4) :=
    hP4.mono_right (pathGraph_isIndContained_graphF1 4)
  have hF2 : K33.IsInducedSubgraphFree (graphF2 4) :=
    hP4.mono_right (pathGraph_isIndContained_graphF2 4)
  have hF3 : K33.IsInducedSubgraphFree (graphF3 4) :=
    hP4.mono_right (pathGraph_isIndContained_graphF3 4)
  have hF4 : K33.IsInducedSubgraphFree (graphF4 4) :=
    hP4.mono_right (pathGraph_isIndContained_graphF4 4)
  have hF5 : K33.IsInducedSubgraphFree (graphF5 4) :=
    hP4.mono_right (pathGraph_isIndContained_graphF5 4)
  exact ⟨hK4, hS4, hT4, hStar4, hP4, hF1, hF2, hF3, hF4, hF5⟩

private lemma four_le_order_of_iso {W : Type} [Fintype W] {G₀ : SimpleGraph W} {H : FinGraph}
    (e : H.2 ≃g G₀) (hle : 4 ≤ Fintype.card W) : 4 ≤ H.order := by
  rw [FinGraph.order_eq, ← Nat.card_fin H.1, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
  exact hle

/-- Non-vacuity check on `n = 4`: the canonical `n = 4` forbidden families of Theorems 1, 5.1, and
5.2 are finite families of connected graphs of order at least `4`, and every member's `IsFamilyFree`
hypotheses are jointly satisfied by `K_{3,3}`. -/
theorem nonvacuity_n4_families :
    let ℱ₁ : Set FinGraph := {FinGraph.complete 4, FinGraph.subdividedStarOne 4,
      FinGraph.graphF1 4, FinGraph.graphF2 4, FinGraph.graphF3 4}
    let ℱ₂ : Set FinGraph := {FinGraph.complete 4, FinGraph.subdividedStarOne 4,
      FinGraph.triangleStar 4, FinGraph.graphF1 4, FinGraph.graphF2 4,
      FinGraph.graphF4 4, FinGraph.graphF5 4}
    ℱ₁.Finite ∧ (∀ H ∈ ℱ₁, H.Connected ∧ 4 ≤ H.order) ∧
    ℱ₂.Finite ∧ (∀ H ∈ ℱ₂, H.Connected ∧ 4 ≤ H.order) ∧
    IsFamilyFree (completeBipartiteGraph (Fin 3) (Fin 3)) ℱ₁ ∧
    IsFamilyFree (completeBipartiteGraph (Fin 3) (Fin 3)) ℱ₂ := by
  intro ℱ₁ ℱ₂
  have hfin₁ : ℱ₁.Finite := by simp [ℱ₁]
  have hfin₂ : ℱ₂.Finite := by simp [ℱ₂]
  have hconn₁ : ∀ H ∈ ℱ₁, H.Connected ∧ 4 ≤ H.order := by
    rintro H (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨FinGraph.connected_complete (by omega), by simp⟩
    · exact ⟨FinGraph.connected_subdividedStarOne 4,
        four_le_order_of_iso (FinGraph.isoSubdividedStarOne 4) (by decide)⟩
    · exact ⟨FinGraph.connected_graphF1 (by omega),
        four_le_order_of_iso (FinGraph.isoGraphF1 4) (by decide)⟩
    · exact ⟨FinGraph.connected_graphF2 (by omega),
        four_le_order_of_iso (FinGraph.isoGraphF2 4) (by decide)⟩
    · exact ⟨FinGraph.connected_graphF3 (by omega),
        four_le_order_of_iso (FinGraph.isoGraphF3 4) (by decide)⟩
  have hconn₂ : ∀ H ∈ ℱ₂, H.Connected ∧ 4 ≤ H.order := by
    rintro H (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨FinGraph.connected_complete (by omega), by simp⟩
    · exact ⟨FinGraph.connected_subdividedStarOne 4,
        four_le_order_of_iso (FinGraph.isoSubdividedStarOne 4) (by decide)⟩
    · exact ⟨FinGraph.connected_triangleStar 4,
        four_le_order_of_iso (FinGraph.isoTriangleStar 4) (by decide)⟩
    · exact ⟨FinGraph.connected_graphF1 (by omega),
        four_le_order_of_iso (FinGraph.isoGraphF1 4) (by decide)⟩
    · exact ⟨FinGraph.connected_graphF2 (by omega),
        four_le_order_of_iso (FinGraph.isoGraphF2 4) (by decide)⟩
    · exact ⟨FinGraph.connected_graphF4 (by omega),
        four_le_order_of_iso (FinGraph.isoGraphF4 4) (by decide)⟩
    · exact ⟨FinGraph.connected_graphF5 (by omega),
        four_le_order_of_iso (FinGraph.isoGraphF5 4) (by decide)⟩
  have hk33 := nonvacuity_k33_all_free.2
  have hfree₁ : IsFamilyFree (completeBipartiteGraph (Fin 3) (Fin 3)) ℱ₁ := by
    refine hk33.mono_left fun H hH ↦ ?_
    rcases hH with rfl | rfl | rfl | rfl | rfl <;> simp
  have hfree₂ : IsFamilyFree (completeBipartiteGraph (Fin 3) (Fin 3)) ℱ₂ := by
    refine hk33.mono_left fun H hH ↦ ?_
    rcases hH with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  exact ⟨hfin₁, hconn₁, hfin₂, hconn₂, hfree₁, hfree₂⟩

/-- Counterexample witnessing that the proof-step inequality `diam(H) ≤ ecc_H(x₀)` cited in
`main.tex` L2271, L4101, and L4133 (`arXiv:2205.14466v1`) does not
hold in general: for the finite connected path graph `pathGraph 3` centered at vertex `1`,
`bfsEcc (pathGraph 3) 1 = 1` whereas `(pathGraph 3).diam ≥ 2`. -/
theorem errata_diam_gt_bfsEcc_path3 :
    (pathGraph 3).Connected ∧
    bfsEcc (pathGraph 3) 1 = 1 ∧
    bfsEcc (pathGraph 3) 1 < (pathGraph 3).diam := by
  have hconn : (pathGraph 3).Connected := connected_pathGraph.mpr (by decide)
  have h01 : (pathGraph 3).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
  have h12 : (pathGraph 3).Adj 1 2 := pathGraph_adj.mpr (Or.inl rfl)
  have h10_dist : (pathGraph 3).dist 1 0 = 1 := dist_eq_one_iff_adj.mpr h01.symm
  have hdist_le : ∀ y : Fin 3, (pathGraph 3).dist 1 y ≤ 1 := fun y ↦ by
    fin_cases y
    · exact h10_dist.le
    · simp
    · exact (dist_eq_one_iff_adj.mpr h12).le
  have hecc_le : bfsEcc (pathGraph 3) 1 ≤ 1 := by
    let _ : Fintype (Fin 3) := Fintype.ofFinite (Fin 3)
    rw [bfsEcc_def]
    exact Finset.sup_le fun y _ ↦ hdist_le y
  have hecc_ge : 1 ≤ bfsEcc (pathGraph 3) 1 := h10_dist ▸ dist_le_bfsEcc (pathGraph 3) 1 0
  have hecc : bfsEcc (pathGraph 3) 1 = 1 := le_antisymm hecc_le hecc_ge
  have h02_dist : (pathGraph 3).dist 0 2 = 2 := by
    have hle : (pathGraph 3).dist 0 2 ≤ 2 :=
      dist_le (Walk.cons h01 (Walk.cons h12 .nil))
    have hne0 : (pathGraph 3).dist 0 2 ≠ 0 :=
      (hconn.dist_eq_zero_iff).ne.mpr (by decide)
    have hne1 : (pathGraph 3).dist 0 2 ≠ 1 := fun h ↦ by
      have hadj : (pathGraph 3).Adj 0 2 := dist_eq_one_iff_adj.mp h
      simp [pathGraph_adj] at hadj
    omega
  have hdiam_ge : 2 ≤ (pathGraph 3).diam :=
    h02_dist ▸ dist_le_diam (connected_iff_ediam_ne_top.mp hconn)
  exact ⟨hconn, hecc, by omega⟩

end NonVacuityAndErrata

end Papers.arxiv_2205_14466
