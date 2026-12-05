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
# Main Theorem: Reduction of Coprime Pair Instability to Graph Instability

Complete formalization of Theorem 1.6 and Section 3 lemmas of Yan-Li Qin, Binzhou Xia, and
Sanming Zhou, *Stability of graph pairs involving vertex-transitive graphs*
(`arXiv:2210.06777v1`, `main.tex`), built directly over the
reusable theory in `PaperLib.Combinatorics.SimpleGraph.PairStability` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2210_06777.pairStability_thm0_repaired`: repaired instability-transfer lemma for
  regular coprime-valency pairs with `H` vertex-transitive under the sharp condition
  `¬ G.IsBipartite ∨ IsGraphStable H`.
* `Papers.arxiv_2210_06777.pairStability_thm0_counterexample`: compiling disproof of the unguarded
  transfer lemma witnessed by `(bipartite18Asymmetric, fin12Circulant)` of degrees `(3, 5)`.
* `Papers.arxiv_2210_06777.pairStability_cvn_a`: `G.tensorProd H` is non-bipartite if and only if
  both `G` and `H` are non-bipartite.
* `Papers.arxiv_2210_06777.pairStability_cvn_b_repaired`: `G.tensorProd H` is twin-free
  (`R`-thin) if and only if both `G` and `H` are twin-free, on nonempty graphs without isolated
  vertices.
* `Papers.arxiv_2210_06777.pairStability_cvn_b_counterexample_nontrivial`: sharpness witness
  (`Fin 2 ⊕ Fin 1` and `Fin 2`) showing isolated vertices can create twins in `G.tensorProd H`
  for nontrivial twin-free factors.
* `Papers.arxiv_2210_06777.pairStability_cvn_b_counterexample_connected`: boundary sharpness
  witness (`Fin 1` and `Fin 2`) showing connected twin-free factors of order `1` and `2` can
  produce twins in `G.tensorProd H`.
* `Papers.arxiv_2210_06777.pairStability_cvn_c_non_bipartite`: Weichsel connectivity of
  `G.tensorProd H` when `G` and `H` are connected on at least `2` vertices and at least one is
  non-bipartite.
* `Papers.arxiv_2210_06777.pairStability_cvn_c_bipartite`: two-component count for
  `G.tensorProd H` when `G` and `H` are connected bipartite graphs on at least `2` vertices.
* `Papers.arxiv_2210_06777.pairStability_thm1_a`: reduction of nontrivial instability of `(G, H)`
  to that of `G` when `G` and `H` are finite regular graphs of coprime valencies and `H` is
  vertex-transitive, connected, twin-free, and bipartite.
* `Papers.arxiv_2210_06777.pairStability_thm1_b_repaired`: repaired exclusion criterion when `H`
  is disconnected, `R`-thick, or non-bipartite, under the sharp condition
  `¬ G.IsBipartite ∨ IsGraphStable H`.
* `Papers.arxiv_2210_06777.pairStability_thm1_b_of_not_connected_or_not_isTwinFree`:
  unconditional exclusion of nontrivial instability whenever `H` is disconnected or `R`-thick.
* `Papers.arxiv_2210_06777.pairStability_thm1_b_sharpness_iff`: exact equivalence
  `¬ IsNontriviallyUnstable G H ↔ ¬ G.IsBipartite ∨ IsGraphStable H` for finite connected twin-free
  coprime-valency regular pairs with `H` vertex-transitive and non-bipartite.
* `Papers.arxiv_2210_06777.pairStability_thm1_b_counterexample`: compiling disproof of the
  unguarded exclusion claim witnessed by `(bipartite18Asymmetric, fin12Circulant)`.
* Joint intended-domain witnesses:
  `Papers.arxiv_2210_06777.pairStability_thm1_a_joint_witness_unstable`,
  `Papers.arxiv_2210_06777.pairStability_thm1_a_joint_witness_stable`,
  `Papers.arxiv_2210_06777.pairStability_thm1_b_repaired_joint_witness`,
  `Papers.arxiv_2210_06777.pairStability_thm1_b_repaired_bipartite_stable_witness`.

## Source correspondence

* `main.tex` (`arXiv:2210.06777v1`):
  * `\label{thm0}` (Lemma 3.1, line 265):
    `Papers.arxiv_2210_06777.pairStability_thm0_repaired`,
    `Papers.arxiv_2210_06777.pairStability_thm0_counterexample`.
  * `\label{cvn}` (Lemma 3.2, line 308):
    `Papers.arxiv_2210_06777.pairStability_cvn_a`,
    `Papers.arxiv_2210_06777.pairStability_cvn_b_repaired`,
    `Papers.arxiv_2210_06777.pairStability_cvn_b_counterexample_nontrivial`,
    `Papers.arxiv_2210_06777.pairStability_cvn_b_counterexample_connected`,
    `Papers.arxiv_2210_06777.pairStability_cvn_c_non_bipartite`,
    `Papers.arxiv_2210_06777.pairStability_cvn_c_bipartite`.
  * `\label{thm1}` (Theorem 1.6, lines 159–165):
    `Papers.arxiv_2210_06777.pairStability_thm1_a`,
    `Papers.arxiv_2210_06777.pairStability_thm1_b_repaired`,
    `Papers.arxiv_2210_06777.pairStability_thm1_b_of_not_connected_or_not_isTwinFree`,
    `Papers.arxiv_2210_06777.pairStability_thm1_b_sharpness_iff`,
    `Papers.arxiv_2210_06777.pairStability_thm1_b_counterexample`, together with the joint
    intended-domain witnesses
    `Papers.arxiv_2210_06777.pairStability_thm1_a_joint_witness_unstable`,
    `Papers.arxiv_2210_06777.pairStability_thm1_a_joint_witness_stable`,
    `Papers.arxiv_2210_06777.pairStability_thm1_b_repaired_joint_witness`, and
    `Papers.arxiv_2210_06777.pairStability_thm1_b_repaired_bipartite_stable_witness`.

## Formalization Notes

Two genuine mathematical obstructions in `main.tex`
(`arXiv:2210.06777v1`) are resolved:

1. **`\label{thm0}` (Lemma 3.1, line 265) and `\label{thm1}`(b) (Theorem 1.6(b), line 163)** (as
   well as the cited `\label{Coprime}`, Lemma 2.6, line 256): when `G` is bipartite and stable while
   `H` is connected, vertex-transitive, `R`-thin, non-bipartite, and unstable of coprime regular
   valency, `(G, H)` is nontrivially unstable even though `G` is stable and `H` is non-bipartite.
   Witnessed by `(bipartite18Asymmetric, fin12Circulant)` of valencies `(3, 5)`
   (`Papers.arxiv_2210_06777.pairStability_thm0_counterexample`,
   `Papers.arxiv_2210_06777.pairStability_thm1_b_counterexample`), and repaired under the sharp
   hypothesis `¬ G.IsBipartite ∨ IsGraphStable H`
   (`Papers.arxiv_2210_06777.pairStability_thm0_repaired`,
   `Papers.arxiv_2210_06777.pairStability_thm1_b_repaired`,
   `Papers.arxiv_2210_06777.pairStability_thm1_b_sharpness_iff`).
2. **`\label{cvn}`(b) (Lemma 3.2(b), line 312, citing `[QXZ2019, Lemma 2.3]`)**: `G.tensorProd H`
   need not be twin-free when either factor has an isolated vertex, even on nontrivial graphs
   (`K_2 ⊕g K_1` and `K_2`,
   `Papers.arxiv_2210_06777.pairStability_cvn_b_counterexample_nontrivial`) or connected graphs
   (`K_1` and `K_2`, `Papers.arxiv_2210_06777.pairStability_cvn_b_counterexample_connected`).
   Twin-freeness equivalence holds for nonempty graphs with no isolated vertices
   (`Papers.arxiv_2210_06777.pairStability_cvn_b_repaired`).
-/

public section

namespace Papers.arxiv_2210_06777

open SimpleGraph
open PaperLib.SimpleGraph
open scoped PaperLib.SimpleGraph.SymmGraph

private lemma nontrivial_of_not_isBipartite_aux {V : Type*} {G : SimpleGraph V}
    (hnb : ¬ G.IsBipartite) : Nontrivial V := by
  by_contra hns
  rw [not_nontrivial_iff_subsingleton] at hns
  exact hnb ⟨Coloring.mk (fun _ ↦ 0) fun {u v} huv ↦
    absurd (Subsingleton.elim u v) huv.ne⟩

private lemma not_isNontriviallyUnstable_of_not_isBipartite_vt {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite] {k l : ℕ}
    (hGk : G.IsRegularOfDegree k) (hHl : H.IsRegularOfDegree l) (hcop : Nat.Coprime k l)
    (hHvt : H.IsVertexTransitive) (hHnb : ¬ H.IsBipartite)
    (hrep : ¬ G.IsBipartite ∨ IsGraphStable H) :
    ¬ IsNontriviallyUnstable G H := by
  intro hnu
  obtain ⟨hns, hGc, hHc, hcopG, hGtf, hHtf, _⟩ := isNontriviallyUnstable_iff.mp hnu
  have hnot : ¬ G.IsBipartite → False := fun hGnb ↦ by
    have hVnt : Nontrivial V := nontrivial_of_not_isBipartite_aux hGnb
    have hWnt : Nontrivial W := nontrivial_of_not_isBipartite_aux hHnb
    have hGne : ∀ v : V, (G.neighborSet v).Nonempty := hGc.neighborSet_nonempty
    obtain ⟨w₀⟩ := hHc.nonempty
    obtain ⟨w₁, hw₀₁⟩ := hHc.neighborSet_nonempty w₀
    have hHne : ∀ w : W, (H.neighborSet w).Nonempty := fun w ↦ by
      obtain ⟨φ, rfl⟩ := hHvt w₀ w
      exact ⟨φ w₁, φ.map_rel_iff.mpr hw₀₁⟩
    exact hns (isPairStable_of_connected_not_isBipartite_isTwinFree hcopG
      (tensorProd_connected_of_not_isBipartite hGc hHc (Or.inl hGnb))
      ((tensorProd_not_isBipartite_iff G H).mpr ⟨hGnb, hHnb⟩)
      ((tensorProd_isTwinFree_iff hGne hHne).mpr ⟨hGtf, hHtf⟩))
  rcases hrep with hGnb | hHstab
  · exact hnot hGnb
  · by_cases hG : G.IsBipartite
    · have hiff := isPairStable_iff_isStable_of_isRegularOfDegree_coprime_isBipartite
        hHl hGk hcop.symm hHc hGc hHtf hGtf hHnb hG
      exact hns ((isPairStable_comm G H).mpr (hiff.mpr hHstab))
    · exact hnot hG

/-! ### 1. Instability Transfer for Coprime Pairs -/

section InstabilityTransfer

/-- Repaired instability-transfer criterion: for finite regular graphs `G` (of degree `k`) and `H`
(of degree `l`) with `Nat.Coprime k l`, `H` vertex-transitive, and
`¬ G.IsBipartite ∨ IsGraphStable H`, if `(G, H)` is nontrivially unstable then `G` is unstable. -/
theorem pairStability_thm0_repaired {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite] {k l : ℕ}
    (hGk : G.IsRegularOfDegree k) (hHl : H.IsRegularOfDegree l) (hcop : Nat.Coprime k l)
    (hHvt : H.IsVertexTransitive) (hrep : ¬ G.IsBipartite ∨ IsGraphStable H)
    (hnu : IsNontriviallyUnstable G H) : ¬ IsGraphStable G := by
  obtain ⟨hns, hGc, hHc, _, hGtf, hHtf, hnb⟩ := isNontriviallyUnstable_iff.mp hnu
  by_cases hH : H.IsBipartite
  · have hGnb : ¬ G.IsBipartite := hnb.resolve_right (not_not.mpr hH)
    have hiff := isPairStable_iff_isStable_of_isRegularOfDegree_coprime_isBipartite
      hGk hHl hcop hGc hHc hGtf hHtf hGnb hH
    exact fun hstab ↦ hns (hiff.mpr hstab)
  · exact absurd hnu (not_isNontriviallyUnstable_of_not_isBipartite_vt
      hGk hHl hcop hHvt hH hrep)

/-- Counterexample showing that without `¬ G.IsBipartite ∨ IsGraphStable H`, a nontrivially unstable
pair `(G, H)` of finite regular graphs of coprime degrees with `H` vertex-transitive can still
have `G` stable, witnessed by `(bipartite18Asymmetric, fin12Circulant)`. -/
theorem pairStability_thm0_counterexample :
    ∃ (V W : Type) (_ : Finite V) (_ : Finite W) (_ : Nonempty V) (_ : Nonempty W)
      (G : SimpleGraph V) (H : SimpleGraph W)
      (_ : G.LocallyFinite) (_ : H.LocallyFinite) (k l : ℕ),
      G.IsRegularOfDegree k ∧ H.IsRegularOfDegree l ∧ Nat.Coprime k l ∧
        H.IsVertexTransitive ∧ IsNontriviallyUnstable G H ∧ IsGraphStable G := by
  obtain ⟨hnu, hGk, hHl, hcop, hHvt, _, hGstab, _⟩ :=
    exists_nontrivial_unstable_bipartite_stable_pair
  exact ⟨Fin 9 ⊕ Fin 9, Fin 12, inferInstance, inferInstance, inferInstance, inferInstance,
    bipartite18Asymmetric, fin12Circulant, inferInstance, inferInstance,
    3, 5, hGk, hHl, hcop, hHvt, hnu, hGstab⟩

end InstabilityTransfer

/-! ### 2. Direct-Product Inheritance of Bipartiteness, Twin-Freeness, and Connectivity -/

section ProductCvn

/-- The direct product `G.tensorProd H` is non-bipartite if and only if both `G` and `H` are
non-bipartite. -/
theorem pairStability_cvn_a {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    ¬ (G.tensorProd H).IsBipartite ↔ ¬ G.IsBipartite ∧ ¬ H.IsBipartite :=
  tensorProd_not_isBipartite_iff G H

/-- Repaired twin-freeness criterion: when `G` and `H` are nonempty graphs with no isolated
vertices, `G.tensorProd H` is twin-free (`R`-thin) if and only if both `G` and `H` are twin-free.
-/
theorem pairStability_cvn_b_repaired {V W : Type*} [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hGne : ∀ v : V, (G.neighborSet v).Nonempty)
    (hHne : ∀ w : W, (H.neighborSet w).Nonempty) :
    (G.tensorProd H).IsTwinFree ↔ G.IsTwinFree ∧ H.IsTwinFree :=
  tensorProd_isTwinFree_iff hGne hHne

/-- Sharpness witness for direct-product twin-freeness: even on nonempty graphs of order at least
`2`, both `G` and `H` can be twin-free while `G.tensorProd H` fails to be twin-free when an
isolated vertex is present. -/
theorem pairStability_cvn_b_counterexample_nontrivial :
    ∃ (G : SimpleGraph (Fin 2 ⊕ Fin 1)) (H : SimpleGraph (Fin 2)),
      G.IsTwinFree ∧ H.IsTwinFree ∧ ¬ (G.tensorProd H).IsTwinFree :=
  exists_nontrivial_isTwinFree_not_tensorProd_isTwinFree

/-- Boundary sharpness witness for direct-product twin-freeness: even when both `G` and `H` are
connected and twin-free, if one factor has only one vertex then `G.tensorProd H` can fail to be
twin-free. -/
theorem pairStability_cvn_b_counterexample_connected :
    ∃ (G : SimpleGraph (Fin 1)) (H : SimpleGraph (Fin 2)),
      G.Connected ∧ H.Connected ∧ G.IsTwinFree ∧ H.IsTwinFree ∧
        ¬ (G.tensorProd H).IsTwinFree :=
  ⟨completeGraph (Fin 1), completeGraph (Fin 2),
    isTwinFree_fin_one_completeGraph_fin_two_not_tensorProd_isTwinFree⟩

/-- For connected graphs `G` and `H` on vertex types of cardinality at least `2`, if at least one
factor is non-bipartite then `G.tensorProd H` is connected. -/
theorem pairStability_cvn_c_non_bipartite {V W : Type*} [Nontrivial V] [Nontrivial W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hGc : G.Connected) (hHc : H.Connected)
    (hnb : ¬ G.IsBipartite ∨ ¬ H.IsBipartite) :
    (G.tensorProd H).Connected :=
  tensorProd_connected_of_not_isBipartite hGc hHc hnb

/-- For connected bipartite graphs `G` and `H` on vertex types of cardinality at least `2`,
`G.tensorProd H` has exactly `2` connected components. -/
theorem pairStability_cvn_c_bipartite {V W : Type*} [Nontrivial V] [Nontrivial W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hGc : G.Connected) (hHc : H.Connected)
    (hGbip : G.IsBipartite) (hHbip : H.IsBipartite) :
    Nat.card (G.tensorProd H).ConnectedComponent = 2 :=
  card_connectedComponent_tensorProd_of_isBipartite hGc hHc hGbip hHbip

end ProductCvn

/-! ### 3. Main Reduction Theorem, Repaired Exclusion, Disproof, and Joint Witnesses -/

section MainReduction

/-- Main reduction for bipartite vertex-transitive second factors: if `G` and `H` are finite
regular graphs of coprime valencies `k` and `l` with `H` vertex-transitive, connected, twin-free,
and bipartite, then `(G, H)` is nontrivially unstable if and only if `G` is nontrivially unstable.
-/
theorem pairStability_thm1_a {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite] {k l : ℕ}
    (hGk : G.IsRegularOfDegree k) (hHl : H.IsRegularOfDegree l) (hcop : Nat.Coprime k l)
    (hHvt : H.IsVertexTransitive) (hHc : H.Connected) (hHtf : H.IsTwinFree)
    (hHbip : H.IsBipartite) :
    IsNontriviallyUnstable G H ↔ IsGraphNontriviallyUnstable G := by
  constructor
  · intro hnu
    obtain ⟨_, hGc, _, _, hGtf, _, hnb⟩ := isNontriviallyUnstable_iff.mp hnu
    have hGnb : ¬ G.IsBipartite := hnb.resolve_right (not_not.mpr hHbip)
    have hGns : ¬ IsGraphStable G :=
      pairStability_thm0_repaired hGk hHl hcop hHvt (Or.inl hGnb) hnu
    exact isGraphNontriviallyUnstable_iff.mpr ⟨hGns, hGc, hGtf, hGnb⟩
  · exact (isNontriviallyUnstable_iff_of_isBipartite hGk hHl hcop hHc hHtf hHbip).mpr

/-- Repaired exclusion criterion: for finite regular graphs `G` and `H` of coprime valencies `k`
and `l` with `H` vertex-transitive, if `H` is disconnected, not twin-free, or non-bipartite, and
additionally `¬ G.IsBipartite ∨ IsGraphStable H`, then `(G, H)` cannot be nontrivially unstable.
-/
theorem pairStability_thm1_b_repaired {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite] {k l : ℕ}
    (hGk : G.IsRegularOfDegree k) (hHl : H.IsRegularOfDegree l) (hcop : Nat.Coprime k l)
    (hHvt : H.IsVertexTransitive)
    (hHcase : ¬ H.Connected ∨ ¬ H.IsTwinFree ∨ ¬ H.IsBipartite)
    (hrep : ¬ G.IsBipartite ∨ IsGraphStable H) :
    ¬ IsNontriviallyUnstable G H := by
  intro hnu
  obtain ⟨_, _, hHc, _, _, hHtf, _⟩ := isNontriviallyUnstable_iff.mp hnu
  have hHnb : ¬ H.IsBipartite := by
    rcases hHcase with hnc | hntf | hnb
    · exact absurd hHc hnc
    · exact absurd hHtf hntf
    · exact hnb
  exact not_isNontriviallyUnstable_of_not_isBipartite_vt hGk hHl hcop hHvt hHnb hrep hnu

/-- Unconditional exclusion when `H` is disconnected or not twin-free (`R`-thick): `(G, H)`
cannot be nontrivially unstable, without any regularity, coprimality, or vertex-transitivity
hypotheses. -/
theorem pairStability_thm1_b_of_not_connected_or_not_isTwinFree {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hHcase : ¬ H.Connected ∨ ¬ H.IsTwinFree) :
    ¬ IsNontriviallyUnstable G H := by
  intro hnu
  obtain ⟨_, _, hHc, _, _, hHtf, _⟩ := isNontriviallyUnstable_iff.mp hnu
  rcases hHcase with hnc | hntf
  · exact hnc hHc
  · exact hntf hHtf

/-- Exact sharpness of the repaired hypothesis `¬ G.IsBipartite ∨ IsGraphStable H` in
`pairStability_thm1_b_repaired`: for finite connected twin-free regular graphs `G` and `H` of
coprime valencies with `H` vertex-transitive and non-bipartite, `(G, H)` avoids nontrivial
instability if and only if `¬ G.IsBipartite ∨ IsGraphStable H`. -/
theorem pairStability_thm1_b_sharpness_iff {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite] {k l : ℕ}
    (hGk : G.IsRegularOfDegree k) (hHl : H.IsRegularOfDegree l) (hcop : Nat.Coprime k l)
    (hHvt : H.IsVertexTransitive) (hGc : G.Connected) (hHc : H.Connected)
    (hGtf : G.IsTwinFree) (hHtf : H.IsTwinFree) (hHnb : ¬ H.IsBipartite) :
    ¬ IsNontriviallyUnstable G H ↔ ¬ G.IsBipartite ∨ IsGraphStable H := by
  constructor
  · intro hnnu
    by_cases hGbip : G.IsBipartite
    · right
      have hiff := isPairStable_iff_isStable_of_isRegularOfDegree_coprime_isBipartite
        hHl hGk hcop.symm hHc hGc hHtf hGtf hHnb hGbip
      apply hiff.mp
      by_contra hns
      apply hnnu
      exact isNontriviallyUnstable_iff.mpr
        ⟨fun hstab ↦ hns ((isPairStable_comm G H).mp hstab),
          hGc, hHc,
          areCoprime_of_isRegularOfDegree_coprime hGk hHl hcop hGc hHc (Or.inr hHnb),
          hGtf, hHtf, Or.inr hHnb⟩
    · exact Or.inl hGbip
  · intro hrep
    exact not_isNontriviallyUnstable_of_not_isBipartite_vt hGk hHl hcop hHvt hHnb hrep

/-- Counterexample showing that without `¬ G.IsBipartite ∨ IsGraphStable H`, a pair `(G, H)` of
finite regular graphs of coprime valencies with `H` vertex-transitive and non-bipartite can still
be nontrivially unstable, witnessed by `(bipartite18Asymmetric, fin12Circulant)`. -/
theorem pairStability_thm1_b_counterexample :
    ∃ (V W : Type) (_ : Finite V) (_ : Finite W) (_ : Nonempty V) (_ : Nonempty W)
      (G : SimpleGraph V) (H : SimpleGraph W)
      (_ : G.LocallyFinite) (_ : H.LocallyFinite) (k l : ℕ),
      G.IsRegularOfDegree k ∧ H.IsRegularOfDegree l ∧ Nat.Coprime k l ∧
        H.IsVertexTransitive ∧ (¬ H.Connected ∨ ¬ H.IsTwinFree ∨ ¬ H.IsBipartite) ∧
        IsNontriviallyUnstable G H := by
  obtain ⟨hnu, hGk, hHl, hcop, hHvt, hHnb, _, _⟩ :=
    exists_nontrivial_unstable_bipartite_stable_pair
  exact ⟨Fin 9 ⊕ Fin 9, Fin 12, inferInstance, inferInstance, inferInstance, inferInstance,
    bipartite18Asymmetric, fin12Circulant, inferInstance, inferInstance,
    3, 5, hGk, hHl, hcop, hHvt, Or.inr (Or.inr hHnb), hnu⟩

/-- Joint intended-domain witness (unstable branch): `(fin12Circulant, cycleGraph 6)` satisfies
every hypothesis of `pairStability_thm1_a` together with nontrivial instability on both sides. -/
theorem pairStability_thm1_a_joint_witness_unstable :
    fin12Circulant.IsRegularOfDegree 5 ∧ (cycleGraph 6).IsRegularOfDegree 2 ∧
      Nat.Coprime 5 2 ∧ (cycleGraph 6).IsVertexTransitive ∧ (cycleGraph 6).Connected ∧
      (cycleGraph 6).IsTwinFree ∧ (cycleGraph 6).IsBipartite ∧
      IsNontriviallyUnstable fin12Circulant (cycleGraph 6) ∧
      IsGraphNontriviallyUnstable fin12Circulant :=
  ⟨fin12Circulant_isRegularOfDegree, isRegularOfDegree_cycleGraph (by decide), by decide,
    isVertexTransitive_cycleGraph 6, connected_cycleGraph_add_one,
    (isTwinFree_cycleGraph_iff (by decide)).mpr (by decide),
    (isBipartite_cycleGraph_iff (by decide)).mpr (by decide),
    isNontriviallyUnstable_fin12Circulant_cycleGraph_six,
    fin12Circulant_isGraphNontriviallyUnstable⟩

/-- Joint intended-domain witness (stable branch): `(completeGraph (Fin 4), cycleGraph 6)`
satisfies every hypothesis of `pairStability_thm1_a` together with failure of nontrivial
instability on both sides. -/
theorem pairStability_thm1_a_joint_witness_stable :
    (completeGraph (Fin 4)).IsRegularOfDegree 3 ∧ (cycleGraph 6).IsRegularOfDegree 2 ∧
      Nat.Coprime 3 2 ∧ (cycleGraph 6).IsVertexTransitive ∧ (cycleGraph 6).Connected ∧
      (cycleGraph 6).IsTwinFree ∧ (cycleGraph 6).IsBipartite ∧
      ¬ IsNontriviallyUnstable (completeGraph (Fin 4)) (cycleGraph 6) ∧
      ¬ IsGraphNontriviallyUnstable (completeGraph (Fin 4)) :=
  ⟨IsRegularOfDegree.top, isRegularOfDegree_cycleGraph (by decide), by decide,
    isVertexTransitive_cycleGraph 6, connected_cycleGraph_add_one,
    (isTwinFree_cycleGraph_iff (by decide)).mpr (by decide),
    (isBipartite_cycleGraph_iff (by decide)).mpr (by decide),
    not_isNontriviallyUnstable_completeGraph_fin_four_cycleGraph_six.1,
    fun h ↦ ((isGraphNontriviallyUnstable_iff).mp h).1 isStable_completeGraph_fin_four⟩

/-- Joint intended-domain witness for the repaired exclusion criterion:
`(completeGraph (Fin 4), completeGraph (Fin 3))` satisfies every hypothesis and the conclusion of
`pairStability_thm1_b_repaired`. -/
theorem pairStability_thm1_b_repaired_joint_witness :
    (completeGraph (Fin 4)).IsRegularOfDegree 3 ∧ (completeGraph (Fin 3)).IsRegularOfDegree 2 ∧
      Nat.Coprime 3 2 ∧ (completeGraph (Fin 3)).IsVertexTransitive ∧
      ¬ (completeGraph (Fin 3)).IsBipartite ∧ ¬ (completeGraph (Fin 4)).IsBipartite ∧
      ¬ IsNontriviallyUnstable (completeGraph (Fin 4)) (completeGraph (Fin 3)) :=
  ⟨IsRegularOfDegree.top, IsRegularOfDegree.top, by decide, isVertexTransitive_top,
    not_isBipartite_completeGraph (by decide), not_isBipartite_completeGraph (by decide),
    pairStability_thm1_b_repaired IsRegularOfDegree.top IsRegularOfDegree.top (by decide)
      isVertexTransitive_top (Or.inr (Or.inr (not_isBipartite_completeGraph (by decide))))
      (Or.inl (not_isBipartite_completeGraph (by decide)))⟩

/-- Joint intended-domain witness exercising the bipartite-stable branch of
`pairStability_thm1_b_repaired`: `(completeGraph (Fin 2), completeGraph (Fin 3))` has `G`
bipartite and `H` stable of coprime regular valencies `(1, 2)` with `H` vertex-transitive and
non-bipartite, and avoids nontrivial instability. -/
theorem pairStability_thm1_b_repaired_bipartite_stable_witness :
    (completeGraph (Fin 2)).IsRegularOfDegree 1 ∧ (completeGraph (Fin 3)).IsRegularOfDegree 2 ∧
      Nat.Coprime 1 2 ∧ (completeGraph (Fin 3)).IsVertexTransitive ∧
      ¬ (completeGraph (Fin 3)).IsBipartite ∧ (completeGraph (Fin 2)).IsBipartite ∧
      IsGraphStable (completeGraph (Fin 3)) ∧
      ¬ IsNontriviallyUnstable (completeGraph (Fin 2)) (completeGraph (Fin 3)) := by
  have hK3_stab : IsGraphStable (completeGraph (Fin 3)) :=
    isStable_completeGraph (Fin 3) ⟨0, 1, 2, by decide, by decide, by decide⟩
  exact ⟨IsRegularOfDegree.top, IsRegularOfDegree.top, by decide, isVertexTransitive_top,
    not_isBipartite_completeGraph (by decide),
    IsRegularOfDegree.isBipartite_of_one IsRegularOfDegree.top,
    hK3_stab,
    pairStability_thm1_b_repaired IsRegularOfDegree.top IsRegularOfDegree.top (by decide)
      isVertexTransitive_top (Or.inr (Or.inr (not_isBipartite_completeGraph (by decide))))
      (Or.inr hK3_stab)⟩

end MainReduction

end Papers.arxiv_2210_06777
