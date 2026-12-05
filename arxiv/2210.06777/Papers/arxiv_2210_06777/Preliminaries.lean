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

/-!
# Preliminaries: Stability of Graph Pairs, Two-Fold and Sigma-Automorphisms

Formalization of Sections 1 and 2 of Yan-Li Qin, Binzhou Xia, and Sanming Zhou,
*"Stability of graph pairs involving vertex-transitive graphs"* (`arXiv:2210.06777v1`,
`main.tex`), built directly on
`PaperLib.Combinatorics.SimpleGraph.PairStability` under standard Lean axioms.

## Main declarations

- **Core definitions (`namespace Papers.arxiv_2210_06777`)**:
  - `IsPairStable`, `isPairStable_def`, `isPairStable_iff`
  - `IsGraphStable`, `isGraphStable_def`, `isGraphStable_iff`
  - `IsNontriviallyUnstable`, `isNontriviallyUnstable_def`, `isNontriviallyUnstable_iff`
  - `IsTriviallyUnstable`, `isTriviallyUnstable_def`, `isTriviallyUnstable_iff`
  - `IsGraphNontriviallyUnstable`, `isGraphNontriviallyUnstable_def`,
    `isGraphNontriviallyUnstable_iff`
  - `IsGraphTriviallyUnstable`, `isGraphTriviallyUnstable_def`, `isGraphTriviallyUnstable_iff`
  - `IsTwoFoldAut`, `isTwoFoldAut_def`, `isTwoFoldAut_iff`
  - `IsSigmaAut`, `isSigmaAut_def`, `isSigmaAut_iff`
  - `IsNonDiagonalSigmaAut`, `isNonDiagonalSigmaAut_def`, `isNonDiagonalSigmaAut_iff`
- **Pair stability, `K_2` bridge, and Hammack–Imrich–Klavžar sufficiency**:
  - `Papers.arxiv_2210_06777.pairStability_isPairStable_iff_mulEquiv`
  - `Papers.arxiv_2210_06777.pairStability_graph_iff_k2`
  - `Papers.arxiv_2210_06777.pairStability_hik_classic`
  - `Papers.arxiv_2210_06777.pairStability_hik_classic_mulEquiv`
- **Necessary conditions for pair stability and singleton sharpness**:
  - `Papers.arxiv_2210_06777.pairStability_triviallyStable_areCoprime`
  - `Papers.arxiv_2210_06777.pairStability_triviallyStable_isTwinFree`
  - `Papers.arxiv_2210_06777.pairStability_triviallyStable_connected_not_isBipartite`
  - `Papers.arxiv_2210_06777.pairStability_triviallyStable`
  - `Papers.arxiv_2210_06777.pairStability_triviallyStable_singleton_counterexample`
- **Instability taxonomy and coprimality criteria**:
  - `Papers.arxiv_2210_06777.pairStability_nontrivial_trivial_k2_iff`
  - `Papers.arxiv_2210_06777.pairStability_areCoprime_of_coprime_card`
  - `Papers.arxiv_2210_06777.pairStability_areCoprime_of_regular_coprime`
  - `Papers.arxiv_2210_06777.pairStability_disconnected_coprime_valency_counterexample`
- **Two-fold automorphisms and `R`-thickness criteria**:
  - `Papers.arxiv_2210_06777.pairStability_twoFold_iff_repaired`
  - `Papers.arxiv_2210_06777.pairStability_twoFold_sufficient`
  - `Papers.arxiv_2210_06777.pairStability_tf_bipartite_counterexample`
  - `Papers.arxiv_2210_06777.pairStability_tf_disconnected_counterexample`
  - `Papers.arxiv_2210_06777.pairStability_rThick_a`
  - `Papers.arxiv_2210_06777.pairStability_rThick_b`
  - `Papers.arxiv_2210_06777.pairStability_rThick_c`
  - `Papers.arxiv_2210_06777.pairStability_rThick_d`
- **Sigma-automorphisms and the coprime nontrivial-instability characterization**:
  - `Papers.arxiv_2210_06777.pairStability_unstable_of_nonDiagonal_isSigmaAut`
  - `Papers.arxiv_2210_06777.pairStability_coprime_lemma_repaired`
  - `Papers.arxiv_2210_06777.pairStability_coprime_lemma_symm`
  - `Papers.arxiv_2210_06777.pairStability_coprime_lemma_counterexample`

## Source correspondence

Anchored to Sections 1–2 of `main.tex` (`arXiv:2210.06777v1`):

- `\label{def:st}` (and $K_2$ bridge): `IsPairStable`, `IsGraphStable`,
  `pairStability_isPairStable_iff_mulEquiv`, `pairStability_graph_iff_k2`.
- `\label{classic}`: `pairStability_hik_classic`, `pairStability_hik_classic_mulEquiv`.
- `\label{TriviallyStable}`: `pairStability_triviallyStable`,
  `pairStability_triviallyStable_areCoprime`, `pairStability_triviallyStable_isTwinFree`,
  `pairStability_triviallyStable_connected_not_isBipartite`,
  `pairStability_triviallyStable_singleton_counterexample`.
- `\label{def-nontrivial-stable}` (and coprimality criteria):
  `IsNontriviallyUnstable`, `IsTriviallyUnstable`, `IsGraphNontriviallyUnstable`,
  `IsGraphTriviallyUnstable`, `pairStability_nontrivial_trivial_k2_iff`,
  `pairStability_areCoprime_of_coprime_card`, `pairStability_areCoprime_of_regular_coprime`,
  `pairStability_disconnected_coprime_valency_counterexample`.
- `\label{def:two-fold-auto}`, `\label{TF}`: `IsTwoFoldAut`,
  `pairStability_twoFold_iff_repaired`, `pairStability_twoFold_sufficient`,
  `pairStability_tf_bipartite_counterexample`, `pairStability_tf_disconnected_counterexample`.
- `\label{R-thick}`: `pairStability_rThick_a`, `pairStability_rThick_b`,
  `pairStability_rThick_c`, `pairStability_rThick_d`.
- `\label{def:sigma-auto}`, `\label{nontrivial}`: `IsSigmaAut`, `IsNonDiagonalSigmaAut`,
  `pairStability_unstable_of_nonDiagonal_isSigmaAut`.
- `\label{Coprime}`: `pairStability_coprime_lemma_repaired`,
  `pairStability_coprime_lemma_symm`, `pairStability_coprime_lemma_counterexample`.

## Formalization Notes

Four statements in `main.tex` (`arXiv:2210.06777v1`) Sections 1–2
omit necessary domain hypotheses and are formally repaired here with compiling Lean disproofs:

1. **`\label{TriviallyStable}` (Section 1)**: under the paper's standing nonemptiness convention,
   twin-freeness of one factor requires at least two vertices in the other (`[Nontrivial V]`
   for `H.IsTwinFree`, `[Nontrivial W]` for `G.IsTwinFree`), witnessed by `(⊥ : Fin 1, ⊥ : Fin 2)`
   in `pairStability_triviallyStable_singleton_counterexample`.
2. **Coprime-valency criterion (Section 1)**: two regular graphs of coprime valencies with at
   least one non-bipartite need not be coprime without connectedness (`K_3 ⊕g K_3` and `K_4 ⊕g K_4`
   share `SymmGraph.loopDiag Bool`), witnessed by
   `pairStability_disconnected_coprime_valency_counterexample`.
3. **`\label{TF}` (Section 2.1)**: an unstable bipartite or disconnected graph need not admit a
   nontrivial two-fold automorphism (`K_2` is connected, twin-free, and unstable, witnessed by
   `pairStability_tf_bipartite_counterexample`; `K_3 ⊕g K_1` is non-bipartite, twin-free,
   disconnected, and unstable, witnessed by `pairStability_tf_disconnected_counterexample`, yet in
   both cases every double-cover pair automorphism is diagonal). The forward direction holds for
   connected non-bipartite graphs (`pairStability_twoFold_iff_repaired`), and the reverse direction
   holds unconditionally on arbitrary graphs (`pairStability_twoFold_sufficient`).
4. **`\label{Coprime}` (Section 2.2)**: when `G` is bipartite and `H` is connected,
   vertex-transitive, twin-free, and non-bipartite of coprime regular valencies, `(G, H)` can be
   nontrivially unstable while every `H`-automorphism of `G` is diagonal, witnessed by
   `(bipartite18Asymmetric, fin12Circulant)` in `pairStability_coprime_lemma_counterexample`.
   Requiring `¬ G.IsBipartite` repairs the one-sided equivalence
   (`pairStability_coprime_lemma_repaired`), while allowing non-diagonal `G`-automorphisms of `H`
   repairs the symmetric case (`pairStability_coprime_lemma_symm`).
-/

public section

public abbrev _root_.SimpleGraph.AreCoprime {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  PaperLib.SimpleGraph.AreCoprime G H

namespace Papers.arxiv_2210_06777

open SimpleGraph
open PaperLib.SimpleGraph
open scoped PaperLib.SimpleGraph.SymmGraph

/-! ### 0. Paper Definitions and Unfolding API -/

section Definitions

/-- A graph pair `(G, H)` is *pair-stable* if every automorphism of `G.tensorProd H` arises
coordinatewise from `Aut(G) × Aut(H)`. -/
public abbrev IsPairStable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    Prop :=
  SimpleGraph.IsPairStable G H

/-- Definitional unfolding of `IsPairStable`. -/
theorem isPairStable_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    IsPairStable G H = (G.canonicalProdAut H = ⊤) := rfl

/-- Characterization of `IsPairStable` in terms of product automorphisms. -/
@[simp, grind =]
theorem isPairStable_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    IsPairStable G H ↔
      ∀ σ : G.tensorProd H ≃g G.tensorProd H,
        ∃ (φ : G ≃g G) (ψ : H ≃g H), σ = Iso.tensorProdCongr φ ψ :=
  SimpleGraph.isPairStable_iff

/-- A simple graph `G` is *stable* if every automorphism of `G.bipartiteDoubleCover` lies in the
canonical automorphism subgroup `G.canonicalDoubleCoverAut`. -/
public abbrev IsGraphStable {V : Type*} (G : SimpleGraph V) : Prop :=
  SimpleGraph.IsStable G

/-- Definitional unfolding of `IsGraphStable`. -/
theorem isGraphStable_def {V : Type*} (G : SimpleGraph V) :
    IsGraphStable G = (G.canonicalDoubleCoverAut = ⊤) := rfl

/-- Characterization of `IsGraphStable` in terms of `G.canonicalDoubleCoverAut`. -/
@[simp, grind =]
theorem isGraphStable_iff {V : Type*} {G : SimpleGraph V} :
    IsGraphStable G ↔
      ∀ φ : G.bipartiteDoubleCover ≃g G.bipartiteDoubleCover,
        φ ∈ G.canonicalDoubleCoverAut :=
  SimpleGraph.isStable_iff

/-- A graph pair `(G, H)` is *nontrivially unstable* if it is unstable while both factors are
connected, coprime, and twin-free with at least one factor non-bipartite. -/
public abbrev IsNontriviallyUnstable {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) : Prop :=
  SimpleGraph.IsNontriviallyUnstable G H

/-- Definitional unfolding of `IsNontriviallyUnstable`. -/
theorem isNontriviallyUnstable_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    IsNontriviallyUnstable G H =
      (¬ IsPairStable G H ∧ G.Connected ∧ H.Connected ∧ G.AreCoprime H ∧
        G.IsTwinFree ∧ H.IsTwinFree ∧ (¬ G.IsBipartite ∨ ¬ H.IsBipartite)) := rfl

/-- Characterization of `IsNontriviallyUnstable`. -/
@[simp, grind =]
theorem isNontriviallyUnstable_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    IsNontriviallyUnstable G H ↔
      ¬ IsPairStable G H ∧ G.Connected ∧ H.Connected ∧ G.AreCoprime H ∧
        G.IsTwinFree ∧ H.IsTwinFree ∧ (¬ G.IsBipartite ∨ ¬ H.IsBipartite) := Iff.rfl

/-- A graph pair `(G, H)` is *trivially unstable* if it is unstable and not nontrivially
unstable. -/
public abbrev IsTriviallyUnstable {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) : Prop :=
  SimpleGraph.IsTriviallyUnstable G H

/-- Definitional unfolding of `IsTriviallyUnstable`. -/
theorem isTriviallyUnstable_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    IsTriviallyUnstable G H = (¬ IsPairStable G H ∧ ¬ IsNontriviallyUnstable G H) := rfl

/-- Characterization of `IsTriviallyUnstable`. -/
@[simp, grind =]
theorem isTriviallyUnstable_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    IsTriviallyUnstable G H ↔ ¬ IsPairStable G H ∧ ¬ IsNontriviallyUnstable G H := Iff.rfl

/-- A single graph `G` is *nontrivially unstable* if it is unstable, connected, twin-free, and
non-bipartite. -/
public abbrev IsGraphNontriviallyUnstable {V : Type*} (G : SimpleGraph V) : Prop :=
  SimpleGraph.IsGraphNontriviallyUnstable G

/-- Definitional unfolding of `IsGraphNontriviallyUnstable`. -/
theorem isGraphNontriviallyUnstable_def {V : Type*} (G : SimpleGraph V) :
    IsGraphNontriviallyUnstable G =
      (¬ IsGraphStable G ∧ G.Connected ∧ G.IsTwinFree ∧ ¬ G.IsBipartite) := rfl

/-- Characterization of `IsGraphNontriviallyUnstable`. -/
@[simp, grind =]
theorem isGraphNontriviallyUnstable_iff {V : Type*} {G : SimpleGraph V} :
    IsGraphNontriviallyUnstable G ↔
      ¬ IsGraphStable G ∧ G.Connected ∧ G.IsTwinFree ∧ ¬ G.IsBipartite := Iff.rfl

/-- A single graph `G` is *trivially unstable* if it is unstable and not nontrivially unstable. -/
public abbrev IsGraphTriviallyUnstable {V : Type*} (G : SimpleGraph V) : Prop :=
  SimpleGraph.IsGraphTriviallyUnstable G

/-- Definitional unfolding of `IsGraphTriviallyUnstable`. -/
theorem isGraphTriviallyUnstable_def {V : Type*} (G : SimpleGraph V) :
    IsGraphTriviallyUnstable G = (¬ IsGraphStable G ∧ ¬ IsGraphNontriviallyUnstable G) := rfl

/-- Characterization of `IsGraphTriviallyUnstable`. -/
@[simp, grind =]
theorem isGraphTriviallyUnstable_iff {V : Type*} {G : SimpleGraph V} :
    IsGraphTriviallyUnstable G ↔ ¬ IsGraphStable G ∧ ¬ IsGraphNontriviallyUnstable G := Iff.rfl

/-- A pair `(g₁, g₂)` of vertex permutations is a *two-fold automorphism* of `G` if
`G.Adj (g₁ u) (g₂ v) ↔ G.Adj u v` for all `u, v : V`. -/
public abbrev IsTwoFoldAut {V : Type*} (G : SimpleGraph V)
    (g₁ g₂ : Equiv.Perm V) : Prop :=
  SimpleGraph.IsDoubleCoverPairAut G g₁ g₂

/-- Definitional unfolding of `IsTwoFoldAut`. -/
theorem isTwoFoldAut_def {V : Type*} (G : SimpleGraph V) (g₁ g₂ : Equiv.Perm V) :
    IsTwoFoldAut G g₁ g₂ = ∀ u v : V, G.Adj (g₁ u) (g₂ v) ↔ G.Adj u v := rfl

/-- Characterization of `IsTwoFoldAut`. -/
@[simp, grind =]
theorem isTwoFoldAut_iff {V : Type*} {G : SimpleGraph V} {g₁ g₂ : Equiv.Perm V} :
    IsTwoFoldAut G g₁ g₂ ↔ ∀ u v : V, G.Adj (g₁ u) (g₂ v) ↔ G.Adj u v := Iff.rfl

/-- A family `α : W → Equiv.Perm V` is an *`H`-automorphism* (`Σ`-automorphism) of `G` if
`(α w₁, α w₂)` is a two-fold automorphism of `G` for every edge `H.Adj w₁ w₂`. -/
public abbrev IsSigmaAut {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (α : W → Equiv.Perm V) : Prop :=
  SimpleGraph.IsSigmaAut G H α

/-- Definitional unfolding of `IsSigmaAut`. -/
theorem isSigmaAut_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (α : W → Equiv.Perm V) :
    IsSigmaAut G H α = ∀ ⦃w₁ w₂ : W⦄, H.Adj w₁ w₂ → IsTwoFoldAut G (α w₁) (α w₂) := rfl

/-- Characterization of `IsSigmaAut`. -/
@[simp, grind =]
theorem isSigmaAut_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {α : W → Equiv.Perm V} :
    IsSigmaAut G H α ↔ ∀ ⦃w₁ w₂ : W⦄, H.Adj w₁ w₂ → IsTwoFoldAut G (α w₁) (α w₂) := Iff.rfl

/-- An `H`-automorphism `α : W → Equiv.Perm V` of `G` is *non-diagonal* if `α w₁ ≠ α w₂` for some
vertices `w₁, w₂ : W`. -/
public abbrev IsNonDiagonalSigmaAut {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) (α : W → Equiv.Perm V) : Prop :=
  IsSigmaAut G H α ∧ ∃ w₁ w₂ : W, α w₁ ≠ α w₂

/-- Definitional unfolding of `IsNonDiagonalSigmaAut`. -/
theorem isNonDiagonalSigmaAut_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (α : W → Equiv.Perm V) :
    IsNonDiagonalSigmaAut G H α = (IsSigmaAut G H α ∧ ∃ w₁ w₂ : W, α w₁ ≠ α w₂) := rfl

/-- Characterization of `IsNonDiagonalSigmaAut`. -/
@[simp, grind =]
theorem isNonDiagonalSigmaAut_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {α : W → Equiv.Perm V} :
    IsNonDiagonalSigmaAut G H α ↔ IsSigmaAut G H α ∧ ∃ w₁ w₂ : W, α w₁ ≠ α w₂ := Iff.rfl

end Definitions

/-! ### 1. Pair Stability, HIK Sufficiency, and Necessary Conditions -/

section Section1

/-- On finite nonempty graphs `G` and `H`, pair stability `IsPairStable G H` is equivalent to
the existence of a group isomorphism
`((G ≃g G) × (H ≃g H)) ≃* (G.tensorProd H ≃g G.tensorProd H)`. -/
theorem pairStability_isPairStable_iff_mulEquiv {V W : Type*} [Finite V] [Finite W]
    [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    IsPairStable G H ↔
      Nonempty (((G ≃g G) × (H ≃g H)) ≃* (G.tensorProd H ≃g G.tensorProd H)) :=
  isPairStable_iff_nonempty_mulEquiv G H

/-- A graph `G` is stable if and only if `(G, completeGraph (Fin 2))` is pair-stable. -/
theorem pairStability_graph_iff_k2 {V : Type*} (G : SimpleGraph V) :
    IsGraphStable G ↔ IsPairStable G (completeGraph (Fin 2)) :=
  isStable_iff_isPairStable_completeGraph_fin_two G

/-- If finite graphs `G` and `H` are coprime and `G.tensorProd H` is connected, non-bipartite, and
twin-free, then `(G, H)` is pair-stable. -/
theorem pairStability_hik_classic {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hcop : G.AreCoprime H)
    (hconn : (G.tensorProd H).Connected) (hnb : ¬ (G.tensorProd H).IsBipartite)
    (htf : (G.tensorProd H).IsTwinFree) : IsPairStable G H :=
  isPairStable_of_connected_not_isBipartite_isTwinFree hcop hconn hnb htf

/-- Group-isomorphism corollary of `pairStability_hik_classic`: if finite graphs `G` and `H` are
coprime and `G.tensorProd H` is connected, non-bipartite, and twin-free, then
`Aut(G) × Aut(H) ≃* Aut(G × H)`. -/
theorem pairStability_hik_classic_mulEquiv {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hcop : G.AreCoprime H)
    (hconn : (G.tensorProd H).Connected) (hnb : ¬ (G.tensorProd H).IsBipartite)
    (htf : (G.tensorProd H).IsTwinFree) :
    Nonempty (((G ≃g G) × (H ≃g H)) ≃* (G.tensorProd H ≃g G.tensorProd H)) := by
  obtain ⟨⟨v₀, w₀⟩⟩ := hconn.nonempty
  have : Nonempty V := ⟨v₀⟩
  have : Nonempty W := ⟨w₀⟩
  exact (pairStability_isPairStable_iff_mulEquiv G H).mp
    (pairStability_hik_classic hcop hconn hnb htf)

/-- If `(G, H)` is pair-stable on nonempty vertex types `V` and `W`, then `G` and `H` are
coprime. -/
theorem pairStability_triviallyStable_areCoprime {V W : Type*} [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hstab : IsPairStable G H) : G.AreCoprime H :=
  areCoprime_of_isPairStable hstab

/-- If `(G, H)` is pair-stable and both `V` and `W` have at least two vertices, then both `G` and
`H` are twin-free. -/
theorem pairStability_triviallyStable_isTwinFree {V W : Type*} [Nontrivial V] [Nontrivial W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hstab : IsPairStable G H) :
    G.IsTwinFree ∧ H.IsTwinFree :=
  ⟨isTwinFree_left_of_isPairStable hstab, isTwinFree_right_of_isPairStable hstab⟩

/-- If `(G, H)` is pair-stable and both `Aut(G)` and `Aut(H)` are nontrivial, then both `G` and
`H` are connected and at least one of them is non-bipartite. -/
theorem pairStability_triviallyStable_connected_not_isBipartite {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (hstab : IsPairStable G H)
    (hG : Nontrivial (G ≃g G)) (hH : Nontrivial (H ≃g H)) :
    G.Connected ∧ H.Connected ∧ (¬ G.IsBipartite ∨ ¬ H.IsBipartite) := by
  obtain ⟨hGc, hHc⟩ := connected_of_isPairStable hstab hG hH
  exact ⟨hGc, hHc, not_isBipartite_of_isPairStable hstab hG hH⟩

/-- Combined necessary conditions for pair stability on nontrivial vertex types `V` and `W`: if
`IsPairStable G H`, then `G` and `H` are coprime and twin-free, and whenever both `Aut(G)` and
`Aut(H)` are nontrivial, both `G` and `H` are connected with at least one non-bipartite. -/
theorem pairStability_triviallyStable {V W : Type*} [Nontrivial V] [Nontrivial W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hstab : IsPairStable G H) :
    G.AreCoprime H ∧ G.IsTwinFree ∧ H.IsTwinFree ∧
      (Nontrivial (G ≃g G) → Nontrivial (H ≃g H) →
        G.Connected ∧ H.Connected ∧ (¬ G.IsBipartite ∨ ¬ H.IsBipartite)) :=
  ⟨pairStability_triviallyStable_areCoprime hstab,
    (pairStability_triviallyStable_isTwinFree hstab).1,
    (pairStability_triviallyStable_isTwinFree hstab).2,
    fun hG hH ↦ pairStability_triviallyStable_connected_not_isBipartite hstab hG hH⟩

/-- Counterexample showing twin-freeness fails without `[Nontrivial V]`: the pair
`(⊥ : SimpleGraph (Fin 1), ⊥ : SimpleGraph (Fin 2))` is pair-stable (and its automorphism group
is isomorphic to `Aut(G) × Aut(H)`), yet `⊥ : SimpleGraph (Fin 2)` is not twin-free. -/
theorem pairStability_triviallyStable_singleton_counterexample :
    ∃ (G : SimpleGraph (Fin 1)) (H : SimpleGraph (Fin 2)),
      IsPairStable G H ∧
        Nonempty (((G ≃g G) × (H ≃g H)) ≃* (G.tensorProd H ≃g G.tensorProd H)) ∧
        ¬ H.IsTwinFree := by
  obtain ⟨hstab, hntf⟩ := isPairStable_bot_fin_one_bot_fin_two
  exact ⟨⊥, ⊥, hstab, (isPairStable_iff_nonempty_mulEquiv _ _).mp hstab, hntf⟩

/-- A graph `G` is nontrivially (resp. trivially) unstable if and only if
`(G, completeGraph (Fin 2))` is nontrivially (resp. trivially) unstable as a graph pair. -/
theorem pairStability_nontrivial_trivial_k2_iff {V : Type*} (G : SimpleGraph V) :
    (IsNontriviallyUnstable G (completeGraph (Fin 2)) ↔ IsGraphNontriviallyUnstable G) ∧
      (IsTriviallyUnstable G (completeGraph (Fin 2)) ↔ IsGraphTriviallyUnstable G) :=
  ⟨isNontriviallyUnstable_completeGraph_fin_two_iff G,
    isTriviallyUnstable_completeGraph_fin_two_iff G⟩

/-- Two finite graphs of coprime vertex orders are coprime. -/
theorem pairStability_areCoprime_of_coprime_card {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hcop : Nat.Coprime (Nat.card V) (Nat.card W)) :
    G.AreCoprime H :=
  areCoprime_of_coprime_card hcop

/-- Two finite connected regular graphs of coprime valencies, at least one of which is
non-bipartite, are coprime. -/
theorem pairStability_areCoprime_of_regular_coprime {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite] {k l : ℕ}
    (hGk : G.IsRegularOfDegree k) (hHl : H.IsRegularOfDegree l) (hcop : Nat.Coprime k l)
    (hGc : G.Connected) (hHc : H.Connected) (hnb : ¬ G.IsBipartite ∨ ¬ H.IsBipartite) :
    G.AreCoprime H :=
  areCoprime_of_isRegularOfDegree_coprime hGk hHl hcop hGc hHc hnb

/-- Counterexample showing connectedness is essential for regular coprime-valency coprimality:
disconnected regular non-bipartite graphs of degrees `2` and `3` (`K_3 ⊕g K_3` and `K_4 ⊕g K_4`)
fail to be coprime. -/
theorem pairStability_disconnected_coprime_valency_counterexample :
    ∃ (G : SimpleGraph (Fin 3 ⊕ Fin 3)) (H : SimpleGraph (Fin 4 ⊕ Fin 4))
      (_ : G.LocallyFinite) (_ : H.LocallyFinite),
      G.IsRegularOfDegree 2 ∧ H.IsRegularOfDegree 3 ∧ Nat.Coprime 2 3 ∧
      ¬ G.IsBipartite ∧ ¬ H.IsBipartite ∧ ¬ G.AreCoprime H :=
  exists_disconnected_regular_coprime_degree_not_isBipartite_not_areCoprime

end Section1

/-! ### 2. Two-Fold Automorphisms and Sigma-Automorphisms -/

section Section2

/-- A connected non-bipartite graph `G` is unstable if and only if it admits a nontrivial
two-fold automorphism `(g₁, g₂)` with `g₁ ≠ g₂`. -/
theorem pairStability_twoFold_iff_repaired {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    ¬ IsGraphStable G ↔ ∃ g₁ g₂ : Equiv.Perm V, g₁ ≠ g₂ ∧ IsTwoFoldAut G g₁ g₂ :=
  not_isStable_iff_exists_pairAut hconn hnb

/-- Any graph `G` admitting a nontrivial two-fold automorphism `(g₁, g₂)` with `g₁ ≠ g₂`
is unstable. -/
theorem pairStability_twoFold_sufficient {V : Type*} {G : SimpleGraph V}
    {g₁ g₂ : Equiv.Perm V} (hne : g₁ ≠ g₂) (hp : IsTwoFoldAut G g₁ g₂) :
    ¬ IsGraphStable G :=
  not_isStable_of_exists_pairAut hne hp

/-- Counterexample showing an unstable connected twin-free bipartite graph need not admit a
nontrivial two-fold automorphism: `completeGraph (Fin 2)` is connected, twin-free, and unstable,
yet every two-fold automorphism `(g₁, g₂)` satisfies `g₁ = g₂`. -/
theorem pairStability_tf_bipartite_counterexample :
    ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (G : SimpleGraph V),
      G.Connected ∧ G.IsTwinFree ∧ ¬ IsGraphStable G ∧
      ∀ g₁ g₂ : Equiv.Perm V, IsTwoFoldAut G g₁ g₂ → g₁ = g₂ :=
  ⟨Fin 2, inferInstance, inferInstance, completeGraph (Fin 2), connected_top,
    isTwinFree_completeGraph_fin_two, not_isStable_completeGraph_fin_two,
    fun _ _ h ↦ forall_eq_of_isDoubleCoverPairAut_completeGraph_fin_two h⟩

/-- Counterexample showing connectedness is essential for the forward direction of
`pairStability_twoFold_iff_repaired`: `completeGraph (Fin 3) ⊕g completeGraph (Fin 1)` is
non-bipartite, twin-free, and unstable, yet every two-fold automorphism `(g₁, g₂)` satisfies
`g₁ = g₂`. -/
theorem pairStability_tf_disconnected_counterexample :
    ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (G : SimpleGraph V),
      ¬ G.IsBipartite ∧ G.IsTwinFree ∧ ¬ IsGraphStable G ∧
      ∀ g₁ g₂ : Equiv.Perm V, IsTwoFoldAut G g₁ g₂ → g₁ = g₂ := by
  let G : SimpleGraph (Fin 3 ⊕ Fin 1) := completeGraph (Fin 3) ⊕g completeGraph (Fin 1)
  refine ⟨Fin 3 ⊕ Fin 1, inferInstance, inferInstance, G, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c⟩
    exact not_isBipartite_completeGraph (by decide) ⟨c.comp ⟨Sum.inl, fun h ↦ h⟩⟩
  · rw [SimpleGraph.isTwinFree_iff]
    intro u v huv
    rcases u with u | u <;> rcases v with v | v
    · have h0 : ∀ w : Fin 3, (completeGraph (Fin 3)).Adj u w ↔ (completeGraph (Fin 3)).Adj v w :=
        fun w ↦ by simpa [G, mem_neighborSet] using Set.ext_iff.mp huv (.inl w)
      exact congrArg Sum.inl (isTwinFree_completeGraph (Fin 3) (Set.ext h0))
    · exfalso
      have hadj : G.Adj (.inl u) (.inl (u + 1)) := by
        change u ≠ u + 1
        fin_cases u <;> decide
      have hbad := (Set.ext_iff.mp huv (.inl (u + 1))).mp hadj
      simp [G] at hbad
    · exfalso
      have hadj : G.Adj (.inl v) (.inl (v + 1)) := by
        change v ≠ v + 1
        fin_cases v <;> decide
      have hbad := (Set.ext_iff.mp huv (.inl (v + 1))).mpr hadj
      simp [G] at hbad
    · exact congrArg Sum.inr (Subsingleton.elim u v)
  · refine not_isStable_of_not_connected fun hconn ↦ ?_
    obtain ⟨p⟩ := hconn.preconnected (.inl 0) (.inr 0)
    have hleft : ∀ {x y : Fin 3 ⊕ Fin 1}, G.Walk x y → x.isLeft = y.isLeft := by
      intro x y q
      induction q with
      | nil => rfl
      | @cons a b _ hab _ ih =>
        have hstep : a.isLeft = b.isLeft := by
          rcases a with _ | _ <;> rcases b with _ | _ <;> simp_all [G]
        exact hstep.trans ih
    exact absurd (hleft p) (by decide)
  · intro g₁ g₂ hp
    have hfix₁ : g₁ (.inr 0) = .inr 0 := by
      cases h : g₁ (.inr 0) with
      | inr j => exact congrArg Sum.inr (Subsingleton.elim j 0)
      | inl i =>
        exfalso
        have hadj : G.Adj (g₁ (.inr 0)) (g₂ (g₂⁻¹ (.inl (i + 1)))) := by
          simp only [h, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
          change i ≠ i + 1
          fin_cases i <;> decide
        have hbad := (hp (.inr 0) (g₂⁻¹ (.inl (i + 1)))).mp hadj
        rcases hq : g₂⁻¹ (.inl (i + 1)) with k | k
        · simp [G, hq] at hbad
        · simp [G, hq, Subsingleton.elim k 0] at hbad
    have hfix₂ : g₂ (.inr 0) = .inr 0 := by
      cases h : g₂ (.inr 0) with
      | inr j => exact congrArg Sum.inr (Subsingleton.elim j 0)
      | inl i =>
        exfalso
        have hadj : G.Adj (g₁ (g₁⁻¹ (.inl (i + 1)))) (g₂ (.inr 0)) := by
          simp only [h, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
          change (i + 1) ≠ i
          fin_cases i <;> decide
        have hbad := (hp (g₁⁻¹ (.inl (i + 1))) (.inr 0)).mp hadj
        rcases hq : g₁⁻¹ (.inl (i + 1)) with k | k
        · simp [G, hq] at hbad
        · simp [G, hq, Subsingleton.elim k 0] at hbad
    ext x
    rcases x with i | j
    · cases h1 : g₁ (.inl i) with
      | inr k =>
        exfalso
        have heq : g₁ (.inl i) = g₁ (.inr 0) :=
          h1.trans ((congrArg Sum.inr (Subsingleton.elim k 0)).trans hfix₁.symm)
        exact Sum.inl_ne_inr (g₁.injective heq)
      | inl a =>
        cases h2 : g₂ (.inl i) with
        | inr k =>
          exfalso
          have heq : g₂ (.inl i) = g₂ (.inr 0) :=
            h2.trans ((congrArg Sum.inr (Subsingleton.elim k 0)).trans hfix₂.symm)
          exact Sum.inl_ne_inr (g₂.injective heq)
        | inl b =>
          by_contra hne
          have hadj : G.Adj (g₁ (.inl i)) (g₂ (.inl i)) := by
            rw [h1, h2]
            exact fun h ↦ hne (congrArg Sum.inl h)
          exact G.irrefl ((hp (.inl i) (.inl i)).mp hadj)
    · rw [Subsingleton.elim j 0, hfix₁, hfix₂]

/-- If `(g₁, g₂)` is a two-fold automorphism of `G`, then so are `(g₂, g₁)` and
`(g₁⁻¹, g₂⁻¹)`. -/
theorem pairStability_rThick_a {V : Type*} {G : SimpleGraph V} {g₁ g₂ : Equiv.Perm V}
    (h : IsTwoFoldAut G g₁ g₂) :
    IsTwoFoldAut G g₂ g₁ ∧ IsTwoFoldAut G g₁⁻¹ g₂⁻¹ :=
  ⟨h.symm, h.inv⟩

/-- Two-fold automorphisms compose coordinatewise: if `(g₁, g₂)` and `(h₁, h₂)` are two-fold
automorphisms of `G`, then so is `(g₁ * h₁, g₂ * h₂)`. -/
theorem pairStability_rThick_b {V : Type*} {G : SimpleGraph V} {g₁ g₂ h₁ h₂ : Equiv.Perm V}
    (hg : IsTwoFoldAut G g₁ g₂) (hh : IsTwoFoldAut G h₁ h₂) :
    IsTwoFoldAut G (g₁ * h₁) (g₂ * h₂) :=
  hg.mul hh

/-- If `(g₁, g₂)` is a nontrivial two-fold automorphism of `G` with `g₁ = 1` or `g₂ = 1`, then `G`
is not twin-free. -/
theorem pairStability_rThick_c {V : Type*} {G : SimpleGraph V} {g₁ g₂ : Equiv.Perm V}
    (h : IsTwoFoldAut G g₁ g₂) (hne : g₁ ≠ g₂) (h1 : g₁ = 1 ∨ g₂ = 1) :
    ¬ G.IsTwinFree :=
  h.not_isTwinFree_of_eq_one hne h1

/-- If `(g₁, g₂)` is a nontrivial two-fold automorphism of `G` with either coordinate arising from
an automorphism of `G`, then `G` is not twin-free. -/
theorem pairStability_rThick_d {V : Type*} {G : SimpleGraph V} {g₁ g₂ : Equiv.Perm V}
    (h : IsTwoFoldAut G g₁ g₂) (hne : g₁ ≠ g₂)
    (haut : (∃ ψ : G ≃g G, ψ.toEquiv = g₁) ∨ (∃ ψ : G ≃g G, ψ.toEquiv = g₂)) :
    ¬ G.IsTwinFree :=
  h.not_isTwinFree_of_exists_iso hne haut

/-- If `G` admits a non-diagonal `H`-automorphism, then `(G, H)` is unstable. -/
theorem pairStability_unstable_of_nonDiagonal_isSigmaAut {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (h : ∃ α : W → Equiv.Perm V, IsSigmaAut G H α ∧ ∃ w₁ w₂ : W, α w₁ ≠ α w₂) :
    ¬ IsPairStable G H :=
  not_isPairStable_of_exists_nonDiagonal_isSigmaAut h

private lemma isRegularOfDegree_of_isVertexTransitive {W : Type*} {H : SimpleGraph W}
    [H.LocallyFinite] (hvt : H.IsVertexTransitive) {l : ℕ} (w₀ : W) (hw₀ : H.degree w₀ = l) :
    H.IsRegularOfDegree l := fun w ↦ by
  obtain ⟨φ, rfl⟩ := isVertexTransitive_iff.mp hvt w₀ w
  exact (φ.degree_eq w₀).trans hw₀

/-- For finite connected twin-free regular graphs `G` and `H` of coprime valencies `k` and `l`
with `H` vertex-transitive and `G` non-bipartite, `(G, H)` is nontrivially unstable if and only if
`G` admits a non-diagonal `H`-automorphism. -/
theorem pairStability_coprime_lemma_repaired {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite] {k l : ℕ}
    (hGk : G.IsRegularOfDegree k) (hHl : H.IsRegularOfDegree l) (hcop : Nat.Coprime k l)
    (hHvt : H.IsVertexTransitive) (hGc : G.Connected) (hHc : H.Connected)
    (hGtf : G.IsTwinFree) (hHtf : H.IsTwinFree) (hGnb : ¬ G.IsBipartite) :
    IsNontriviallyUnstable G H ↔
      ∃ α : W → Equiv.Perm V, IsSigmaAut G H α ∧ ∃ w₁ w₂ : W, α w₁ ≠ α w₂ := by
  obtain ⟨w₀⟩ := hHc.nonempty
  have hHl' : H.IsRegularOfDegree l :=
    isRegularOfDegree_of_isVertexTransitive hHvt w₀ (hHl w₀)
  exact isNontriviallyUnstable_iff_exists_nonDiagonal_isSigmaAut_of_not_isBipartite
    hGk hHl' hcop hGc hHc hGtf hHtf hGnb

/-- Symmetric characterization of nontrivial instability for finite connected twin-free regular
graphs `G` and `H` of coprime valencies with `H` vertex-transitive and at least one factor
non-bipartite: `(G, H)` is nontrivially unstable if and only if `G` admits a non-diagonal
`H`-automorphism or `H` admits a non-diagonal `G`-automorphism. -/
theorem pairStability_coprime_lemma_symm {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite] {k l : ℕ}
    (hGk : G.IsRegularOfDegree k) (hHl : H.IsRegularOfDegree l) (hcop : Nat.Coprime k l)
    (hHvt : H.IsVertexTransitive) (hGc : G.Connected) (hHc : H.Connected)
    (hGtf : G.IsTwinFree) (hHtf : H.IsTwinFree) (hnb : ¬ G.IsBipartite ∨ ¬ H.IsBipartite) :
    IsNontriviallyUnstable G H ↔
      (∃ α : W → Equiv.Perm V, IsSigmaAut G H α ∧ ∃ w₁ w₂ : W, α w₁ ≠ α w₂) ∨
        (∃ β : V → Equiv.Perm W, IsSigmaAut H G β ∧ ∃ v₁ v₂ : V, β v₁ ≠ β v₂) := by
  obtain ⟨w₀⟩ := hHc.nonempty
  have hHl' : H.IsRegularOfDegree l :=
    isRegularOfDegree_of_isVertexTransitive hHvt w₀ (hHl w₀)
  exact isNontriviallyUnstable_iff_exists_nonDiagonal_isSigmaAut_or
    hGk hHl' hcop hGc hHc hGtf hHtf hnb

/-- Counterexample showing that without `¬ G.IsBipartite`, a finite connected twin-free regular
pair `(G, H)` of coprime valencies with `H` vertex-transitive and non-bipartite can be
nontrivially unstable even though every `H`-automorphism of `G` is diagonal, witnessed by
`(bipartite18Asymmetric, fin12Circulant)`. -/
theorem pairStability_coprime_lemma_counterexample :
    ∃ (V W : Type) (_ : Finite V) (_ : Finite W) (_ : Nonempty V) (_ : Nonempty W)
      (G : SimpleGraph V) (H : SimpleGraph W)
      (_ : G.LocallyFinite) (_ : H.LocallyFinite) (k l : ℕ),
      G.IsRegularOfDegree k ∧ H.IsRegularOfDegree l ∧ Nat.Coprime k l ∧ H.IsVertexTransitive ∧
      G.Connected ∧ H.Connected ∧ G.IsTwinFree ∧ H.IsTwinFree ∧
      (¬ G.IsBipartite ∨ ¬ H.IsBipartite) ∧ IsNontriviallyUnstable G H ∧
      ¬ (∃ α : W → Equiv.Perm V, IsSigmaAut G H α ∧ ∃ w₁ w₂ : W, α w₁ ≠ α w₂) := by
  obtain ⟨hnu, hGdeg, hHdeg, hcop, hHvt, hHnb, _, hdiag⟩ :=
    exists_nontrivial_unstable_bipartite_stable_pair
  obtain ⟨_, hGc, hHc, _, hGtf, hHtf, _⟩ := SimpleGraph.isNontriviallyUnstable_iff.mp hnu
  refine ⟨Fin 9 ⊕ Fin 9, Fin 12, inferInstance, inferInstance, inferInstance, inferInstance,
    bipartite18Asymmetric, fin12Circulant, inferInstance, inferInstance, 3, 5,
    hGdeg, hHdeg, hcop, hHvt, hGc, hHc, hGtf, hHtf, Or.inr hHnb, hnu, ?_⟩
  rintro ⟨α, hα, w₁, w₂, hne⟩
  exact hne (hdiag α hα w₁ w₂)

end Section2

end Papers.arxiv_2210_06777
