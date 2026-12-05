/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Jianping Li, Zheng Xie, "The
   minimum spectral radius of graphs with a given domination number", arXiv:2212.01017,
   https://arxiv.org/abs/2212.01017, DOI: https://doi.org/10.1016/j.laa.2023.04.029. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SpectralGraph.Subdivision
public import PaperLib.Combinatorics.SpectralGraph.TreeCharpoly

import PaperLib.Combinatorics.Domination.TreeDomination

/-!
# Extremal Graph Families and Spectral Minimizers for Given Domination Number

Formalization of the extremal graph class $\mathbb{G}_{n,\gamma}$, spectral-radius minimizers,
and the canonical candidate tree families from Sections 1, 3, 4, and 5 of Chang Liu, Jianping Li,
and Zheng Xie, *The minimum spectral radius of graphs with a given domination number*
(`arXiv:2212.01017`, `Manuscript_radomin_0812.tex`).

## Main declarations

- **Class $\mathbb{G}_{n,\gamma}$ and spectral minimizers**:
  `InDominationClass` (`_def`, `_iff`, `inDominationClass_iff_of_iso`),
  `IsDominationSpectralMinimizer` (`_def`, `_iff`, `_congr`,
  `isDominationSpectralMinimizer_iff_of_iso`, `isDominationSpectralMinimizer_iff_fin`,
  `adjSpectralRadius_le_of_isDominationSpectralMinimizer`),
  `exists_isDominationSpectralMinimizer_of_nonempty`, `inDominationClass_pathGraph`.
- **Section 3 double-star $H_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}$**:
  `doubleStarPathFour` (`_def`, `_adj`, `isTree_doubleStarPathFour`,
  `connected_doubleStarPathFour`, `card_doubleStarPathFour`, `dominationNumber_doubleStarPathFour`,
  `inDominationClass_doubleStarPathFour`), `gammaTwoMinimizerGraph` (`_def`, `_adj`,
  `isTree_gammaTwoMinimizerGraph`, `connected_gammaTwoMinimizerGraph`,
  `card_gammaTwoMinimizerGraph`, `dominationNumber_gammaTwoMinimizerGraph`,
  `inDominationClass_gammaTwoMinimizerGraph`), `pathGraphFourDeleteZeroIsoDeleteThree`.
- **Section 4 $\gamma = 3$ candidate families $G_1(a, b, c)$ and $G_2(a, b, c)$**:
  `gammaThreeStarTree` (`_def`, `_adj`, `isTree_gammaThreeStarTree`,
  `connected_gammaThreeStarTree`, `card_gammaThreeStarTree`, `dominationNumber_gammaThreeStarTree`,
  `inDominationClass_gammaThreeStarTree`, `isDominatingSet_gammaThreeStarTree_zero_center`,
  `dist_gammaThreeStarTree_zero_two`), `gammaThreePathTree` (`_def`, `_adj`,
  `gammaThreePathTreeIsoAttachTwoLeaves`, `pathGraphSevenAttachLeavesDeleteInlZeroIsoDeleteInlSix`,
  `isTree_gammaThreePathTree`, `connected_gammaThreePathTree`, `card_gammaThreePathTree`,
  `dominationNumber_gammaThreePathTree`, `inDominationClass_gammaThreePathTree`).
- **Section 5 odd-order candidate $H'_m$ and one-fork tree $D_k$**:
  `oddHalfDomCandidate` (`_def`, `_adj`, `isTree_oddHalfDomCandidate`,
  `connected_oddHalfDomCandidate`, `card_oddHalfDomCandidate`,
  `dominationNumber_oddHalfDomCandidate`, `inDominationClass_oddHalfDomCandidate`),
  `dGraph` (`_def`, `_adj`, `isTree_dGraph`, `connected_dGraph`, `card_dGraph`,
  `dominationNumber_dGraph`, `inDominationClass_dGraph`, `adjSpectralRadius_dGraph`,
  `adjSpectralRadius_dGraph_lt_two`).

## Source correspondence

Corresponds to `Manuscript_radomin_0812.tex` (`arXiv:2212.01017`):
- Section 1 (line 125): `InDominationClass`, `IsDominationSpectralMinimizer`,
  `exists_isDominationSpectralMinimizer_of_nonempty`.
- Section 3 (line 348, `fig7H2.png`): `doubleStarPathFour`, `gammaTwoMinimizerGraph`,
  `pathGraphFourDeleteZeroIsoDeleteThree`.
- Section 4 (line 373, `fig8and9.png`): `gammaThreeStarTree`, `gammaThreePathTree`,
  `gammaThreePathTreeIsoAttachTwoLeaves`.
- Section 5 (line 944, `fig14H.png`): `oddHalfDomCandidate`, `dGraph`.

## Formalization Notes

- For `gammaTwoMinimizerGraph` ($H_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}$), `4 ≤ n` is needed so
  the subtracted leaf counts $\lfloor n/2 \rfloor - 2$ and $\lceil n/2 \rceil - 2$ are nonnegative.
- In $G_1(a, b, c)$, when $b = 0$ the set $\{v_1, v_5, v_3\}$ (`.inl 0, .inl 2, .inl 4`) is a
  minimum dominating set of pairwise distance `2` (supporting `b ≥ 1` in Section 4's reduction),
  while `dominationNumber = 3` still holds for all `b : ℕ` whenever `1 ≤ a` and `1 ≤ c`.
- Section 5 prints $\rho(G) \ge \rho(H)$ for $\rho(H')$; `oddHalfDomCandidate`
  defines the subdivided odd-order corona tree $H'_m$ cleanly on `2 * m + 1` vertices for `1 ≤ m`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2212_01017

open SimpleGraph

/-! ### 1. Class $\mathbb{G}_{n,\gamma}$ and Spectral-Radius Minimizers -/

section DominationClass

/-- The class $\mathbb{G}_{n,\gamma}$ of connected finite simple graphs on `n` vertices with
domination number `γ`. -/
def InDominationClass {V : Type*} [Fintype V] (G : SimpleGraph V) (n γ : ℕ) : Prop :=
  G.Connected ∧ Fintype.card V = n ∧ G.dominationNumber = γ

/-- Definitional expansion of `InDominationClass`. -/
theorem inDominationClass_def {V : Type*} [Fintype V] (G : SimpleGraph V) (n γ : ℕ) :
    InDominationClass G n γ = (G.Connected ∧ Fintype.card V = n ∧ G.dominationNumber = γ) :=
  rfl

/-- Unfolding characterization of `InDominationClass`. -/
@[simp, grind =]
theorem inDominationClass_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (n γ : ℕ) :
    InDominationClass G n γ ↔ G.Connected ∧ Fintype.card V = n ∧ G.dominationNumber = γ :=
  Iff.rfl

/-- Graph isomorphisms preserve membership in `InDominationClass n γ`. -/
theorem inDominationClass_iff_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (n γ : ℕ) :
    InDominationClass G n γ ↔ InDominationClass H n γ := by
  rw [inDominationClass_iff, inDominationClass_iff, e.connected_iff,
    Fintype.card_congr e.toEquiv, e.dominationNumber_eq]

/-- A finite simple graph `G` is a **spectral minimizer** in $\mathbb{G}_{n,\gamma}$ if it belongs
to $\mathbb{G}_{n,\gamma}$ and achieves the minimum adjacency spectral radius among all finite
simple graphs in $\mathbb{G}_{n,\gamma}$. -/
def IsDominationSpectralMinimizer {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n γ : ℕ) : Prop :=
  InDominationClass G n γ ∧
    ∀ {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      InDominationClass H n γ → G.adjSpectralRadius ≤ H.adjSpectralRadius

/-- Definitional expansion of `IsDominationSpectralMinimizer`. -/
theorem isDominationSpectralMinimizer_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n γ : ℕ) :
    IsDominationSpectralMinimizer G n γ =
      (InDominationClass G n γ ∧
        ∀ {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
          InDominationClass H n γ → G.adjSpectralRadius ≤ H.adjSpectralRadius) :=
  rfl

/-- Unfolding characterization of `IsDominationSpectralMinimizer`. -/
theorem isDominationSpectralMinimizer_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n γ : ℕ) :
    IsDominationSpectralMinimizer G n γ ↔
      InDominationClass G n γ ∧
        ∀ {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
          InDominationClass H n γ → G.adjSpectralRadius ≤ H.adjSpectralRadius :=
  Iff.rfl

/-- `IsDominationSpectralMinimizer` is independent of the choice of `DecidableRel` instance. -/
theorem isDominationSpectralMinimizer_congr {V : Type*} [Fintype V] {G : SimpleGraph V}
    (d₁ d₂ : DecidableRel G.Adj) (n γ : ℕ) :
    @IsDominationSpectralMinimizer V _ G d₁ n γ ↔
      @IsDominationSpectralMinimizer V _ G d₂ n γ := by
  simp only [isDominationSpectralMinimizer_iff, adjSpectralRadius_congr d₁ d₂]

/-- Graph isomorphisms preserve `IsDominationSpectralMinimizer`. -/
theorem isDominationSpectralMinimizer_iff_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (n γ : ℕ) :
    IsDominationSpectralMinimizer G n γ ↔ IsDominationSpectralMinimizer H n γ := by
  rw [isDominationSpectralMinimizer_iff, isDominationSpectralMinimizer_iff,
    inDominationClass_iff_of_iso e]
  simp_rw [e.adjSpectralRadius_eq]

/-- Checking spectral minimality against all finite types `W : Type` reduces to checking
`SimpleGraph (Fin n)`. -/
theorem isDominationSpectralMinimizer_iff_fin {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n γ : ℕ) :
    IsDominationSpectralMinimizer G n γ ↔
      InDominationClass G n γ ∧
        ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
          InDominationClass H n γ → G.adjSpectralRadius ≤ H.adjSpectralRadius := by
  refine ⟨fun ⟨hG, hmin⟩ ↦ ⟨hG, fun H _ hH ↦ hmin H hH⟩,
    fun ⟨hG, hmin⟩ ↦ ⟨hG, fun {W} _ H _ hH ↦ ?_⟩⟩
  classical
  let e : W ≃ Fin n := Fintype.equivFinOfCardEq hH.2.1
  let H' : SimpleGraph (Fin n) := H.comap e.symm
  let iso : H ≃g H' := ⟨e, fun {x y} ↦ by simp [H']⟩
  have hH' : InDominationClass H' n γ := (inDominationClass_iff_of_iso iso n γ).mp hH
  exact (hmin H' hH').trans_eq iso.adjSpectralRadius_eq.symm

/-- A spectral minimizer `G` in $\mathbb{G}_{n,\gamma}$ satisfies
`G.adjSpectralRadius ≤ H.adjSpectralRadius` against any graph `H ∈ 𝔾_{n,γ}` across arbitrary
universes. -/
theorem adjSpectralRadius_le_of_isDominationSpectralMinimizer {V W : Type*} [Fintype V]
    [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}
    [DecidableRel H.Adj] {n γ : ℕ} (hmin : IsDominationSpectralMinimizer G n γ)
    (hH : InDominationClass H n γ) : G.adjSpectralRadius ≤ H.adjSpectralRadius := by
  classical
  let e : W ≃ Fin n := Fintype.equivFinOfCardEq hH.2.1
  let H' : SimpleGraph (Fin n) := H.comap e.symm
  let iso : H ≃g H' := ⟨e, fun {x y} ↦ by simp [H']⟩
  have hH' : InDominationClass H' n γ := (inDominationClass_iff_of_iso iso n γ).mp hH
  exact (hmin.2 H' hH').trans_eq iso.adjSpectralRadius_eq.symm

/-- Whenever $\mathbb{G}_{n,\gamma}$ is nonempty on `Fin n`, a spectral minimizer exists on
`Fin n`. -/
theorem exists_isDominationSpectralMinimizer_of_nonempty (n γ : ℕ)
    (hne : ∃ H : SimpleGraph (Fin n), InDominationClass H n γ) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      IsDominationSpectralMinimizer G n γ := by
  classical
  let s : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun H : SimpleGraph (Fin n) ↦ InDominationClass H n γ
  obtain ⟨H₀, hH₀⟩ := hne
  have hs_ne : s.Nonempty := ⟨H₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH₀⟩⟩
  obtain ⟨G, hGs, hGmin⟩ :=
    s.exists_min_image (fun H : SimpleGraph (Fin n) ↦ H.adjSpectralRadius) hs_ne
  refine ⟨G, Classical.decRel G.Adj, (isDominationSpectralMinimizer_iff_fin G n γ).mpr
    ⟨(Finset.mem_filter.mp hGs).2, fun H _ hH ↦ ?_⟩⟩
  have hHs : H ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩
  exact (hGmin H hHs).trans_eq (adjSpectralRadius_congr _ _)

/-- For `1 ≤ n`, the path graph `pathGraph n` lies in $\mathbb{G}_{n, (n + 2) / 3}$. -/
theorem inDominationClass_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    InDominationClass (pathGraph n) n ((n + 2) / 3) :=
  ⟨connected_pathGraph.mpr (by omega), Fintype.card_fin n, dominationNumber_pathGraph n⟩

end DominationClass

private lemma card_le_of_isDominatingSet_of_pairwise_disjoint {V : Type*}
    {G : SimpleGraph V} {D : Finset V} (hD : G.IsDominatingSet (D : Set V))
    {m : ℕ} (f : Fin m → V)
    (hdisj : ∀ i j : Fin m, i ≠ j → ∀ x : V,
      ¬ ((x = f i ∨ G.Adj (f i) x) ∧ (x = f j ∨ G.Adj (f j) x))) :
    m ≤ D.card := by
  classical
  have hex : ∀ i : Fin m, ∃ d ∈ D, d = f i ∨ G.Adj (f i) d := fun i ↦ by
    by_cases hfi : f i ∈ D
    · exact ⟨f i, hfi, Or.inl rfl⟩
    · obtain ⟨d, hdD, hdadj⟩ := hD (f i) hfi
      exact ⟨d, Finset.mem_coe.mp hdD, Or.inr hdadj⟩
  choose g hgD hgN using hex
  have hinj : Function.Injective g := fun i j hij ↦ by
    by_contra hne
    exact hdisj i j hne (g i) ⟨hgN i, hij ▸ hgN j⟩
  calc m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
    _ ≤ D.card := Finset.card_le_card_of_injOn g (fun i _ ↦ hgD i) (fun i _ j _ h ↦ hinj h)

/-! ### 2. Section 3 Double-Star Extremal Graph $H_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}$ -/

section DoubleStar

/-- Double star `doubleStarPathFour a b` obtained from `pathGraph 4` (`0 - 1 - 2 - 3`) by
attaching `a` pendant leaves at `0` and `b` pendant leaves at `3`. -/
def doubleStarPathFour (a b : ℕ) : SimpleGraph (Fin 4 ⊕ Fin a ⊕ Fin b) :=
  (pathGraph 4).attachTwoLeaves 0 3 a b

/-- Definitional expansion of `doubleStarPathFour`. -/
theorem doubleStarPathFour_def (a b : ℕ) :
    doubleStarPathFour a b = (pathGraph 4).attachTwoLeaves 0 3 a b := rfl

/-- Adjacency characterization of `doubleStarPathFour`. -/
@[simp, grind =]
theorem doubleStarPathFour_adj (a b : ℕ) (x y : Fin 4 ⊕ Fin a ⊕ Fin b) :
    (doubleStarPathFour a b).Adj x y ↔ ((pathGraph 4).attachTwoLeaves 0 3 a b).Adj x y := Iff.rfl

/-- Decidable adjacency for `doubleStarPathFour`. -/
instance instDecidableRelDoubleStarPathFourAdj (a b : ℕ) :
    DecidableRel (doubleStarPathFour a b).Adj :=
  inferInstanceAs (DecidableRel ((pathGraph 4).attachTwoLeaves 0 3 a b).Adj)

/-- Every `doubleStarPathFour a b` is a tree. -/
theorem isTree_doubleStarPathFour (a b : ℕ) : (doubleStarPathFour a b).IsTree :=
  (isTree_pathGraph_add_one 3).attachTwoLeaves 0 3 a b

/-- Every `doubleStarPathFour a b` is connected. -/
theorem connected_doubleStarPathFour (a b : ℕ) : (doubleStarPathFour a b).Connected :=
  (isTree_doubleStarPathFour a b).connected

/-- Vertex cardinality of `doubleStarPathFour a b` equals `4 + a + b`. -/
theorem card_doubleStarPathFour (a b : ℕ) : Fintype.card (Fin 4 ⊕ Fin a ⊕ Fin b) = 4 + a + b := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    add_assoc]

/-- The domination number of `doubleStarPathFour a b` equals `2` for all `a, b : ℕ`. -/
theorem dominationNumber_doubleStarPathFour (a b : ℕ) :
    (doubleStarPathFour a b).dominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · let D : Finset (Fin 4 ⊕ Fin a ⊕ Fin b) := {.inl 0, .inl 3}
    have hD : (doubleStarPathFour a b).IsDominatingSet (D : Set (Fin 4 ⊕ Fin a ⊕ Fin b)) := by
      rintro (i | (j | k)) hw
      · fin_cases i
        · exact absurd (by simp [D]) hw
        · exact ⟨.inl 0, by simp [D], by simp [pathGraph_adj]⟩
        · exact ⟨.inl 3, by simp [D], by simp [pathGraph_adj]⟩
        · exact absurd (by simp [D]) hw
      · exact ⟨.inl 0, by simp [D], by simp⟩
      · exact ⟨.inl 3, by simp [D], by simp⟩
    exact ((doubleStarPathFour a b).dominationNumber_le_of_isDominatingSet hD).trans
      (Finset.card_le_two)
  · obtain ⟨D, hD, hcard⟩ :=
      (doubleStarPathFour a b).exists_isDominatingSet_card_eq_dominationNumber
    rw [← hcard]
    refine card_le_of_isDominatingSet_of_pairwise_disjoint hD ![.inl 0, .inl 3] fun i j hij x ↦ ?_
    have hij' : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by fin_cases i <;> fin_cases j <;> simp_all
    rcases x with u | (_ | _) <;> [fin_cases u; skip; skip] <;>
      rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [pathGraph_adj]

/-- `doubleStarPathFour a b` belongs to `InDominationClass (4 + a + b) 2`. -/
theorem inDominationClass_doubleStarPathFour (a b : ℕ) :
    InDominationClass (doubleStarPathFour a b) (4 + a + b) 2 :=
  ⟨connected_doubleStarPathFour a b, card_doubleStarPathFour a b,
    dominationNumber_doubleStarPathFour a b⟩

/-- Balanced double-star extremal graph $H_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}$ for
`4 ≤ n`. -/
def gammaTwoMinimizerGraph (n : ℕ) :
    SimpleGraph (Fin 4 ⊕ Fin (n / 2 - 2) ⊕ Fin ((n + 1) / 2 - 2)) :=
  doubleStarPathFour (n / 2 - 2) ((n + 1) / 2 - 2)

/-- Definitional expansion of `gammaTwoMinimizerGraph`. -/
theorem gammaTwoMinimizerGraph_def (n : ℕ) :
    gammaTwoMinimizerGraph n = doubleStarPathFour (n / 2 - 2) ((n + 1) / 2 - 2) := rfl

/-- Adjacency characterization of `gammaTwoMinimizerGraph`. -/
@[simp, grind =]
theorem gammaTwoMinimizerGraph_adj (n : ℕ)
    (x y : Fin 4 ⊕ Fin (n / 2 - 2) ⊕ Fin ((n + 1) / 2 - 2)) :
    (gammaTwoMinimizerGraph n).Adj x y ↔
      (doubleStarPathFour (n / 2 - 2) ((n + 1) / 2 - 2)).Adj x y := Iff.rfl

/-- Decidable adjacency for `gammaTwoMinimizerGraph`. -/
instance instDecidableRelGammaTwoMinimizerGraphAdj (n : ℕ) :
    DecidableRel (gammaTwoMinimizerGraph n).Adj :=
  inferInstanceAs (DecidableRel (doubleStarPathFour (n / 2 - 2) ((n + 1) / 2 - 2)).Adj)

/-- Every `gammaTwoMinimizerGraph n` is a tree. -/
theorem isTree_gammaTwoMinimizerGraph (n : ℕ) : (gammaTwoMinimizerGraph n).IsTree :=
  isTree_doubleStarPathFour _ _

/-- Every `gammaTwoMinimizerGraph n` is connected. -/
theorem connected_gammaTwoMinimizerGraph (n : ℕ) : (gammaTwoMinimizerGraph n).Connected :=
  (isTree_gammaTwoMinimizerGraph n).connected

/-- For `4 ≤ n`, `gammaTwoMinimizerGraph n` has `n` vertices. -/
theorem card_gammaTwoMinimizerGraph {n : ℕ} (hn : 4 ≤ n) :
    Fintype.card (Fin 4 ⊕ Fin (n / 2 - 2) ⊕ Fin ((n + 1) / 2 - 2)) = n := by
  rw [card_doubleStarPathFour]; omega

/-- The domination number of `gammaTwoMinimizerGraph n` equals `2`. -/
theorem dominationNumber_gammaTwoMinimizerGraph (n : ℕ) :
    (gammaTwoMinimizerGraph n).dominationNumber = 2 := dominationNumber_doubleStarPathFour _ _

/-- For `4 ≤ n`, `gammaTwoMinimizerGraph n` belongs to $\mathbb{G}_{n,2}$. -/
theorem inDominationClass_gammaTwoMinimizerGraph {n : ℕ} (hn : 4 ≤ n) :
    InDominationClass (gammaTwoMinimizerGraph n) n 2 :=
  ⟨connected_gammaTwoMinimizerGraph n, card_gammaTwoMinimizerGraph hn,
    dominationNumber_gammaTwoMinimizerGraph n⟩

/-- Endpoint symmetry of `pathGraph 4`: deleting `0` is isomorphic to deleting `3`. -/
def pathGraphFourDeleteZeroIsoDeleteThree :
    (pathGraph 4).induce {w | w ≠ (0 : Fin 4)} ≃g
      (pathGraph 4).induce {w | w ≠ (3 : Fin 4)} where
  toEquiv :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨Fin.rev w, fun h ↦ hw (by fin_cases w <;> simp_all [Fin.rev])⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨Fin.rev w, fun h ↦ hw (by fin_cases w <;> simp_all [Fin.rev])⟩
      left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (Fin.rev_rev w)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (Fin.rev_rev w) }
  map_rel_iff' := fun {a b} ↦ by
    rcases a with ⟨a, _⟩; rcases b with ⟨b, _⟩
    simp only [Equiv.coe_fn_mk, comap_adj, Function.Embedding.coe_subtype, pathGraph_adj]
    fin_cases a <;> fin_cases b <;> simp [Fin.rev]

end DoubleStar

/-! ### 3. Section 4 Candidate Families $G_1(a, b, c)$ and $G_2(a, b, c)$ -/

section GammaThreeFamilies

private def gammaThreeStarCore : SimpleGraph (Fin 6) where
  Adj i j :=
    (i.val + 1 = j.val ∧ j.val ≤ 4) ∨ (j.val + 1 = i.val ∧ i.val ≤ 4) ∨
      (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun a h ↦ by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> [omega; omega; cases h; cases h]⟩

private instance instDecidableRelGammaThreeStarCoreAdj : DecidableRel gammaThreeStarCore.Adj :=
  fun a b ↦ inferInstanceAs (Decidable ((a.val + 1 = b.val ∧ b.val ≤ 4) ∨ _))

private def gammaThreeStarCoreIsoAttach :
    gammaThreeStarCore ≃g (pathGraph 5).attachPendantLeaves 2 1 where
  toEquiv :=
    { toFun := fun k ↦ if h : k.val < 5 then .inl ⟨k.val, h⟩ else .inr 0
      invFun := fun
        | .inl i => ⟨i.val, by omega⟩
        | .inr _ => 5
      left_inv := fun k ↦ by
        by_cases h : k.val < 5
        · simp [h]
        · have hk : k = 5 := Fin.ext (by omega)
          simp [hk]
      right_inv := fun
        | .inl i => by simp [i.isLt]
        | .inr j => by obtain rfl := Subsingleton.elim j 0; simp }
  map_rel_iff' := fun {a b} ↦ by
    fin_cases a <;> fin_cases b <;> decide

private lemma isTree_gammaThreeStarCore : gammaThreeStarCore.IsTree :=
  gammaThreeStarCoreIsoAttach.isTree_iff.mpr ((isTree_pathGraph_add_one 4).attachPendantLeaves 2 1)

/-- Double-center candidate tree $G_1(a, b, c)$ on `Fin 6 ⊕ Fin a ⊕ Fin b ⊕ Fin c`: path
`0 - 1 - 2 - 3 - 4` ($v_1 - v_4 - v_5 - v_6 - v_3$) joined at `2` ($v_5$) to `5` ($v_2$), with
`a` pendant leaves at `0`, `b` pendant leaves at `5`, and `c` pendant leaves at `4`. -/
def gammaThreeStarTree (a b c : ℕ) : SimpleGraph (Fin 6 ⊕ Fin a ⊕ Fin b ⊕ Fin c) where
  Adj x y := match x, y with
    | .inl i, .inl j =>
      (i.val + 1 = j.val ∧ j.val ≤ 4) ∨ (j.val + 1 = i.val ∧ i.val ≤ 4) ∨
        (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2)
    | .inl i, .inr (.inl _) => i = 0
    | .inr (.inl _), .inl j => j = 0
    | .inl i, .inr (.inr (.inl _)) => i = 5
    | .inr (.inr (.inl _)), .inl j => j = 5
    | .inl i, .inr (.inr (.inr _)) => i = 4
    | .inr (.inr (.inr _)), .inl j => j = 4
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with _ | (_ | (_ | _)) <;> rcases y with _ | (_ | (_ | _)) <;>
      simp_all; tauto⟩
  loopless := ⟨fun x h ↦ by
    rcases x with i | (_ | (_ | _))
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> [omega; omega; cases h; cases h]
    all_goals exact h⟩

/-- Definitional expansion of `gammaThreeStarTree`. -/
theorem gammaThreeStarTree_def (a b c : ℕ) :
    (gammaThreeStarTree a b c).Adj = fun x y ↦ match x, y with
      | .inl i, .inl j =>
        (i.val + 1 = j.val ∧ j.val ≤ 4) ∨ (j.val + 1 = i.val ∧ i.val ≤ 4) ∨
          (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2)
      | .inl i, .inr (.inl _) => i = 0
      | .inr (.inl _), .inl j => j = 0
      | .inl i, .inr (.inr (.inl _)) => i = 5
      | .inr (.inr (.inl _)), .inl j => j = 5
      | .inl i, .inr (.inr (.inr _)) => i = 4
      | .inr (.inr (.inr _)), .inl j => j = 4
      | .inr _, .inr _ => False := rfl

/-- Adjacency characterization of `gammaThreeStarTree`. -/
@[simp, grind =]
theorem gammaThreeStarTree_adj (a b c : ℕ) (x y : Fin 6 ⊕ Fin a ⊕ Fin b ⊕ Fin c) :
    (gammaThreeStarTree a b c).Adj x y ↔ match x, y with
      | .inl i, .inl j =>
        (i.val + 1 = j.val ∧ j.val ≤ 4) ∨ (j.val + 1 = i.val ∧ i.val ≤ 4) ∨
          (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2)
      | .inl i, .inr (.inl _) => i = 0
      | .inr (.inl _), .inl j => j = 0
      | .inl i, .inr (.inr (.inl _)) => i = 5
      | .inr (.inr (.inl _)), .inl j => j = 5
      | .inl i, .inr (.inr (.inr _)) => i = 4
      | .inr (.inr (.inr _)), .inl j => j = 4
      | .inr _, .inr _ => False := Iff.rfl

/-- Decidable adjacency for `gammaThreeStarTree`. -/
instance instDecidableRelGammaThreeStarTreeAdj (a b c : ℕ) :
    DecidableRel (gammaThreeStarTree a b c).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable ((i.val + 1 = j.val ∧ j.val ≤ 4) ∨ _))
  | .inl i, .inr (.inl _) => inferInstanceAs (Decidable (i = 0))
  | .inr (.inl _), .inl j => inferInstanceAs (Decidable (j = 0))
  | .inl i, .inr (.inr (.inl _)) => inferInstanceAs (Decidable (i = 5))
  | .inr (.inr (.inl _)), .inl j => inferInstanceAs (Decidable (j = 5))
  | .inl i, .inr (.inr (.inr _)) => inferInstanceAs (Decidable (i = 4))
  | .inr (.inr (.inr _)), .inl j => inferInstanceAs (Decidable (j = 4))
  | .inr (.inl _), .inr (.inl _) | .inr (.inl _), .inr (.inr (.inl _))
  | .inr (.inl _), .inr (.inr (.inr _)) | .inr (.inr (.inl _)), .inr (.inl _)
  | .inr (.inr (.inl _)), .inr (.inr (.inl _)) | .inr (.inr (.inl _)), .inr (.inr (.inr _))
  | .inr (.inr (.inr _)), .inr (.inl _) | .inr (.inr (.inr _)), .inr (.inr (.inl _))
  | .inr (.inr (.inr _)), .inr (.inr (.inr _)) => isFalse id

private def gammaThreeStarTreeIsoAttach (a b c : ℕ) :
    gammaThreeStarTree a b c ≃g
      (gammaThreeStarCore.attachPendantLeaves 0 a).attachTwoLeaves (.inl 5) (.inl 4) b c where
  toEquiv := (Equiv.sumAssoc (Fin 6) (Fin a) (Fin b ⊕ Fin c)).symm
  map_rel_iff' := fun {x y} ↦ by
    rcases x with _ | (_ | (_ | _)) <;> rcases y with _ | (_ | (_ | _)) <;>
      simp [gammaThreeStarCore]

/-- Every `gammaThreeStarTree a b c` is a tree. -/
theorem isTree_gammaThreeStarTree (a b c : ℕ) : (gammaThreeStarTree a b c).IsTree :=
  (gammaThreeStarTreeIsoAttach a b c).isTree_iff.mpr
    ((isTree_gammaThreeStarCore.attachPendantLeaves 0 a).attachTwoLeaves (.inl 5) (.inl 4) b c)

/-- Every `gammaThreeStarTree a b c` is connected. -/
theorem connected_gammaThreeStarTree (a b c : ℕ) : (gammaThreeStarTree a b c).Connected :=
  (isTree_gammaThreeStarTree a b c).connected

/-- Vertex cardinality of `gammaThreeStarTree a b c` equals `6 + a + b + c`. -/
theorem card_gammaThreeStarTree (a b c : ℕ) :
    Fintype.card (Fin 6 ⊕ Fin a ⊕ Fin b ⊕ Fin c) = 6 + a + b + c := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]; omega

/-- For `1 ≤ a` and `1 ≤ c` (and all `b : ℕ`, including `b = 0`), the domination number of
`gammaThreeStarTree a b c` equals `3`. -/
theorem dominationNumber_gammaThreeStarTree {a b c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) :
    (gammaThreeStarTree a b c).dominationNumber = 3 := by
  refine le_antisymm ?_ ?_
  · let D : Finset (Fin 6 ⊕ Fin a ⊕ Fin b ⊕ Fin c) := {.inl 0, .inl 5, .inl 4}
    have hD : (gammaThreeStarTree a b c).IsDominatingSet
        (D : Set (Fin 6 ⊕ Fin a ⊕ Fin b ⊕ Fin c)) := by
      rintro (i | (x | (y | z))) hw
      · fin_cases i <;>
          (solve
            | (exfalso; apply hw; simp [D])
            | (refine ⟨.inl 0, ?_, ?_⟩ <;> simp [D])
            | (refine ⟨.inl 5, ?_, ?_⟩ <;> simp [D])
            | (refine ⟨.inl 4, ?_, ?_⟩ <;> simp [D]))
      · exact ⟨.inl 0, by simp [D], by simp⟩
      · exact ⟨.inl 5, by simp [D], by simp⟩
      · exact ⟨.inl 4, by simp [D], by simp⟩
    exact ((gammaThreeStarTree a b c).dominationNumber_le_of_isDominatingSet hD).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1))
  · obtain ⟨D, hD, hcard⟩ :=
      (gammaThreeStarTree a b c).exists_isDominatingSet_card_eq_dominationNumber
    rw [← hcard]
    let f : Fin 3 → Fin 6 ⊕ Fin a ⊕ Fin b ⊕ Fin c :=
      ![.inr (.inl ⟨0, ha⟩), .inl 5, .inr (.inr (.inr ⟨0, hc⟩))]
    refine card_le_of_isDominatingSet_of_pairwise_disjoint hD f fun i j hij x ↦ ?_
    fin_cases i <;> fin_cases j <;> simp at hij
    all_goals
      rcases x with u | (_ | (_ | _)) <;> [fin_cases u; skip; skip; skip] <;>
        simp [f, gammaThreeStarTree_adj]

/-- For `1 ≤ a` and `1 ≤ c`, `gammaThreeStarTree a b c` belongs to
$\mathbb{G}_{6 + a + b + c, 3}$. -/
theorem inDominationClass_gammaThreeStarTree {a b c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) :
    InDominationClass (gammaThreeStarTree a b c) (6 + a + b + c) 3 :=
  ⟨connected_gammaThreeStarTree a b c, card_gammaThreeStarTree a b c,
    dominationNumber_gammaThreeStarTree ha hc⟩

/-- At `b = 0`, `{.inl 0, .inl 2, .inl 4}` dominates `gammaThreeStarTree a 0 c`. -/
theorem isDominatingSet_gammaThreeStarTree_zero_center (a c : ℕ) :
    (gammaThreeStarTree a 0 c).IsDominatingSet
      (({.inl 0, .inl 2, .inl 4} : Finset (Fin 6 ⊕ Fin a ⊕ Fin 0 ⊕ Fin c)) :
        Set (Fin 6 ⊕ Fin a ⊕ Fin 0 ⊕ Fin c)) := by
  rintro (i | (x | (y | z))) hw
  · fin_cases i <;>
      (solve
        | (exfalso; apply hw; simp)
        | (refine ⟨.inl 0, ?_, ?_⟩ <;> simp)
        | (refine ⟨.inl 2, ?_, ?_⟩ <;> simp))
  · exact ⟨.inl 0, by simp, by simp⟩
  · exact Fin.elim0 y
  · exact ⟨.inl 4, by simp, by simp⟩

/-- Distance between `.inl 0` ($v_1$) and `.inl 2` ($v_5$) in `gammaThreeStarTree a b c` is `2`.
-/
theorem dist_gammaThreeStarTree_zero_two (a b c : ℕ) :
    (gammaThreeStarTree a b c).dist (.inl 0) (.inl 2) = 2 := by
  let p : (gammaThreeStarTree a b c).Walk (.inl 0) (.inl 2) :=
    Walk.cons (by simp : (gammaThreeStarTree a b c).Adj (.inl 0) (.inl 1))
      (Walk.cons (by simp : (gammaThreeStarTree a b c).Adj (.inl 1) (.inl 2)) .nil)
  have hle : (gammaThreeStarTree a b c).dist (.inl 0) (.inl 2) ≤ 2 :=
    (dist_le p).trans_eq rfl
  have hne0 : (gammaThreeStarTree a b c).dist (.inl 0) (.inl 2) ≠ 0 :=
    mt (connected_gammaThreeStarTree a b c).dist_eq_zero_iff.mp (by simp)
  have hne1 : (gammaThreeStarTree a b c).dist (.inl 0) (.inl 2) ≠ 1 :=
    mt dist_eq_one_iff_adj.mp (by simp)
  omega

/-- Three-center path candidate tree $G_2(a, b, c)$ on `Fin 7 ⊕ Fin a ⊕ Fin b ⊕ Fin c`: path
`0 - 1 - 2 - 3 - 4 - 5 - 6` ($v_1 - v_4 - v_5 - v_2 - v_6 - v_7 - v_3$) with `a` pendant leaves at
`0`, `b` pendant leaves at `3`, and `c` pendant leaves at `6`. -/
def gammaThreePathTree (a b c : ℕ) : SimpleGraph (Fin 7 ⊕ Fin a ⊕ Fin b ⊕ Fin c) where
  Adj x y := match x, y with
    | .inl i, .inl j => (pathGraph 7).Adj i j
    | .inl i, .inr (.inl _) => i = 0
    | .inr (.inl _), .inl j => j = 0
    | .inl i, .inr (.inr (.inl _)) => i = 3
    | .inr (.inr (.inl _)), .inl j => j = 3
    | .inl i, .inr (.inr (.inr _)) => i = 6
    | .inr (.inr (.inr _)), .inl j => j = 6
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with _ | (_ | (_ | _)) <;> rcases y with _ | (_ | (_ | _)) <;>
      simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun x h ↦ by
    rcases x with i | (_ | (_ | _))
    · exact (pathGraph 7).loopless.irrefl i h
    all_goals exact h⟩

/-- Definitional expansion of `gammaThreePathTree`. -/
theorem gammaThreePathTree_def (a b c : ℕ) :
    (gammaThreePathTree a b c).Adj = fun x y ↦ match x, y with
      | .inl i, .inl j => (pathGraph 7).Adj i j
      | .inl i, .inr (.inl _) => i = 0
      | .inr (.inl _), .inl j => j = 0
      | .inl i, .inr (.inr (.inl _)) => i = 3
      | .inr (.inr (.inl _)), .inl j => j = 3
      | .inl i, .inr (.inr (.inr _)) => i = 6
      | .inr (.inr (.inr _)), .inl j => j = 6
      | .inr _, .inr _ => False := rfl

/-- Adjacency characterization of `gammaThreePathTree`. -/
@[simp, grind =]
theorem gammaThreePathTree_adj (a b c : ℕ) (x y : Fin 7 ⊕ Fin a ⊕ Fin b ⊕ Fin c) :
    (gammaThreePathTree a b c).Adj x y ↔ match x, y with
      | .inl i, .inl j => (pathGraph 7).Adj i j
      | .inl i, .inr (.inl _) => i = 0
      | .inr (.inl _), .inl j => j = 0
      | .inl i, .inr (.inr (.inl _)) => i = 3
      | .inr (.inr (.inl _)), .inl j => j = 3
      | .inl i, .inr (.inr (.inr _)) => i = 6
      | .inr (.inr (.inr _)), .inl j => j = 6
      | .inr _, .inr _ => False := Iff.rfl

/-- Decidable adjacency for `gammaThreePathTree`. -/
instance instDecidableRelGammaThreePathTreeAdj (a b c : ℕ) :
    DecidableRel (gammaThreePathTree a b c).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable ((pathGraph 7).Adj i j))
  | .inl i, .inr (.inl _) => inferInstanceAs (Decidable (i = 0))
  | .inr (.inl _), .inl j => inferInstanceAs (Decidable (j = 0))
  | .inl i, .inr (.inr (.inl _)) => inferInstanceAs (Decidable (i = 3))
  | .inr (.inr (.inl _)), .inl j => inferInstanceAs (Decidable (j = 3))
  | .inl i, .inr (.inr (.inr _)) => inferInstanceAs (Decidable (i = 6))
  | .inr (.inr (.inr _)), .inl j => inferInstanceAs (Decidable (j = 6))
  | .inr (.inl _), .inr (.inl _) | .inr (.inl _), .inr (.inr (.inl _))
  | .inr (.inl _), .inr (.inr (.inr _)) | .inr (.inr (.inl _)), .inr (.inl _)
  | .inr (.inr (.inl _)), .inr (.inr (.inl _)) | .inr (.inr (.inl _)), .inr (.inr (.inr _))
  | .inr (.inr (.inr _)), .inr (.inl _) | .inr (.inr (.inr _)), .inr (.inr (.inl _))
  | .inr (.inr (.inr _)), .inr (.inr (.inr _)) => isFalse id

/-- Explicit isomorphism identifying `gammaThreePathTree a b c` with
`((pathGraph 7).attachPendantLeaves 3 b).attachTwoLeaves (.inl 0) (.inl 6) a c`. -/
def gammaThreePathTreeIsoAttachTwoLeaves (a b c : ℕ) :
    gammaThreePathTree a b c ≃g
      ((pathGraph 7).attachPendantLeaves 3 b).attachTwoLeaves (.inl 0) (.inl 6) a c where
  toEquiv :=
    { toFun := fun
        | .inl i => .inl (.inl i)
        | .inr (.inl x) => .inr (.inl x)
        | .inr (.inr (.inl y)) => .inl (.inr y)
        | .inr (.inr (.inr z)) => .inr (.inr z)
      invFun := fun
        | .inl (.inl i) => .inl i
        | .inl (.inr y) => .inr (.inr (.inl y))
        | .inr (.inl x) => .inr (.inl x)
        | .inr (.inr z) => .inr (.inr (.inr z))
      left_inv := fun x ↦ by rcases x with _ | (_ | (_ | _)) <;> rfl
      right_inv := fun y ↦ by rcases y with (_ | _) | (_ | _) <;> rfl }
  map_rel_iff' := fun {x y} ↦ by
    rcases x with _ | (_ | (_ | _)) <;> rcases y with _ | (_ | (_ | _)) <;> simp

@[simp, grind =]
theorem gammaThreePathTreeIsoAttachTwoLeaves_apply_inl (a b c : ℕ) (i : Fin 7) :
    gammaThreePathTreeIsoAttachTwoLeaves a b c (.inl i) = .inl (.inl i) := rfl

@[simp, grind =]
theorem gammaThreePathTreeIsoAttachTwoLeaves_apply_inr_inl (a b c : ℕ) (x : Fin a) :
    gammaThreePathTreeIsoAttachTwoLeaves a b c (.inr (.inl x)) = .inr (.inl x) := rfl

@[simp, grind =]
theorem gammaThreePathTreeIsoAttachTwoLeaves_apply_inr_inr_inl (a b c : ℕ) (y : Fin b) :
    gammaThreePathTreeIsoAttachTwoLeaves a b c (.inr (.inr (.inl y))) = .inl (.inr y) := rfl

@[simp, grind =]
theorem gammaThreePathTreeIsoAttachTwoLeaves_apply_inr_inr_inr (a b c : ℕ) (z : Fin c) :
    gammaThreePathTreeIsoAttachTwoLeaves a b c (.inr (.inr (.inr z))) = .inr (.inr z) := rfl

/-- Symmetry of `(pathGraph 7).attachPendantLeaves 3 b` swapping endpoints `.inl 0` and `.inl 6`
after deletion, used to invoke Lin–Guo leaf-transfer monotonicity on `gammaThreePathTree`. -/
def pathGraphSevenAttachLeavesDeleteInlZeroIsoDeleteInlSix (b : ℕ) :
    ((pathGraph 7).attachPendantLeaves 3 b).induce {w | w ≠ .inl 0} ≃g
      ((pathGraph 7).attachPendantLeaves 3 b).induce {w | w ≠ .inl 6} where
  toEquiv :=
    { toFun := fun ⟨w, hw⟩ ↦ match w with
        | .inl i => ⟨.inl i.rev, fun h ↦ hw (by
            have hi : i.rev = 6 := Sum.inl.inj h
            have h0 : i = 0 := by fin_cases i <;> simp_all [Fin.rev]
            exact congrArg Sum.inl h0)⟩
        | .inr j => ⟨.inr j, Sum.inr_ne_inl⟩
      invFun := fun ⟨w, hw⟩ ↦ match w with
        | .inl i => ⟨.inl i.rev, fun h ↦ hw (by
            have hi : i.rev = 0 := Sum.inl.inj h
            have h6 : i = 6 := by fin_cases i <;> simp_all [Fin.rev]
            exact congrArg Sum.inl h6)⟩
        | .inr j => ⟨.inr j, Sum.inr_ne_inl⟩
      left_inv := fun ⟨w, _⟩ ↦ by cases w <;> simp
      right_inv := fun ⟨w, _⟩ ↦ by cases w <;> simp }
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ⟨i | _, hx⟩ <;> rcases y with ⟨j | _, hy⟩
    · simp only [Equiv.coe_fn_mk, comap_adj, Function.Embedding.coe_subtype,
        attachPendantLeaves_adj]
      fin_cases i <;> fin_cases j <;> decide
    · simp only [Equiv.coe_fn_mk, comap_adj, Function.Embedding.coe_subtype,
        attachPendantLeaves_adj]
      fin_cases i <;> decide
    · simp only [Equiv.coe_fn_mk, comap_adj, Function.Embedding.coe_subtype,
        attachPendantLeaves_adj]
      fin_cases j <;> decide
    · simp

/-- Every `gammaThreePathTree a b c` is a tree. -/
theorem isTree_gammaThreePathTree (a b c : ℕ) : (gammaThreePathTree a b c).IsTree :=
  (gammaThreePathTreeIsoAttachTwoLeaves a b c).isTree_iff.mpr
    (((isTree_pathGraph_add_one 6).attachPendantLeaves 3 b).attachTwoLeaves (.inl 0) (.inl 6) a c)

/-- Every `gammaThreePathTree a b c` is connected. -/
theorem connected_gammaThreePathTree (a b c : ℕ) : (gammaThreePathTree a b c).Connected :=
  (isTree_gammaThreePathTree a b c).connected

/-- Vertex cardinality of `gammaThreePathTree a b c` equals `7 + a + b + c`. -/
theorem card_gammaThreePathTree (a b c : ℕ) :
    Fintype.card (Fin 7 ⊕ Fin a ⊕ Fin b ⊕ Fin c) = 7 + a + b + c := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]; omega

/-- For `1 ≤ a` and `1 ≤ c` (and ALL `b : ℕ`, including `b = 0`), the domination number of
`gammaThreePathTree a b c` equals `3`. -/
theorem dominationNumber_gammaThreePathTree {a b c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) :
    (gammaThreePathTree a b c).dominationNumber = 3 := by
  refine le_antisymm ?_ ?_
  · let D : Finset (Fin 7 ⊕ Fin a ⊕ Fin b ⊕ Fin c) := {.inl 0, .inl 3, .inl 6}
    have hD : (gammaThreePathTree a b c).IsDominatingSet
        (D : Set (Fin 7 ⊕ Fin a ⊕ Fin b ⊕ Fin c)) := by
      rintro (i | (x | (y | z))) hw
      · fin_cases i <;>
          (solve
            | (exfalso; apply hw; simp [D])
            | (refine ⟨.inl 0, ?_, ?_⟩ <;> simp [D, pathGraph_adj])
            | (refine ⟨.inl 3, ?_, ?_⟩ <;> simp [D, pathGraph_adj])
            | (refine ⟨.inl 6, ?_, ?_⟩ <;> simp [D, pathGraph_adj]))
      · exact ⟨.inl 0, by simp [D], by simp⟩
      · exact ⟨.inl 3, by simp [D], by simp⟩
      · exact ⟨.inl 6, by simp [D], by simp⟩
    exact ((gammaThreePathTree a b c).dominationNumber_le_of_isDominatingSet hD).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1))
  · obtain ⟨D, hD, hcard⟩ :=
      (gammaThreePathTree a b c).exists_isDominatingSet_card_eq_dominationNumber
    rw [← hcard]
    let f : Fin 3 → Fin 7 ⊕ Fin a ⊕ Fin b ⊕ Fin c :=
      ![.inr (.inl ⟨0, ha⟩), .inl 3, .inr (.inr (.inr ⟨0, hc⟩))]
    refine card_le_of_isDominatingSet_of_pairwise_disjoint hD f fun i j hij x ↦ ?_
    fin_cases i <;> fin_cases j <;> simp at hij
    all_goals
      rcases x with u | (_ | (_ | _)) <;> [fin_cases u; skip; skip; skip] <;>
        simp [f, pathGraph_adj]

/-- For `1 ≤ a` and `1 ≤ c`, `gammaThreePathTree a b c` belongs to
$\mathbb{G}_{7 + a + b + c, 3}$. -/
theorem inDominationClass_gammaThreePathTree {a b c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) :
    InDominationClass (gammaThreePathTree a b c) (7 + a + b + c) 3 :=
  ⟨connected_gammaThreePathTree a b c, card_gammaThreePathTree a b c,
    dominationNumber_gammaThreePathTree ha hc⟩

end GammaThreeFamilies

/-! ### 4. Section 5 Odd-Order Candidate $H'_m$ and One-Fork Tree $D_k$ -/

section HalfOrderAndOneFork

/-- Odd-order candidate tree $H'_m$ on `(Fin m ⊕ Fin m) ⊕ Unit` ($2m + 1$ vertices, `1 ≤ m`),
obtained from `(pathGraph m).coronaK1` by subdividing the diameter pendant edge at index `0`. -/
def oddHalfDomCandidate (m : ℕ) (hm : 1 ≤ m) : SimpleGraph ((Fin m ⊕ Fin m) ⊕ Unit) :=
  ((pathGraph m).coronaK1).subdivideEdge s(.inl ⟨0, hm⟩, .inr ⟨0, hm⟩)

/-- Definitional expansion of `oddHalfDomCandidate`. -/
theorem oddHalfDomCandidate_def (m : ℕ) (hm : 1 ≤ m) :
    oddHalfDomCandidate m hm =
      ((pathGraph m).coronaK1).subdivideEdge s(.inl ⟨0, hm⟩, .inr ⟨0, hm⟩) := rfl

/-- Adjacency characterization of `oddHalfDomCandidate`. -/
@[simp, grind =]
theorem oddHalfDomCandidate_adj (m : ℕ) (hm : 1 ≤ m) (x y : (Fin m ⊕ Fin m) ⊕ Unit) :
    (oddHalfDomCandidate m hm).Adj x y ↔
      (((pathGraph m).coronaK1).subdivideEdge s(.inl ⟨0, hm⟩, .inr ⟨0, hm⟩)).Adj x y := Iff.rfl

/-- Decidable adjacency for `oddHalfDomCandidate`. -/
instance instDecidableRelOddHalfDomCandidateAdj (m : ℕ) (hm : 1 ≤ m) :
    DecidableRel (oddHalfDomCandidate m hm).Adj :=
  inferInstanceAs
    (DecidableRel (((pathGraph m).coronaK1).subdivideEdge s(.inl ⟨0, hm⟩, .inr ⟨0, hm⟩)).Adj)

/-- Every `oddHalfDomCandidate m hm` is a tree. -/
theorem isTree_oddHalfDomCandidate (m : ℕ) (hm : 1 ≤ m) : (oddHalfDomCandidate m hm).IsTree := by
  have hPm : (pathGraph m).IsTree := isTree_pathGraph.mpr (by omega)
  have he : s(.inl ⟨0, hm⟩, .inr ⟨0, hm⟩) ∈ ((pathGraph m).coronaK1).edgeSet := by
    simp [coronaK1_adj_inl_inr]
  exact hPm.coronaK1.subdivideEdge he

/-- Every `oddHalfDomCandidate m hm` is connected. -/
theorem connected_oddHalfDomCandidate (m : ℕ) (hm : 1 ≤ m) :
    (oddHalfDomCandidate m hm).Connected := (isTree_oddHalfDomCandidate m hm).connected

/-- Vertex cardinality of `oddHalfDomCandidate m hm` equals `2 * m + 1`. -/
theorem card_oddHalfDomCandidate (m : ℕ) : Fintype.card ((Fin m ⊕ Fin m) ⊕ Unit) = 2 * m + 1 := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, two_mul]

/-- The domination number of `oddHalfDomCandidate m hm` equals `m`. -/
theorem dominationNumber_oddHalfDomCandidate {m : ℕ} (hm : 1 ≤ m) :
    (oddHalfDomCandidate m hm).dominationNumber = m := by
  refine le_antisymm ?_ ?_
  · let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 1 ≤ i.val
    let D : Finset ((Fin m ⊕ Fin m) ⊕ Unit) :=
      insert (.inr ()) (S.image fun i ↦ Sum.inl (.inl i))
    have hD : (oddHalfDomCandidate m hm).IsDominatingSet
        (D : Set ((Fin m ⊕ Fin m) ⊕ Unit)) := by
      rintro ((i | i) | ⟨⟩) hw
      · have hi0 : i = ⟨0, hm⟩ := by
          by_contra hne
          have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
          exact hw (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩, rfl⟩)))
        refine ⟨.inr (), by simp [D], ?_⟩
        rw [oddHalfDomCandidate_adj, subdivideEdge_adj_inl_inr, hi0]
        exact Sym2.mem_mk_left _ _
      · by_cases hi0 : i = ⟨0, hm⟩
        · refine ⟨.inr (), by simp [D], ?_⟩
          rw [oddHalfDomCandidate_adj, subdivideEdge_adj_inl_inr, hi0]
          exact Sym2.mem_mk_right _ _
        · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero fun h0 ↦ hi0 (Fin.ext h0)
          refine ⟨.inl (.inl i), Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩, rfl⟩)), ?_⟩
          rw [oddHalfDomCandidate_adj, subdivideEdge_adj_inl_inl]
          refine ⟨(coronaK1_adj_inr_inl (pathGraph m) i i).mpr rfl, fun heq ↦ ?_⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · cases h1
          · exact hi0 (Sum.inr.inj h1)
      · exact absurd (by simp [D]) hw
    have hS_eq : S = Finset.univ.erase ⟨0, hm⟩ := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true,
        ne_eq, Fin.ext_iff]
      change 1 ≤ i.val ↔ i.val ≠ 0
      omega
    have hcard : D.card = m := by
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective S fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h),
        hS_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    exact ((oddHalfDomCandidate m hm).dominationNumber_le_of_isDominatingSet hD).trans_eq hcard
  · have he : s(.inl (⟨0, hm⟩ : Fin m), .inr ⟨0, hm⟩) ∈ ((pathGraph m).coronaK1).edgeSet := by
      simp [coronaK1_adj_inl_inr]
    rw [oddHalfDomCandidate_def]
    simpa [dominationNumber_coronaK1, Fintype.card_fin] using
      dominationNumber_le_dominationNumber_subdivideEdge he

/-- `oddHalfDomCandidate m hm` belongs to $\mathbb{G}_{2m + 1, m}$. -/
theorem inDominationClass_oddHalfDomCandidate {m : ℕ} (hm : 1 ≤ m) :
    InDominationClass (oddHalfDomCandidate m hm) (2 * m + 1) m :=
  ⟨connected_oddHalfDomCandidate m hm, card_oddHalfDomCandidate m,
    dominationNumber_oddHalfDomCandidate hm⟩

/-- One-fork tree `dGraph k` ($D_{k+4}$) on `Fin (k + 2) ⊕ Fin 2`, obtained by attaching `2`
pendant leaves at endpoint `0` of `pathGraph (k + 2)`. -/
def dGraph (k : ℕ) : SimpleGraph (Fin (k + 2) ⊕ Fin 2) :=
  (pathGraph (k + 2)).attachPendantLeaves 0 2

/-- Definitional expansion of `dGraph`. -/
theorem dGraph_def (k : ℕ) : dGraph k = (pathGraph (k + 2)).attachPendantLeaves 0 2 := rfl

/-- Adjacency characterization of `dGraph`. -/
@[simp, grind =]
theorem dGraph_adj (k : ℕ) (x y : Fin (k + 2) ⊕ Fin 2) :
    (dGraph k).Adj x y ↔ ((pathGraph (k + 2)).attachPendantLeaves 0 2).Adj x y := Iff.rfl

/-- Decidable adjacency for `dGraph`. -/
instance instDecidableRelDGraphAdj (k : ℕ) : DecidableRel (dGraph k).Adj :=
  inferInstanceAs (DecidableRel ((pathGraph (k + 2)).attachPendantLeaves 0 2).Adj)

/-- Every `dGraph k` is a tree. -/
theorem isTree_dGraph (k : ℕ) : (dGraph k).IsTree :=
  (isTree_pathGraph_add_one (k + 1)).attachPendantLeaves 0 2

/-- Every `dGraph k` is connected. -/
theorem connected_dGraph (k : ℕ) : (dGraph k).Connected := (isTree_dGraph k).connected

/-- Vertex cardinality of `dGraph k` equals `k + 4`. -/
theorem card_dGraph (k : ℕ) : Fintype.card (Fin (k + 2) ⊕ Fin 2) = k + 4 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

private lemma dGraph_neighborFinset (k : ℕ) (x : Fin (k + 2) ⊕ Fin 2) :
    (dGraph k).neighborFinset x = match x with
      | .inr _ => {.inl 0}
      | .inl j =>
        if j.val = 0 then {.inr 0, .inr 1, .inl 1}
        else if hk : j.val ≤ k then {.inl ⟨j.val - 1, by omega⟩, .inl ⟨j.val + 1, by omega⟩}
        else {.inl ⟨k, by omega⟩} := by
  ext y
  rcases x with j | p <;> rcases y with j' | q
  · rw [mem_neighborFinset, dGraph_adj, attachPendantLeaves_adj]
    dsimp only; split_ifs with h0 hk
    · simp only [pathGraph_adj, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
        reduceCtorEq, false_or, Fin.ext_iff, Fin.val_one]; omega
    · simp only [pathGraph_adj, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
        Fin.ext_iff]; omega
    · simp only [pathGraph_adj, Finset.mem_singleton, Sum.inl.injEq, Fin.ext_iff]; omega
  · rw [mem_neighborFinset, dGraph_adj, attachPendantLeaves_adj]
    dsimp only; split_ifs with h0 hk
    · have hj : j = 0 := Fin.ext (by simp [h0])
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq, or_false]
      fin_cases q <;> simp [hj]
    · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, iff_false]
      exact fun h ↦ h0 (by rw [h, Fin.val_zero])
    · simp only [Finset.mem_singleton, reduceCtorEq, iff_false]
      exact fun h ↦ h0 (by rw [h, Fin.val_zero])
  · simp only [mem_neighborFinset, dGraph_adj, attachPendantLeaves_adj, Finset.mem_singleton,
      Sum.inl.injEq]
  · simp only [mem_neighborFinset, dGraph_adj, attachPendantLeaves_adj, Finset.mem_singleton,
      reduceCtorEq]

private lemma finTwo_eq_zero_of_inr_ne {α : Type*} {p : Fin 2}
    (h : (Sum.inr p : α ⊕ Fin 2) ≠ .inr 1) : p = 0 :=
  Fin.ext (by have := p.isLt; have : p.val ≠ 1 := fun h1 ↦ h (congrArg Sum.inr (Fin.ext h1)); omega)

private def dGraphDeleteLeafIsoPathGraph (k : ℕ) :
    (dGraph k).deleteVertex (.inr 1) ≃g pathGraph (k + 3) where
  toEquiv :=
    { toFun := fun ⟨x, _⟩ ↦ match x with
        | .inr _ => 0
        | .inl j => ⟨j.val + 1, by omega⟩
      invFun := fun m ↦
        if hm : m.val = 0 then ⟨.inr 0, by simp⟩
        else ⟨.inl ⟨m.val - 1, by omega⟩, Sum.inl_ne_inr⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        dsimp only
        rcases x with j | p
        · rw [dite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero j.val))]
          exact Subtype.ext (congrArg Sum.inl (Fin.ext (Nat.succ_sub_one j.val)))
        · obtain rfl := finTwo_eq_zero_of_inr_ne hx; rfl
      right_inv := fun m ↦ by
        dsimp only
        by_cases hm : m.val = 0
        · rw [dite_eq_left hm]; exact Fin.ext hm.symm
        · rw [dite_eq_right hm]; exact Fin.ext (by dsimp; omega) }
  map_rel_iff' := fun {a b} ↦ by
    rcases a with ⟨i | p, ha⟩ <;> rcases b with ⟨j | q, hb⟩
    · simp only [Equiv.coe_fn_mk, deleteVertex_adj, dGraph_adj, attachPendantLeaves_adj,
        pathGraph_adj]
      omega
    · obtain rfl := finTwo_eq_zero_of_inr_ne hb
      simp only [Equiv.coe_fn_mk, deleteVertex_adj, dGraph_adj, attachPendantLeaves_adj,
        pathGraph_adj, Fin.ext_iff, Fin.val_zero]; omega
    · obtain rfl := finTwo_eq_zero_of_inr_ne ha
      simp only [Equiv.coe_fn_mk, deleteVertex_adj, dGraph_adj, attachPendantLeaves_adj,
        pathGraph_adj, Fin.ext_iff, Fin.val_zero]; omega
    · obtain rfl := finTwo_eq_zero_of_inr_ne ha
      obtain rfl := finTwo_eq_zero_of_inr_ne hb
      simp only [Equiv.coe_fn_mk, deleteVertex_adj, dGraph_adj, attachPendantLeaves_adj,
        pathGraph_adj, Fin.val_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self]

/-- The domination number of `dGraph k` equals `(k + 5) / 3`. -/
theorem dominationNumber_dGraph (k : ℕ) : (dGraph k).dominationNumber = (k + 5) / 3 := by
  have hdeg0 : (dGraph k).degree (.inr 0) = 1 := by
    rw [← card_neighborFinset_eq_degree, dGraph_neighborFinset, Finset.card_singleton]
  have hdeg1 : (dGraph k).degree (.inr 1) = 1 := by
    rw [← card_neighborFinset_eq_degree, dGraph_neighborFinset, Finset.card_singleton]
  have hadj0 : (dGraph k).Adj (.inl 0) (.inr 0) := by simp
  have hadj1 : (dGraph k).Adj (.inl 0) (.inr 1) := by simp
  rw [← dominationNumber_eq_dominationNumber_deleteVertex_of_two_leaf_neighbors
      (dGraph k) (by simp) hdeg1 hdeg0 hadj1.symm hadj0.symm,
    (dGraphDeleteLeafIsoPathGraph k).dominationNumber_eq, dominationNumber_pathGraph]

/-- `dGraph k` belongs to $\mathbb{G}_{k + 4, (k + 5) / 3}$. -/
theorem inDominationClass_dGraph (k : ℕ) :
    InDominationClass (dGraph k) (k + 4) ((k + 5) / 3) :=
  ⟨connected_dGraph k, card_dGraph k, dominationNumber_dGraph k⟩

/-- The real adjacency spectral radius of `dGraph k` equals `2 * cos (π / (2k + 6))`. -/
theorem adjSpectralRadius_dGraph (k : ℕ) :
    (dGraph k).adjSpectralRadius = 2 * Real.cos (Real.pi / (2 * (k : ℝ) + 6)) := by
  let θ : ℝ := Real.pi / (2 * (k : ℝ) + 6)
  let v : Fin (k + 2) ⊕ Fin 2 → ℝ := fun
    | .inl j => 2 * Real.cos (((j.val : ℝ) + 1) * θ)
    | .inr _ => 1
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_sum : ((k : ℝ) + 3) * θ = Real.pi / 2 := by
    dsimp [θ]; field_simp; ring
  have hv_nn : ∀ x, 0 ≤ v x := by
    rintro (j | p)
    · have hle : ((j.val : ℝ) + 1) ≤ (k : ℝ) + 2 := by
        exact_mod_cast (by omega : j.val + 1 ≤ k + 2)
      have hlt : ((j.val : ℝ) + 1) * θ < Real.pi / 2 := by
        calc ((j.val : ℝ) + 1) * θ ≤ ((k : ℝ) + 2) * θ :=
              mul_le_mul_of_nonneg_right hle hθ_pos.le
          _ < ((k : ℝ) + 3) * θ := mul_lt_mul_of_pos_right (by linarith) hθ_pos
          _ = Real.pi / 2 := hθ_sum
      have hpos : 0 < ((j.val : ℝ) + 1) * θ := mul_pos (by positivity) hθ_pos
      have hcos : 0 < Real.cos (((j.val : ℝ) + 1) * θ) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
      exact mul_nonneg (by norm_num) hcos.le
    · norm_num [v]
  have hv_ne : v ≠ 0 := fun h0 ↦ by have := congrFun h0 (.inr 0); norm_num [v] at this
  have heig : (dGraph k).adjMatrix ℝ *ᵥ v = (2 * Real.cos θ) • v := by
    ext x
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, dGraph_neighborFinset]
    rcases x with j | p
    · dsimp only
      split_ifs with h0 hk
      · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
        simp only [v, h0, Nat.cast_zero, zero_add, one_mul, Fin.val_one, Nat.cast_one]
        have h2 : (1 + (1 : ℝ)) * θ = 2 * θ := by ring
        rw [h2, Real.cos_two_mul]
        ring
      · rw [Finset.sum_pair (by simp [Fin.ext_iff])]
        simp only [v]
        rw [Nat.cast_sub (by omega : 1 ≤ j.val), Nat.cast_add, Nat.cast_one]
        have h1 : ((j.val : ℝ) - 1 + 1) * θ = ((j.val : ℝ) + 1) * θ - θ := by ring
        have h2 : ((j.val : ℝ) + 1 + 1) * θ = ((j.val : ℝ) + 1) * θ + θ := by ring
        rw [h1, h2]
        linear_combination -2 * Real.two_mul_cos_mul_cos (((j.val : ℝ) + 1) * θ) θ
      · rw [Finset.sum_singleton]
        have hj : j.val = k + 1 := by omega
        simp only [v, hj, Nat.cast_add, Nat.cast_one]
        have h1 : ((k : ℝ) + 1 + 1) * θ = ((k : ℝ) + 2) * θ := by ring
        have h2 : ((k : ℝ) + 2) * θ - θ = ((k : ℝ) + 1) * θ := by ring
        have h3 : ((k : ℝ) + 2) * θ + θ = Real.pi / 2 := by linarith [hθ_sum]
        have hprod := Real.two_mul_cos_mul_cos (((k : ℝ) + 2) * θ) θ
        rw [h2, h3, Real.cos_pi_div_two, add_zero] at hprod
        rw [h1]
        linear_combination -2 * hprod
    · rw [Finset.sum_singleton]
      simp [v]
  exact ((connected_dGraph k).eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul hv_nn hv_ne heig).symm

/-- Every `dGraph k` has adjacency spectral radius strictly less than `2`. -/
theorem adjSpectralRadius_dGraph_lt_two (k : ℕ) : (dGraph k).adjSpectralRadius < 2 := by
  rw [adjSpectralRadius_dGraph]
  have hθ_pos : 0 < Real.pi / (2 * (k : ℝ) + 6) := div_pos Real.pi_pos (by positivity)
  have hθ_lt : Real.pi / (2 * (k : ℝ) + 6) < Real.pi :=
    div_lt_self Real.pi_pos (by linarith [show (0 : ℝ) ≤ k by positivity])
  have hcos : Real.cos (Real.pi / (2 * (k : ℝ) + 6)) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hθ_pos.le, hθ_lt.le⟩ hθ_pos
  linarith

end HalfOrderAndOneFork

end Papers.arxiv_2212_01017
