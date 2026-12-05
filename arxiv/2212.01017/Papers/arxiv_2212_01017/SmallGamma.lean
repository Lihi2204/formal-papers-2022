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

public import Papers.arxiv_2212_01017.DistanceMin

import PaperLib.Combinatorics.SpectralGraph.CollatzSinogowitz
import PaperLib.Combinatorics.SpectralGraph.TreeCharpoly
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Spectral Minimizers in $\mathbb{G}_{n,\gamma}$ for $\gamma \in \{1, 2, \lceil n/3 \rceil\}$

Formalization of Section 3, Theorem 3.1 of Chang Liu, Jianping Li, and Zheng Xie, *The minimum
spectral radius of graphs with a given domination number* (`arXiv:2212.01017`,
`Manuscript_radomin_0812.tex`, lines 346–368):

- **Case $\gamma = 1$ (`n ≥ 1`)**: the star graph $S_n$ is the unique spectral minimizer in
  $\mathbb{G}_{n,1}$ (`inDominationClass_starGraph`,
  `adjSpectralRadius_starGraph_le_of_inDominationClass`,
  `adjSpectralRadius_eq_starGraph_iff_of_inDominationClass`,
  `isDominationSpectralMinimizer_starGraph`, `isDominationSpectralMinimizer_gamma_one_iff`).
- **Case $\gamma = \lceil n/3 \rceil = (n + 2) / 3$ (`n ≥ 1`)**: by the Collatz–Sinogowitz theorem,
  the path graph $P_n$ is the unique spectral minimizer in $\mathbb{G}_{n, \lceil n/3 \rceil}$
  (`adjSpectralRadius_pathGraph_le_of_inDominationClass`,
  `adjSpectralRadius_eq_pathGraph_iff_of_inDominationClass`,
  `isDominationSpectralMinimizer_pathGraph`,
  `isDominationSpectralMinimizer_gamma_ceil_div_three_iff`).
- **Case $\gamma = 2$ (`4 ≤ n`, automatically forced by Ore's bound)**: the balanced double star
  $H_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}$ (`gammaTwoMinimizerGraph n`) is the unique spectral
  minimizer in $\mathbb{G}_{n,2}$, verified via explicit path isomorphisms for $n \in \{4, 5, 6\}$
  (`gammaTwoMinimizerGraphFourIsoPathFour`, `gammaTwoMinimizerGraphFiveIsoPathFive`,
  `gammaTwoMinimizerGraphSixIsoPathSix`) and via Theorem 2.13 (`DistanceMin.lean`) combined with
  the Lin–Guo symmetric leaf-transfer theorem
  (`Connected.adjSpectralRadius_attachTwoLeaves_balanced_lt`) for $n \ge 7$
  (`adjSpectralRadius_gammaTwoMinimizerGraph_le_of_inDominationClass`,
  `adjSpectralRadius_eq_gammaTwoMinimizerGraph_iff_of_inDominationClass`,
  `isDominationSpectralMinimizer_gammaTwoMinimizerGraph`,
  `isDominationSpectralMinimizer_gamma_two_iff`).
- **Unified Theorem 3.1 and non-vacuity witnesses**: `theorem_three_one` and
  `exists_witness_smallGamma_minimizers`.

All proofs rely solely on standard Lean axioms.

## Source correspondence

Corresponds to `Manuscript_radomin_0812.tex` (`arXiv:2212.01017`,
Section 3, Theorem 3.1, lines 346–368, `fig7H2.png`).
-/

public section

namespace Papers.arxiv_2212_01017

open SimpleGraph

/-! ### 1. Case $\gamma = 1$: Star Graph $S_n$ -/

section GammaOne

private noncomputable def starGraphIsoOfCardEq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq W] (c : V) (d : W) (hcard : Fintype.card V = Fintype.card W) :
    starGraph c ≃g starGraph d :=
  let φ : V ≃ W := Fintype.equivOfCardEq hcard
  let f : V ≃ W := φ.trans (Equiv.swap (φ c) d)
  have hfc : ∀ x : V, f x = d ↔ x = c := fun x ↦ by
    dsimp [f]
    constructor
    · intro h
      have h1 : φ x = φ c :=
        (Equiv.swap (φ c) d).injective (h.trans (Equiv.swap_apply_left _ _).symm)
      exact φ.injective h1
    · intro h; subst h; exact Equiv.swap_apply_left _ _
  { toEquiv := f
    map_rel_iff' := fun {x y} ↦ by simp only [starGraph_adj, f.injective.ne_iff, hfc] }

private lemma gammaOne_spectral_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (hn : 1 ≤ n) (hG : InDominationClass G n 1) :
    (starGraph (⟨0, hn⟩ : Fin n)).adjSpectralRadius ≤ G.adjSpectralRadius ∧
      (G.adjSpectralRadius = (starGraph (⟨0, hn⟩ : Fin n)).adjSpectralRadius ↔
        Nonempty (G ≃g starGraph (⟨0, hn⟩ : Fin n))) := by
  classical
  obtain ⟨hG_conn, hcard, hdom⟩ := (inDominationClass_iff G n 1).mp hG
  obtain ⟨D, hD, hDcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (hDcard.trans hdom)
  have hadj_v : ∀ x : V, x ≠ v → G.Adj x v := fun x hx ↦ by
    obtain ⟨d, hd, hxd⟩ := hD x (by simpa using hx)
    rw [Finset.mem_coe, Finset.mem_singleton] at hd
    rwa [hd] at hxd
  have hle : starGraph v ≤ G := fun a b hab ↦ by
    obtain ⟨hne, rfl | rfl⟩ := starGraph_adj.mp hab
    exacts [(hadj_v b hne.symm).symm, hadj_v a hne]
  let e : starGraph (⟨0, hn⟩ : Fin n) ≃g starGraph v :=
    starGraphIsoOfCardEq (⟨0, hn⟩ : Fin n) v (by rw [Fintype.card_fin, hcard])
  have he_rad : (starGraph (⟨0, hn⟩ : Fin n)).adjSpectralRadius =
      (starGraph v).adjSpectralRadius := e.adjSpectralRadius_eq
  have hmono : (starGraph v).adjSpectralRadius ≤ G.adjSpectralRadius := adjSpectralRadius_mono hle
  refine ⟨he_rad.symm ▸ hmono, ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ φ.adjSpectralRadius_eq⟩⟩
  have hSG : starGraph v = G :=
    (hG_conn.adjSpectralRadius_eq_iff_eq_of_le_right hle).mp (heq.trans he_rad).symm
  exact ⟨(show G ≃g starGraph v by subst hSG; exact Iso.refl).trans e.symm⟩

/-- For `1 ≤ n`, the star graph `starGraph ⟨0, hn⟩` on `Fin n` belongs to $\mathbb{G}_{n,1}$. -/
theorem inDominationClass_starGraph {n : ℕ} (hn : 1 ≤ n) :
    InDominationClass (starGraph (⟨0, hn⟩ : Fin n)) n 1 :=
  ⟨connected_starGraph _, Fintype.card_fin n, dominationNumber_starGraph _⟩

/-- For `1 ≤ n`, every graph `G` in $\mathbb{G}_{n,1}$ has adjacency spectral radius at least that
of `starGraph ⟨0, hn⟩`. -/
theorem adjSpectralRadius_starGraph_le_of_inDominationClass {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hn : 1 ≤ n)
    (hG : InDominationClass G n 1) :
    (starGraph (⟨0, hn⟩ : Fin n)).adjSpectralRadius ≤ G.adjSpectralRadius :=
  (gammaOne_spectral_aux hn hG).1

/-- For `1 ≤ n`, a graph `G` in $\mathbb{G}_{n,1}$ attains the minimum spectral radius
`(starGraph ⟨0, hn⟩).adjSpectralRadius` if and only if `G ≃g starGraph ⟨0, hn⟩`. -/
theorem adjSpectralRadius_eq_starGraph_iff_of_inDominationClass {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hn : 1 ≤ n)
    (hG : InDominationClass G n 1) :
    G.adjSpectralRadius = (starGraph (⟨0, hn⟩ : Fin n)).adjSpectralRadius ↔
      Nonempty (G ≃g starGraph (⟨0, hn⟩ : Fin n)) :=
  (gammaOne_spectral_aux hn hG).2

/-- For `1 ≤ n`, the star graph `starGraph ⟨0, hn⟩` on `Fin n` is a spectral minimizer in
$\mathbb{G}_{n,1}$. -/
theorem isDominationSpectralMinimizer_starGraph {n : ℕ} (hn : 1 ≤ n) :
    IsDominationSpectralMinimizer (starGraph (⟨0, hn⟩ : Fin n)) n 1 :=
  (isDominationSpectralMinimizer_iff _ n 1).mpr
    ⟨inDominationClass_starGraph hn, fun _ _ hH ↦
      adjSpectralRadius_starGraph_le_of_inDominationClass hn hH⟩

/-- For `1 ≤ n`, a graph `G` is a spectral minimizer in $\mathbb{G}_{n,1}$ if and only if
`G ∈ 𝔾_{n,1}` and `G ≃g starGraph ⟨0, hn⟩`. -/
theorem isDominationSpectralMinimizer_gamma_one_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hn : 1 ≤ n) :
    IsDominationSpectralMinimizer G n 1 ↔
      InDominationClass G n 1 ∧ Nonempty (G ≃g starGraph (⟨0, hn⟩ : Fin n)) := by
  refine ⟨fun hmin ↦ ?_, fun ⟨_, ⟨φ⟩⟩ ↦ ?_⟩
  · obtain ⟨hG, hle⟩ := (isDominationSpectralMinimizer_iff G n 1).mp hmin
    have heq : G.adjSpectralRadius = (starGraph (⟨0, hn⟩ : Fin n)).adjSpectralRadius :=
      le_antisymm (hle _ (inDominationClass_starGraph hn))
        (adjSpectralRadius_starGraph_le_of_inDominationClass hn hG)
    exact ⟨hG, (adjSpectralRadius_eq_starGraph_iff_of_inDominationClass hn hG).mp heq⟩
  · exact (isDominationSpectralMinimizer_iff_of_iso φ n 1).mpr
      (isDominationSpectralMinimizer_starGraph hn)

end GammaOne

/-! ### 2. Case $\gamma = \lceil n/3 \rceil$: Path Graph $P_n$ -/

section GammaCeilDivThree

private def pathGraphCongr {m n : ℕ} (h : m = n) : pathGraph m ≃g pathGraph n := by
  subst h; exact Iso.refl

private lemma gammaCeilDivThree_spectral_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (hG : InDominationClass G n ((n + 2) / 3)) :
    (pathGraph n).adjSpectralRadius ≤ G.adjSpectralRadius ∧
      (G.adjSpectralRadius = (pathGraph n).adjSpectralRadius ↔ Nonempty (G ≃g pathGraph n)) := by
  obtain ⟨hG_conn, hcard, _⟩ := (inDominationClass_iff G n ((n + 2) / 3)).mp hG
  let isoP : pathGraph (Fintype.card V) ≃g pathGraph n := pathGraphCongr hcard
  have hle : (pathGraph n).adjSpectralRadius ≤ G.adjSpectralRadius :=
    isoP.adjSpectralRadius_eq ▸ hG_conn.adjSpectralRadius_pathGraph_le
  refine ⟨hle, ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ φ.adjSpectralRadius_eq⟩⟩
  have heq' : G.adjSpectralRadius = (pathGraph (Fintype.card V)).adjSpectralRadius :=
    heq.trans isoP.adjSpectralRadius_eq.symm
  obtain ⟨φ⟩ := hG_conn.adjSpectralRadius_eq_pathGraph_iff_nonempty_iso.mp heq'
  exact ⟨φ.trans isoP⟩

/-- Every graph `G` in $\mathbb{G}_{n, (n + 2) / 3}$ has adjacency spectral radius at least that
of `pathGraph n`. -/
theorem adjSpectralRadius_pathGraph_le_of_inDominationClass {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hG : InDominationClass G n ((n + 2) / 3)) :
    (pathGraph n).adjSpectralRadius ≤ G.adjSpectralRadius :=
  (gammaCeilDivThree_spectral_aux hG).1

/-- A graph `G` in $\mathbb{G}_{n, (n + 2) / 3}$ attains the minimum spectral radius
`(pathGraph n).adjSpectralRadius` if and only if `G ≃g pathGraph n`. -/
theorem adjSpectralRadius_eq_pathGraph_iff_of_inDominationClass {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hG : InDominationClass G n ((n + 2) / 3)) :
    G.adjSpectralRadius = (pathGraph n).adjSpectralRadius ↔ Nonempty (G ≃g pathGraph n) :=
  (gammaCeilDivThree_spectral_aux hG).2

/-- For `1 ≤ n`, the path graph `pathGraph n` is a spectral minimizer in
$\mathbb{G}_{n, (n + 2) / 3}$. -/
theorem isDominationSpectralMinimizer_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    IsDominationSpectralMinimizer (pathGraph n) n ((n + 2) / 3) :=
  (isDominationSpectralMinimizer_iff _ n ((n + 2) / 3)).mpr
    ⟨inDominationClass_pathGraph hn, fun _ _ hH ↦
      adjSpectralRadius_pathGraph_le_of_inDominationClass hH⟩

/-- A graph `G` is a spectral minimizer in $\mathbb{G}_{n, (n + 2) / 3}$ if and only if
`G ∈ 𝔾_{n, (n + 2) / 3}` and `G ≃g pathGraph n`. -/
theorem isDominationSpectralMinimizer_gamma_ceil_div_three_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} :
    IsDominationSpectralMinimizer G n ((n + 2) / 3) ↔
      InDominationClass G n ((n + 2) / 3) ∧ Nonempty (G ≃g pathGraph n) := by
  refine ⟨fun hmin ↦ ?_, fun ⟨hG, ⟨φ⟩⟩ ↦ ?_⟩
  · obtain ⟨hG, hle⟩ := (isDominationSpectralMinimizer_iff G n ((n + 2) / 3)).mp hmin
    have hn : 1 ≤ n := by have := hG.1.nonempty; exact hG.2.1 ▸ Fintype.card_pos
    have heq : G.adjSpectralRadius = (pathGraph n).adjSpectralRadius :=
      le_antisymm (hle _ (inDominationClass_pathGraph hn))
        (adjSpectralRadius_pathGraph_le_of_inDominationClass hG)
    exact ⟨hG, (adjSpectralRadius_eq_pathGraph_iff_of_inDominationClass hG).mp heq⟩
  · have hn : 1 ≤ n := by have := hG.1.nonempty; exact hG.2.1 ▸ Fintype.card_pos
    exact (isDominationSpectralMinimizer_iff_of_iso φ n ((n + 2) / 3)).mpr
      (isDominationSpectralMinimizer_pathGraph hn)

end GammaCeilDivThree

/-! ### 3. Case $\gamma = 2$: Balanced Double Star $H_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}$ -/

section GammaTwo

/-- Explicit graph isomorphism `gammaTwoMinimizerGraph 4 ≃g pathGraph 4`. -/
def gammaTwoMinimizerGraphFourIsoPathFour : gammaTwoMinimizerGraph 4 ≃g pathGraph 4 where
  toEquiv :=
    { toFun := fun
        | .inl i => i
        | .inr (.inl j) => j.elim0
        | .inr (.inr k) => k.elim0
      invFun := .inl
      left_inv := fun
        | .inl _ => rfl
        | .inr (.inl j) => j.elim0
        | .inr (.inr k) => k.elim0
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := fun {x y} ↦ by
    rcases x with i | (j | k) <;> rcases y with i' | (j' | k')
    · simp
    · exact j'.elim0
    · exact k'.elim0
    · exact j.elim0
    · exact j.elim0
    · exact j.elim0
    · exact k.elim0
    · exact k.elim0
    · exact k.elim0

/-- Explicit graph isomorphism `gammaTwoMinimizerGraph 5 ≃g pathGraph 5`. -/
def gammaTwoMinimizerGraphFiveIsoPathFive : gammaTwoMinimizerGraph 5 ≃g pathGraph 5 where
  toEquiv :=
    { toFun := fun
        | .inl i => ⟨i.val, by omega⟩
        | .inr (.inl j) => j.elim0
        | .inr (.inr _) => 4
      invFun := fun m ↦ if h : m.val < 4 then .inl ⟨m.val, h⟩ else .inr (.inr 0)
      left_inv := fun
        | .inl i => by simp [i.isLt]
        | .inr (.inl j) => j.elim0
        | .inr (.inr k) => by fin_cases k; rfl
      right_inv := fun m ↦ by fin_cases m <;> rfl }
  map_rel_iff' := fun {x y} ↦ by
    rcases x with i | (j | k) <;> rcases y with i' | (j' | k')
    · fin_cases i <;> fin_cases i' <;> decide
    · exact j'.elim0
    · fin_cases i <;> (fin_cases k'; decide)
    · exact j.elim0
    · exact j.elim0
    · exact j.elim0
    · fin_cases k; fin_cases i' <;> decide
    · exact j'.elim0
    · fin_cases k; fin_cases k'; decide

/-- Explicit graph isomorphism `gammaTwoMinimizerGraph 6 ≃g pathGraph 6`. -/
def gammaTwoMinimizerGraphSixIsoPathSix : gammaTwoMinimizerGraph 6 ≃g pathGraph 6 where
  toEquiv :=
    { toFun := fun
        | .inl i => ⟨i.val + 1, by omega⟩
        | .inr (.inl _) => 0
        | .inr (.inr _) => 5
      invFun := fun m ↦
        if m.val = 0 then .inr (.inl 0)
        else if h : m.val ≤ 4 then .inl ⟨m.val - 1, by omega⟩
        else .inr (.inr 0)
      left_inv := fun
        | .inl i => by simp [show i.val + 1 ≤ 4 by omega]
        | .inr (.inl j) => by fin_cases j; rfl
        | .inr (.inr k) => by fin_cases k; rfl
      right_inv := fun m ↦ by fin_cases m <;> rfl }
  map_rel_iff' := fun {x y} ↦ by
    rcases x with i | (j | k) <;> rcases y with i' | (j' | k')
    · fin_cases i <;> fin_cases i' <;> decide
    · fin_cases i <;> (fin_cases j'; decide)
    · fin_cases i <;> (fin_cases k'; decide)
    · fin_cases j; fin_cases i' <;> decide
    · fin_cases j; fin_cases j'; decide
    · fin_cases j; fin_cases k'; decide
    · fin_cases k; fin_cases i' <;> decide
    · fin_cases k; fin_cases j'; decide
    · fin_cases k; fin_cases k'; decide

private def doubleStarPathFourCongr {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    doubleStarPathFour a₁ b₁ ≃g doubleStarPathFour a₂ b₂ := by
  subst ha; subst hb; exact Iso.refl

private def doubleStarPathFourSymmIso (a b : ℕ) :
    doubleStarPathFour a b ≃g doubleStarPathFour b a := by
  have h3 : TauCeti.pathGraphRevIso 4 3 = (0 : Fin 4) := by
    rw [TauCeti.pathGraphRevIso_apply]; decide
  have h0 : TauCeti.pathGraphRevIso 4 0 = (3 : Fin 4) := by
    rw [TauCeti.pathGraphRevIso_apply]; decide
  have iso2 : (pathGraph 4).attachTwoLeaves 3 0 b a ≃g
      (pathGraph 4).attachTwoLeaves 0 3 b a := by
    simpa [h3, h0] using (TauCeti.pathGraphRevIso 4).attachTwoLeaves 3 0 b a
  exact ((pathGraph 4).attachTwoLeavesSymmIso 0 3 a b).trans iso2

private lemma four_le_of_inDominationClass_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (hG : InDominationClass G n 2) : 4 ≤ n := by
  obtain ⟨hconn, hcard, hdom⟩ := (inDominationClass_iff G n 2).mp hG
  have h2 : 2 ≤ Fintype.card V := hdom ▸ G.dominationNumber_le_card
  have h4 := hconn.two_mul_dominationNumber_le_card h2
  omega

private lemma gammaTwo_iso_doubleStar_of_seven_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (hmin : IsDominationSpectralMinimizer G n 2) (hn7 : 7 ≤ n) :
    ∃ a b : ℕ, a + b = n - 4 ∧ Nonempty (G ≃g doubleStarPathFour a b) := by
  classical
  have hT : G.IsTree := isTree_of_isDominationSpectralMinimizer hmin
  have hcard : Fintype.card V = n := hmin.1.2.1
  have hdom : G.dominationNumber = 2 := hmin.1.2.2
  obtain ⟨D, hD, hDcard'⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  have hDcard : D.card = 2 := hDcard'.trans hdom
  obtain ⟨v₁, v₄, hv₁₄, rfl⟩ := Finset.card_eq_two.mp hDcard
  have hminD := minPairwiseDist_eq_three_of_isDominationSpectralMinimizer hmin le_rfl
    (by omega : 3 * 2 < n) hD hDcard
  have hcard2 : 2 ≤ ({v₁, v₄} : Finset V).card := by rw [Finset.card_pair hv₁₄]
  have hdist14 : G.dist v₁ v₄ = 3 := by
    have hlb : 3 ≤ G.dist v₁ v₄ :=
      (le_minPairwiseDist_iff hcard2 3).mp hminD.ge v₁ (by simp) v₄ (by simp) hv₁₄
    obtain ⟨u, hu, v, hv, huv, hle⟩ := (minPairwiseDist_le_iff hcard2 3).mp hminD.le
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · omega
    · rw [SimpleGraph.dist_comm] at hle; omega
    · exact absurd rfl huv
  let p := hT.uniquePath v₁ v₄
  have hp : p.IsPath := hT.uniquePath_isPath v₁ v₄
  have hplen : p.length = 3 := (hT.uniquePath_length_eq_dist v₁ v₄).trans hdist14
  let v₂ := p.getVert 1
  let v₃ := p.getVert 2
  have hv0 : p.getVert 0 = v₁ := Walk.getVert_zero p
  have hv3 : p.getVert 3 = v₄ := by rw [← hplen]; exact p.getVert_length
  have h12 : G.Adj v₁ v₂ := by simpa [hv0] using p.adj_getVert_succ (i := 0) (by omega)
  have h23 : G.Adj v₂ v₃ := by simpa using p.adj_getVert_succ (i := 1) (by omega)
  have h34 : G.Adj v₃ v₄ := by simpa [hv3] using p.adj_getVert_succ (i := 2) (by omega)
  have hget_inj : ∀ {i j : ℕ}, i ≤ 3 → j ≤ 3 → p.getVert i = p.getVert j → i = j := by
    intro i j hi hj heq
    have hnd := List.nodup_iff_injective_getElem.mp hp.support_nodup
    have h1 : i < p.support.length := by rw [Walk.length_support, hplen]; omega
    have h2 : j < p.support.length := by rw [Walk.length_support, hplen]; omega
    exact congrArg Fin.val (@hnd ⟨i, h1⟩ ⟨j, h2⟩ (by
      dsimp only
      rwa [← Walk.getVert_eq_support_getElem p (by omega),
        ← Walk.getVert_eq_support_getElem p (by omega)]))
  have hv₁₂ : v₁ ≠ v₂ := fun h ↦ by have := hget_inj (by omega) (by omega) (hv0.trans h); omega
  have hv₁₃ : v₁ ≠ v₃ := fun h ↦ by have := hget_inj (by omega) (by omega) (hv0.trans h); omega
  have hv₂₃ : v₂ ≠ v₃ := fun h ↦ by have := hget_inj (by omega) (by omega) h; omega
  have hv₂₄ : v₂ ≠ v₄ := fun h ↦ by have := hget_inj (by omega) (by omega) (h.trans hv3.symm); omega
  have hv₃₄ : v₃ ≠ v₄ := fun h ↦ by have := hget_inj (by omega) (by omega) (h.trans hv3.symm); omega
  have hn13 : ¬ G.Adj v₁ v₃ := by
    simpa [hv0] using hT.isAcyclic.not_adj_getVert_of_add_one_lt hp (i := 0) (j := 2) (by omega)
      (by omega)
  have hn14 : ¬ G.Adj v₁ v₄ := by
    simpa [hv0, hv3] using hT.isAcyclic.not_adj_getVert_of_add_one_lt hp (i := 0) (j := 3)
      (by omega) (by omega)
  have hn24 : ¬ G.Adj v₂ v₄ := by
    simpa [hv3] using hT.isAcyclic.not_adj_getVert_of_add_one_lt hp (i := 1) (j := 3) (by omega)
      (by omega)
  have hn31 : ¬ G.Adj v₃ v₁ := fun h ↦ hn13 h.symm
  have hn41 : ¬ G.Adj v₄ v₁ := fun h ↦ hn14 h.symm
  have hn42 : ¬ G.Adj v₄ v₂ := fun h ↦ hn24 h.symm
  let S : Finset V := {v₁, v₂, v₃, v₄}
  have hS_mem : ∀ z, z ∈ S ↔ z = v₁ ∨ z = v₂ ∨ z = v₃ ∨ z = v₄ := by
    intro z; simp [S]
  have hv₁S : v₁ ∈ S := (hS_mem v₁).mpr (Or.inl rfl)
  have hv₄S : v₄ ∈ S := (hS_mem v₄).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hp_sup : ∀ z ∈ p.support, z ∈ S := fun z hz ↦ by
    obtain ⟨k, hk, hzk⟩ := List.mem_iff_getElem.mp hz
    have hkl : k ≤ 3 := by rw [Walk.length_support, hplen] at hk; omega
    have hzeq : p.getVert k = z := by
      rw [Walk.getVert_eq_support_getElem p (by omega)]; exact hzk
    rw [hS_mem, ← hzeq]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · exact Or.inl hv0
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr hv3))
  have hdom_out : ∀ {x : V}, x ∉ S → G.Adj x v₁ ∨ G.Adj x v₄ := fun {x} hxS ↦ by
    have hxD : x ∉ ({v₁, v₄} : Finset V) := fun h ↦ hxS (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rw [hS_mem]; rcases h with rfl | rfl <;> tauto)
    obtain ⟨d, hd, hxd⟩ := hD x hxD
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> tauto
  have hnot_both : ∀ {x : V}, G.Adj x v₁ → G.Adj x v₄ → False := fun {x} hx1 hx4 ↦ by
    have hd1 : G.dist v₁ x ≤ 1 := (dist_eq_one_iff_adj.mpr hx1.symm).le
    have hd4 : G.dist x v₄ ≤ 1 := (dist_eq_one_iff_adj.mpr hx4).le
    have := hT.connected.dist_triangle (u := v₁) (v := x) (w := v₄)
    omega
  have hno_v₂ : ∀ {x : V}, x ∉ S → ¬ G.Adj v₂ x := fun {x} hxS h2x ↦ by
    rcases hdom_out hxS with hx1 | hx4
    · exact hT.isAcyclic.not_adj_of_adj_start_of_adj_end (Walk.IsPath.nil : (Walk.nil :
          G.Walk v₁ v₁).IsPath) h12 (by simp [hv₁₂.symm]) hx1.symm
        (fun h ↦ hxS ((by simpa using h : x = v₁) ▸ hv₁S)) h2x
    · let q₃₄ : G.Walk v₃ v₄ := Walk.cons h34 .nil
      have hq₃₄ : q₃₄.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hv₃₄])
      have hv₂q : v₂ ∉ q₃₄.support := by simp [q₃₄, hv₂₃, hv₂₄]
      have hxq : x ∉ q₃₄.support := fun h ↦ hxS (by
        simp only [q₃₄, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at h
        rw [hS_mem]; rcases h with rfl | rfl <;> tauto)
      exact hT.isAcyclic.not_adj_of_adj_start_of_adj_end hq₃₄ h23.symm hv₂q hx4.symm hxq h2x
  have hno_v₃ : ∀ {x : V}, x ∉ S → ¬ G.Adj v₃ x := fun {x} hxS h3x ↦ by
    rcases hdom_out hxS with hx1 | hx4
    · let q₁₂ : G.Walk v₁ v₂ := Walk.cons h12 .nil
      have hq₁₂ : q₁₂.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hv₁₂])
      have hv₃q : v₃ ∉ q₁₂.support := by simp [q₁₂, hv₁₃.symm, hv₂₃.symm]
      have hxq : x ∉ q₁₂.support := fun h ↦ hxS (by
        simp only [q₁₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at h
        rw [hS_mem]; rcases h with rfl | rfl <;> tauto)
      exact hT.isAcyclic.not_adj_of_adj_start_of_adj_end hq₁₂ hx1.symm hxq h23 hv₃q h3x.symm
    · exact hT.isAcyclic.not_adj_of_adj_start_of_adj_end (Walk.IsPath.nil : (Walk.nil :
          G.Walk v₄ v₄).IsPath) h34.symm (by simp [hv₃₄]) hx4.symm
        (fun h ↦ hxS ((by simpa using h : x = v₄) ▸ hv₄S)) h3x
  have hno_out : ∀ {x y : V}, x ∉ S → y ∉ S → ¬ G.Adj x y := fun {x y} hxS hyS hxy ↦ by
    have hxp : x ∉ p.support := fun h ↦ hxS (hp_sup x h)
    have hyp : y ∉ p.support := fun h ↦ hyS (hp_sup y h)
    rcases hdom_out hxS with hx1 | hx4 <;> rcases hdom_out hyS with hy1 | hy4
    · exact hT.isAcyclic.not_adj_of_adj_start_of_adj_end (Walk.IsPath.nil : (Walk.nil :
          G.Walk v₁ v₁).IsPath) hx1.symm (fun h ↦ hxS ((by simpa using h : x = v₁) ▸ hv₁S))
        hy1.symm (fun h ↦ hyS ((by simpa using h : y = v₁) ▸ hv₁S)) hxy
    · exact hT.isAcyclic.not_adj_of_adj_start_of_adj_end hp hx1.symm hxp hy4.symm hyp hxy
    · exact hT.isAcyclic.not_adj_of_adj_start_of_adj_end hp hy1.symm hyp hx4.symm hxp hxy.symm
    · exact hT.isAcyclic.not_adj_of_adj_start_of_adj_end (Walk.IsPath.nil : (Walk.nil :
          G.Walk v₄ v₄).IsPath) hx4.symm
        (fun h ↦ hxS ((by simpa using h : x = v₄) ▸ hv₄S)) hy4.symm
        (fun h ↦ hyS ((by simpa using h : y = v₄) ▸ hv₄S)) hxy
  let A : Finset V := Finset.univ.filter fun x ↦ x ∉ S ∧ G.Adj x v₁
  let B : Finset V := Finset.univ.filter fun x ↦ x ∉ S ∧ G.Adj x v₄
  have hS_card : S.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hv₁₂, hv₁₃, hv₁₄]),
      Finset.card_insert_of_notMem (by simp [hv₂₃, hv₂₄]),
      Finset.card_pair hv₃₄]
  have hdisj_SA : Disjoint S A := Finset.disjoint_left.mpr fun x hx hA ↦
    (Finset.mem_filter.mp hA).2.1 hx
  have hdisj_SB : Disjoint S B := Finset.disjoint_left.mpr fun x hx hB ↦
    (Finset.mem_filter.mp hB).2.1 hx
  have hdisj_AB : Disjoint A B := Finset.disjoint_left.mpr fun x hA hB ↦
    hnot_both (Finset.mem_filter.mp hA).2.2 (Finset.mem_filter.mp hB).2.2
  have huniv : S ∪ (A ∪ B) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hxS : x ∈ S
    · exact Or.inl hxS
    · right; rcases hdom_out hxS with hx1 | hx4
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS, hx1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS, hx4⟩)
  have hsum : 4 + A.card + B.card = n := by
    have hc : (S ∪ (A ∪ B)).card = Fintype.card V := by rw [huniv, Finset.card_univ]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_SA, hdisj_SB⟩),
      Finset.card_union_of_disjoint hdisj_AB, hS_card, hcard] at hc
    omega
  let eA : A ≃ Fin A.card := (Fintype.equivFin A).trans (finCongr (Fintype.card_coe A))
  let eB : B ≃ Fin B.card := (Fintype.equivFin B).trans (finCongr (Fintype.card_coe B))
  let core : Fin 4 → V := ![v₁, v₂, v₃, v₄]
  let invFun : Fin 4 ⊕ Fin A.card ⊕ Fin B.card → V := fun
    | .inl i => core i
    | .inr (.inl j) => (eA.symm j).1
    | .inr (.inr k) => (eB.symm k).1
  let toFun : V → Fin 4 ⊕ Fin A.card ⊕ Fin B.card := fun x ↦
    if hx1 : x = v₁ then .inl 0
    else if hx2 : x = v₂ then .inl 1
    else if hx3 : x = v₃ then .inl 2
    else if hx4 : x = v₄ then .inl 3
    else if hxA : x ∈ A then .inr (.inl (eA ⟨x, hxA⟩))
    else .inr (.inr (eB ⟨x, Finset.mem_filter.mpr (by
      have hxS : x ∉ S := fun h ↦ by
        rw [hS_mem] at h; rcases h with rfl | rfl | rfl | rfl <;> contradiction
      exact ⟨Finset.mem_univ _, hxS, (hdom_out hxS).resolve_left fun h1 ↦
        hxA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS, h1⟩)⟩)⟩))
  have hleft : ∀ z, toFun (invFun z) = z := fun z ↦ by
    rcases z with i | (j | k)
    · fin_cases i <;> simp [invFun, core, toFun, hv₁₂.symm, hv₁₃.symm, hv₁₄.symm,
        hv₂₃.symm, hv₂₄.symm, hv₃₄.symm]
    · have hjA : (eA.symm j).1 ∈ A := (eA.symm j).2
      have hjS : (eA.symm j).1 ∉ S := (Finset.mem_filter.mp hjA).2.1
      dsimp only [invFun, toFun]
      split_ifs <;> simp_all [S]
    · have hkB : (eB.symm k).1 ∈ B := (eB.symm k).2
      have hkS : (eB.symm k).1 ∉ S := (Finset.mem_filter.mp hkB).2.1
      have hkA : (eB.symm k).1 ∉ A := Finset.disjoint_right.mp hdisj_AB hkB
      dsimp only [invFun, toFun]
      split_ifs <;> simp_all [S]
  have hright : ∀ x, invFun (toFun x) = x := fun x ↦ by
    dsimp only [toFun]
    split_ifs <;> simp_all [invFun, core]
  have hiso : doubleStarPathFour A.card B.card ≃g G :=
    { toEquiv := ⟨invFun, toFun, hleft, hright⟩
      map_rel_iff' := fun {x y} ↦ by
        rcases x with i | (j | k) <;> rcases y with i' | (j' | k')
        · simp only [Equiv.coe_fn_mk, invFun, doubleStarPathFour_adj, attachTwoLeaves_adj]
          fin_cases i <;> fin_cases i' <;>
            simp [core, pathGraph_adj, h12, h12.symm, h23, h23.symm, h34, h34.symm,
              hn13, hn31, hn14, hn41, hn24, hn42]
        · have hj' := Finset.mem_filter.mp (eA.symm j').2
          simp only [Equiv.coe_fn_mk, invFun, doubleStarPathFour_adj, attachTwoLeaves_adj]
          fin_cases i <;> dsimp [core]
          · exact ⟨fun _ ↦ rfl, fun _ ↦ hj'.2.2.symm⟩
          · exact ⟨fun h ↦ absurd h (hno_v₂ hj'.2.1), fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ absurd h (hno_v₃ hj'.2.1), fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ absurd h (fun h' ↦ hnot_both hj'.2.2 h'.symm),
              fun h ↦ absurd h (by decide)⟩
        · have hk' := Finset.mem_filter.mp (eB.symm k').2
          simp only [Equiv.coe_fn_mk, invFun, doubleStarPathFour_adj, attachTwoLeaves_adj]
          fin_cases i <;> dsimp [core]
          · exact ⟨fun h ↦ absurd h (fun h' ↦ hnot_both h'.symm hk'.2.2),
              fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ absurd h (hno_v₂ hk'.2.1), fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ absurd h (hno_v₃ hk'.2.1), fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ rfl, fun _ ↦ hk'.2.2.symm⟩
        · have hj := Finset.mem_filter.mp (eA.symm j).2
          simp only [Equiv.coe_fn_mk, invFun, doubleStarPathFour_adj, attachTwoLeaves_adj]
          fin_cases i' <;> dsimp [core]
          · exact ⟨fun _ ↦ rfl, fun _ ↦ hj.2.2⟩
          · exact ⟨fun h ↦ absurd h.symm (hno_v₂ hj.2.1), fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ absurd h.symm (hno_v₃ hj.2.1), fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ absurd h (fun h' ↦ hnot_both hj.2.2 h'),
              fun h ↦ absurd h (by decide)⟩
        · have hj := Finset.mem_filter.mp (eA.symm j).2
          have hj' := Finset.mem_filter.mp (eA.symm j').2
          exact ⟨fun h ↦ hno_out hj.2.1 hj'.2.1 h, fun h ↦ absurd h (by simp)⟩
        · have hj := Finset.mem_filter.mp (eA.symm j).2
          have hk' := Finset.mem_filter.mp (eB.symm k').2
          exact ⟨fun h ↦ hno_out hj.2.1 hk'.2.1 h, fun h ↦ absurd h (by simp)⟩
        · have hk := Finset.mem_filter.mp (eB.symm k).2
          simp only [Equiv.coe_fn_mk, invFun, doubleStarPathFour_adj, attachTwoLeaves_adj]
          fin_cases i' <;> dsimp [core]
          · exact ⟨fun h ↦ absurd h (fun h' ↦ hnot_both h' hk.2.2),
              fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ absurd h.symm (hno_v₂ hk.2.1), fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun h ↦ absurd h.symm (hno_v₃ hk.2.1), fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ rfl, fun _ ↦ hk.2.2⟩
        · have hk := Finset.mem_filter.mp (eB.symm k).2
          have hj' := Finset.mem_filter.mp (eA.symm j').2
          exact ⟨fun h ↦ hno_out hk.2.1 hj'.2.1 h, fun h ↦ absurd h (by simp)⟩
        · have hk := Finset.mem_filter.mp (eB.symm k).2
          have hk' := Finset.mem_filter.mp (eB.symm k').2
          exact ⟨fun h ↦ hno_out hk.2.1 hk'.2.1 h, fun h ↦ absurd h (by simp)⟩ }
  exact ⟨A.card, B.card, by omega, ⟨hiso.symm⟩⟩

private lemma isDominationSpectralMinimizer_implies_iso_gammaTwoMinimizerGraph
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hmin : IsDominationSpectralMinimizer G n 2) :
    Nonempty (G ≃g gammaTwoMinimizerGraph n) := by
  have hn4 : 4 ≤ n := four_le_of_inDominationClass_two hmin.1
  by_cases hn7 : n < 7
  · have hisoP : Nonempty (gammaTwoMinimizerGraph n ≃g pathGraph n) := by
      rcases (by omega : n = 4 ∨ n = 5 ∨ n = 6) with rfl | rfl | rfl
      exacts [⟨gammaTwoMinimizerGraphFourIsoPathFour⟩,
        ⟨gammaTwoMinimizerGraphFiveIsoPathFive⟩, ⟨gammaTwoMinimizerGraphSixIsoPathSix⟩]
    obtain ⟨φP⟩ := hisoP
    have hle1 : G.adjSpectralRadius ≤ (gammaTwoMinimizerGraph n).adjSpectralRadius :=
      adjSpectralRadius_le_of_isDominationSpectralMinimizer hmin
        (inDominationClass_gammaTwoMinimizerGraph hn4)
    have hle2 : (pathGraph n).adjSpectralRadius ≤ G.adjSpectralRadius :=
      (pathGraphCongr hmin.1.2.1).adjSpectralRadius_eq ▸ hmin.1.1.adjSpectralRadius_pathGraph_le
    have heq : G.adjSpectralRadius = (pathGraph (Fintype.card V)).adjSpectralRadius :=
      (le_antisymm (hle1.trans_eq φP.adjSpectralRadius_eq) hle2).trans
        (pathGraphCongr hmin.1.2.1).symm.adjSpectralRadius_eq
    obtain ⟨ψ⟩ := hmin.1.1.adjSpectralRadius_eq_pathGraph_iff_nonempty_iso.mp heq
    exact ⟨(ψ.trans (pathGraphCongr hmin.1.2.1)).trans φP.symm⟩
  · have hn7' : 7 ≤ n := by omega
    obtain ⟨a, b, hab, ⟨φ⟩⟩ := gammaTwo_iso_doubleStar_of_seven_le hmin hn7'
    have hbal : (a = (n - 4) / 2 ∧ b = (n - 4 + 1) / 2) ∨
        (a = (n - 4 + 1) / 2 ∧ b = (n - 4) / 2) := by
      by_contra hne
      have hlt := (connected_pathGraph_add_one 3).adjSpectralRadius_attachTwoLeaves_balanced_lt
        (u := (0 : Fin 4)) (v := (3 : Fin 4)) (by decide)
        ⟨pathGraphFourDeleteZeroIsoDeleteThree⟩ hab hne
      let Hbal := (pathGraph 4).attachTwoLeaves 0 3 ((n - 4) / 2) ((n - 4 + 1) / 2)
      have iso_bal : gammaTwoMinimizerGraph n ≃g Hbal :=
        (doubleStarPathFourCongr (by omega) (by omega)).symm
      have hbal_rad : (gammaTwoMinimizerGraph n).adjSpectralRadius = Hbal.adjSpectralRadius :=
        @Iso.adjSpectralRadius_eq _ _ _ _ (gammaTwoMinimizerGraph n) Hbal _ _ iso_bal
      have hphi_rad : G.adjSpectralRadius =
          ((pathGraph 4).attachTwoLeaves 0 3 a b).adjSpectralRadius :=
        @Iso.adjSpectralRadius_eq _ _ _ _ G ((pathGraph 4).attachTwoLeaves 0 3 a b) _ _ φ
      have hmin_le : G.adjSpectralRadius ≤ (gammaTwoMinimizerGraph n).adjSpectralRadius :=
        adjSpectralRadius_le_of_isDominationSpectralMinimizer hmin
          (inDominationClass_gammaTwoMinimizerGraph hn4)
      linarith
    rcases hbal with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have ha' : a = n / 2 - 2 := by omega
      have hb' : b = (n + 1) / 2 - 2 := by omega
      exact ⟨φ.trans (doubleStarPathFourCongr ha' hb')⟩
    · have ha' : a = (n + 1) / 2 - 2 := by omega
      have hb' : b = n / 2 - 2 := by omega
      exact ⟨φ.trans ((doubleStarPathFourSymmIso a b).trans (doubleStarPathFourCongr hb' ha'))⟩

/-- Every graph `G` in $\mathbb{G}_{n,2}$ has adjacency spectral radius at least that of
`gammaTwoMinimizerGraph n`. -/
theorem adjSpectralRadius_gammaTwoMinimizerGraph_le_of_inDominationClass {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hG : InDominationClass G n 2) :
    (gammaTwoMinimizerGraph n).adjSpectralRadius ≤ G.adjSpectralRadius := by
  classical
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hG.2.1
  let H₀ : SimpleGraph (Fin n) := G.comap e.symm
  let iso : G ≃g H₀ := ⟨e, fun {x y} ↦ by simp [H₀]⟩
  have hH₀ : InDominationClass H₀ n 2 := (inDominationClass_iff_of_iso iso n 2).mp hG
  obtain ⟨M, dM, hmin⟩ := exists_isDominationSpectralMinimizer_of_nonempty n 2 ⟨H₀, hH₀⟩
  obtain ⟨ψ⟩ := isDominationSpectralMinimizer_implies_iso_gammaTwoMinimizerGraph hmin
  have hle : M.adjSpectralRadius ≤ H₀.adjSpectralRadius := hmin.2 H₀ hH₀
  rw [← ψ.adjSpectralRadius_eq]
  exact hle.trans_eq iso.adjSpectralRadius_eq.symm

/-- A graph `G` in $\mathbb{G}_{n,2}$ attains the minimum spectral radius
`(gammaTwoMinimizerGraph n).adjSpectralRadius` if and only if
`G ≃g gammaTwoMinimizerGraph n`. -/
theorem adjSpectralRadius_eq_gammaTwoMinimizerGraph_iff_of_inDominationClass {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hG : InDominationClass G n 2) :
    G.adjSpectralRadius = (gammaTwoMinimizerGraph n).adjSpectralRadius ↔
      Nonempty (G ≃g gammaTwoMinimizerGraph n) := by
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ φ.adjSpectralRadius_eq⟩
  refine isDominationSpectralMinimizer_implies_iso_gammaTwoMinimizerGraph
    ((isDominationSpectralMinimizer_iff G n 2).mpr ⟨hG, fun H _ hH ↦ ?_⟩)
  exact heq.trans_le (adjSpectralRadius_gammaTwoMinimizerGraph_le_of_inDominationClass hH)

/-- For `4 ≤ n`, `gammaTwoMinimizerGraph n` is a spectral minimizer in $\mathbb{G}_{n,2}$. -/
theorem isDominationSpectralMinimizer_gammaTwoMinimizerGraph {n : ℕ} (hn : 4 ≤ n) :
    IsDominationSpectralMinimizer (gammaTwoMinimizerGraph n) n 2 :=
  (isDominationSpectralMinimizer_iff _ n 2).mpr
    ⟨inDominationClass_gammaTwoMinimizerGraph hn, fun _ _ hH ↦
      adjSpectralRadius_gammaTwoMinimizerGraph_le_of_inDominationClass hH⟩

/-- A graph `G` is a spectral minimizer in $\mathbb{G}_{n,2}$ if and only if `G ∈ 𝔾_{n,2}` and
`G ≃g gammaTwoMinimizerGraph n`. -/
theorem isDominationSpectralMinimizer_gamma_two_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} :
    IsDominationSpectralMinimizer G n 2 ↔
      InDominationClass G n 2 ∧ Nonempty (G ≃g gammaTwoMinimizerGraph n) := by
  refine ⟨fun hmin ↦
    ⟨hmin.1, isDominationSpectralMinimizer_implies_iso_gammaTwoMinimizerGraph hmin⟩,
    fun ⟨hG, ⟨φ⟩⟩ ↦ ?_⟩
  exact (isDominationSpectralMinimizer_iff_of_iso φ n 2).mpr
    (isDominationSpectralMinimizer_gammaTwoMinimizerGraph (four_le_of_inDominationClass_two hG))

end GammaTwo

/-! ### 4. Unified Theorem 3.1 and Joint Non-Vacuity Witnesses -/

section TheoremThreeOne

/-- **Theorem 3.1**: Every spectral minimizer `G` in $\mathbb{G}_{n,\gamma}$ with
$\gamma \in \{1, 2, \lceil n/3 \rceil\}$ is isomorphic to $S_n$ when $\gamma = 1$, to
$H_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}$ when $\gamma = 2$, and to $P_n$ when
$\gamma = (n + 2) / 3$. -/
theorem theorem_three_one {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n γ : ℕ} (hmin : IsDominationSpectralMinimizer G n γ) :
    (γ = 1 → ∃ hn : 1 ≤ n, Nonempty (G ≃g starGraph (⟨0, hn⟩ : Fin n))) ∧
      (γ = 2 → Nonempty (G ≃g gammaTwoMinimizerGraph n)) ∧
      (γ = (n + 2) / 3 → Nonempty (G ≃g pathGraph n)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have hn : 1 ≤ n := by have := hmin.1.1.nonempty; exact hmin.1.2.1 ▸ Fintype.card_pos
    exact ⟨hn, ((isDominationSpectralMinimizer_gamma_one_iff hn).mp hmin).2⟩
  · rintro rfl
    exact (isDominationSpectralMinimizer_gamma_two_iff.mp hmin).2
  · rintro rfl
    exact (isDominationSpectralMinimizer_gamma_ceil_div_three_iff.mp hmin).2

/-- Joint non-vacuity witnesses for Theorem 3.1 covering all three regimes: `γ = 1` (`n = 5`),
`γ = 2` (`n = 7`), and `γ = ⌈n/3⌉` (`n = 8, γ = 3`). -/
theorem exists_witness_smallGamma_minimizers :
    IsDominationSpectralMinimizer (starGraph (0 : Fin 5)) 5 1 ∧
      IsDominationSpectralMinimizer (gammaTwoMinimizerGraph 7) 7 2 ∧
      IsDominationSpectralMinimizer (pathGraph 8) 8 3 :=
  ⟨isDominationSpectralMinimizer_starGraph (n := 5) (by decide),
    isDominationSpectralMinimizer_gammaTwoMinimizerGraph (n := 7) (by decide),
    isDominationSpectralMinimizer_pathGraph (n := 8) (by decide)⟩

end TheoremThreeOne

end Papers.arxiv_2212_01017
