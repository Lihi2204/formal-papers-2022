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

public import Papers.arxiv_2212_01017.Families

import PaperLib.Combinatorics.Domination.TreeDomination
import PaperLib.Combinatorics.SpectralGraph.CollatzSinogowitz

/-!
# Minimizer Graphs in $\mathbb{G}_{n,\lfloor n/2 \rfloor}$

Formalization of Section 5 of Chang Liu, Jianping Li, and Zheng Xie, *The minimum spectral radius
of graphs with a given domination number* (`arXiv:2212.01017`,
`Manuscript_radomin_0812.tex`, lines 887–953): the unit-leaf
corona $P_{n/2} \circ K_1$ as the unique spectral minimizer in $\mathbb{G}_{n, n/2}$ for even
$n \ge 2$ (via `SimpleGraph.IsTree.dominationNumber_eq_half_iff` and
`SimpleGraph.IsTree.adjSpectralRadius_pathGraph_coronaK1_le`), together with the complete
resolution of the odd-order conjecture: true for $n \in \{3, 5\}$ and false at
$n = 7$ (counterexample $P_7 \in \mathbb{G}_{7, 3}$).

## Main declarations

- **Unit-leaf corona membership**: `inDominationClass_pathGraph_coronaK1`.
- **Even-order minimizers ($n \ge 2$ even)**:
  `adjSpectralRadius_pathGraph_coronaK1_le_of_inDominationClass`,
  `adjSpectralRadius_eq_pathGraph_coronaK1_iff_of_inDominationClass`,
  `isDominationSpectralMinimizer_pathGraph_coronaK1`,
  `isDominationSpectralMinimizer_iff_iso_pathGraph_coronaK1`,
  `exists_witness_even_halfOrder_minimizer`.
- **Odd-order conjecture, disproof ($n = 7$), and positive cases ($n = 3, 5$)**:
  `ConjectureFiveFive` (`_def`, `_iff`, `conjectureFiveFive_iff_fin`),
  `adjSpectralRadius_pathGraph_seven_lt_oddHalfDomCandidate_three`,
  `not_conjectureFiveFive`, `oddHalfDomCandidateOneIsoPathThree`,
  `oddHalfDomCandidateTwoIsoPathFive`,
  `adjSpectralRadius_oddHalfDomCandidate_one_le_of_inDominationClass`,
  `adjSpectralRadius_eq_oddHalfDomCandidate_one_iff_of_inDominationClass`,
  `isDominationSpectralMinimizer_oddHalfDomCandidate_one`,
  `isDominationSpectralMinimizer_iff_iso_oddHalfDomCandidate_one`,
  `adjSpectralRadius_oddHalfDomCandidate_two_le_of_inDominationClass`,
  `adjSpectralRadius_eq_oddHalfDomCandidate_two_iff_of_inDominationClass`,
  `isDominationSpectralMinimizer_oddHalfDomCandidate_two`,
  `isDominationSpectralMinimizer_iff_iso_oddHalfDomCandidate_two`,
  `conjectureFiveFive_of_le_five`.

## Source correspondence

Corresponds to `Manuscript_radomin_0812.tex` (`arXiv:2212.01017`,
Section 5, lines 887–953):
- Definition 5.1 ($H_1 \circ H_2$, lines 890–892) already exists as `SimpleGraph.corona` in
  upstream `PaperLib.Combinatorics.FailedZeroForcing.Products`, which cannot be co-imported
  with `PaperLib.Combinatorics.VertexSpan.Metric` due to an upstream `SimpleGraph.wheelGraph`
  name collision. Example 5.2 ($H \circ K_1$, lines 894–896) through Conjecture 5.5 are
  therefore formalized canonically via `SimpleGraph.coronaK1` (`VertexSpan.Metric`), with
  `inDominationClass_pathGraph_coronaK1` establishing $(P_k \circ K_1) \in \mathbb{G}_{2k, k}$.
- Lemma 5.3 (`\label{lemcirc}`, lines 904–906): formalized in
  `PaperLib.Combinatorics.Domination.TreeDomination` as
  `SimpleGraph.IsTree.dominationNumber_eq_half_iff`.
- Theorem 5.4 (lines 908–910):
  `adjSpectralRadius_pathGraph_coronaK1_le_of_inDominationClass`,
  `adjSpectralRadius_eq_pathGraph_coronaK1_iff_of_inDominationClass`,
  `isDominationSpectralMinimizer_pathGraph_coronaK1`,
  `isDominationSpectralMinimizer_iff_iso_pathGraph_coronaK1`, and witness
  `exists_witness_even_halfOrder_minimizer`.
- Conjecture 5.5 (`\label{conject}`, lines 945–947): `ConjectureFiveFive`,
  `adjSpectralRadius_pathGraph_seven_lt_oddHalfDomCandidate_three`, `not_conjectureFiveFive`,
  `oddHalfDomCandidateOneIsoPathThree`, `oddHalfDomCandidateTwoIsoPathFive`,
  `isDominationSpectralMinimizer_oddHalfDomCandidate_one`,
  `isDominationSpectralMinimizer_oddHalfDomCandidate_two`, and `conjectureFiveFive_of_le_five`.

## Formalization Notes

- Section 5 (`\label{conject}`, line 946) prints $\rho(G) \ge \rho(H)$ instead of $\rho(G) \ge
  \rho(H')$; more substantively, **Conjecture 5.5 is false** for $n = 7$ (`not_conjectureFiveFive`),
  since $P_7 \in \mathbb{G}_{7, 3}$ satisfies $\rho(P_7) < \rho(H'_3)$, whereas $H'_1 \cong P_3$
  and $H'_2 \cong P_5$ are indeed the unique spectral minimizers for $n = 3$ and $n = 5$.
- In the proof of Theorem 5.4 (lines 933–935), the determinant $|\lambda I_{n/2}|$ is misprinted as
  $\lambda$ rather than $\lambda^{n/2}$ (handled exactly via `charpoly_adjMatrix_coronaK1`).
-/

@[expose] public section

namespace Papers.arxiv_2212_01017

open SimpleGraph

private def pathGraphCongr {m n : ℕ} (h : m = n) : pathGraph m ≃g pathGraph n := by
  subst h; exact Iso.refl

/-! ### 1. Unit-Leaf Corona Domination Class -/

section CoronaClass

/-- For `1 ≤ k`, the unit-leaf corona `(pathGraph k).coronaK1` belongs to $\mathbb{G}_{2k, k}$. -/
theorem inDominationClass_pathGraph_coronaK1 (k : ℕ) (hk : 1 ≤ k) :
    InDominationClass (pathGraph k).coronaK1 (2 * k) k := by
  rw [inDominationClass_iff]
  refine ⟨(connected_pathGraph.mpr (by omega)).coronaK1, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_fin, two_mul]
  · rw [dominationNumber_coronaK1, Fintype.card_fin]

end CoronaClass

/-! ### 2. Even-Order Minimizers ($n \ge 2$ Even) -/

section EvenHalfOrder

private lemma evenHalfOrder_spectral_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (heven : Even n) (hG : InDominationClass G n (n / 2)) :
    (pathGraph (n / 2)).coronaK1.adjSpectralRadius ≤ G.adjSpectralRadius ∧
      (G.adjSpectralRadius = (pathGraph (n / 2)).coronaK1.adjSpectralRadius ↔
        Nonempty (G ≃g (pathGraph (n / 2)).coronaK1)) := by
  obtain ⟨hG_conn, hV_card, hG_dom⟩ := (inDominationClass_iff G n (n / 2)).mp hG
  obtain ⟨D, hD, hD_card⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  obtain ⟨T, hTG, hT_tree, -, hT_dom⟩ :=
    hG_conn.exists_isTree_le_dominationNumber_eq hD hD_card
  have hV_even : Even (Fintype.card V) := hV_card ▸ heven
  have hT_half : T.dominationNumber = Fintype.card V / 2 := by rw [hT_dom, hG_dom, hV_card]
  obtain ⟨H, hH_tree, ⟨e⟩⟩ := (hT_tree.dominationNumber_eq_half_iff hV_even).mp hT_half
  have hcard_half : Fintype.card (Fin (Fintype.card V / 2)) = n / 2 := by
    rw [Fintype.card_fin, hV_card]
  have hp_iso : (pathGraph (Fintype.card (Fin (Fintype.card V / 2)))).coronaK1 ≃g
      (pathGraph (n / 2)).coronaK1 :=
    (pathGraphCongr hcard_half).coronaK1
  let dT : DecidableRel T.Adj := Classical.decRel T.Adj
  let dH : DecidableRel H.Adj := Classical.decRel H.Adj
  have hmin_H : (pathGraph (n / 2)).coronaK1.adjSpectralRadius ≤ H.coronaK1.adjSpectralRadius := by
    rw [← hp_iso.adjSpectralRadius_eq]
    exact hH_tree.adjSpectralRadius_pathGraph_coronaK1_le
  have hH_T : H.coronaK1.adjSpectralRadius = T.adjSpectralRadius := e.symm.adjSpectralRadius_eq
  have hT_G : T.adjSpectralRadius ≤ G.adjSpectralRadius := adjSpectralRadius_mono hTG
  refine ⟨hmin_H.trans (hH_T.trans_le hT_G), ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ φ.adjSpectralRadius_eq⟩⟩
  have hTG_eq : T = G := (hG_conn.adjSpectralRadius_eq_iff_eq_of_le_right hTG).mp (by linarith)
  have hH_eq : H.coronaK1.adjSpectralRadius =
      (pathGraph (Fintype.card (Fin (Fintype.card V / 2)))).coronaK1.adjSpectralRadius := by
    linarith [hp_iso.adjSpectralRadius_eq]
  obtain ⟨ψ⟩ := hH_tree.adjSpectralRadius_coronaK1_eq_pathGraph_iff.mp hH_eq
  have hG_iso_T : G ≃g T := by subst hTG_eq; exact Iso.refl
  exact ⟨(hG_iso_T.trans e).trans (ψ.coronaK1.trans hp_iso)⟩

/-- For even `n`, every graph `G` in $\mathbb{G}_{n, n/2}$ (necessarily `2 ≤ n`) has adjacency
spectral radius at least that of `(pathGraph (n / 2)).coronaK1`. -/
theorem adjSpectralRadius_pathGraph_coronaK1_le_of_inDominationClass {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (heven : Even n)
    (hG : InDominationClass G n (n / 2)) :
    (pathGraph (n / 2)).coronaK1.adjSpectralRadius ≤ G.adjSpectralRadius :=
  (evenHalfOrder_spectral_aux heven hG).1

/-- For even `n`, a graph `G` in $\mathbb{G}_{n, n/2}$ (necessarily `2 ≤ n`) attains the minimum
spectral radius `(pathGraph (n / 2)).coronaK1.adjSpectralRadius` if and only if
`G ≃g (pathGraph (n / 2)).coronaK1`. -/
theorem adjSpectralRadius_eq_pathGraph_coronaK1_iff_of_inDominationClass {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (heven : Even n)
    (hG : InDominationClass G n (n / 2)) :
    G.adjSpectralRadius = (pathGraph (n / 2)).coronaK1.adjSpectralRadius ↔
      Nonempty (G ≃g (pathGraph (n / 2)).coronaK1) :=
  (evenHalfOrder_spectral_aux heven hG).2

/-- For even `2 ≤ n`, `(pathGraph (n / 2)).coronaK1` is a spectral minimizer in
$\mathbb{G}_{n, n/2}$. -/
theorem isDominationSpectralMinimizer_pathGraph_coronaK1 {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    IsDominationSpectralMinimizer (pathGraph (n / 2)).coronaK1 n (n / 2) := by
  rw [isDominationSpectralMinimizer_iff]
  refine ⟨?_, fun H _ hH ↦ (evenHalfOrder_spectral_aux heven hH).1⟩
  have h1n : 1 ≤ n / 2 := by obtain ⟨k, rfl⟩ := heven; omega
  have h2n : 2 * (n / 2) = n := by obtain ⟨k, rfl⟩ := heven; omega
  have hmem := inDominationClass_pathGraph_coronaK1 (n / 2) h1n
  rwa [h2n] at hmem

/-- For even `2 ≤ n`, a graph `G` is a spectral minimizer in $\mathbb{G}_{n, n/2}$ if and only if
`G ∈ 𝔾_{n, n/2}` and `G ≃g (pathGraph (n / 2)).coronaK1`. -/
theorem isDominationSpectralMinimizer_iff_iso_pathGraph_coronaK1 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    IsDominationSpectralMinimizer G n (n / 2) ↔
      InDominationClass G n (n / 2) ∧ Nonempty (G ≃g (pathGraph (n / 2)).coronaK1) := by
  refine ⟨fun hmin ↦ ?_, fun ⟨_, ⟨φ⟩⟩ ↦ ?_⟩
  · obtain ⟨hG, hle⟩ := (isDominationSpectralMinimizer_iff G n (n / 2)).mp hmin
    have h1n : 1 ≤ n / 2 := by obtain ⟨k, rfl⟩ := heven; omega
    have h2n : 2 * (n / 2) = n := by obtain ⟨k, rfl⟩ := heven; omega
    have hP : InDominationClass (pathGraph (n / 2)).coronaK1 n (n / 2) := by
      have hmem := inDominationClass_pathGraph_coronaK1 (n / 2) h1n
      rwa [h2n] at hmem
    have heq : G.adjSpectralRadius = (pathGraph (n / 2)).coronaK1.adjSpectralRadius :=
      le_antisymm (hle _ hP) (adjSpectralRadius_pathGraph_coronaK1_le_of_inDominationClass heven hG)
    exact ⟨hG, (adjSpectralRadius_eq_pathGraph_coronaK1_iff_of_inDominationClass heven hG).mp heq⟩
  · exact (isDominationSpectralMinimizer_iff_of_iso φ n (n / 2)).mpr
      (isDominationSpectralMinimizer_pathGraph_coronaK1 hn heven)

/-- Joint non-vacuity witness for even half-order spectral minimization: `(pathGraph 3).coronaK1`
on `Fin 3 ⊕ Fin 3` satisfies `2 ≤ 6`, `Even 6`, belongs to $\mathbb{G}_{6, 3}$, and is a spectral
minimizer in $\mathbb{G}_{6, 3}$. -/
theorem exists_witness_even_halfOrder_minimizer :
    2 ≤ 6 ∧ Even 6 ∧ InDominationClass (pathGraph 3).coronaK1 6 3 ∧
      IsDominationSpectralMinimizer (pathGraph 3).coronaK1 6 3 :=
  ⟨by decide, ⟨3, rfl⟩, inDominationClass_pathGraph_coronaK1 3 (by decide),
    isDominationSpectralMinimizer_pathGraph_coronaK1 (n := 6) (by decide) ⟨3, rfl⟩⟩

end EvenHalfOrder

/-! ### 3. Odd-Order Conjecture, $n = 7$ Refutation, and Exact Cases $n = 3, 5$ -/

section OddHalfOrder

/-- The odd-order half-domination spectral minimizer conjecture: for every odd `n ≥ 3` and every
finite graph `G ∈ 𝔾_{n, ⌊n/2⌋}`, `(oddHalfDomCandidate (n / 2) _).adjSpectralRadius ≤
G.adjSpectralRadius` with equality if and only if `G ≃g oddHalfDomCandidate (n / 2) _`. -/
def ConjectureFiveFive : Prop :=
  ∀ (n : ℕ), Odd n → ∀ (h3 : 3 ≤ n) {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj], InDominationClass G n (n / 2) →
    (oddHalfDomCandidate (n / 2) (by omega)).adjSpectralRadius ≤ G.adjSpectralRadius ∧
      (G.adjSpectralRadius = (oddHalfDomCandidate (n / 2) (by omega)).adjSpectralRadius ↔
        Nonempty (G ≃g oddHalfDomCandidate (n / 2) (by omega)))

/-- Definitional expansion of `ConjectureFiveFive`. -/
theorem conjectureFiveFive_def :
    ConjectureFiveFive =
      (∀ (n : ℕ), Odd n → ∀ (h3 : 3 ≤ n) {V : Type} [Fintype V] (G : SimpleGraph V)
        [DecidableRel G.Adj], InDominationClass G n (n / 2) →
        (oddHalfDomCandidate (n / 2) (by omega)).adjSpectralRadius ≤ G.adjSpectralRadius ∧
          (G.adjSpectralRadius = (oddHalfDomCandidate (n / 2) (by omega)).adjSpectralRadius ↔
            Nonempty (G ≃g oddHalfDomCandidate (n / 2) (by omega)))) :=
  rfl

/-- Unfolding characterization of `ConjectureFiveFive`. -/
theorem conjectureFiveFive_iff :
    ConjectureFiveFive ↔
      ∀ (n : ℕ), Odd n → ∀ (h3 : 3 ≤ n) {V : Type} [Fintype V] (G : SimpleGraph V)
        [DecidableRel G.Adj], InDominationClass G n (n / 2) →
        (oddHalfDomCandidate (n / 2) (by omega)).adjSpectralRadius ≤ G.adjSpectralRadius ∧
          (G.adjSpectralRadius = (oddHalfDomCandidate (n / 2) (by omega)).adjSpectralRadius ↔
            Nonempty (G ≃g oddHalfDomCandidate (n / 2) (by omega))) :=
  Iff.rfl

/-- Checking `ConjectureFiveFive` over all finite types `V : Type` reduces to checking
`SimpleGraph (Fin n)`. -/
theorem conjectureFiveFive_iff_fin :
    ConjectureFiveFive ↔
      ∀ (n : ℕ), Odd n → ∀ (h3 : 3 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        InDominationClass G n (n / 2) →
        (oddHalfDomCandidate (n / 2) (by omega)).adjSpectralRadius ≤ G.adjSpectralRadius ∧
          (G.adjSpectralRadius = (oddHalfDomCandidate (n / 2) (by omega)).adjSpectralRadius ↔
            Nonempty (G ≃g oddHalfDomCandidate (n / 2) (by omega))) := by
  refine ⟨fun h n hn h3 G _ hG ↦ h n hn h3 G hG, fun h n hn h3 {V} _ G _ hG ↦ ?_⟩
  classical
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hG.2.1
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  let iso : G ≃g G' := ⟨e, fun {x y} ↦ by simp [G']⟩
  have hG' : InDominationClass G' n (n / 2) := (inDominationClass_iff_of_iso iso n (n / 2)).mp hG
  obtain ⟨hle, heq_iff⟩ := h n hn h3 G' hG'
  rw [iso.adjSpectralRadius_eq]
  refine ⟨hle, heq_iff.trans ⟨fun ⟨φ⟩ ↦ ⟨iso.trans φ⟩, fun ⟨φ⟩ ↦ ⟨iso.symm.trans φ⟩⟩⟩

/-- At `n = 7`, `pathGraph 7` lies in $\mathbb{G}_{7, 3}$ yet has strictly smaller adjacency
spectral radius than `oddHalfDomCandidate 3 _`, because `oddHalfDomCandidate 3 _` has a vertex of
degree `3` whereas every vertex of `pathGraph 7` has degree at most `2`. -/
theorem adjSpectralRadius_pathGraph_seven_lt_oddHalfDomCandidate_three :
    (pathGraph 7).adjSpectralRadius < (oddHalfDomCandidate 3 (by decide)).adjSpectralRadius := by
  have hT : (oddHalfDomCandidate 3 (by decide)).IsTree := isTree_oddHalfDomCandidate 3 (by decide)
  have hcard : Fintype.card ((Fin 3 ⊕ Fin 3) ⊕ Unit) = 7 := card_oddHalfDomCandidate 3
  have hp_iso : pathGraph (Fintype.card ((Fin 3 ⊕ Fin 3) ⊕ Unit)) ≃g pathGraph 7 :=
    pathGraphCongr hcard
  have hle : (pathGraph 7).adjSpectralRadius ≤
      (oddHalfDomCandidate 3 (by decide)).adjSpectralRadius := by
    rw [← hp_iso.adjSpectralRadius_eq]
    exact hT.adjSpectralRadius_pathGraph_le
  have hne : (oddHalfDomCandidate 3 (by decide)).adjSpectralRadius ≠
      (pathGraph 7).adjSpectralRadius := by
    intro heq
    rw [← hp_iso.adjSpectralRadius_eq] at heq
    obtain ⟨φ⟩ := hT.adjSpectralRadius_eq_pathGraph_iff_nonempty_iso.mp heq
    let ψ : oddHalfDomCandidate 3 (by decide) ≃g pathGraph 7 := φ.trans hp_iso
    have hdeg3 : (oddHalfDomCandidate 3 (by decide)).degree (.inl (.inl 1)) = 3 := by decide
    have hdegP : (pathGraph 7).degree (ψ (.inl (.inl 1))) ≤ 2 := by
      have hall : ∀ x : Fin 7, (pathGraph 7).degree x ≤ 2 := fun x ↦ by fin_cases x <;> decide
      exact hall _
    have hdeg_eq := ψ.degree_eq (.inl (.inl 1))
    omega
  exact hle.lt_of_ne hne.symm

/-- Refutation of `ConjectureFiveFive` at `n = 7` via `pathGraph 7`. -/
theorem not_conjectureFiveFive : ¬ ConjectureFiveFive := by
  intro hconj
  have hP7 : InDominationClass (pathGraph 7) 7 (7 / 2) := by
    simpa using inDominationClass_pathGraph (n := 7) (by decide)
  obtain ⟨hle, -⟩ := hconj 7 ⟨3, by norm_num⟩ (by decide) (pathGraph 7) hP7
  have hlt := adjSpectralRadius_pathGraph_seven_lt_oddHalfDomCandidate_three
  linarith

/-- Explicit graph isomorphism identifying `oddHalfDomCandidate 1 le_rfl` with `pathGraph 3`. -/
def oddHalfDomCandidateOneIsoPathThree : oddHalfDomCandidate 1 le_rfl ≃g pathGraph 3 where
  toEquiv :=
    { toFun := fun
        | .inl (.inl _) => 0
        | .inr () => 1
        | .inl (.inr _) => 2
      invFun := fun
        | 0 => .inl (.inl 0)
        | 1 => .inr ()
        | 2 => .inl (.inr 0)
      left_inv := fun
        | .inl (.inl i) => by obtain rfl := Subsingleton.elim i 0; rfl
        | .inl (.inr i) => by obtain rfl := Subsingleton.elim i 0; rfl
        | .inr () => rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  map_rel_iff' := fun {a b} ↦ by
    rcases a with (i | i) | a <;> rcases b with (j | j) | b
    · obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0; decide
    · obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0; decide
    · obtain rfl := Subsingleton.elim i 0; obtain rfl : b = () := rfl; decide
    · obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0; decide
    · obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0; decide
    · obtain rfl := Subsingleton.elim i 0; obtain rfl : b = () := rfl; decide
    · obtain rfl : a = () := rfl; obtain rfl := Subsingleton.elim j 0; decide
    · obtain rfl : a = () := rfl; obtain rfl := Subsingleton.elim j 0; decide
    · obtain rfl : a = () := rfl; obtain rfl : b = () := rfl; decide

/-- Explicit graph isomorphism identifying `oddHalfDomCandidate 2 _` with `pathGraph 5`. -/
def oddHalfDomCandidateTwoIsoPathFive :
    oddHalfDomCandidate 2 (by omega) ≃g pathGraph 5 where
  toEquiv :=
    { toFun := fun
        | .inl (.inr i) => if i = 0 then 0 else 4
        | .inr () => 1
        | .inl (.inl i) => if i = 0 then 2 else 3
      invFun := fun
        | 0 => .inl (.inr 0)
        | 1 => .inr ()
        | 2 => .inl (.inl 0)
        | 3 => .inl (.inl 1)
        | 4 => .inl (.inr 1)
      left_inv := fun
        | .inl (.inl i) => by fin_cases i <;> rfl
        | .inl (.inr i) => by fin_cases i <;> rfl
        | .inr () => rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  map_rel_iff' := fun {a b} ↦ by
    rcases a with (i | i) | a <;> rcases b with (j | j) | b
    · fin_cases i <;> fin_cases j <;> decide
    · fin_cases i <;> fin_cases j <;> decide
    · obtain rfl : b = () := rfl; fin_cases i <;> decide
    · fin_cases i <;> fin_cases j <;> decide
    · fin_cases i <;> fin_cases j <;> decide
    · obtain rfl : b = () := rfl; fin_cases i <;> decide
    · obtain rfl : a = () := rfl; fin_cases j <;> decide
    · obtain rfl : a = () := rfl; fin_cases j <;> decide
    · obtain rfl : a = () := rfl; obtain rfl : b = () := rfl; decide

private lemma spectral_of_inDominationClass_iso_path {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {W : Type*} [Fintype W] {C : SimpleGraph W} [DecidableRel C.Adj]
    {n : ℕ} (hcard : Fintype.card V = n) (hG_conn : G.Connected) (e : C ≃g pathGraph n) :
    C.adjSpectralRadius ≤ G.adjSpectralRadius ∧
      (G.adjSpectralRadius = C.adjSpectralRadius ↔ Nonempty (G ≃g C)) := by
  have hp : pathGraph (Fintype.card V) ≃g pathGraph n := pathGraphCongr hcard
  have hle : C.adjSpectralRadius ≤ G.adjSpectralRadius := by
    rw [e.adjSpectralRadius_eq, ← hp.adjSpectralRadius_eq]
    exact hG_conn.adjSpectralRadius_pathGraph_le
  refine ⟨hle, ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ φ.adjSpectralRadius_eq⟩⟩
  rw [e.adjSpectralRadius_eq, ← hp.adjSpectralRadius_eq] at heq
  obtain ⟨ψ⟩ := hG_conn.adjSpectralRadius_eq_pathGraph_iff_nonempty_iso.mp heq
  exact ⟨(ψ.trans hp).trans e.symm⟩

/-- Positive edge case `n = 3`: every graph `G` in $\mathbb{G}_{3, 1}$ has adjacency spectral
radius at least `(oddHalfDomCandidate 1 le_rfl).adjSpectralRadius`. -/
theorem adjSpectralRadius_oddHalfDomCandidate_one_le_of_inDominationClass {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : InDominationClass G 3 1) :
    (oddHalfDomCandidate 1 le_rfl).adjSpectralRadius ≤ G.adjSpectralRadius :=
  (spectral_of_inDominationClass_iso_path hG.2.1 hG.1 oddHalfDomCandidateOneIsoPathThree).1

/-- Positive edge case `n = 3`: a graph `G` in $\mathbb{G}_{3, 1}$ achieves
`(oddHalfDomCandidate 1 le_rfl).adjSpectralRadius` if and only if
`G ≃g oddHalfDomCandidate 1 le_rfl`. -/
theorem adjSpectralRadius_eq_oddHalfDomCandidate_one_iff_of_inDominationClass {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : InDominationClass G 3 1) :
    G.adjSpectralRadius = (oddHalfDomCandidate 1 le_rfl).adjSpectralRadius ↔
      Nonempty (G ≃g oddHalfDomCandidate 1 le_rfl) :=
  (spectral_of_inDominationClass_iso_path hG.2.1 hG.1 oddHalfDomCandidateOneIsoPathThree).2

/-- `oddHalfDomCandidate 1 le_rfl` is a spectral minimizer in $\mathbb{G}_{3, 1}$. -/
theorem isDominationSpectralMinimizer_oddHalfDomCandidate_one :
    IsDominationSpectralMinimizer (oddHalfDomCandidate 1 le_rfl) 3 1 := by
  rw [isDominationSpectralMinimizer_iff]
  exact ⟨inDominationClass_oddHalfDomCandidate le_rfl,
    fun _ _ hH ↦ adjSpectralRadius_oddHalfDomCandidate_one_le_of_inDominationClass hH⟩

/-- Characterization of spectral minimizers in $\mathbb{G}_{3, 1}$. -/
theorem isDominationSpectralMinimizer_iff_iso_oddHalfDomCandidate_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsDominationSpectralMinimizer G 3 1 ↔
      InDominationClass G 3 1 ∧ Nonempty (G ≃g oddHalfDomCandidate 1 le_rfl) := by
  refine ⟨fun hmin ↦ ?_, fun ⟨_, ⟨φ⟩⟩ ↦ ?_⟩
  · obtain ⟨hG, hle⟩ := (isDominationSpectralMinimizer_iff G 3 1).mp hmin
    have heq : G.adjSpectralRadius = (oddHalfDomCandidate 1 le_rfl).adjSpectralRadius :=
      le_antisymm (hle _ (inDominationClass_oddHalfDomCandidate le_rfl))
        (adjSpectralRadius_oddHalfDomCandidate_one_le_of_inDominationClass hG)
    exact ⟨hG, (adjSpectralRadius_eq_oddHalfDomCandidate_one_iff_of_inDominationClass hG).mp heq⟩
  · exact (isDominationSpectralMinimizer_iff_of_iso φ 3 1).mpr
      isDominationSpectralMinimizer_oddHalfDomCandidate_one

/-- Positive edge case `n = 5`: every graph `G` in $\mathbb{G}_{5, 2}$ has adjacency spectral
radius at least `(oddHalfDomCandidate 2 _).adjSpectralRadius`. -/
theorem adjSpectralRadius_oddHalfDomCandidate_two_le_of_inDominationClass {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : InDominationClass G 5 2) :
    (oddHalfDomCandidate 2 (by omega)).adjSpectralRadius ≤ G.adjSpectralRadius :=
  (spectral_of_inDominationClass_iso_path hG.2.1 hG.1 oddHalfDomCandidateTwoIsoPathFive).1

/-- Positive edge case `n = 5`: a graph `G` in $\mathbb{G}_{5, 2}$ achieves
`(oddHalfDomCandidate 2 _).adjSpectralRadius` if and only if
`G ≃g oddHalfDomCandidate 2 _`. -/
theorem adjSpectralRadius_eq_oddHalfDomCandidate_two_iff_of_inDominationClass {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : InDominationClass G 5 2) :
    G.adjSpectralRadius = (oddHalfDomCandidate 2 (by omega)).adjSpectralRadius ↔
      Nonempty (G ≃g oddHalfDomCandidate 2 (by omega)) :=
  (spectral_of_inDominationClass_iso_path hG.2.1 hG.1 oddHalfDomCandidateTwoIsoPathFive).2

/-- `oddHalfDomCandidate 2 _` is a spectral minimizer in $\mathbb{G}_{5, 2}$. -/
theorem isDominationSpectralMinimizer_oddHalfDomCandidate_two :
    IsDominationSpectralMinimizer (oddHalfDomCandidate 2 (by omega)) 5 2 := by
  rw [isDominationSpectralMinimizer_iff]
  exact ⟨inDominationClass_oddHalfDomCandidate (by omega),
    fun _ _ hH ↦ adjSpectralRadius_oddHalfDomCandidate_two_le_of_inDominationClass hH⟩

/-- Characterization of spectral minimizers in $\mathbb{G}_{5, 2}$. -/
theorem isDominationSpectralMinimizer_iff_iso_oddHalfDomCandidate_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsDominationSpectralMinimizer G 5 2 ↔
      InDominationClass G 5 2 ∧ Nonempty (G ≃g oddHalfDomCandidate 2 (by omega)) := by
  refine ⟨fun hmin ↦ ?_, fun ⟨_, ⟨φ⟩⟩ ↦ ?_⟩
  · obtain ⟨hG, hle⟩ := (isDominationSpectralMinimizer_iff G 5 2).mp hmin
    have heq : G.adjSpectralRadius = (oddHalfDomCandidate 2 (by omega)).adjSpectralRadius :=
      le_antisymm (hle _ (inDominationClass_oddHalfDomCandidate (by omega)))
        (adjSpectralRadius_oddHalfDomCandidate_two_le_of_inDominationClass hG)
    exact ⟨hG, (adjSpectralRadius_eq_oddHalfDomCandidate_two_iff_of_inDominationClass hG).mp heq⟩
  · exact (isDominationSpectralMinimizer_iff_of_iso φ 5 2).mpr
      isDominationSpectralMinimizer_oddHalfDomCandidate_two

/-- The odd-order half-domination minimizer characterization holds for all odd `3 ≤ n ≤ 5` (that
is, `n = 3` and `n = 5`). -/
theorem conjectureFiveFive_of_le_five {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) (h5 : n ≤ 5)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : InDominationClass G n (n / 2)) :
    (oddHalfDomCandidate (n / 2) (by omega)).adjSpectralRadius ≤ G.adjSpectralRadius ∧
      (G.adjSpectralRadius = (oddHalfDomCandidate (n / 2) (by omega)).adjSpectralRadius ↔
        Nonempty (G ≃g oddHalfDomCandidate (n / 2) (by omega))) := by
  have hcases : n = 3 ∨ n = 5 := by
    obtain ⟨k, rfl⟩ := hn
    omega
  rcases hcases with rfl | rfl
  · exact ⟨adjSpectralRadius_oddHalfDomCandidate_one_le_of_inDominationClass hG,
      adjSpectralRadius_eq_oddHalfDomCandidate_one_iff_of_inDominationClass hG⟩
  · exact ⟨adjSpectralRadius_oddHalfDomCandidate_two_le_of_inDominationClass hG,
      adjSpectralRadius_eq_oddHalfDomCandidate_two_iff_of_inDominationClass hG⟩

end OddHalfOrder

end Papers.arxiv_2212_01017
