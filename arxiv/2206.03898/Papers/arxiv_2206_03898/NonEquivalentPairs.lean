module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simona Boyadzhiyska, Dennis Clemens,
   Pranshu Gupta, Jonathan Rollin, "Ramsey Equivalence for Asymmetric Pairs of Graphs",
   arXiv:2206.03898, https://arxiv.org/abs/2206.03898, DOI: https://doi.org/10.1137/23m1558239.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2206_03898.Defs

import PaperLib.Combinatorics.Caterpillar.Parameterized
import Papers.arxiv_2206_03898.ConnectedPartner
import Papers.arxiv_2206_03898.DiameterTrees
import Papers.arxiv_2206_03898.DiameterTreesEven
import Papers.arxiv_2206_03898.NoExternalCycle
import Papers.arxiv_2206_03898.StarClique
import Papers.arxiv_2206_03898.WovenCaterpillar

/-!
# Bundled Non-Equivalence Theorem and Path Characterization

This module bundles Theorem 1.7 (`\label{thm:non-equivalentpairs}`) and formalizes the exact path
Ramsey equivalence dichotomy (`paper.tex:260`) of Simona Boyadzhiyska, Dennis Clemens, Pranshu
Gupta, and Jonathan Rollin, *Ramsey equivalence for asymmetric pairs of graphs*
(`arXiv:2206.03898`, DOI `10.1137/23m1558239`, CC BY 4.0), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2206.03898».thm_nonEquivalentPairs`: Theorem 1.7
  (`\label{thm:non-equivalentpairs}`), bundling parts (a) `thm_diameterTrees`, (b) the sharp
  repaired `thm_noExternalCycle`, and (c) `thm_connectedG`.
- `Papers.«arxiv-2206.03898».path_ramseyEquiv_iff`: characterization of Ramsey equivalence for
  paths (`paper.tex:260`): for sufficiently large `t` and a path `P` with `m ≥ 2` edges,
  `(P, K_t) ~ (P, K_t · K_2)` if and only if `m = 2 ∨ m = 4`.

## Source correspondence

- `paper.tex:248-257` (`\label{thm:non-equivalentpairs}`): `thm_nonEquivalentPairs`.
- `paper.tex:260`: `path_ramseyEquiv_iff`.

## Formalization notes

Part (b) of `thm_nonEquivalentPairs` incorporates the sharp repaired hypothesis from
`NoExternalCycle.lean` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2206_03898

open SimpleGraph

/-! ### 1. Path Equivalence and Class `\mathcal{T}` Helpers -/

section PathHelpers

private def pathThreeIsoStar : pathGraph 3 ≃g starGraph (0 : Fin 3) where
  toEquiv := Equiv.swap (0 : Fin 3) 1
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide

private def pathFiveIsoCaterpillar :
    pathGraph 5 ≃g caterpillarGraph (![1, 0, 1] : Fin 3 → ℕ) where
  toEquiv :=
    { toFun := fun
        | 0 => .inr ⟨0, Fin.mk 0 (by decide)⟩
        | 1 => .inl 0
        | 2 => .inl 1
        | 3 => .inl 2
        | 4 => .inr ⟨2, Fin.mk 0 (by decide)⟩
      invFun := fun
        | .inl 0 => 1
        | .inl 1 => 2
        | .inl 2 => 3
        | .inr ⟨0, _⟩ => 0
        | .inr ⟨1, k⟩ => Fin.elim0 k
        | .inr ⟨2, _⟩ => 4
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := by
        rintro (i | ⟨i, k⟩)
        · fin_cases i <;> rfl
        · fin_cases i
          · obtain ⟨k, hk⟩ := k
            change k < 1 at hk
            have : k = 0 := by omega
            subst this; rfl
          · exact Fin.elim0 k
          · obtain ⟨k, hk⟩ := k
            change k < 1 at hk
            have : k = 0 := by omega
            subst this; rfl }
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [pathGraph_adj, caterpillarGraph_adj_inl_inl, caterpillarGraph_adj_inl_inr,
        caterpillarGraph_adj_inr_inl, caterpillarGraph_adj_inr_inr]

private lemma pathGraph_five_isSuitableCaterpillar :
    IsSuitableCaterpillar (pathGraph 5) := by
  rw [isSuitableCaterpillar_def]
  refine ⟨1, isSuitableCaterpillarFor_iff_exists_iso_caterpillarGraph.mpr ?_⟩
  exact ⟨le_rfl, 0, by decide, ⟨pathFiveIsoCaterpillar⟩⟩

private def pathWalkAdd (n a : ℕ) :
    ∀ k : ℕ, (hk : a + k < n) →
      (pathGraph n).Walk ⟨a, by omega⟩ ⟨a + k, hk⟩
  | 0, _ => .nil
  | k + 1, hk =>
    have hadj : (pathGraph n).Adj ⟨a, by omega⟩ ⟨a + 1, by omega⟩ :=
      pathGraph_adj.mpr (Or.inl rfl)
    have hrest : (pathGraph n).Walk ⟨a + 1, by omega⟩ ⟨a + (k + 1), hk⟩ :=
      (pathWalkAdd n (a + 1) k (by omega)).copy rfl (by ext; dsimp; omega)
    .cons hadj hrest

private lemma pathWalkAdd_length (n a k : ℕ) (hk : a + k < n) :
    (pathWalkAdd n a k hk).length = k := by
  induction k generalizing a with
  | zero => simp [pathWalkAdd]
  | succ k ih =>
    simp only [pathWalkAdd, Walk.length_cons, Walk.length_copy]
    rw [ih (a + 1) (by omega)]

private lemma pathWalkAdd_support_ge (n a k : ℕ) (hk : a + k < n) :
    ∀ x ∈ (pathWalkAdd n a k hk).support, a ≤ x.1 := by
  induction k generalizing a with
  | zero =>
    intro x hx
    simp only [pathWalkAdd, Walk.support_nil, List.mem_singleton] at hx
    rw [hx]
  | succ k ih =>
    intro x hx
    simp only [pathWalkAdd, Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · simp only [Walk.support_copy] at hx
      exact Nat.le_of_succ_le (ih (a + 1) (by omega) x hx)

private lemma pathWalkAdd_isPath (n a k : ℕ) (hk : a + k < n) :
    (pathWalkAdd n a k hk).IsPath := by
  induction k generalizing a with
  | zero => simp [pathWalkAdd]
  | succ k ih =>
    simp only [pathWalkAdd, Walk.cons_isPath_iff]
    refine ⟨(Walk.isPath_copy _ _ _).mpr (ih (a + 1) (by omega)), fun hmem ↦ ?_⟩
    simp only [Walk.support_copy] at hmem
    have hle := pathWalkAdd_support_ge n (a + 1) k (by omega) ⟨a, by omega⟩ hmem
    dsimp only at hle
    omega

private lemma pathGraph_diam_eq (m : ℕ) : (pathGraph (m + 1)).diam = m := by
  let T := pathGraph (m + 1)
  have hT : T.IsTree := isTree_pathGraph.mpr (by omega)
  have hdist_le : ∀ u v : Fin (m + 1), T.dist u v ≤ m := by
    intro u v
    suffices h : ∀ a b : Fin (m + 1), a.1 ≤ b.1 → T.dist a b ≤ m by
      rcases le_total u.1 v.1 with huv | hvu
      · exact h u v huv
      · rw [SimpleGraph.dist_comm]; exact h v u hvu
    intro a b hab
    let w : T.Walk a b := (pathWalkAdd (m + 1) a.1 (b.1 - a.1) (by omega)).copy
      (Fin.ext rfl) (Fin.ext (by dsimp; omega))
    have hle : T.dist a b ≤ w.length := dist_le w
    rw [Walk.length_copy, pathWalkAdd_length] at hle
    omega
  have hed : T.ediam ≠ ⊤ := T.connected_iff_ediam_ne_top.mp hT.connected
  have hdiam_le : T.diam ≤ m := ENat.toNat_le_of_le_natCast (by
    simpa using ediam_le_iff.mpr fun u v ↦ by
      rw [← (hT.connected u v).coe_dist_eq_edist]
      exact_mod_cast hdist_le u v)
  let w0 : T.Walk ⟨0, Nat.zero_lt_succ m⟩ ⟨m, Nat.lt_succ_self m⟩ :=
    (pathWalkAdd (m + 1) 0 m (by omega)).copy rfl (Fin.ext (Nat.zero_add m))
  have hw0_path : w0.IsPath :=
    (Walk.isPath_copy _ _ _).mpr (pathWalkAdd_isPath (m + 1) 0 m (by omega))
  have hdist_m : T.dist ⟨0, Nat.zero_lt_succ m⟩ ⟨m, Nat.lt_succ_self m⟩ = m := by
    rw [isTree_dist_eq_path_length hT hw0_path, Walk.length_copy, pathWalkAdd_length]
  have hm_le : T.dist ⟨0, Nat.zero_lt_succ m⟩ ⟨m, Nat.lt_succ_self m⟩ ≤ T.diam :=
    T.dist_le_diam hed
  dsimp only [T] at hdiam_le hdist_m hm_le
  omega

private lemma pathGraph_neighborSet_ncard_le_two (n : ℕ) (y : Fin n) :
    ((pathGraph n).neighborSet y).ncard ≤ 2 := by
  let S₁ : Set (Fin n) := {z : Fin n | z.1 + 1 = y.1}
  let S₂ : Set (Fin n) := {z : Fin n | y.1 + 1 = z.1}
  have hsub : (pathGraph n).neighborSet y ⊆ S₁ ∪ S₂ := by
    intro z hz
    rw [mem_neighborSet, pathGraph_adj] at hz
    rcases hz with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hS₁ : S₁.Subsingleton := fun a ha b hb ↦ Fin.ext (by dsimp [S₁] at ha hb; omega)
  have hS₂ : S₂.Subsingleton := fun a ha b hb ↦ Fin.ext (by dsimp [S₂] at ha hb; omega)
  have hnc_le : ∀ {S : Set (Fin n)}, S.Subsingleton → S.ncard ≤ 1 := fun {S} hS ↦ by
    rcases hS.eq_empty_or_singleton with rfl | ⟨x, rfl⟩ <;> simp
  calc ((pathGraph n).neighborSet y).ncard
      ≤ (S₁ ∪ S₂).ncard := Set.ncard_le_ncard hsub
    _ ≤ S₁.ncard + S₂.ncard := Set.ncard_union_le S₁ S₂
    _ ≤ 1 + 1 := Nat.add_le_add (hnc_le hS₁) (hnc_le hS₂)
    _ = 2 := rfl

private lemma pathGraph_inClassT {m : ℕ} (hm3 : 3 ≤ m) (hm4 : m ≠ 4) :
    InClassT (pathGraph (m + 1)) := by
  rw [inClassT_def]
  have hdiam : (pathGraph (m + 1)).diam = m := pathGraph_diam_eq m
  refine ⟨inferInstance, isTree_pathGraph.mpr (by omega), by omega, fun _ ↦ ?_⟩
  refine ⟨fun _ _ y _ ↦ pathGraph_neighborSet_ncard_le_two (m + 1) y, fun h4 ↦ ?_⟩
  omega

end PathHelpers

/-! ### 2. Bundled Theorem 1.7 and Path Dichotomy -/

section MainTheorems

/-- **Theorem 1.7** (`\label{thm:non-equivalentpairs}`, `paper.tex:248-257`):
Let `T` be a finite tree, `t ≥ 3`, and let `G` and `H` be finite graphs with `(G, H) ≠ (T, K_t)`.
Then `(T, K_t) ≁ (G, H)` if any of the following holds:
(a) `G = T`, `T ∈ \mathcal{T}`, and `H` is connected (`thm_diameterTrees`);
(b) `T` has at least two edges (`|V(T)| ≥ 3`), `H` contains a `t`-clique `K`, and `H` contains
    a cycle meeting at least two distinct vertices of `K` and at least one vertex outside `K`
    (sharp repaired `thm_noExternalCycle`);
(c) `G ≄g T`, `G` is connected, and `H = K_t` (`thm_connectedG`). -/
theorem thm_nonEquivalentPairs :
    (∀ {t : ℕ}, 3 ≤ t → ∀ {W V_H : Type*} [Finite W] [Finite V_H]
      {T : SimpleGraph W} {H : SimpleGraph V_H},
      InClassT T → H.Connected → IsEmpty (H ≃g (⊤ : SimpleGraph (Fin t))) →
      ¬ AreRamseyEquiv T (⊤ : SimpleGraph (Fin t)) T H) ∧
    (∀ {t : ℕ}, 3 ≤ t → ∀ {W V_G V_H : Type*} [Finite W] [Finite V_G] [Finite V_H]
      {T : SimpleGraph W} {G : SimpleGraph V_G} {H : SimpleGraph V_H},
      T.IsTree → 3 ≤ Nat.card W →
      ∀ (K : Finset V_H), H.IsNClique t K →
      ∀ (v : V_H) (c : H.Walk v v), c.IsCycle →
      ∀ x₁ x₂ : V_H, x₁ ∈ c.support → x₂ ∈ c.support →
      x₁ ∈ K → x₂ ∈ K → x₁ ≠ x₂ → (∃ y ∈ c.support, y ∉ K) →
      ¬ AreRamseyEquiv T (⊤ : SimpleGraph (Fin t)) G H) ∧
    (∀ {t : ℕ}, 3 ≤ t → ∀ {W V : Type*} [Finite W] [Finite V]
      {T : SimpleGraph W} {G : SimpleGraph V},
      T.IsTree → G.Connected → IsEmpty (G ≃g T) →
      ¬ AreRamseyEquiv T (⊤ : SimpleGraph (Fin t)) G (⊤ : SimpleGraph (Fin t))) :=
  ⟨fun {_} ht {_ _} _ _ {_ _} hT hH hne ↦ thm_diameterTrees ht hT hH hne,
   fun {_} ht {_ _ _} _ _ _ {_ _ _} hT hcard K hK v c hc x₁ x₂ hx₁ hx₂ hx₁K hx₂K hne hout ↦
     thm_noExternalCycle ht hT hcard K hK v c hc x₁ x₂ hx₁ hx₂ hx₁K hx₂K hne hout,
   fun {_} ht {_ _} _ _ {_ _} hT hG hne ↦ thm_connectedG ht hT hG hne⟩

/-- **Path characterization (`paper.tex:260`)**: for sufficiently large `t` and any path `P`
with `m ≥ 2` edges (`pathGraph (m + 1)`), `(P, K_t) ~ (P, K_t · K_2)` if and only if `m = 2`
or `m = 4`. -/
theorem path_ramseyEquiv_iff :
    ∃ t₀ : ℕ, 3 ≤ t₀ ∧ ∀ {m t : ℕ}, 2 ≤ m → t₀ ≤ t →
      (AreRamseyEquiv (pathGraph (m + 1)) (⊤ : SimpleGraph (Fin t))
        (pathGraph (m + 1)) (cliqueAttachedCliques t 1 2) ↔ m = 2 ∨ m = 4) := by
  obtain ⟨t₁, ht₁⟩ := thm_starCaterpillar (W := Fin 5) (T := pathGraph 5) (a := 1) (b := 2)
    le_rfl (by omega) (Or.inr pathGraph_five_isSuitableCaterpillar)
  refine ⟨max t₁ 3, le_max_right _ _, fun {m t} hm ht ↦ ?_⟩
  constructor
  · intro hEq
    by_contra hnot
    have hm3 : 3 ≤ m := by omega
    have hm4 : m ≠ 4 := fun h ↦ hnot (Or.inr h)
    exact thm_diameterTrees (by omega) (pathGraph_inClassT hm3 hm4)
      (connected_cliqueAttachedCliques (by omega) (by omega))
      (cliqueAttachedCliques_isEmpty_iso_top le_rfl (by omega)) hEq
  · rintro (rfl | rfl)
    · have hiso1 := areRamseyEquiv_of_iso pathThreeIsoStar
        (Iso.refl (G := (⊤ : SimpleGraph (Fin t))))
      have hiso2 := areRamseyEquiv_of_iso pathThreeIsoStar.symm
        (Iso.refl (G := cliqueAttachedCliques t 1 2))
      exact hiso1.trans ((thm_starClique (s := 2) (t := t) le_rfl (by omega)).trans hiso2)
    · exact ht₁ t (le_trans (le_max_left _ _) ht)

end MainTheorems

end Papers.arxiv_2206_03898
