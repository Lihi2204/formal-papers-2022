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

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Papers.arxiv_2205_14466.ForbiddenGraphs

import Mathlib.Data.Finset.Max

/-!
# Furuya's Domination Lemma (`arXiv:2205.14466`)

Formalization of Furuya's Ramsey-type domination bound for connected $\{K^*_n, S^*_n\}$-free
graphs of bounded eccentricity or bounded diameter (`arXiv:2205.14466v2`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `alphaFuruya`, `alphaFuruya_def`, `alphaFuruya_zero`, `alphaFuruya_one`, `alphaFuruya_add_two`:
  recursive sequence $\alpha_{n,h}$ defined by $\alpha_{n,1} = 1$ and
  $\alpha_{n,h} = R(n, (n - 1)\alpha_{n,h-1} + 1) - 1$ for $h \ge 2$.
* `furuya_domination_le_of_exists_ecc_le`: generalized eccentricity form showing that every finite
  connected $\{K^*_n, S^*_n\}$-free graph with a vertex of eccentricity at most $l$ has a
  dominating set of size at most $R(n, n)\sum_{2 \le h \le l} \alpha_{n,h} + 1$.
* `furuya_domination_le`: diameter corollary (`\label{lem-2-indstar-01}`) for connected
  $\{K^*_n, S^*_n\}$-free graphs with $\mathrm{diam}(H) \le l$ ($l \ge 1$).
* `dominationNumber_le_furuya`: domination-number bound $\gamma(H) \le R(n, n)\sum_{2 \le h \le l}
  \alpha_{n,h} + 1$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2205.14466v2`):
* `\label{sec2}`, `\label{lem-2-indstar-01}`: `alphaFuruya`,
  `furuya_domination_le_of_exists_ecc_le`, `furuya_domination_le`, `dominationNumber_le_furuya`.

## Formalization notes

* `furuya_domination_le_of_exists_ecc_le` provides the bounded-eccentricity variant used in
  `LayerDecomp.lean` and `InducedSP.lean`; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2205_14466

open SimpleGraph

/-! ### 1. Furuya's Recursive Sequence $\alpha_{n,h}$ -/

section AlphaSequence

/-- Recursive sequence $\alpha_{n,h}$ from Furuya's domination lemma:
$\alpha_{n,0} = \alpha_{n,1} = 1$, and $\alpha_{n,h+2} = R(n, (n - 1)\alpha_{n,h+1} + 1) - 1$. -/
noncomputable def alphaFuruya (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | h + 2 => cliqueRamsey n ((n - 1) * alphaFuruya n (h + 1) + 1) - 1

/-- Definitional unfolding of `alphaFuruya`. -/
lemma alphaFuruya_def (n h : ℕ) :
    alphaFuruya n h =
      match h with
      | 0 => 1
      | 1 => 1
      | h' + 2 => cliqueRamsey n ((n - 1) * alphaFuruya n (h' + 1) + 1) - 1 := by
  cases h with
  | zero => rfl
  | succ h => cases h <;> rfl

@[simp] lemma alphaFuruya_zero (n : ℕ) : alphaFuruya n 0 = 1 := rfl

@[simp] lemma alphaFuruya_one (n : ℕ) : alphaFuruya n 1 = 1 := rfl

@[simp] lemma alphaFuruya_add_two (n h : ℕ) :
    alphaFuruya n (h + 2) = cliqueRamsey n ((n - 1) * alphaFuruya n (h + 1) + 1) - 1 := rfl

private lemma one_le_cliqueRamsey_of_pos {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    1 ≤ cliqueRamsey s t := by
  calc 1 = cliqueRamsey 1 1 := (cliqueRamsey_one_left le_rfl).symm
    _ ≤ cliqueRamsey s t := cliqueRamsey_mono hs ht

private lemma two_le_cliqueRamsey_diag {n : ℕ} (hn : 2 ≤ n) : 2 ≤ cliqueRamsey n n := by
  calc 2 = cliqueRamsey 2 2 := (cliqueRamsey_two_left (by decide)).symm
    _ ≤ cliqueRamsey n n := cliqueRamsey_mono hn hn

end AlphaSequence

/-! ### 2. Induced Embeddings and Ramsey Helpers -/

section EmbeddingAndRamsey

private lemma false_of_pendantCompleteGraph_embed {V : Type*} {H : SimpleGraph V} {n : ℕ}
    (hK : H.IsInducedSubgraphFree (pendantCompleteGraph n)) (K y : Fin n → V)
    (hK_adj : ∀ {i j : Fin n}, i ≠ j → H.Adj (K i) (K j))
    (hKy_adj : ∀ i : Fin n, H.Adj (K i) (y i))
    (hKy_nadj : ∀ {i j : Fin n}, i ≠ j → ¬ H.Adj (K i) (y j))
    (hy_nadj : ∀ {i j : Fin n}, i ≠ j → ¬ H.Adj (y i) (y j)) : False := by
  let f : Fin n × Bool → V := fun p ↦ if p.2 then y p.1 else K p.1
  have hinj : Function.Injective f := by
    rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ h <;> simp only [f, Bool.false_eq_true, ↓reduceIte] at h
    · by_cases hij : i = j
      · subst hij; rfl
      · have hadj := hK_adj hij
        rw [h] at hadj
        exact False.elim (H.loopless.irrefl (K j) hadj)
    · by_cases hij : i = j
      · subst hij; exact absurd (h ▸ hKy_adj i) (H.loopless.irrefl _)
      · exact absurd (h ▸ hKy_adj i) (hy_nadj (Ne.symm hij))
    · by_cases hij : i = j
      · subst hij; exact absurd (h ▸ hKy_adj i) (H.loopless.irrefl _)
      · exact absurd (h.symm ▸ hKy_adj j) (hy_nadj hij)
    · by_cases hij : i = j
      · subst hij; rfl
      · exact absurd (h ▸ hKy_adj i) (hKy_nadj hij)
  have hrel : ∀ {a b : Fin n × Bool},
      H.Adj (f a) (f b) ↔ (pendantCompleteGraph n).Adj a b := by
    rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ <;>
      simp only [f, Bool.false_eq_true, ↓reduceIte, pendantCompleteGraph_adj, ne_eq,
        Bool.true_eq_false, false_and, and_false, or_false, false_or, true_and, or_true, and_true]
    · exact ⟨fun hadj hij ↦ H.loopless.irrefl (K j) (hij ▸ hadj), hK_adj⟩
    · refine ⟨fun hadj ↦ ?_, fun hij ↦ by subst hij; exact hKy_adj i⟩
      by_contra hij
      exact hKy_nadj hij hadj
    · refine ⟨fun hadj ↦ ?_, fun hij ↦ by subst hij; exact (hKy_adj i).symm⟩
      by_contra hij
      exact hKy_nadj (Ne.symm hij) hadj.symm
    · rw [iff_false]
      intro hadj
      by_cases hij : i = j
      · subst hij; exact H.loopless.irrefl (y i) hadj
      · exact hy_nadj hij hadj
  exact (isInducedSubgraphFree_iff _ _).mp hK |>.false ⟨⟨f, hinj⟩, hrel⟩

private lemma false_of_subdividedStarOneGraph_embed {V : Type*} {H : SimpleGraph V} {n : ℕ}
    (hS : H.IsInducedSubgraphFree (subdividedStarOneGraph n)) (w : V) (u y : Fin n → V)
    (hwu : ∀ i : Fin n, H.Adj w (u i))
    (hwy : ∀ i : Fin n, ¬ H.Adj w (y i))
    (hwy_ne : ∀ i : Fin n, w ≠ y i)
    (hu_inj : Function.Injective u)
    (hu_nadj : ∀ {i j : Fin n}, i ≠ j → ¬ H.Adj (u i) (u j))
    (huy_adj : ∀ i : Fin n, H.Adj (u i) (y i))
    (huy_nadj : ∀ {i j : Fin n}, i ≠ j → ¬ H.Adj (u i) (y j))
    (hy_nadj : ∀ {i j : Fin n}, i ≠ j → ¬ H.Adj (y i) (y j)) : False := by
  let f : Option (Fin n × Bool) → V
    | none => w
    | some (i, false) => u i
    | some (i, true) => y i
  have hinj : Function.Injective f := by
    rintro (_ | ⟨i, _ | _⟩) (_ | ⟨j, _ | _⟩) h <;> dsimp only [f] at h
    · rfl
    · exact absurd h (hwu j).ne
    · exact absurd h (hwy_ne j)
    · exact absurd h.symm (hwu i).ne
    · rw [hu_inj h]
    · exact absurd (h ▸ hwu i) (hwy j)
    · exact absurd h.symm (hwy_ne i)
    · exact absurd (h.symm ▸ hwu j) (hwy i)
    · by_cases hij : i = j
      · subst hij; rfl
      · exact absurd (h ▸ huy_adj i) (huy_nadj hij)
  have hrel : ∀ {a b : Option (Fin n × Bool)},
      H.Adj (f a) (f b) ↔ (subdividedStarOneGraph n).Adj a b := by
    rintro (_ | ⟨i, _ | _⟩) (_ | ⟨j, _ | _⟩)
    · exact iff_of_false (H.loopless.irrefl w) ((subdividedStarOneGraph n).loopless.irrefl none)
    · simp [f, subdividedStarOneGraph_adj_none_some, hwu j]
    · simp [f, subdividedStarOneGraph_adj_none_some, hwy j]
    · simp [f, subdividedStarOneGraph_adj_some_none, (hwu i).symm]
    · simp only [f, subdividedStarOneGraph_adj_some_some, ne_eq, not_true_eq_false, and_false,
        iff_false]
      intro hadj
      by_cases hij : i = j
      · subst hij; exact H.loopless.irrefl (u i) hadj
      · exact hu_nadj hij hadj
    · simp only [f, subdividedStarOneGraph_adj_some_some, ne_eq, Bool.false_eq_true,
        not_false_eq_true, and_true]
      refine ⟨fun hadj ↦ ?_, fun hij ↦ by subst hij; exact huy_adj i⟩
      by_contra hij
      exact huy_nadj hij hadj
    · simp only [f, subdividedStarOneGraph_adj_some_none, Bool.true_eq_false, iff_false]
      exact fun hadj ↦ hwy i hadj.symm
    · simp only [f, subdividedStarOneGraph_adj_some_some, ne_eq, Bool.true_eq_false,
        not_false_eq_true, and_true]
      refine ⟨fun hadj ↦ ?_, fun hij ↦ by subst hij; exact (huy_adj i).symm⟩
      by_contra hij
      exact huy_nadj (Ne.symm hij) hadj.symm
    · simp only [f, subdividedStarOneGraph_adj_some_some, ne_eq, not_true_eq_false, and_false,
        iff_false]
      intro hadj
      by_cases hij : i = j
      · subst hij; exact H.loopless.irrefl (y i) hadj
      · exact hy_nadj hij hadj
  exact (isInducedSubgraphFree_iff _ _).mp hS |>.false ⟨⟨f, hinj⟩, hrel⟩

private lemma exists_isNClique_or_isNIndepSet_of_cliqueRamsey_le
    {V : Type*} {H : SimpleGraph V} {S : Finset V} {a b : ℕ}
    (hcard : cliqueRamsey a b ≤ S.card) :
    (∃ K ⊆ S, H.IsNClique a K) ∨ (∃ I ⊆ S, H.IsNIndepSet b I) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin (cliqueRamsey a b)) (β := S) (by simpa using hcard)
  have hcopy : (⊤ : SimpleGraph (Fin (cliqueRamsey a b))) ⊑ (⊤ : SimpleGraph S) :=
    ⟨⟨⟨e, fun {x y} hxy ↦ by simp [e.injective.ne hxy]⟩, e.injective⟩⟩
  have hR : (⊤ : SimpleGraph S).IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin a)) (⊤ : SimpleGraph (Fin b)) :=
    hcopy.isEdgeRamsey₂ (isEdgeRamsey₂_top_cliqueRamsey a b)
  let G : SimpleGraph S := H.induce (S : Set V)
  rcases isEdgeRamsey₂_iff.mp hR Gᶜ.toTopEdgeLabeling with h0 | h1
  · rw [toTopEdgeLabeling_labelGraph_compl, compl_compl] at h0
    obtain ⟨f⟩ := h0
    let K' : Finset S := Finset.univ.map f.toEmbedding
    have hK' : G.IsNClique a K' := by
      simpa [K'] using isNClique_map_copy_top f
    let K : Finset V := K'.map (.subtype _)
    refine Or.inl ⟨K, fun x hx ↦ ?_, (isNClique_induce_iff (S : Set V) K' a).mp hK'⟩
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
    exact y.2
  · rw [toTopEdgeLabeling_labelGraph] at h1
    obtain ⟨g⟩ := h1
    let I' : Finset S := Finset.univ.map g.toEmbedding
    have hI' : Gᶜ.IsNClique b I' := by
      simpa [I'] using isNClique_map_copy_top g
    let I : Finset V := I'.map (.subtype _)
    refine Or.inr ⟨I, fun x hx ↦ ?_, ?_⟩
    · obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
      exact y.2
    · rw [← isNClique_compl]
      rw [show Gᶜ = Hᶜ.induce (S : Set V) from compl_induce H (S : Set V)] at hI'
      exact (isNClique_induce_iff (S : Set V) I' b).mp hI'

end EmbeddingAndRamsey

/-! ### 3. Layer Distances and the Layer-Domination Ramsey Lemma -/

section LayerDomination

private lemma exists_adj_dist_eq_of_dist_eq_succ {V : Type*} {H : SimpleGraph V}
    (hconn : H.Connected) {x₀ y : V} {k : ℕ} (hdist : H.dist x₀ y = k + 1) :
    ∃ u : V, H.dist x₀ u = k ∧ H.Adj u y := by
  obtain ⟨q, hqlen⟩ := hconn.exists_walk_length_eq_dist y x₀
  rw [dist_comm, hdist] at hqlen
  cases q with
  | nil => simp at hqlen
  | @cons _ u _ hadj q' =>
    have hq'len : q'.length = k := by simpa using hqlen
    have hle : H.dist x₀ u ≤ k := by
      rw [dist_comm, ← hq'len]
      exact dist_le q'
    have hge : k ≤ H.dist x₀ u := by
      have htri : H.dist x₀ y ≤ H.dist x₀ u + H.dist u y := hconn.dist_triangle
      have h1 : H.dist u y = 1 := dist_eq_one_iff_adj.mpr hadj.symm
      omega
    exact ⟨u, le_antisymm hle hge, hadj.symm⟩

private lemma not_adj_of_dist_eq_add_two {V : Type*} {H : SimpleGraph V}
    (hconn : H.Connected) {x₀ w y : V} {k : ℕ}
    (hw : H.dist x₀ w = k) (hy : H.dist x₀ y = k + 2) : ¬ H.Adj w y := by
  intro hadj
  have htri : H.dist x₀ y ≤ H.dist x₀ w + H.dist w y := hconn.dist_triangle
  have h1 : H.dist w y = 1 := dist_eq_one_iff_adj.mpr hadj
  omega

private lemma exists_min_dominating_of_layer {V : Type*} [Finite V] {H : SimpleGraph V}
    {L I : Finset V} (hcov : ∀ y ∈ I, ∃ u ∈ L, H.Adj u y) :
    ∃ S ⊆ L, (∀ y ∈ I, ∃ u ∈ S, H.Adj u y) ∧
      ∀ u ∈ S, ∃ y ∈ I, H.Adj u y ∧ ∀ v ∈ S, v ≠ u → ¬ H.Adj v y := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let ℱ : Finset (Finset V) := L.powerset.filter fun S ↦ ∀ y ∈ I, ∃ u ∈ S, H.Adj u y
  have hLmem : L ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hcov⟩
  obtain ⟨S, hSℱ, hSmin⟩ := Finset.exists_min_image ℱ Finset.card ⟨L, hLmem⟩
  obtain ⟨hSL, hSdom⟩ := Finset.mem_filter.mp hSℱ
  rw [Finset.mem_powerset] at hSL
  refine ⟨S, hSL, hSdom, fun u hu ↦ ?_⟩
  by_contra! hno
  have hS'mem : S.erase u ∈ ℱ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset u S).trans hSL),
      fun y hy ↦ ?_⟩
    obtain ⟨w, hwS, hwy⟩ := hSdom y hy
    by_cases hwu : w = u
    · subst hwu
      obtain ⟨v, hvS, hvu, hvy⟩ := hno y hy hwy
      exact ⟨v, Finset.mem_erase.mpr ⟨hvu, hvS⟩, hvy⟩
    · exact ⟨w, Finset.mem_erase.mpr ⟨hwu, hwS⟩, hwy⟩
  have hle := hSmin (S.erase u) hS'mem
  have hlt := Finset.card_erase_lt_of_mem hu
  omega

private lemma layer_indep_domination {V : Type*} [Finite V] {n : ℕ} (hn : 2 ≤ n)
    {H : SimpleGraph V} (hconn : H.Connected)
    (hK : H.IsInducedSubgraphFree (pendantCompleteGraph n))
    (hS : H.IsInducedSubgraphFree (subdividedStarOneGraph n)) (x₀ : V) :
    ∀ (h : ℕ), 1 ≤ h → ∀ I : Finset V,
      (∀ y ∈ I, H.dist x₀ y = h) → H.IsIndepSet (I : Set V) →
      ∃ S : Finset V, (∀ u ∈ S, H.dist x₀ u = h - 1) ∧
        (∀ y ∈ I, ∃ u ∈ S, H.Adj u y) ∧ S.card ≤ alphaFuruya n h := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro h
  induction h with
  | zero => intro hh; omega
  | succ h' ih =>
    cases h' with
    | zero =>
      intro _ I hIdist _
      refine ⟨{x₀}, fun u hu ↦ ?_, fun y hy ↦ ?_, by simp⟩
      · rw [Finset.mem_singleton.mp hu, dist_self]
      · exact ⟨x₀, Finset.mem_singleton_self x₀, dist_eq_one_iff_adj.mp (hIdist y hy)⟩
    | succ k =>
      intro _ I hIdist hIind
      let L₁ : Finset V := Finset.univ.filter fun u ↦ H.dist x₀ u = k + 1
      have hcov : ∀ y ∈ I, ∃ u ∈ L₁, H.Adj u y := fun y hy ↦ by
        obtain ⟨u, hu_dist, huy⟩ := exists_adj_dist_eq_of_dist_eq_succ hconn (hIdist y hy)
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_dist⟩, huy⟩
      obtain ⟨S, hSL, hSdom, hSpriv⟩ := exists_min_dominating_of_layer hcov
      have hSdist : ∀ u ∈ S, H.dist x₀ u = k + 1 := fun u hu ↦
        (Finset.mem_filter.mp (hSL hu)).2
      refine ⟨S, hSdist, hSdom, ?_⟩
      by_contra! hgt
      have hram_pos : 1 ≤ cliqueRamsey n ((n - 1) * alphaFuruya n (k + 1) + 1) :=
        one_le_cliqueRamsey_of_pos (by omega) (by omega)
      have hScard : cliqueRamsey n ((n - 1) * alphaFuruya n (k + 1) + 1) ≤ S.card := by
        rw [alphaFuruya_add_two] at hgt
        omega
      let yOf : V → V := fun u ↦ if hu : u ∈ S then (hSpriv u hu).choose else x₀
      have hyOf_mem : ∀ {u}, u ∈ S → yOf u ∈ I := fun {u} hu ↦ by
        simp only [yOf, hu, ↓reduceDIte]
        exact (hSpriv u hu).choose_spec.1
      have hyOf_adj : ∀ {u}, u ∈ S → H.Adj u (yOf u) := fun {u} hu ↦ by
        simp only [yOf, hu, ↓reduceDIte]
        exact (hSpriv u hu).choose_spec.2.1
      have hyOf_nadj : ∀ {u v}, u ∈ S → v ∈ S → v ≠ u → ¬ H.Adj v (yOf u) :=
        fun {u v} hu hv hvu ↦ by
          simp only [yOf, hu, ↓reduceDIte]
          exact (hSpriv u hu).choose_spec.2.2 v hv hvu
      rcases exists_isNClique_or_isNIndepSet_of_cliqueRamsey_le (H := H) hScard with
        ⟨K, hKS, hKcl⟩ | ⟨S', hS'S, hS'ind⟩
      · obtain ⟨hKclique, hKcard⟩ := H.isNClique_iff.mp hKcl
        let eK : Fin n ≃ K := (Finset.equivFinOfCardEq hKcard).symm
        let KFn : Fin n → V := fun i ↦ (eK i).1
        let yFn : Fin n → V := fun i ↦ yOf (KFn i)
        have hKFn_mem : ∀ i, KFn i ∈ S := fun i ↦ hKS (eK i).2
        refine false_of_pendantCompleteGraph_embed hK KFn yFn
          (fun {i j} hij ↦ hKclique (eK i).2 (eK j).2 (fun heq ↦
            hij (eK.injective (Subtype.ext heq))))
          (fun i ↦ hyOf_adj (hKFn_mem i))
          (fun {i j} hij ↦ hyOf_nadj (hKFn_mem j) (hKFn_mem i) fun heq ↦
            hij (eK.injective (Subtype.ext heq)))
          (fun {i j} hij hadj ↦ by
            by_cases heq : yFn i = yFn j
            · exact H.loopless.irrefl (yFn i) (heq ▸ hadj)
            · exact H.isIndepSet_iff.mp hIind
                (hyOf_mem (hKFn_mem i)) (hyOf_mem (hKFn_mem j)) heq hadj)
      · obtain ⟨hS'indep, hS'card⟩ := (H.isNIndepSet_iff _ S').mp hS'ind
        obtain ⟨T, hTdist, hTdom, hTcard⟩ := ih (by omega) S'
          (fun u hu ↦ hSdist u (hS'S hu)) hS'indep
        let g : V → V := fun u ↦ if hu : u ∈ S' then (hTdom u hu).choose else x₀
        have hg_mem : ∀ u ∈ S', g u ∈ T := fun u hu ↦ by
          simp only [g, hu, ↓reduceDIte]
          exact (hTdom u hu).choose_spec.1
        have hg_adj : ∀ u ∈ S', H.Adj (g u) u := fun u hu ↦ by
          simp only [g, hu, ↓reduceDIte]
          exact (hTdom u hu).choose_spec.2
        have hfib : S'.card = ∑ w ∈ T, (S'.filter fun u ↦ g u = w).card :=
          Finset.card_eq_sum_card_fiberwise fun u hu ↦ hg_mem u hu
        have hsum_lt : ∑ _w ∈ T, (n - 1) < ∑ w ∈ T, (S'.filter fun u ↦ g u = w).card := by
          rw [← hfib, Finset.sum_const, smul_eq_mul, hS'card]
          have hmul : T.card * (n - 1) ≤ alphaFuruya n (k + 1) * (n - 1) :=
            Nat.mul_le_mul_right (n - 1) hTcard
          nlinarith
        obtain ⟨w, hwT, hwlt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
        obtain ⟨S'', hS''sub, hS''card⟩ :=
          Finset.exists_subset_card_eq (by omega : n ≤ (S'.filter fun u ↦ g u = w).card)
        let eS'' : Fin n ≃ S'' := (Finset.equivFinOfCardEq hS''card).symm
        let uFn : Fin n → V := fun i ↦ (eS'' i).1
        let yFn : Fin n → V := fun i ↦ yOf (uFn i)
        have huFn_inj : Function.Injective uFn := fun i j heq ↦
          eS''.injective (Subtype.ext heq)
        have huFn_mem_fib : ∀ i, uFn i ∈ S'.filter fun u ↦ g u = w := fun i ↦
          hS''sub (eS'' i).2
        have huFn_mem_S' : ∀ i, uFn i ∈ S' := fun i ↦
          (Finset.mem_filter.mp (huFn_mem_fib i)).1
        have huFn_mem_S : ∀ i, uFn i ∈ S := fun i ↦ hS'S (huFn_mem_S' i)
        exact false_of_subdividedStarOneGraph_embed hS w uFn yFn
          (fun i ↦ by
            have hgw : g (uFn i) = w := (Finset.mem_filter.mp (huFn_mem_fib i)).2
            exact hgw ▸ hg_adj (uFn i) (huFn_mem_S' i))
          (fun i ↦ not_adj_of_dist_eq_add_two hconn (hTdist w hwT)
            (hIdist (yFn i) (hyOf_mem (huFn_mem_S i))))
          (fun i heq ↦ by
            have hw0 := hTdist w hwT
            have hy0 := hIdist (yFn i) (hyOf_mem (huFn_mem_S i))
            rw [heq] at hw0
            omega)
          huFn_inj
          (fun {i j} hij ↦ H.isIndepSet_iff.mp hS'indep
            (huFn_mem_S' i) (huFn_mem_S' j) (huFn_inj.ne hij))
          (fun i ↦ hyOf_adj (huFn_mem_S i))
          (fun {i j} hij ↦ hyOf_nadj (huFn_mem_S j) (huFn_mem_S i) (huFn_inj.ne hij))
          (fun {i j} hij hadj ↦ by
            by_cases heq : yFn i = yFn j
            · exact H.loopless.irrefl (yFn i) (heq ▸ hadj)
            · exact H.isIndepSet_iff.mp hIind
                (hyOf_mem (huFn_mem_S i)) (hyOf_mem (huFn_mem_S j)) heq hadj)

end LayerDomination

/-! ### 4. Main Domination Bounds -/

section MainTheorems

private lemma layer_full_domination {V : Type*} [Finite V] {n : ℕ} (hn : 2 ≤ n)
    {H : SimpleGraph V} (hconn : H.Connected)
    (hK : H.IsInducedSubgraphFree (pendantCompleteGraph n))
    (hS : H.IsInducedSubgraphFree (subdividedStarOneGraph n)) (x₀ : V)
    {h : ℕ} (hh : 2 ≤ h) :
    ∃ U_h : Finset V, (∀ y : V, H.dist x₀ y = h → ∃ u ∈ U_h, H.Adj u y) ∧
      U_h.card ≤ cliqueRamsey n n * alphaFuruya n h := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let Xh : Finset V := Finset.univ.filter fun y ↦ H.dist x₀ y = h
  let ℐ : Finset (Finset V) := Xh.powerset.filter fun I ↦ H.IsIndepSet (I : Set V)
  have hEmptyMem : (∅ : Finset V) ∈ ℐ :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset Xh), by
      rw [H.isIndepSet_iff]; simp⟩
  obtain ⟨Ih, hIhℐ, hIhmax⟩ := Finset.exists_max_image ℐ Finset.card ⟨∅, hEmptyMem⟩
  obtain ⟨hIhXh, hIhInd⟩ := Finset.mem_filter.mp hIhℐ
  rw [Finset.mem_powerset] at hIhXh
  have hIh_max : ∀ z ∈ Xh, z ∉ Ih → ∃ y ∈ Ih, H.Adj z y := by
    intro z hzXh hzIh
    by_contra! hno
    have hinsMem : insert z Ih ∈ ℐ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset hzXh hIhXh), ?_⟩
      rw [H.isIndepSet_iff]
      intro a ha b hb hab
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hab rfl).elim
      · exact hno b hb
      · exact fun hadj ↦ hno a ha hadj.symm
      · exact H.isIndepSet_iff.mp hIhInd ha hb hab
    have hle := hIhmax (insert z Ih) hinsMem
    rw [Finset.card_insert_of_notMem hzIh] at hle
    omega
  obtain ⟨Sh, hShdist, hShdom, hShcard⟩ := layer_indep_domination hn hconn hK hS x₀ h
    (by omega) Ih (fun y hy ↦ (Finset.mem_filter.mp (hIhXh hy)).2) hIhInd
  let Rh : Finset V := Xh.filter fun z ↦ ∀ u ∈ Sh, ¬ H.Adj u z
  let Iu : V → Finset V := fun u ↦ Ih.filter fun y ↦ H.Adj u y
  let Ru : V → Finset V := fun u ↦ Rh.filter fun z ↦ ∃ y ∈ Iu u, H.Adj y z
  have hZ_exists : ∀ u ∈ Sh, ∃ Zu ⊆ Iu u,
      (∀ z ∈ Ru u, ∃ y ∈ Zu, H.Adj y z) ∧ Zu.card ≤ cliqueRamsey n n - 1 := by
    intro u hu
    have hcov : ∀ z ∈ Ru u, ∃ y ∈ Iu u, H.Adj y z := fun z hz ↦
      (Finset.mem_filter.mp hz).2
    obtain ⟨Zu, hZuI, hZudom, hZupriv⟩ := exists_min_dominating_of_layer hcov
    refine ⟨Zu, hZuI, hZudom, ?_⟩
    by_contra! hgt
    have hdiag := two_le_cliqueRamsey_diag hn
    have hZcard : cliqueRamsey n n ≤ Zu.card := by omega
    let zOf : V → V := fun y ↦ if hy : y ∈ Zu then (hZupriv y hy).choose else x₀
    have hzOf_mem : ∀ {y}, y ∈ Zu → zOf y ∈ Ru u := fun {y} hy ↦ by
      simp only [zOf, hy, ↓reduceDIte]
      exact (hZupriv y hy).choose_spec.1
    have hzOf_adj : ∀ {y}, y ∈ Zu → H.Adj y (zOf y) := fun {y} hy ↦ by
      simp only [zOf, hy, ↓reduceDIte]
      exact (hZupriv y hy).choose_spec.2.1
    have hzOf_nadj : ∀ {y y'}, y ∈ Zu → y' ∈ Zu → y' ≠ y → ¬ H.Adj y' (zOf y) :=
      fun {y y'} hy hy' hy'y ↦ by
        simp only [zOf, hy, ↓reduceDIte]
        exact (hZupriv y hy).choose_spec.2.2 y' hy' hy'y
    rcases exists_isNClique_or_isNIndepSet_of_cliqueRamsey_le (H := H.comap zOf) hZcard with
      ⟨K, hKZ, hKcl⟩ | ⟨J, hJZ, hJind⟩
    · obtain ⟨hKclique, hKcard⟩ := (H.comap zOf).isNClique_iff.mp hKcl
      let eK : Fin n ≃ K := (Finset.equivFinOfCardEq hKcard).symm
      let yFn : Fin n → V := fun i ↦ (eK i).1
      let KFn : Fin n → V := fun i ↦ zOf (yFn i)
      have hyFn_mem : ∀ i, yFn i ∈ Zu := fun i ↦ hKZ (eK i).2
      have hyFn_Ih : ∀ i, yFn i ∈ Ih := fun i ↦
        (Finset.mem_filter.mp (hZuI (hyFn_mem i))).1
      refine false_of_pendantCompleteGraph_embed hK KFn yFn
        (fun {i j} hij ↦ (comap_adj).mp
          (hKclique (eK i).2 (eK j).2 (fun heq ↦ hij (eK.injective (Subtype.ext heq)))))
        (fun i ↦ (hzOf_adj (hyFn_mem i)).symm)
        (fun {i j} hij hadj ↦ hzOf_nadj (hyFn_mem i) (hyFn_mem j)
          (fun heq ↦ hij (eK.injective (Subtype.ext (heq.symm)))) hadj.symm)
        (fun {i j} hij hadj ↦ H.isIndepSet_iff.mp hIhInd
          (hyFn_Ih i) (hyFn_Ih j) (fun heq ↦ hij (eK.injective (Subtype.ext heq))) hadj)
    · obtain ⟨hJindep, hJcard⟩ := ((H.comap zOf).isNIndepSet_iff n J).mp hJind
      let eJ : Fin n ≃ J := (Finset.equivFinOfCardEq hJcard).symm
      let yFn : Fin n → V := fun i ↦ (eJ i).1
      let zFn : Fin n → V := fun i ↦ zOf (yFn i)
      have hyFn_inj : Function.Injective yFn := fun i j heq ↦
        eJ.injective (Subtype.ext heq)
      have hyFn_Zu : ∀ i, yFn i ∈ Zu := fun i ↦ hJZ (eJ i).2
      have hyFn_Iu : ∀ i, yFn i ∈ Iu u := fun i ↦ hZuI (hyFn_Zu i)
      have hyFn_Ih : ∀ i, yFn i ∈ Ih := fun i ↦ (Finset.mem_filter.mp (hyFn_Iu i)).1
      have hzFn_Ru : ∀ i, zFn i ∈ Ru u := fun i ↦ hzOf_mem (hyFn_Zu i)
      have hzFn_Rh : ∀ i, zFn i ∈ Rh := fun i ↦ (Finset.mem_filter.mp (hzFn_Ru i)).1
      exact false_of_subdividedStarOneGraph_embed hS u yFn zFn
        (fun i ↦ (Finset.mem_filter.mp (hyFn_Iu i)).2)
        (fun i ↦ (Finset.mem_filter.mp (hzFn_Rh i)).2 u hu)
        (fun i heq ↦ by
          have hu0 := hShdist u hu
          have hz0 : H.dist x₀ (zFn i) = h :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp (hzFn_Rh i)).1).2
          rw [← heq] at hz0
          omega)
        hyFn_inj
        (fun {i j} hij ↦ H.isIndepSet_iff.mp hIhInd
          (hyFn_Ih i) (hyFn_Ih j) (hyFn_inj.ne hij))
        (fun i ↦ hzOf_adj (hyFn_Zu i))
        (fun {i j} hij ↦ hzOf_nadj (hyFn_Zu j) (hyFn_Zu i) (hyFn_inj.ne hij))
        (fun {i j} hij hadj ↦ (H.comap zOf).isIndepSet_iff.mp hJindep
          (eJ i).2 (eJ j).2 (fun heq ↦ hij (eJ.injective (Subtype.ext heq)))
          (comap_adj.mpr hadj))
  let ZuOf : V → Finset V := fun u ↦ if hu : u ∈ Sh then (hZ_exists u hu).choose else ∅
  let Uh : Finset V := Sh.biUnion fun u ↦ insert u (ZuOf u)
  refine ⟨Uh, fun y hy ↦ ?_, ?_⟩
  · have hyXh : y ∈ Xh := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
    by_cases hdomS : ∃ u ∈ Sh, H.Adj u y
    · obtain ⟨u, huSh, huy⟩ := hdomS
      exact ⟨u, Finset.mem_biUnion.mpr ⟨u, huSh, Finset.mem_insert_self u _⟩, huy⟩
    · push Not at hdomS
      have hyRh : y ∈ Rh := Finset.mem_filter.mpr ⟨hyXh, hdomS⟩
      have hyIh : y ∉ Ih := fun hyI ↦ by
        obtain ⟨u, huSh, huy⟩ := hShdom y hyI
        exact hdomS u huSh huy
      obtain ⟨w, hwIh, hyw⟩ := hIh_max y hyXh hyIh
      obtain ⟨u, huSh, huw⟩ := hShdom w hwIh
      have hyRu : y ∈ Ru u :=
        Finset.mem_filter.mpr ⟨hyRh, w, Finset.mem_filter.mpr ⟨hwIh, huw⟩, hyw.symm⟩
      obtain ⟨hZsub, hZdom, -⟩ := (hZ_exists u huSh).choose_spec
      obtain ⟨z, hzZu, hzy⟩ := hZdom y hyRu
      have hzUh : z ∈ Uh := by
        refine Finset.mem_biUnion.mpr ⟨u, huSh, Finset.mem_insert_of_mem ?_⟩
        simpa only [ZuOf, huSh, ↓reduceDIte] using hzZu
      exact ⟨z, hzUh, hzy⟩
  · have hdiag := two_le_cliqueRamsey_diag hn
    calc Uh.card
        ≤ ∑ u ∈ Sh, (insert u (ZuOf u)).card := Finset.card_biUnion_le
      _ ≤ ∑ u ∈ Sh, ((ZuOf u).card + 1) :=
          Finset.sum_le_sum fun u _ ↦ Finset.card_insert_le u (ZuOf u)
      _ ≤ ∑ _u ∈ Sh, cliqueRamsey n n := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hZc := (hZ_exists u hu).choose_spec.2.2
          simp only [ZuOf, hu, ↓reduceDIte]
          omega
      _ = Sh.card * cliqueRamsey n n := by simp
      _ ≤ alphaFuruya n h * cliqueRamsey n n := Nat.mul_le_mul_right _ hShcard
      _ = cliqueRamsey n n * alphaFuruya n h := Nat.mul_comm _ _

/-- Generalized eccentricity form of Furuya's domination lemma: if a finite connected
$\{K^*_n, S^*_n\}$-free graph `H` ($n \ge 1$) has a vertex `x₀` at distance at most `l` from every
vertex, then `H` has a dominating set of size at most
$R(n, n) \sum_{2 \le h \le l} \alpha_{n,h} + 1$. -/
theorem furuya_domination_le_of_exists_ecc_le {V : Type*} [Finite V] {n l : ℕ} (hn : 1 ≤ n)
    {H : SimpleGraph V} (hconn : H.Connected)
    (hK : H.IsInducedSubgraphFree (pendantCompleteGraph n))
    (hS : H.IsInducedSubgraphFree (subdividedStarOneGraph n))
    {x₀ : V} (hecc : ∀ y : V, H.dist x₀ y ≤ l) :
    ∃ U : Finset V, H.IsDominatingSet (U : Set V) ∧
      U.card ≤ cliqueRamsey n n * (∑ h ∈ Finset.Icc 2 l, alphaFuruya n h) + 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hnoadj : ∀ u v : V, ¬ H.Adj u v := fun u v hadj ↦
      false_of_pendantCompleteGraph_embed hK (fun _ ↦ u) (fun _ ↦ v)
        (fun {i j} hij ↦ absurd (Subsingleton.elim i j) hij)
        (fun _ ↦ hadj)
        (fun {i j} hij ↦ absurd (Subsingleton.elim i j) hij)
        (fun {i j} hij ↦ absurd (Subsingleton.elim i j) hij)
    have huniq : ∀ y : V, y = x₀ := fun y ↦ by
      obtain ⟨w⟩ := hconn x₀ y
      cases w with
      | nil => rfl
      | cons hadj _ => exact False.elim (hnoadj _ _ hadj)
    refine ⟨{x₀}, (isDominatingSet_iff H ({x₀} : Finset V)).mpr fun u hu ↦ ?_, by simp⟩
    exact False.elim (hu (Finset.mem_coe.mpr (Finset.mem_singleton.mpr (huniq u))))
  · have hlayer : ∀ h : ℕ, 2 ≤ h → ∃ Uh : Finset V,
        (∀ y : V, H.dist x₀ y = h → ∃ u ∈ Uh, H.Adj u y) ∧
        Uh.card ≤ cliqueRamsey n n * alphaFuruya n h :=
      fun h hh ↦ layer_full_domination hn2 hconn hK hS x₀ hh
    let UhOf : ℕ → Finset V := fun h ↦ if hh : 2 ≤ h then (hlayer h hh).choose else ∅
    let U : Finset V := insert x₀ ((Finset.Icc 2 l).biUnion UhOf)
    refine ⟨U, (isDominatingSet_iff H (U : Set V)).mpr fun y hyU ↦ ?_, ?_⟩
    · have hyx₀ : y ≠ x₀ := fun heq ↦
        hyU (Finset.mem_coe.mpr (heq ▸ Finset.mem_insert_self x₀ _))
      have hpos : 1 ≤ H.dist x₀ y := hconn.pos_dist_of_ne hyx₀.symm
      have hle : H.dist x₀ y ≤ l := hecc y
      rcases Nat.eq_or_lt_of_le hpos with h1 | h2
      · exact ⟨x₀, Finset.mem_coe.mpr (Finset.mem_insert_self x₀ _),
          (dist_eq_one_iff_adj.mp h1.symm).symm⟩
      · have h2' : 2 ≤ H.dist x₀ y := h2
        have hhIcc : H.dist x₀ y ∈ Finset.Icc 2 l := Finset.mem_Icc.mpr ⟨h2', hle⟩
        obtain ⟨u, huUh, huy⟩ := (hlayer (H.dist x₀ y) h2').choose_spec.1 y rfl
        have huU : u ∈ U := Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨H.dist x₀ y, hhIcc,
            by simpa only [UhOf, h2', ↓reduceDIte] using huUh⟩)
        exact ⟨u, Finset.mem_coe.mpr huU, huy.symm⟩
    · calc U.card
          ≤ ((Finset.Icc 2 l).biUnion UhOf).card + 1 := Finset.card_insert_le _ _
        _ ≤ (∑ h ∈ Finset.Icc 2 l, (UhOf h).card) + 1 :=
            Nat.add_le_add_right Finset.card_biUnion_le 1
        _ ≤ (∑ h ∈ Finset.Icc 2 l, cliqueRamsey n n * alphaFuruya n h) + 1 := by
            refine Nat.add_le_add_right (Finset.sum_le_sum fun h hh ↦ ?_) 1
            have hh2 : 2 ≤ h := (Finset.mem_Icc.mp hh).1
            simpa only [UhOf, hh2, ↓reduceDIte] using (hlayer h hh2).choose_spec.2
        _ = cliqueRamsey n n * (∑ h ∈ Finset.Icc 2 l, alphaFuruya n h) + 1 := by
            rw [Finset.mul_sum]

/-- Furuya's domination lemma (`\label{lem-2-indstar-01}`): every finite connected
$\{K^*_n, S^*_n\}$-free graph `H` ($n \ge 1$) with $\mathrm{diam}(H) \le l$ ($l \ge 1$) has a
dominating set $U$ with $|U| \le R(n, n) \sum_{2 \le h \le l} \alpha_{n,h} + 1$. -/
theorem furuya_domination_le {V : Type*} [Finite V] {n l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l)
    {H : SimpleGraph V} (hconn : H.Connected)
    (hK : H.IsInducedSubgraphFree (pendantCompleteGraph n))
    (hS : H.IsInducedSubgraphFree (subdividedStarOneGraph n))
    (hdiam : H.diam ≤ l) :
    ∃ U : Finset V, H.IsDominatingSet (U : Set V) ∧
      U.card ≤ cliqueRamsey n n * (∑ h ∈ Finset.Icc 2 l, alphaFuruya n h) + 1 := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨x₀⟩ := hconn.nonempty
  have hediam : H.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hecc : ∀ y : V, H.dist x₀ y ≤ l := fun y ↦ (dist_le_diam hediam).trans hdiam
  rcases Nat.eq_or_lt_of_le hl with rfl | hl2
  · refine ⟨{x₀}, (isDominatingSet_iff H ({x₀} : Finset V)).mpr fun y hy ↦ ?_, by simp⟩
    have hyx₀ : y ≠ x₀ := fun h ↦ hy (Finset.mem_coe.mpr (Finset.mem_singleton.mpr h))
    have h1 : H.dist x₀ y = 1 := le_antisymm (hecc y) (hconn.pos_dist_of_ne hyx₀.symm)
    exact ⟨x₀, Finset.mem_coe.mpr (Finset.mem_singleton_self x₀),
      (dist_eq_one_iff_adj.mp h1).symm⟩
  · exact furuya_domination_le_of_exists_ecc_le hn hconn hK hS hecc

/-- Domination-number form of Furuya's domination lemma: for every finite connected
$\{K^*_n, S^*_n\}$-free graph `H` ($n \ge 1$) with $\mathrm{diam}(H) \le l$ ($l \ge 1$),
$\gamma(H) \le R(n, n) \sum_{2 \le h \le l} \alpha_{n,h} + 1$. -/
theorem dominationNumber_le_furuya {V : Type*} [Fintype V] {n l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l)
    {H : SimpleGraph V} (hconn : H.Connected)
    (hK : H.IsInducedSubgraphFree (pendantCompleteGraph n))
    (hS : H.IsInducedSubgraphFree (subdividedStarOneGraph n))
    (hdiam : H.diam ≤ l) :
    H.dominationNumber ≤ cliqueRamsey n n * (∑ h ∈ Finset.Icc 2 l, alphaFuruya n h) + 1 := by
  obtain ⟨U, hUdom, hUcard⟩ := furuya_domination_le hn hl hconn hK hS hdiam
  exact (H.dominationNumber_le_of_isDominatingSet hUdom).trans hUcard

end MainTheorems

end Papers.arxiv_2205_14466
