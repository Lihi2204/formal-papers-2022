module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Wang, "The uniform measure for quantum
   walk on hypercube: A quantum Bernoulli noises approach", arXiv:2211.07948 (arXiv:2211.07948v1),
   https://arxiv.org/abs/2211.07948, DOI: https://doi.org/10.1063/5.0070451. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.FinCases

/-!
# Alternative Power-Set Realization of Hypercube Graphs

This module formalizes the binary-tuple $\ell^1$ Hamming distance and hypercube graph
$(V^{(m)}, E^{(m)})$ (connected directly to `SimpleGraph.uniformHammingGraph m 2` and
`SimpleGraph.hypercubeGraph m` in `PaperLib.Combinatorics.SimpleGraph.HammingGraph`) together
with the power-set hypercube graph $(\Gamma_n, \mathfrak{E}_n)$ on subsets of
$\mathbb{N}_n = \{0, 1, \dots, n\}$ from Ce Wang (`arXiv:2211.07948v1`), establishing their
explicit indicator graph isomorphisms, degree regularity, edge enumeration, unique
single-element symmetric-difference characterization, and single-coordinate vertex-toggle
operations. All declarations in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.07948».hypercubeHammingDist`: integer-valued coordinatewise Hamming distance
  $\sum_{k=0}^{m-1} |x_k - y_k|$ on `Fin m → Fin 2`, bridged to `hammingDist` and
  `SimpleGraph.uniformHammingGraph m 2` via `hypercubeHammingDist_eq_hammingDist`,
  `uniformHammingGraph_two_adj_iff_hypercubeHammingDist`,
  `isRegularOfDegree_uniformHammingGraph_two`, and `card_edgeFinset_uniformHammingGraph_two`.
* `Papers.«arxiv-2211.07948».powersetHypercubeGraph`: the power-set hypercube graph
  $(\Gamma_n, \mathfrak{E}_n)$ on `↥((Finset.Iic n).powerset)` with adjacency
  $\#(\sigma \triangle \tau) = 1$.
* `Papers.«arxiv-2211.07948».powersetHypercubeIsoUniform`,
  `Papers.«arxiv-2211.07948».powersetHypercubeIso`: explicit indicator graph isomorphisms
  `powersetHypercubeGraph n ≃g SimpleGraph.uniformHammingGraph (n + 1) 2` and
  `powersetHypercubeGraph n ≃g SimpleGraph.hypercubeGraph (n + 1)`, together with
  `nonempty_powersetHypercubeIsoUniform`, `nonempty_powersetHypercubeIso`,
  `degree_powersetHypercubeGraph`, `isRegularOfDegree_powersetHypercubeGraph`,
  `card_edgeFinset_powersetHypercubeGraph`, and `isRegularOfDegree_powersetHypercubeGraph_one`.
* `Papers.«arxiv-2211.07948».powersetHypercubeGraph_adj_iff_existsUnique`: adjacency in
  `powersetHypercubeGraph n` holds if and only if there exists a unique $k \in \{0, \dots, n\}$
  with either $k \in \sigma$ and $\sigma \setminus \{k\} = \tau$ or $k \notin \sigma$ and
  $\sigma \cup \{k\} = \tau$.
* `Papers.«arxiv-2211.07948».powersetHypercubeGraph_adj_sdiff_singleton`,
  `Papers.«arxiv-2211.07948».powersetHypercubeGraph_adj_union_singleton`,
  `Papers.«arxiv-2211.07948».powersetToggle`,
  `Papers.«arxiv-2211.07948».powersetToggle_involutive`, and
  `Papers.«arxiv-2211.07948».powersetHypercubeGraph_adj_powersetToggle`: single-element deletion,
  insertion, and involutive toggle operations producing adjacent vertices in
  `powersetHypercubeGraph n`.

## Source correspondence

* `arXiv:2211.07948v1` (`main.tex`), Subsection 3.1 (lines 205–303):
  * Standard $m$-dimensional hypercube $(V^{(m)}, E^{(m)})$ (lines 220–235):
    `hypercubeHammingDist`, `hypercubeHammingDist_def`, `hypercubeHammingDist_self`,
    `hypercubeHammingDist_comm`, `hypercubeHammingDist_eq_hammingDist`,
    `uniformHammingGraph_two_adj_iff_hypercubeHammingDist`,
    `isRegularOfDegree_uniformHammingGraph_two`, `card_edgeFinset_uniformHammingGraph_two`
    (alongside `SimpleGraph.hypercubeGraph`, `SimpleGraph.isRegularOfDegree_hypercubeGraph`,
    and `SimpleGraph.card_edgeFinset_hypercubeGraph`).
  * Definition 3.1 (lines 236–253): `powersetHypercubeGraph`, `powersetHypercubeGraph_def`,
    `powersetHypercubeGraph_adj`.
  * Proposition 3.1 (lines 257–277): `powersetHypercubeIsoUniform`,
    `powersetHypercubeIsoUniform_apply`, `powersetHypercubeIsoUniform_symm_apply`,
    `hammingDist_powersetHypercubeIsoUniform`, `nonempty_powersetHypercubeIsoUniform`,
    `powersetHypercubeIso`, `powersetHypercubeIso_def`, `powersetHypercubeIso_apply`,
    `powersetHypercubeIso_symm_apply`, `nonempty_powersetHypercubeIso`,
    `degree_powersetHypercubeGraph`, `isRegularOfDegree_powersetHypercubeGraph`,
    `card_edgeFinset_powersetHypercubeGraph`.
  * Proposition 3.2 (lines 283–296):
    `powersetHypercubeGraph_adj_iff_existsUnique`.
  * Corollary 3.3 (lines 298–302):
    `powersetHypercubeGraph_adj_sdiff_singleton`, `powersetHypercubeGraph_adj_union_singleton`,
    `powersetToggle`, `powersetToggle_def`, `coe_powersetToggle_of_mem`,
    `coe_powersetToggle_of_notMem`, `coe_powersetToggle_eq_symmDiff`,
    `powersetToggle_involutive`, `powersetToggle_powersetToggle`, `powersetToggle_comm`,
    `powersetToggle_right_injective`, `powersetHypercubeGraph_adj_powersetToggle`,
    `powersetHypercubeGraph_adj_iff_exists_powersetToggle`.
* `arXiv:2211.07948v1` (`main.tex`), Subsection 3.6
  (Eq. (3.29), lines 983–991):
  `powerset_Iic_one`, `isRegularOfDegree_powersetHypercubeGraph_one`,
  `powersetHypercubeGraph_one_ne_bot`, `powersetHypercubeGraph_one_ne_top`.
-/

public section

namespace Papers.arxiv_2211_07948

open SimpleGraph

/-! ### Coordinatewise $\ell^1$ Hamming distance and binary hypercube bridges -/

section StandardHypercube

/-- The integer-valued coordinatewise Hamming distance $\sum_{k=0}^{m-1} |x_k - y_k|$ between
binary tuples `x y : Fin m → Fin 2`. -/
def hypercubeHammingDist (m : ℕ) (x y : Fin m → Fin 2) : ℤ :=
  ∑ k : Fin m, |(x k : ℤ) - (y k : ℤ)|

/-- Definitional expansion of `hypercubeHammingDist`. -/
theorem hypercubeHammingDist_def (m : ℕ) (x y : Fin m → Fin 2) :
    hypercubeHammingDist m x y = ∑ k : Fin m, |(x k : ℤ) - (y k : ℤ)| := by
  rfl

/-- The integer-valued Hamming distance from a binary tuple `x` to itself vanishes. -/
@[simp]
theorem hypercubeHammingDist_self (m : ℕ) (x : Fin m → Fin 2) :
    hypercubeHammingDist m x x = 0 := by
  simp [hypercubeHammingDist]

/-- Symmetry of `hypercubeHammingDist`. -/
theorem hypercubeHammingDist_comm (m : ℕ) (x y : Fin m → Fin 2) :
    hypercubeHammingDist m x y = hypercubeHammingDist m y x := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact abs_sub_comm (x k : ℤ) (y k : ℤ)

private lemma abs_sub_fin_two_eq_ite (a b : Fin 2) :
    |(a : ℤ) - (b : ℤ)| = if a ≠ b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> decide

/-- `hypercubeHammingDist` agrees with the integer cast of `hammingDist`. -/
@[simp, grind =]
theorem hypercubeHammingDist_eq_hammingDist (m : ℕ) (x y : Fin m → Fin 2) :
    hypercubeHammingDist m x y = (hammingDist x y : ℤ) := by
  rw [hypercubeHammingDist_def, hammingDist, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [abs_sub_fin_two_eq_ite]
  split_ifs <;> rfl

/-- Adjacency in the binary Hamming graph `SimpleGraph.uniformHammingGraph m 2` on
`Fin m → Fin 2` holds if and only if `hypercubeHammingDist m x y = 1`. -/
theorem uniformHammingGraph_two_adj_iff_hypercubeHammingDist (m : ℕ) (x y : Fin m → Fin 2) :
    (uniformHammingGraph m 2).Adj x y ↔ hypercubeHammingDist m x y = 1 := by
  rw [uniformHammingGraph_adj_iff_hammingDist_eq_one, hypercubeHammingDist_eq_hammingDist]
  exact_mod_cast Iff.rfl

/-- The binary Hamming graph `SimpleGraph.uniformHammingGraph m 2` on `{0, 1}^m` is regular of
degree `m`. -/
theorem isRegularOfDegree_uniformHammingGraph_two (m : ℕ) :
    (uniformHammingGraph m 2).IsRegularOfDegree m := by
  simpa using isRegularOfDegree_uniformHammingGraph m 2

/-- The binary Hamming graph `SimpleGraph.uniformHammingGraph m 2` on `{0, 1}^m` has
`m * 2 ^ (m - 1)` edges. -/
theorem card_edgeFinset_uniformHammingGraph_two (m : ℕ) :
    (uniformHammingGraph m 2).edgeFinset.card = m * 2 ^ (m - 1) := by
  rw [(uniformHammingGraphTwoIsoHypercubeGraph m).card_edgeFinset_eq,
    card_edgeFinset_hypercubeGraph]

end StandardHypercube

/-! ### Power-set hypercube $(\Gamma_n, \mathfrak{E}_n)$ and indicator graph isomorphisms -/

section PowersetHypercube

/-- The power-set hypercube graph $(\Gamma_n, \mathfrak{E}_n)$ on the power set
`↥((Finset.Iic n).powerset)` of $\{0, \dots, n\}$, where two subsets $\sigma, \tau$ are adjacent
if and only if their symmetric difference has cardinality `1`. -/
def powersetHypercubeGraph (n : ℕ) : SimpleGraph ↥((Finset.Iic n).powerset) where
  Adj σ τ := (symmDiff (σ : Finset ℕ) (τ : Finset ℕ)).card = 1
  symm := ⟨fun σ τ h ↦ by rwa [symmDiff_comm]⟩
  loopless := ⟨fun σ h ↦ by simp at h⟩

/-- Definitional expansion of `powersetHypercubeGraph`. -/
theorem powersetHypercubeGraph_def (n : ℕ) :
    powersetHypercubeGraph n =
      { Adj := fun σ τ ↦ (symmDiff (σ : Finset ℕ) (τ : Finset ℕ)).card = 1
        symm := ⟨fun σ τ h ↦ by rwa [symmDiff_comm]⟩
        loopless := ⟨fun σ h ↦ by simp at h⟩ } := by
  rfl

/-- Adjacency characterization of `powersetHypercubeGraph`. -/
@[simp, grind =]
theorem powersetHypercubeGraph_adj (n : ℕ) (σ τ : ↥((Finset.Iic n).powerset)) :
    (powersetHypercubeGraph n).Adj σ τ ↔
      (symmDiff (σ : Finset ℕ) (τ : Finset ℕ)).card = 1 := by
  rfl

/-- Decidable adjacency instance for `powersetHypercubeGraph n`. -/
instance instDecidableRelPowersetHypercubeGraphAdj (n : ℕ) :
    DecidableRel (powersetHypercubeGraph n).Adj :=
  fun σ τ ↦ inferInstanceAs (Decidable ((symmDiff (σ : Finset ℕ) (τ : Finset ℕ)).card = 1))

private lemma indicator_ne_iff_mem_symmDiff {s t : Finset ℕ} (m : ℕ) :
    ((if m ∈ s then (1 : Fin 2) else 0) ≠ (if m ∈ t then (1 : Fin 2) else 0)) ↔
      m ∈ symmDiff s t := by
  rw [Finset.mem_symmDiff]
  by_cases hs : m ∈ s <;> by_cases ht : m ∈ t <;> simp [hs, ht]

private lemma symmDiff_eq_map_filter_indicator {n : ℕ} (σ τ : ↥((Finset.Iic n).powerset)) :
    symmDiff (σ : Finset ℕ) (τ : Finset ℕ) =
      (Finset.univ.filter fun k : Fin (n + 1) ↦
          (if (k : ℕ) ∈ (σ : Finset ℕ) then (1 : Fin 2) else 0) ≠
            (if (k : ℕ) ∈ (τ : Finset ℕ) then (1 : Fin 2) else 0)).map
        ⟨Fin.val, Fin.val_injective⟩ := by
  ext m
  rw [Finset.mem_map]
  refine ⟨fun hm ↦ ?_, fun ⟨k, hk, hkm⟩ ↦ ?_⟩
  · have hsub : symmDiff (σ : Finset ℕ) (τ : Finset ℕ) ⊆ Finset.Iic n :=
      symmDiff_le_sup.trans
        (Finset.union_subset (Finset.mem_powerset.mp σ.2) (Finset.mem_powerset.mp τ.2))
    have hm_lt : m < n + 1 := Nat.lt_succ_of_le (Finset.mem_Iic.mp (hsub hm))
    refine ⟨⟨m, hm_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact (indicator_ne_iff_mem_symmDiff m).mpr hm
  · subst hkm
    exact (indicator_ne_iff_mem_symmDiff (k : ℕ)).mp (Finset.mem_filter.mp hk).2

/-- The explicit indicator graph isomorphism
`powersetHypercubeGraph n ≃g SimpleGraph.uniformHammingGraph (n + 1) 2` sending each subset
$\sigma \subseteq \{0, \dots, n\}$ to its $\{0, 1\}$-valued indicator tuple
$(\mathbf{1}_\sigma(0), \dots, \mathbf{1}_\sigma(n))$. -/
def powersetHypercubeIsoUniform (n : ℕ) :
    powersetHypercubeGraph n ≃g uniformHammingGraph (n + 1) 2 where
  toFun σ k := if (k : ℕ) ∈ (σ : Finset ℕ) then 1 else 0
  invFun x :=
    ⟨(Finset.univ.filter fun k : Fin (n + 1) ↦ x k = 1).map ⟨Fin.val, Fin.val_injective⟩,
      Finset.mem_powerset.mpr fun m hm ↦ by
        obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hm
        exact Finset.mem_Iic.mpr (Nat.le_of_lt_succ k.isLt)⟩
  left_inv σ := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨k, hk, hkm⟩ ↦ ?_, fun hm ↦ ?_⟩
    · subst hkm
      by_contra hnot
      simp [hnot] at hk
    · have hm_lt : m < n + 1 :=
        Nat.lt_succ_of_le (Finset.mem_Iic.mp (Finset.mem_powerset.mp σ.2 hm))
      exact ⟨⟨m, hm_lt⟩, by simp [hm], rfl⟩
  right_inv x := by
    funext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Fin.val_inj, exists_eq_right]
    generalize x k = b
    fin_cases b <;> rfl
  map_rel_iff' {σ τ} := by
    simp only [Equiv.coe_fn_mk, uniformHammingGraph_adj_iff_hammingDist_eq_one,
      powersetHypercubeGraph_adj, symmDiff_eq_map_filter_indicator σ τ, Finset.card_map,
      hammingDist]

/-- Coordinate evaluation of `powersetHypercubeIsoUniform`. -/
@[simp, grind =]
theorem powersetHypercubeIsoUniform_apply (n : ℕ) (σ : ↥((Finset.Iic n).powerset))
    (k : Fin (n + 1)) :
    powersetHypercubeIsoUniform n σ k = if (k : ℕ) ∈ (σ : Finset ℕ) then (1 : Fin 2) else 0 := by
  rfl

/-- Underlying finset of the inverse of `powersetHypercubeIsoUniform`. -/
@[simp, grind =]
theorem powersetHypercubeIsoUniform_symm_apply (n : ℕ) (x : Fin (n + 1) → Fin 2) :
    ((powersetHypercubeIsoUniform n).symm x : Finset ℕ) =
      (Finset.univ.filter fun k : Fin (n + 1) ↦ x k = 1).map ⟨Fin.val, Fin.val_injective⟩ := by
  rfl

/-- `powersetHypercubeIsoUniform` carries symmetric-difference cardinality to `hammingDist`. -/
@[simp]
theorem hammingDist_powersetHypercubeIsoUniform (n : ℕ) (σ τ : ↥((Finset.Iic n).powerset)) :
    hammingDist (powersetHypercubeIsoUniform n σ) (powersetHypercubeIsoUniform n τ) =
      (symmDiff (σ : Finset ℕ) (τ : Finset ℕ)).card := by
  rw [symmDiff_eq_map_filter_indicator σ τ, Finset.card_map, hammingDist]
  rfl

/-- The power-set hypercube graph `powersetHypercubeGraph n` is isomorphic to
`SimpleGraph.uniformHammingGraph (n + 1) 2`. -/
theorem nonempty_powersetHypercubeIsoUniform (n : ℕ) :
    Nonempty (powersetHypercubeGraph n ≃g uniformHammingGraph (n + 1) 2) :=
  ⟨powersetHypercubeIsoUniform n⟩

/-- Graph isomorphism `powersetHypercubeGraph n ≃g SimpleGraph.hypercubeGraph (n + 1)` obtained
by composing `powersetHypercubeIsoUniform n` with
`SimpleGraph.uniformHammingGraphTwoIsoHypercubeGraph (n + 1)`. -/
def powersetHypercubeIso (n : ℕ) :
    powersetHypercubeGraph n ≃g hypercubeGraph (n + 1) :=
  (powersetHypercubeIsoUniform n).trans (uniformHammingGraphTwoIsoHypercubeGraph (n + 1))

/-- Definitional expansion of `powersetHypercubeIso`. -/
theorem powersetHypercubeIso_def (n : ℕ) :
    powersetHypercubeIso n =
      (powersetHypercubeIsoUniform n).trans (uniformHammingGraphTwoIsoHypercubeGraph (n + 1)) := by
  rfl

/-- Coordinate evaluation of `powersetHypercubeIso`. -/
@[simp, grind =]
theorem powersetHypercubeIso_apply (n : ℕ) (σ : ↥((Finset.Iic n).powerset)) (k : Fin (n + 1)) :
    powersetHypercubeIso n σ k = decide ((k : ℕ) ∈ (σ : Finset ℕ)) := by
  change uniformHammingGraphTwoIsoHypercubeGraph (n + 1) (powersetHypercubeIsoUniform n σ) k = _
  rw [uniformHammingGraphTwoIsoHypercubeGraph_apply]
  dsimp only
  rw [powersetHypercubeIsoUniform_apply]
  by_cases hk : (k : ℕ) ∈ (σ : Finset ℕ) <;>
    simp only [hk, ↓reduceIte, decide_true, decide_false] <;> rfl

/-- Underlying finset of the inverse of `powersetHypercubeIso`. -/
@[simp, grind =]
theorem powersetHypercubeIso_symm_apply (n : ℕ) (y : Fin (n + 1) → Bool) :
    ((powersetHypercubeIso n).symm y : Finset ℕ) =
      (Finset.univ.filter fun k : Fin (n + 1) ↦ y k = true).map ⟨Fin.val, Fin.val_injective⟩ := by
  change ((powersetHypercubeIsoUniform n).symm
    ((uniformHammingGraphTwoIsoHypercubeGraph (n + 1)).symm y) : Finset ℕ) = _
  rw [powersetHypercubeIsoUniform_symm_apply, uniformHammingGraphTwoIsoHypercubeGraph_symm_apply]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases y k <;> decide

/-- The power-set hypercube graph `powersetHypercubeGraph n` is isomorphic to the
`(n + 1)`-dimensional hypercube graph `SimpleGraph.hypercubeGraph (n + 1)`. -/
theorem nonempty_powersetHypercubeIso (n : ℕ) :
    Nonempty (powersetHypercubeGraph n ≃g hypercubeGraph (n + 1)) :=
  ⟨powersetHypercubeIso n⟩

/-- Every vertex in `powersetHypercubeGraph n` has degree `n + 1`. -/
@[simp]
theorem degree_powersetHypercubeGraph (n : ℕ) (σ : ↥((Finset.Iic n).powerset)) :
    (powersetHypercubeGraph n).degree σ = n + 1 := by
  rw [← (powersetHypercubeIso n).degree_eq σ, degree_hypercubeGraph]

/-- The power-set hypercube graph `powersetHypercubeGraph n` is regular of degree `n + 1`. -/
theorem isRegularOfDegree_powersetHypercubeGraph (n : ℕ) :
    (powersetHypercubeGraph n).IsRegularOfDegree (n + 1) :=
  fun σ ↦ degree_powersetHypercubeGraph n σ

/-- The power-set hypercube graph `powersetHypercubeGraph n` has `(n + 1) * 2 ^ n` edges. -/
theorem card_edgeFinset_powersetHypercubeGraph (n : ℕ) :
    (powersetHypercubeGraph n).edgeFinset.card = (n + 1) * 2 ^ n := by
  rw [(powersetHypercubeIso n).card_edgeFinset_eq, card_edgeFinset_hypercubeGraph,
    Nat.add_sub_cancel]

/-- Explicit enumeration `(Finset.Iic 1).powerset = {∅, {0}, {1}, {0, 1}}` of the vertex set
$\Gamma_1$ of the 2-dimensional power-set hypercube. -/
theorem powerset_Iic_one :
    (Finset.Iic 1).powerset = ({∅, {0}, {1}, {0, 1}} : Finset (Finset ℕ)) := by
  decide

/-- The power-set hypercube graph `powersetHypercubeGraph 1` on subsets of `{0, 1}` is regular of
degree `2`. -/
theorem isRegularOfDegree_powersetHypercubeGraph_one :
    (powersetHypercubeGraph 1).IsRegularOfDegree 2 :=
  isRegularOfDegree_powersetHypercubeGraph 1

end PowersetHypercube

/-! ### Unique single-element symmetric-difference characterization and vertex toggling -/

section AdjacencyAndToggle

private lemma symmDiff_eq_singleton_iff {n : ℕ} (σ τ : ↥((Finset.Iic n).powerset)) (k : ℕ) :
    symmDiff (σ : Finset ℕ) (τ : Finset ℕ) = {k} ↔
      k ∈ Finset.Iic n ∧
        ((k ∈ (σ : Finset ℕ) ∧ (σ : Finset ℕ) \ {k} = (τ : Finset ℕ)) ∨
          (k ∉ (σ : Finset ℕ) ∧ (σ : Finset ℕ) ∪ {k} = (τ : Finset ℕ))) := by
  refine ⟨fun hEq ↦ ?_, fun ⟨_, hcases⟩ ↦ ?_⟩
  · have hk_mem : k ∈ symmDiff (σ : Finset ℕ) (τ : Finset ℕ) :=
      hEq ▸ Finset.mem_singleton_self k
    rcases Finset.mem_symmDiff.mp hk_mem with ⟨hkσ, hkτ⟩ | ⟨hkτ, hkσ⟩
    · refine ⟨Finset.mem_powerset.mp σ.2 hkσ, Or.inl ⟨hkσ, Finset.ext fun x ↦ ?_⟩⟩
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      by_cases hxk : x = k
      · subst hxk; simp [hkτ]
      · have hx_not : x ∉ symmDiff (σ : Finset ℕ) (τ : Finset ℕ) := by
          rw [hEq, Finset.mem_singleton]; exact hxk
        rw [Finset.mem_symmDiff] at hx_not
        tauto
    · refine ⟨Finset.mem_powerset.mp τ.2 hkτ, Or.inr ⟨hkσ, Finset.ext fun x ↦ ?_⟩⟩
      rw [Finset.mem_union, Finset.mem_singleton]
      by_cases hxk : x = k
      · subst hxk; simp [hkτ]
      · have hx_not : x ∉ symmDiff (σ : Finset ℕ) (τ : Finset ℕ) := by
          rw [hEq, Finset.mem_singleton]; exact hxk
        rw [Finset.mem_symmDiff] at hx_not
        tauto
  · rcases hcases with ⟨hkσ, hτ⟩ | ⟨hkσ, hτ⟩
    · rw [← hτ]
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_singleton]
      by_cases hxk : x = k
      · subst hxk; simp [hkσ]
      · tauto
    · rw [← hτ]
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_singleton]
      by_cases hxk : x = k
      · subst hxk; simp [hkσ]
      · tauto

/-- Two vertices `σ` and `τ` in `powersetHypercubeGraph n` are adjacent if and only if there
exists a unique `k ∈ Finset.Iic n` such that either `k ∈ σ` with `σ \ {k} = τ` or `k ∉ σ` with
`σ ∪ {k} = τ`. -/
theorem powersetHypercubeGraph_adj_iff_existsUnique {n : ℕ}
    (σ τ : ↥((Finset.Iic n).powerset)) :
    (powersetHypercubeGraph n).Adj σ τ ↔
      ∃! k : ℕ, k ∈ Finset.Iic n ∧
        ((k ∈ (σ : Finset ℕ) ∧ (σ : Finset ℕ) \ {k} = (τ : Finset ℕ)) ∨
          (k ∉ (σ : Finset ℕ) ∧ (σ : Finset ℕ) ∪ {k} = (τ : Finset ℕ))) := by
  rw [powersetHypercubeGraph_adj, Finset.card_eq_one]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, (symmDiff_eq_singleton_iff σ τ k).mp hk, fun j hj ↦ ?_⟩,
    fun ⟨k, hk, _⟩ ↦ ⟨k, (symmDiff_eq_singleton_iff σ τ k).mpr hk⟩⟩
  have hj_eq : symmDiff (σ : Finset ℕ) (τ : Finset ℕ) = {j} :=
    (symmDiff_eq_singleton_iff σ τ j).mpr hj
  exact Finset.singleton_injective (hj_eq.symm.trans hk)

private lemma sdiff_singleton_mem_powerset_Iic {n : ℕ} (σ : ↥((Finset.Iic n).powerset)) (k : ℕ) :
    (σ : Finset ℕ) \ {k} ∈ (Finset.Iic n).powerset :=
  Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.mem_powerset.mp σ.2))

private lemma union_singleton_mem_powerset_Iic {n : ℕ} (σ : ↥((Finset.Iic n).powerset)) {k : ℕ}
    (hk_le : k ∈ Finset.Iic n) :
    (σ : Finset ℕ) ∪ {k} ∈ (Finset.Iic n).powerset :=
  Finset.mem_powerset.mpr
    (Finset.union_subset (Finset.mem_powerset.mp σ.2) (Finset.singleton_subset_iff.mpr hk_le))

/-- If `k ∈ σ`, then `σ` and `σ \ {k}` are adjacent in `powersetHypercubeGraph n`. -/
theorem powersetHypercubeGraph_adj_sdiff_singleton {n : ℕ}
    (σ : ↥((Finset.Iic n).powerset)) {k : ℕ} (hk : k ∈ (σ : Finset ℕ)) :
    (powersetHypercubeGraph n).Adj σ
      ⟨(σ : Finset ℕ) \ {k},
        Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.mem_powerset.mp σ.2))⟩ := by
  rw [powersetHypercubeGraph_adj]
  have hEq : symmDiff (σ : Finset ℕ) ((σ : Finset ℕ) \ {k}) = {k} :=
    (symmDiff_eq_singleton_iff σ ⟨(σ : Finset ℕ) \ {k}, sdiff_singleton_mem_powerset_Iic σ k⟩
      k).mpr ⟨Finset.mem_powerset.mp σ.2 hk, Or.inl ⟨hk, rfl⟩⟩
  rw [hEq, Finset.card_singleton]

/-- If `k ∈ Finset.Iic n` and `k ∉ σ`, then `σ` and `σ ∪ {k}` are adjacent in
`powersetHypercubeGraph n`. -/
theorem powersetHypercubeGraph_adj_union_singleton {n : ℕ}
    (σ : ↥((Finset.Iic n).powerset)) {k : ℕ} (hk_le : k ∈ Finset.Iic n)
    (hk : k ∉ (σ : Finset ℕ)) :
    (powersetHypercubeGraph n).Adj σ
      ⟨(σ : Finset ℕ) ∪ {k},
        Finset.mem_powerset.mpr
          (Finset.union_subset (Finset.mem_powerset.mp σ.2)
            (Finset.singleton_subset_iff.mpr hk_le))⟩ := by
  rw [powersetHypercubeGraph_adj]
  have hEq : symmDiff (σ : Finset ℕ) ((σ : Finset ℕ) ∪ {k}) = {k} :=
    (symmDiff_eq_singleton_iff σ
      ⟨(σ : Finset ℕ) ∪ {k}, union_singleton_mem_powerset_Iic σ hk_le⟩ k).mpr
      ⟨hk_le, Or.inr ⟨hk, rfl⟩⟩
  rw [hEq, Finset.card_singleton]

/-- Toggles membership of `(k : ℕ)` in a vertex `σ` of `powersetHypercubeGraph n`, returning
`σ \ {↑k}` when `↑k ∈ σ` and `σ ∪ {↑k}` when `↑k ∉ σ`. -/
def powersetToggle {n : ℕ} (σ : ↥((Finset.Iic n).powerset)) (k : Fin (n + 1)) :
    ↥((Finset.Iic n).powerset) :=
  if (k : ℕ) ∈ (σ : Finset ℕ) then
    ⟨(σ : Finset ℕ) \ {(k : ℕ)},
      Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.mem_powerset.mp σ.2))⟩
  else
    ⟨(σ : Finset ℕ) ∪ {(k : ℕ)},
      Finset.mem_powerset.mpr
        (Finset.union_subset (Finset.mem_powerset.mp σ.2)
          (Finset.singleton_subset_iff.mpr
            (Finset.mem_Iic.mpr (Nat.le_of_lt_succ k.isLt))))⟩

/-- Definitional expansion of `powersetToggle`. -/
theorem powersetToggle_def {n : ℕ} (σ : ↥((Finset.Iic n).powerset)) (k : Fin (n + 1)) :
    powersetToggle σ k =
      if (k : ℕ) ∈ (σ : Finset ℕ) then
        ⟨(σ : Finset ℕ) \ {(k : ℕ)},
          Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.mem_powerset.mp σ.2))⟩
      else
        ⟨(σ : Finset ℕ) ∪ {(k : ℕ)},
          Finset.mem_powerset.mpr
            (Finset.union_subset (Finset.mem_powerset.mp σ.2)
              (Finset.singleton_subset_iff.mpr
                (Finset.mem_Iic.mpr (Nat.le_of_lt_succ k.isLt))))⟩ := by
  rfl

/-- When `(k : ℕ) ∈ σ`, `powersetToggle σ k` has underlying finset `σ \ {↑k}`. -/
@[simp, grind =]
theorem coe_powersetToggle_of_mem {n : ℕ} (σ : ↥((Finset.Iic n).powerset)) {k : Fin (n + 1)}
    (hk : (k : ℕ) ∈ (σ : Finset ℕ)) :
    (powersetToggle σ k : Finset ℕ) = (σ : Finset ℕ) \ {(k : ℕ)} := by
  simp [powersetToggle, hk]

/-- When `(k : ℕ) ∉ σ`, `powersetToggle σ k` has underlying finset `σ ∪ {↑k}`. -/
@[simp, grind =]
theorem coe_powersetToggle_of_notMem {n : ℕ} (σ : ↥((Finset.Iic n).powerset)) {k : Fin (n + 1)}
    (hk : (k : ℕ) ∉ (σ : Finset ℕ)) :
    (powersetToggle σ k : Finset ℕ) = (σ : Finset ℕ) ∪ {(k : ℕ)} := by
  simp [powersetToggle, hk]

/-- The underlying finset of `powersetToggle σ k` equals the symmetric difference
`symmDiff (σ : Finset ℕ) {(k : ℕ)}`. -/
theorem coe_powersetToggle_eq_symmDiff {n : ℕ} (σ : ↥((Finset.Iic n).powerset))
    (k : Fin (n + 1)) :
    (powersetToggle σ k : Finset ℕ) = symmDiff (σ : Finset ℕ) {(k : ℕ)} := by
  by_cases hk : (k : ℕ) ∈ (σ : Finset ℕ)
  · rw [coe_powersetToggle_of_mem σ hk]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_symmDiff]
    by_cases hxk : x = (k : ℕ)
    · subst hxk; simp [hk]
    · tauto
  · rw [coe_powersetToggle_of_notMem σ hk]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_symmDiff]
    by_cases hxk : x = (k : ℕ)
    · subst hxk; simp [hk]
    · tauto

/-- Toggling the same coordinate `k` is an involution on `↥((Finset.Iic n).powerset)`. -/
theorem powersetToggle_involutive {n : ℕ} (k : Fin (n + 1)) :
    Function.Involutive (fun σ : ↥((Finset.Iic n).powerset) ↦ powersetToggle σ k) := by
  intro σ
  apply Subtype.ext
  rw [coe_powersetToggle_eq_symmDiff, coe_powersetToggle_eq_symmDiff, symmDiff_assoc,
    symmDiff_self, symmDiff_bot]

/-- Toggling coordinate `k` twice returns the original subset `σ`. -/
@[simp]
theorem powersetToggle_powersetToggle {n : ℕ} (σ : ↥((Finset.Iic n).powerset))
    (k : Fin (n + 1)) :
    powersetToggle (powersetToggle σ k) k = σ :=
  powersetToggle_involutive k σ

/-- Coordinate toggles at any two indices `k` and `l` commute. -/
theorem powersetToggle_comm {n : ℕ} (σ : ↥((Finset.Iic n).powerset)) (k l : Fin (n + 1)) :
    powersetToggle (powersetToggle σ k) l = powersetToggle (powersetToggle σ l) k := by
  apply Subtype.ext
  rw [coe_powersetToggle_eq_symmDiff, coe_powersetToggle_eq_symmDiff,
    coe_powersetToggle_eq_symmDiff, coe_powersetToggle_eq_symmDiff, symmDiff_assoc,
    symmDiff_comm {(k : ℕ)}, ← symmDiff_assoc]

/-- For a fixed vertex `σ`, toggling distinct coordinates yields distinct vertices. -/
theorem powersetToggle_right_injective {n : ℕ} (σ : ↥((Finset.Iic n).powerset)) :
    Function.Injective (powersetToggle σ) := by
  intro k l h
  have hcoe := congrArg Subtype.val h
  rw [coe_powersetToggle_eq_symmDiff, coe_powersetToggle_eq_symmDiff] at hcoe
  have hsing : ({(k : ℕ)} : Finset ℕ) = {(l : ℕ)} := by
    simpa [← symmDiff_assoc] using congrArg (symmDiff (σ : Finset ℕ)) hcoe
  exact Fin.ext (Finset.singleton_injective hsing)

/-- Every vertex `σ` in `powersetHypercubeGraph n` is adjacent to `powersetToggle σ k` for each
`k : Fin (n + 1)`. -/
theorem powersetHypercubeGraph_adj_powersetToggle {n : ℕ} (σ : ↥((Finset.Iic n).powerset))
    (k : Fin (n + 1)) :
    (powersetHypercubeGraph n).Adj σ (powersetToggle σ k) := by
  rw [powersetToggle_def]
  split_ifs with hk
  · exact powersetHypercubeGraph_adj_sdiff_singleton σ hk
  · exact powersetHypercubeGraph_adj_union_singleton σ
      (Finset.mem_Iic.mpr (Nat.le_of_lt_succ k.isLt)) hk

/-- Two vertices `σ` and `τ` in `powersetHypercubeGraph n` are adjacent if and only if `τ` is
obtained from `σ` by toggling some coordinate `k : Fin (n + 1)`. -/
theorem powersetHypercubeGraph_adj_iff_exists_powersetToggle {n : ℕ}
    (σ τ : ↥((Finset.Iic n).powerset)) :
    (powersetHypercubeGraph n).Adj σ τ ↔ ∃ k : Fin (n + 1), powersetToggle σ k = τ := by
  refine ⟨fun hadj ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ powersetHypercubeGraph_adj_powersetToggle σ k⟩
  obtain ⟨m, ⟨hm_le, hcases⟩, -⟩ :=
    (powersetHypercubeGraph_adj_iff_existsUnique σ τ).mp hadj
  refine ⟨⟨m, Nat.lt_succ_of_le (Finset.mem_Iic.mp hm_le)⟩, Subtype.ext ?_⟩
  rcases hcases with ⟨hmσ, hτ⟩ | ⟨hmσ, hτ⟩
  · exact (coe_powersetToggle_of_mem σ hmσ).trans hτ
  · exact (coe_powersetToggle_of_notMem σ hmσ).trans hτ

/-- Non-emptiness benchmark on `powersetHypercubeGraph 1`: the 2-dimensional power-set hypercube
has at least one edge (`∅ ~ {0}`). -/
theorem powersetHypercubeGraph_one_ne_bot : powersetHypercubeGraph 1 ≠ ⊥ := by
  intro hbot
  have hadj :=
    powersetHypercubeGraph_adj_powersetToggle (n := 1) ⟨∅, Finset.empty_mem_powerset _⟩ 0
  rw [hbot] at hadj
  exact SimpleGraph.bot_adj _ _ |>.mp hadj

/-- Non-completeness benchmark on `powersetHypercubeGraph 1`: antipodal subsets `∅` and `{0, 1}`
are distinct and non-adjacent, so `powersetHypercubeGraph 1 ≠ ⊤`. -/
theorem powersetHypercubeGraph_one_ne_top : powersetHypercubeGraph 1 ≠ ⊤ := by
  rw [SimpleGraph.ne_top_iff_exists_not_adj]
  refine ⟨⟨∅, Finset.empty_mem_powerset _⟩, ⟨Finset.Iic 1, Finset.mem_powerset_self _⟩, ?_, ?_⟩
  · decide
  · rw [powersetHypercubeGraph_adj]
    decide

end AdjacencyAndToggle

end Papers.arxiv_2211_07948
