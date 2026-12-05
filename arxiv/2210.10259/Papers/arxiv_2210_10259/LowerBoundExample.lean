module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Enrico Celestino Colón, John Urschel, "Hamilton Powers of Eulerian Digraphs",
   arXiv:2210.10259, https://arxiv.org/abs/2210.10259, DOI: https://doi.org/10.37236/11905.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.MinimallyEulerian
public import PaperLib.Combinatorics.Digraph.Power
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.Combinatorics.Digraph.MetricGirth
import PaperLib.Combinatorics.Digraph.DirectedPathCycle
import PaperLib.Combinatorics.HypergraphRegularity.AbsorbingHamiltonicity
import Mathlib.Tactic.Positivity

/-!
# Lower-Bound Family of Minimally Eulerian Digraphs

Formalization under standard Lean axioms of the lower-bound family `G_k` (`k ≥ 4`) from Colón
and Urschel (`arXiv:2210.10259`): for `ℓ = k(k + 1)/2`, `exampleDigraph k` on `n = k^2 + k - 1`
vertices (`u₁, ..., u_{ℓ-1}` and `v₁, ..., v_ℓ`) is minimally Eulerian with `k(k^2 + 2k - 1)/2`
arcs, yet distinct `v_i ≠ v_j` satisfy `edist v_i v_j ≥ ⌈(ℓ + 1)/k⌉ = ⌈k/2⌉ + 1 ≥ ⌊√n/2⌋ + 1`.
By pigeonhole between `v`- and `u`-vertices, `(exampleDigraph k).powerGraph p` has no directed
Hamilton cycle for any `p < ⌈k / 2⌉ + 1` (in particular for `p ≤ ⌊√n / 2⌋`).

## Main declarations

- `exampleEll`, `exampleEll_def`, `exampleVertexCard`, `exampleVertexCard_def`, `ExampleVertex`,
  `examplePhi`, `examplePhi_def`, `exampleDigraph`, `exampleDigraph_def`
- `examplePhi_eq_iff`, `examplePhi_ge_one`, `examplePhi_le_k`
- `exampleDigraph_card_vertices`, `exampleDigraph_arcCount`, `exampleDigraph_isMinimallyEulerian`
- `exampleDigraph_ceil_ell_add_one_div_eq`, `exampleDigraph_floor_sqrt_le_ceil`,
  `exampleDigraph_edist_ge`, `exampleDigraph_powerGraph_not_hasDirectedHamiltonCycle`,
  `exampleDigraph_powerGraph_floor_sqrt_not_hasDirectedHamiltonCycle`,
  `exists_infinite_minimallyEulerian_powerGraph_not_hamiltonian`, `exampleDigraph_fin4_witness`

## Source correspondence

- `main.tex` (`arXiv:2210.10259`):
  -  (lines 202–206): `exampleEll`, `exampleVertexCard`, `ExampleVertex`,
    `examplePhi`, `exampleDigraph`, `exampleDigraph_card_vertices`, `exampleDigraph_arcCount`,
    `exampleDigraph_isMinimallyEulerian`, `exampleDigraph_ceil_ell_add_one_div_eq`,
    `exampleDigraph_floor_sqrt_le_ceil`, `exampleDigraph_edist_ge`,
    `exampleDigraph_powerGraph_not_hasDirectedHamiltonCycle`,
    `exampleDigraph_powerGraph_floor_sqrt_not_hasDirectedHamiltonCycle`,
    `exists_infinite_minimallyEulerian_powerGraph_not_hamiltonian`, `exampleDigraph_fin4_witness`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2210_10259

section ParametersAndPhi

/-- The block count `ℓ = k(k + 1) / 2` in the lower-bound digraph construction. -/
def exampleEll (k : ℕ) : ℕ := k * (k + 1) / 2

/-- Definitional unfolding of `exampleEll`. -/
lemma exampleEll_def (k : ℕ) : exampleEll k = k * (k + 1) / 2 := by rfl

/-- The vertex count `n = k^2 + k - 1` of the lower-bound digraph for parameter `k`. -/
def exampleVertexCard (k : ℕ) : ℕ := k ^ 2 + k - 1

/-- Definitional unfolding of `exampleVertexCard`. -/
lemma exampleVertexCard_def (k : ℕ) : exampleVertexCard k = k ^ 2 + k - 1 := by rfl

/-- The vertex type `{u₁, ..., u_{ℓ-1}} ⊕ {v₁, ..., v_ℓ}` (0-indexed via `Fin`) of `G_k`. -/
abbrev ExampleVertex (k : ℕ) := Fin (exampleEll k - 1) ⊕ Fin (exampleEll k)

/-- The block index `φ(i)`: the least `p ∈ {1, ..., k}` with `∑_{j=1}^p (k + 1 - j) ≥ i`,
defaulting to `0` when no such `p` exists. -/
def examplePhi (k i : ℕ) : ℕ :=
  let S := (Finset.Icc 1 k).filter fun p ↦ i ≤ ∑ j ∈ Finset.Icc 1 p, (k + 1 - j)
  if h : S.Nonempty then S.min' h else 0

/-- Definitional unfolding of `examplePhi`. -/
lemma examplePhi_def (k i : ℕ) :
    examplePhi k i =
      let S := (Finset.Icc 1 k).filter fun p ↦ i ≤ ∑ j ∈ Finset.Icc 1 p, (k + 1 - j)
      if h : S.Nonempty then S.min' h else 0 := by rfl

private lemma two_mul_exampleEll (k : ℕ) : 2 * exampleEll k = k * (k + 1) := by
  dsimp [exampleEll]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show (m + m) * (m + m + 1) = 2 * (m * (2 * m + 1)) by ring, Nat.mul_div_right _ (by omega)]
  · rw [show (2 * m + 1) * (2 * m + 1 + 1) = 2 * ((2 * m + 1) * (m + 1)) by ring,
      Nat.mul_div_right _ (by omega)]

private lemma sum_Icc_sub_eq {k p : ℕ} (hp : p ≤ k) :
    2 * ∑ j ∈ Finset.Icc 1 p, (k + 1 - j) = p * (2 * k + 1 - p) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih (by omega)]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [show 2 * (p + 1 + d) + 1 - p = p + 2 * d + 3 by omega,
      show p + 1 + d + 1 - (p + 1) = d + 1 by omega,
      show 2 * (p + 1 + d) + 1 - (p + 1) = p + 2 * d + 2 by omega]; ring

private lemma sum_Icc_sub_self (k : ℕ) : ∑ j ∈ Finset.Icc 1 k, (k + 1 - j) = exampleEll k := by
  have h1 := sum_Icc_sub_eq (k := k) le_rfl; have h2 := two_mul_exampleEll k
  rw [show 2 * k + 1 - k = k + 1 by omega] at h1; omega

private lemma sum_Icc_sub_mono {k a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc 1 a, (k + 1 - j) ≤ ∑ j ∈ Finset.Icc 1 b, (k + 1 - j) :=
  Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hab)

/-- Characterization of `examplePhi k i = p` for `1 ≤ k` and `1 ≤ i ≤ exampleEll k`. -/
theorem examplePhi_eq_iff {k i p : ℕ} (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hi2 : i ≤ exampleEll k) :
    examplePhi k i = p ↔
      1 ≤ p ∧ p ≤ k ∧ ∑ j ∈ Finset.Icc 1 (p - 1), (k + 1 - j) < i ∧
        i ≤ ∑ j ∈ Finset.Icc 1 p, (k + 1 - j) := by
  let S := (Finset.Icc 1 k).filter fun q ↦ i ≤ ∑ j ∈ Finset.Icc 1 q, (k + 1 - j)
  have hS : S.Nonempty := ⟨k, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hk, le_rfl⟩, (sum_Icc_sub_self k).symm ▸ hi2⟩⟩
  change (if h : S.Nonempty then S.min' h else 0) = p ↔ _; split_ifs
  constructor
  · rintro rfl
    have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hS)
    have hp1 : 1 ≤ S.min' hS := (Finset.mem_Icc.mp hmem.1).1
    have hpk : S.min' hS ≤ k := (Finset.mem_Icc.mp hmem.1).2
    refine ⟨hp1, hpk, ?_, hmem.2⟩
    by_cases hp_eq : S.min' hS = 1
    · rw [hp_eq]; simp; omega
    · have hnot : S.min' hS - 1 ∉ S := fun hm ↦
        Nat.lt_irrefl _ ((Finset.min'_le _ _ hm).trans_lt (by omega))
      rw [Finset.mem_filter, Finset.mem_Icc] at hnot; push Not at hnot
      exact hnot ⟨by omega, by omega⟩
  · rintro ⟨hp1, hpk, hlt, hle⟩
    refine le_antisymm (Finset.min'_le _ p
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, hpk⟩, hle⟩))
      (Finset.le_min' _ hS p fun q hq ↦ ?_)
    by_contra hqp
    have hsum_le := sum_Icc_sub_mono (k := k) (by omega : q ≤ p - 1)
    have hq_mem := (Finset.mem_filter.mp hq).2; omega

/-- For `1 ≤ k` and `1 ≤ i ≤ exampleEll k`, `1 ≤ examplePhi k i`. -/
theorem examplePhi_ge_one {k i : ℕ} (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hi2 : i ≤ exampleEll k) :
    1 ≤ examplePhi k i := ((examplePhi_eq_iff hk hi1 hi2).mp rfl).1

/-- For `1 ≤ k` and `1 ≤ i ≤ exampleEll k`, `examplePhi k i ≤ k`. -/
theorem examplePhi_le_k {k i : ℕ} (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hi2 : i ≤ exampleEll k) :
    examplePhi k i ≤ k := ((examplePhi_eq_iff hk hi1 hi2).mp rfl).2.1

private lemma examplePhi_fin_bounds {k : ℕ} (hk : 1 ≤ k) (i : Fin (exampleEll k)) :
    1 ≤ examplePhi k (i.val + 1) ∧ examplePhi k (i.val + 1) ≤ k :=
  ⟨examplePhi_ge_one hk (by omega) (by omega), examplePhi_le_k hk (by omega) (by omega)⟩

private lemma examplePhi_eq_k_iff {k i : ℕ} (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hi2 : i ≤ exampleEll k) :
    examplePhi k i = k ↔ i = exampleEll k := by
  have hsum : ∑ j ∈ Finset.Icc 1 (k - 1), (k + 1 - j) = exampleEll k - 1 := by
    have h := Finset.sum_Icc_succ_top (a := 1) (b := k - 1) (by omega) (fun j ↦ k + 1 - j)
    rw [show k - 1 + 1 = k by omega, sum_Icc_sub_self, show k + 1 - k = 1 by omega] at h; omega
  rw [examplePhi_eq_iff hk hi1 hi2, sum_Icc_sub_self, hsum]; omega

private lemma examplePhi_add_le_of_ne {k : ℕ} (hk : 1 ≤ k) {i j : Fin (exampleEll k)}
    (hij : i ≠ j) : examplePhi k (i.val + 1) + examplePhi k (j.val + 1) ≤ 2 * k - 1 := by
  have hi_bd := examplePhi_fin_bounds hk i; have hj_bd := examplePhi_fin_bounds hk j
  by_contra hgt
  have h1 := (examplePhi_eq_k_iff hk (by omega) (by omega : i.val + 1 ≤ exampleEll k)).mp (by omega)
  have h2 := (examplePhi_eq_k_iff hk (by omega) (by omega : j.val + 1 ≤ exampleEll k)).mp (by omega)
  exact hij (Fin.ext (by omega))

private lemma two_mul_lt_exampleEll {k : ℕ} (hk : 4 ≤ k) : 2 * k < exampleEll k := by
  have h2 := two_mul_exampleEll k; have h4 : 4 * k < k * (k + 1) := by nlinarith
  omega

end ParametersAndPhi

section DigraphConstruction

/-- The lower-bound digraph `G_k` on `ExampleVertex k = Fin (ℓ - 1) ⊕ Fin ℓ` (`ℓ = k(k + 1)/2`),
having forward arcs `u_a → u_b` (`0 < b - a ≤ k`), `v_i → u_{φ(i)}`, and `u_{ℓ - φ(i)} → v_i`. -/
def exampleDigraph (k : ℕ) : Digraph (ExampleVertex k) where
  Adj a b :=
    match a, b with
    | .inl x, .inl y => x.val < y.val ∧ y.val - x.val ≤ k
    | .inr i, .inl x => x.val + 1 = examplePhi k (i.val + 1)
    | .inl x, .inr i => x.val + 1 = exampleEll k - examplePhi k (i.val + 1)
    | .inr _, .inr _ => False

/-- Definitional unfolding of `exampleDigraph`. -/
lemma exampleDigraph_def (k : ℕ) :
    exampleDigraph k =
      ⟨fun a b ↦
        match a, b with
        | .inl x, .inl y => x.val < y.val ∧ y.val - x.val ≤ k
        | .inr i, .inl x => x.val + 1 = examplePhi k (i.val + 1)
        | .inl x, .inr i => x.val + 1 = exampleEll k - examplePhi k (i.val + 1)
        | .inr _, .inr _ => False⟩ := by rfl

/-- Adjacency between two `u`-vertices in `exampleDigraph k`. -/
@[simp] theorem exampleDigraph_adj_inl_inl (k : ℕ) (x y : Fin (exampleEll k - 1)) :
    (exampleDigraph k).Adj (.inl x) (.inl y) ↔ x.val < y.val ∧ y.val - x.val ≤ k := by rfl

/-- Adjacency from a `v`-vertex to a `u`-vertex in `exampleDigraph k`. -/
@[simp] theorem exampleDigraph_adj_inr_inl (k : ℕ) (i : Fin (exampleEll k))
    (x : Fin (exampleEll k - 1)) :
    (exampleDigraph k).Adj (.inr i) (.inl x) ↔ x.val + 1 = examplePhi k (i.val + 1) := by rfl

/-- Adjacency from a `u`-vertex to a `v`-vertex in `exampleDigraph k`. -/
@[simp] theorem exampleDigraph_adj_inl_inr (k : ℕ) (x : Fin (exampleEll k - 1))
    (i : Fin (exampleEll k)) :
    (exampleDigraph k).Adj (.inl x) (.inr i) ↔
      x.val + 1 = exampleEll k - examplePhi k (i.val + 1) := by rfl

/-- There are no arcs between `v`-vertices in `exampleDigraph k`. -/
@[simp] theorem exampleDigraph_adj_inr_inr (k : ℕ) (i j : Fin (exampleEll k)) :
    ¬ (exampleDigraph k).Adj (.inr i) (.inr j) := by exact id

/-- `ExampleVertex k` has cardinality `exampleVertexCard k = k^2 + k - 1`. -/
theorem exampleDigraph_card_vertices (k : ℕ) :
    Fintype.card (ExampleVertex k) = exampleVertexCard k := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, exampleVertexCard_def]
  have h2 := two_mul_exampleEll k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [show exampleEll 0 = 0 by omega]
  · have hell : 1 ≤ exampleEll k := by nlinarith
    have hsq : k * (k + 1) = k ^ 2 + k := by ring
    omega

private lemma card_fin_filter_Ico {n a b : ℕ} (hb : b ≤ n) :
    #(Finset.univ.filter fun x : Fin n ↦ a ≤ x.val ∧ x.val < b) = b - a := by
  rw [← Nat.card_Ico]
  exact Finset.card_bij (fun x _ ↦ x.val)
    (fun _ hx ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).2)
    (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hm⟩, rfl⟩

private lemma card_filter_examplePhi_eq_ite {k p : ℕ} (hk : 1 ≤ k) (hp1 : 1 ≤ p) :
    #(Finset.univ.filter fun i : Fin (exampleEll k) ↦ examplePhi k (i.val + 1) = p) =
      if p ≤ k then k + 1 - p else 0 := by
  split_ifs with hpk
  · let a := ∑ j ∈ Finset.Icc 1 (p - 1), (k + 1 - j)
    let b := ∑ j ∈ Finset.Icc 1 p, (k + 1 - j)
    have hb_eq : b = a + (k + 1 - p) := by
      have h := Finset.sum_Icc_succ_top (a := 1) (b := p - 1) (by omega) (fun j ↦ k + 1 - j)
      rwa [show p - 1 + 1 = p by omega] at h
    have hb_le : b ≤ exampleEll k := by
      simpa [b, sum_Icc_sub_self] using sum_Icc_sub_mono (k := k) hpk
    have hfilt : (Finset.univ.filter fun i : Fin (exampleEll k) ↦ examplePhi k (i.val + 1) = p) =
        Finset.univ.filter fun i : Fin (exampleEll k) ↦ a ≤ i.val ∧ i.val < b := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [examplePhi_eq_iff hk (by omega) (by omega : i.val + 1 ≤ exampleEll k)]
      exact ⟨fun ⟨_, _, h1, h2⟩ ↦ ⟨by omega, by omega⟩,
        fun ⟨h1, h2⟩ ↦ ⟨hp1, hpk, by omega, by omega⟩⟩
    rw [hfilt, card_fin_filter_Ico hb_le, hb_eq]; omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hphi; have := examplePhi_fin_bounds hk i; omega

private lemma outNeighborSet_inr {k : ℕ} (hk : 4 ≤ k) (i : Fin (exampleEll k)) :
    (exampleDigraph k).outNeighborSet (.inr i) =
      ({.inl ⟨examplePhi k (i.val + 1) - 1,
        by have := examplePhi_fin_bounds (by omega) i; have := two_mul_lt_exampleEll hk; omega⟩} :
        Set (ExampleVertex k)) := by
  have hbd := examplePhi_fin_bounds (by omega) i
  ext w; cases w with
  | inl x => simp [Digraph.mem_outNeighborSet_iff, Fin.ext_iff]; omega
  | inr _ => simp

private lemma inNeighborSet_inr {k : ℕ} (hk : 4 ≤ k) (i : Fin (exampleEll k)) :
    (exampleDigraph k).inNeighborSet (.inr i) =
      ({.inl ⟨exampleEll k - examplePhi k (i.val + 1) - 1,
        by have := examplePhi_fin_bounds (by omega) i; have := two_mul_lt_exampleEll hk; omega⟩} :
        Set (ExampleVertex k)) := by
  have hbd := examplePhi_fin_bounds (by omega) i; have h3 := two_mul_lt_exampleEll hk
  ext w; cases w with
  | inl x => simp [Digraph.mem_inNeighborSet_iff, Fin.ext_iff]; omega
  | inr _ => simp

private lemma degree_inl_aux {k : ℕ} (S₁ : Finset (Fin (exampleEll k - 1)))
    (S₂ : Finset (Fin (exampleEll k))) (hsum : #S₁ + #S₂ = k)
    (hset : Set (ExampleVertex k))
    (heq : hset = ((S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      S₂.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (ExampleVertex k)) : Set (ExampleVertex k))) :
    hset.ncard = k := by
  have hdisj : Disjoint (S₁.map ⟨Sum.inl, Sum.inl_injective⟩)
      (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]; intro _ hw₁ hw₂
    rcases Finset.mem_map.mp hw₁ with ⟨_, _, rfl⟩; rcases Finset.mem_map.mp hw₂ with ⟨_, _, h⟩
    cases h
  rw [heq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, Finset.card_map, hsum]

private lemma outDegree_inl {k : ℕ} (hk : 4 ≤ k) (x : Fin (exampleEll k - 1)) :
    (exampleDigraph k).outDegree (.inl x) = k := by
  let S₁ : Finset (Fin (exampleEll k - 1)) :=
    Finset.univ.filter fun y ↦ x.val < y.val ∧ y.val - x.val ≤ k
  let S₂ : Finset (Fin (exampleEll k)) :=
    Finset.univ.filter fun i ↦ examplePhi k (i.val + 1) = exampleEll k - (x.val + 1)
  have h3 := two_mul_lt_exampleEll hk
  have hx : x.val + 1 < exampleEll k := by have := x.isLt; omega
  have hS₁ : #S₁ = min (x.val + k + 1) (exampleEll k - 1) - (x.val + 1) := by
    rw [show S₁ = Finset.univ.filter fun y : Fin (exampleEll k - 1) ↦
        x.val + 1 ≤ y.val ∧ y.val < min (x.val + k + 1) (exampleEll k - 1) by
      ext y; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega]
    exact card_fin_filter_Ico (min_le_right _ _)
  have hS₂ : #S₂ = if exampleEll k - (x.val + 1) ≤ k then k + 1 - (exampleEll k - (x.val + 1))
      else 0 := card_filter_examplePhi_eq_ite (by omega) (by omega)
  rw [Digraph.outDegree_def]
  refine degree_inl_aux S₁ S₂ (by rw [hS₁, hS₂, Nat.min_def]; split_ifs <;> omega) _ ?_
  ext w; cases w with
  | inl y => simp [S₁]
  | inr i =>
    have hphi := (examplePhi_fin_bounds (by omega) i).2
    simp [Digraph.mem_outNeighborSet_iff, S₂]; omega

private lemma inDegree_inl {k : ℕ} (hk : 4 ≤ k) (x : Fin (exampleEll k - 1)) :
    (exampleDigraph k).inDegree (.inl x) = k := by
  let S₁ : Finset (Fin (exampleEll k - 1)) :=
    Finset.univ.filter fun y ↦ y.val < x.val ∧ x.val - y.val ≤ k
  let S₂ : Finset (Fin (exampleEll k)) :=
    Finset.univ.filter fun i ↦ examplePhi k (i.val + 1) = x.val + 1
  have hS₁ : #S₁ = x.val - (x.val - k) := by
    rw [show S₁ = Finset.univ.filter fun y : Fin (exampleEll k - 1) ↦
        x.val - k ≤ y.val ∧ y.val < x.val by
      ext y; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega]
    exact card_fin_filter_Ico x.isLt.le
  have hS₂ : #S₂ = if x.val + 1 ≤ k then k + 1 - (x.val + 1) else 0 :=
    card_filter_examplePhi_eq_ite (by omega) (by omega)
  rw [Digraph.inDegree_def]
  refine degree_inl_aux S₁ S₂ (by rw [hS₁, hS₂]; split_ifs <;> omega) _ ?_
  ext w; cases w with
  | inl y => simp [S₁]
  | inr i => simp [Digraph.mem_inNeighborSet_iff, S₂, eq_comm]

private lemma exampleDigraph_isBalanced {k : ℕ} (hk : 4 ≤ k) : (exampleDigraph k).IsBalanced := by
  intro w; cases w with
  | inl x => rw [inDegree_inl hk x, outDegree_inl hk x]
  | inr i =>
    rw [Digraph.inDegree_def, inNeighborSet_inr hk i, Set.ncard_singleton,
      Digraph.outDegree_def, outNeighborSet_inr hk i, Set.ncard_singleton]

/-- For `k ≥ 4`, `exampleDigraph k` has `k(k^2 + 2k - 1) / 2` arcs. -/
theorem exampleDigraph_arcCount {k : ℕ} (hk : 4 ≤ k) :
    (exampleDigraph k).arcCount = k * (k ^ 2 + 2 * k - 1) / 2 := by
  rw [← Digraph.sum_outDegree_eq_arcCount, Fintype.sum_sum_type]
  have hsum1 : ∑ x : Fin (exampleEll k - 1), (exampleDigraph k).outDegree (.inl x) =
      (exampleEll k - 1) * k := by simp [outDegree_inl hk]
  have hsum2 : ∑ i : Fin (exampleEll k), (exampleDigraph k).outDegree (.inr i) =
      exampleEll k := by simp [Digraph.outDegree_def, outNeighborSet_inr hk, Set.ncard_singleton]
  rw [hsum1, hsum2]
  have h2 := two_mul_exampleEll k; have h3 := two_mul_lt_exampleEll hk
  have hdoub : 2 * ((exampleEll k - 1) * k + exampleEll k) = k * (k ^ 2 + 2 * k - 1) := by
    have hge1 : 1 ≤ exampleEll k := by omega
    have hge2 : 1 ≤ k ^ 2 + 2 * k := by nlinarith
    zify [hge1, hge2]
    have h2z : 2 * (exampleEll k : ℤ) = (k : ℤ) ^ 2 + k := by
      exact_mod_cast h2.trans (by ring : k * (k + 1) = k ^ 2 + k)
    have hk2z : 2 * (exampleEll k : ℤ) * k = ((k : ℤ) ^ 2 + k) * k :=
      congrArg (· * (k : ℤ)) h2z
    linarith [show ((k : ℤ) ^ 2 + k) * k + ((k : ℤ) ^ 2 + k) - 2 * k =
      (k : ℤ) * ((k : ℤ) ^ 2 + 2 * k - 1) by ring]
  rw [← hdoub, Nat.mul_div_cancel_left _ (by decide)]

end DigraphConstruction

section MinimalEulerianity

private lemma exampleDigraph_connected {k : ℕ} (hk : 4 ≤ k) :
    (exampleDigraph k).toSimpleGraphInclusive.Connected := by
  have h3 := two_mul_lt_exampleEll hk
  let u₀ : ExampleVertex k := .inl ⟨0, by omega⟩
  have hreach_inl : ∀ m (hm : m < exampleEll k - 1),
      (exampleDigraph k).toSimpleGraphInclusive.Reachable u₀ (.inl ⟨m, hm⟩) := by
    intro m; induction m with
    | zero => intro _; exact .refl _
    | succ m ih =>
      intro hm; refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ⟨by simp, .inl ?_⟩)
      simp only [exampleDigraph_adj_inl_inl]; omega
  have hfrom0 : ∀ w : ExampleVertex k,
      (exampleDigraph k).toSimpleGraphInclusive.Reachable u₀ w := by
    intro w; cases w with
    | inl x => exact hreach_inl x.val x.isLt
    | inr i =>
      have hbd := examplePhi_fin_bounds (by omega) i
      let x : Fin (exampleEll k - 1) := ⟨examplePhi k (i.val + 1) - 1, by omega⟩
      refine (hreach_inl x.val x.isLt).trans (SimpleGraph.Adj.reachable ⟨by simp, .inr ?_⟩)
      simp only [exampleDigraph_adj_inr_inl, x]; omega
  have : Nonempty (ExampleVertex k) := ⟨u₀⟩
  exact ⟨fun a b ↦ (hfrom0 a).symm.trans (hfrom0 b)⟩

private lemma inl_chain_bounds {k : ℕ} :
    ∀ (L : List (ExampleVertex k)) (x y : Fin (exampleEll k - 1)),
      L.IsChain (exampleDigraph k).Adj → (∀ w ∈ L, ∃ z, w = .inl z) →
      L.head? = some (.inl x) → L.getLast? = some (.inl y) →
      (2 ≤ L.length → x.val < y.val) ∧ y.val ≤ x.val + (L.length - 1) * k
  | [], _, _, _, _, hhead, _ => by simp at hhead
  | [_], x, y, _, _, hhead, hlast => by
    have hxy : x = y := Sum.inl.inj ((Option.some.inj hhead).symm.trans (Option.some.inj hlast))
    subst hxy; exact ⟨fun h ↦ by simp at h, by simp⟩
  | a :: b :: rest, x, y, hch, hL, hhead, hlast => by
    have ha : a = .inl x := Option.some.inj hhead; subst ha
    obtain ⟨x', rfl⟩ := hL b (List.mem_cons_of_mem _ List.mem_cons_self)
    have hstep := List.isChain_cons_cons.mp hch
    have hxx' := (exampleDigraph_adj_inl_inl k x x').mp hstep.1
    have hlast' : (Sum.inl x' :: rest).getLast? = some (.inl y) := by
      simpa [List.getLast?_cons_cons] using hlast
    have ih := inl_chain_bounds (Sum.inl x' :: rest) x' y hstep.2
      (fun w hw ↦ hL w (List.mem_cons_of_mem _ hw)) rfl hlast'
    have hlen : (Sum.inl x :: Sum.inl x' :: rest).length - 1 =
        (Sum.inl x' :: rest).length - 1 + 1 := by simp
    refine ⟨fun _ ↦ ?_, by rw [hlen, Nat.add_mul, Nat.one_mul]; omega⟩
    cases rest with
    | nil => exact (Sum.inl.inj (Option.some.inj hlast')) ▸ hxx'.1
    | cons _ _ => exact hxx'.1.trans (ih.1 (by simp))

private lemma exists_inr_mem_of_isDirectedCycle {k : ℕ} {C : List (ExampleVertex k)}
    (hC : (exampleDigraph k).IsDirectedCycle C) :
    ∃ i : Fin (exampleEll k), Sum.inr i ∈ C := by
  by_contra hnone; push Not at hnone
  have hall_inl : ∀ w ∈ C, ∃ x : Fin (exampleEll k - 1), w = .inl x := fun w hw ↦ by
    cases w with | inl x => exact ⟨x, rfl⟩ | inr i => exact absurd hw (hnone i)
  obtain ⟨x₀, hx₀⟩ := hall_inl (C.head hC.ne_nil) (List.head_mem hC.ne_nil)
  obtain ⟨y, hy⟩ := hall_inl (C.getLast hC.ne_nil) (List.getLast_mem hC.ne_nil)
  have hlt_close : y.val < x₀.val :=
    ((exampleDigraph_adj_inl_inl k y x₀).mp (by simpa [hx₀, hy] using hC.adj_getLast_head)).1
  have hbounds := inl_chain_bounds C x₀ y hC.isChain hall_inl
    (by rw [List.head?_eq_some_head hC.ne_nil, hx₀])
    (by rw [List.getLast?_eq_some_getLast hC.ne_nil, hy])
  cases C with
  | nil => exact absurd rfl hC.ne_nil
  | cons a rest =>
    cases rest with
    | nil => have heq : x₀ = y := Sum.inl.inj (hx₀.symm.trans hy); omega
    | cons _ _ => have := hbounds.1 (by simp); omega

private lemma exists_zip_pair_left {α : Type*} {L M : List α} (hlen : L.length = M.length)
    {u : α} (hu : u ∈ L) : ∃ v : α, (u, v) ∈ L.zip M := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
  have hm := List.getElem_mem (by simp [← hlen, hidx] : idx < (L.zip M).length)
  simp only [List.getElem_zip] at hm; exact ⟨M[idx]'(hlen ▸ hidx), hm⟩

private lemma exists_zip_pair_right {α : Type*} {L M : List α} (hlen : L.length = M.length)
    {v : α} (hv : v ∈ M) : ∃ u : α, (u, v) ∈ L.zip M := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
  have hm := List.getElem_mem (by simp [hlen, hidx] : idx < (L.zip M).length)
  simp only [List.getElem_zip] at hm; exact ⟨L[idx]'(hlen.symm ▸ hidx), hm⟩

/-- For every `k ≥ 4`, `exampleDigraph k` is minimally Eulerian. -/
theorem exampleDigraph_isMinimallyEulerian {k : ℕ} (hk : 4 ≤ k) :
    (exampleDigraph k).IsMinimallyEulerian := by
  rw [Digraph.isMinimallyEulerian_iff_forall_isDirectedCycle_not_connected]
  refine ⟨exampleDigraph_connected hk, exampleDigraph_isBalanced hk, fun C hC hconn ↦ ?_⟩
  obtain ⟨i, hi_mem⟩ := exists_inr_mem_of_isDirectedCycle hC
  cases C with
  | nil => exact absurd rfl hC.ne_nil
  | cons a rest =>
    have hlen : (a :: rest).length = (rest ++ [a]).length := by simp
    obtain ⟨wOut, hwOut⟩ := exists_zip_pair_left hlen hi_mem
    obtain ⟨wIn, hwIn⟩ := exists_zip_pair_right hlen (by simpa [or_comm] using hi_mem)
    have hCout := (Digraph.cycleDigraph_cons_adj a rest (.inr i) wOut).mpr hwOut
    have hCin := (Digraph.cycleDigraph_cons_adj a rest wIn (.inr i)).mpr hwIn
    have hno_inc : ∀ z : ExampleVertex k,
        ¬ ((exampleDigraph k \ Digraph.cycleDigraph (a :: rest)).toSimpleGraphInclusive.Adj
          (.inr i) z) := by
      rintro z ⟨_, ⟨hzD, hzC⟩ | ⟨hzD, hzC⟩⟩
      · have hz1 := (outNeighborSet_inr hk i).subset (Digraph.mem_outNeighborSet_iff.mpr hzD)
        have hw1 := (outNeighborSet_inr hk i).subset
          (Digraph.mem_outNeighborSet_iff.mpr (hC.cycleDigraph_le hCout))
        rw [Set.mem_singleton_iff] at hz1 hw1; exact hzC ((hz1.trans hw1.symm) ▸ hCout)
      · have hz1 := (inNeighborSet_inr hk i).subset (Digraph.mem_inNeighborSet_iff.mpr hzD)
        have hw1 := (inNeighborSet_inr hk i).subset
          (Digraph.mem_inNeighborSet_iff.mpr (hC.cycleDigraph_le hCin))
        rw [Set.mem_singleton_iff] at hz1 hw1; exact hzC ((hz1.trans hw1.symm) ▸ hCin)
    have h3 := two_mul_lt_exampleEll hk
    obtain ⟨walk⟩ := hconn.preconnected (.inr i) (.inl ⟨0, by omega⟩)
    cases walk with | @cons _ z _ hadj _ => exact hno_inc z hadj

end MinimalEulerianity

section DistanceAndNonHamiltonicity

private lemma getLast?_cons_append_singleton {α : Type*} (x z : α) (l : List α) :
    (x :: (l ++ [z])).getLast? = some z := by
  induction l generalizing x with
  | nil => rfl
  | cons _ _ ih => simpa [List.getLast?_cons_cons] using ih _

private lemma chain_inr_to_inr_length_bound {k : ℕ} (hk : 4 ≤ k) :
    ∀ (m : ℕ) (l : List (ExampleVertex k)) (i j : Fin (exampleEll k)),
      l.length = m → l.IsChain (exampleDigraph k).Adj →
      l.head? = some (.inr i) → l.getLast? = some (.inr j) → i ≠ j →
      exampleEll k + 1 ≤ (l.length - 1) * k := by
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro l i j hm hch hhead hlast hij
    cases l with
    | nil => simp at hhead
    | cons a rest =>
      have ha : a = .inr i := Option.some.inj hhead; subst ha
      cases rest with
      | nil => exact absurd (Sum.inr.inj (Option.some.inj hlast)) hij
      | cons b rest' =>
        have hne : b :: rest' ≠ [] := List.cons_ne_nil _ _
        have hsplit := List.dropLast_append_getLast hne
        have hlast_eq : (b :: rest').getLast hne = .inr j := by
          have h1 : (b :: rest').getLast? = some (.inr j) := by
            simpa [List.getLast?_cons_cons] using hlast
          rw [List.getLast?_eq_some_getLast hne] at h1; exact Option.some.inj h1
        let mid := (b :: rest').dropLast
        have hl_eq : Sum.inr i :: b :: rest' = Sum.inr i :: (mid ++ [.inr j]) := by
          rw [← hlast_eq]; exact congrArg (Sum.inr i :: ·) hsplit.symm
        by_cases hex : ∃ r : Fin (exampleEll k), Sum.inr r ∈ mid
        · obtain ⟨r, hr⟩ := hex; obtain ⟨l₁, l₂, hmid⟩ := List.mem_iff_append.mp hr
          have hl_full : Sum.inr i :: b :: rest' =
              Sum.inr i :: (l₁ ++ Sum.inr r :: l₂ ++ [.inr j]) := by
            rw [hl_eq, hmid, List.append_assoc]
          have hlen_full : (Sum.inr i :: b :: rest').length = l₁.length + l₂.length + 3 := by
            have h1 := congrArg List.length hl_full
            simp only [List.length_cons, List.length_append, List.length_nil] at h1; omega
          by_cases hri : r = i
          · subst hri; let l' := Sum.inr r :: (l₂ ++ [.inr j])
            have hl'_len : l'.length < m := by
              dsimp [l']; simp only [List.length_cons, List.length_append, List.length_nil]; omega
            exact (ih l'.length hl'_len l' r j rfl
              (hch.suffix ⟨Sum.inr r :: l₁, by simpa [l', List.append_assoc] using hl_full.symm⟩)
              rfl (getLast?_cons_append_singleton _ _ _) hij).trans
              (Nat.mul_le_mul_right k (by rw [hm]; omega))
          · let l' := Sum.inr i :: (l₁ ++ [.inr r])
            have hl'_len : l'.length < m := by
              dsimp [l']; simp only [List.length_cons, List.length_append, List.length_nil]; omega
            exact (ih l'.length hl'_len l' i r rfl
              (hch.prefix ⟨l₂ ++ [.inr j], by simpa [l', List.append_assoc] using hl_full.symm⟩)
              rfl (getLast?_cons_append_singleton _ _ _) (Ne.symm hri)).trans
              (Nat.mul_le_mul_right k (by rw [hm]; omega))
        · push Not at hex
          have hmid_inl : ∀ w ∈ mid, ∃ x : Fin (exampleEll k - 1), w = .inl x := fun w hw ↦ by
            cases w with | inl x => exact ⟨x, rfl⟩ | inr r => exact absurd hw (hex r)
          have hmid_ne : mid ≠ [] := fun hnil ↦ by
            rw [hl_eq, hnil, List.nil_append] at hch
            exact exampleDigraph_adj_inr_inr k i j (List.isChain_cons_cons.mp hch).1
          obtain ⟨x, hx⟩ := hmid_inl (mid.head hmid_ne) (List.head_mem hmid_ne)
          obtain ⟨y, hy⟩ := hmid_inl (mid.getLast hmid_ne) (List.getLast_mem hmid_ne)
          have hinl := inl_chain_bounds mid x y
            ((List.isChain_cons.mp hch).2.prefix ⟨[.inr j], hlast_eq ▸ hsplit⟩) hmid_inl
            (by rw [List.head?_eq_some_head hmid_ne, hx])
            (by rw [List.getLast?_eq_some_getLast hmid_ne, hy])
          have hfirst_eq : mid.head hmid_ne = b := by
            have h1 := congrArg List.head? hsplit
            rw [List.head?_append_of_ne_nil _ hmid_ne, List.head?_eq_some_head hmid_ne] at h1
            exact Option.some.inj h1
          have hx_eq : x.val + 1 = examplePhi k (i.val + 1) :=
            (exampleDigraph_adj_inr_inl k i x).mp (by
              have hstep := (List.isChain_cons_cons.mp hch).1; rwa [← hfirst_eq, hx] at hstep)
          have hy_eq : y.val + 1 = exampleEll k - examplePhi k (j.val + 1) :=
            (exampleDigraph_adj_inl_inr k y j).mp (by
              rw [hl_eq, List.isChain_cons] at hch
              exact (List.isChain_append.mp hch.2).2.2 (.inl y)
                (Option.mem_def.mpr (by rw [List.getLast?_eq_some_getLast hmid_ne, hy]))
                (.inr j) rfl)
          have hlen_l : (Sum.inr i :: b :: rest').length - 1 = mid.length - 1 + 2 := by
            have h1 := congrArg List.length hl_eq
            have hpos : 1 ≤ mid.length := List.length_pos_iff.mpr hmid_ne
            simp only [List.length_cons, List.length_append, List.length_nil] at h1 ⊢; omega
          have hphi_sum := examplePhi_add_le_of_ne (by omega : 1 ≤ k) hij
          have hphi_j : examplePhi k (j.val + 1) ≤ exampleEll k :=
            (examplePhi_fin_bounds (by omega) j).2.trans
              ((two_mul_lt_exampleEll hk).le.trans' (by omega))
          rw [hlen_l, Nat.add_mul]; omega

/-- Exact ceiling identity `⌈(ℓ + 1) / k⌉ = ⌈k / 2⌉ + 1` for every `k ≥ 1`. -/
theorem exampleDigraph_ceil_ell_add_one_div_eq {k : ℕ} (hk : 1 ≤ k) :
    Nat.ceil (((exampleEll k + 1 : ℕ) : ℝ) / (k : ℝ)) = Nat.ceil ((k : ℝ) / 2) + 1 := by
  have h2 := two_mul_exampleEll k; have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hceil_half : Nat.ceil ((k : ℝ) / 2) = (k + 1) / 2 := by
    rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [show (q + q + 1) / 2 = q by omega]
      refine le_antisymm (Nat.ceil_le.mpr (by push_cast; linarith)) ?_
      by_cases hq0 : q = 0
      · subst hq0; simp
      · have hlt : q - 1 < Nat.ceil ((↑(q + q) : ℝ) / 2) :=
          Nat.lt_ceil.mpr (by rw [Nat.cast_sub (by omega)]; push_cast; linarith)
        omega
    · rw [show (2 * q + 1 + 1) / 2 = q + 1 by omega]
      exact le_antisymm (Nat.ceil_le.mpr (by push_cast; linarith))
        (Nat.lt_ceil.mpr (by push_cast; linarith))
  rw [hceil_half]
  let m : ℕ := (k + 1) / 2 + 1
  have hbounds : (m - 1) * k < exampleEll k + 1 ∧ exampleEll k + 1 ≤ m * k := by
    rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have : m - 1 = q := by omega
      have : m = q + 1 := by omega
      rw [‹m - 1 = q›, ‹m = q + 1›]; exact ⟨by nlinarith, by nlinarith⟩
    · have : m - 1 = q + 1 := by omega
      have : m = q + 2 := by omega
      rw [‹m - 1 = q + 1›, ‹m = q + 2›]; exact ⟨by nlinarith, by nlinarith⟩
  refine le_antisymm (Nat.ceil_le.mpr ((div_le_iff₀ hk_pos).mpr (by exact_mod_cast hbounds.2))) ?_
  have hm1_cast : ((m - 1 : ℕ) : ℝ) * (k : ℝ) = (((m - 1) * k : ℕ) : ℝ) := by push_cast; rfl
  have hlt : m - 1 < Nat.ceil (((exampleEll k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    refine Nat.lt_ceil.mpr ((lt_div_iff₀ hk_pos).mpr ?_); rw [hm1_cast]; exact_mod_cast hbounds.1
  omega

/-- Floor-ceiling comparison `⌊√n / 2⌋ ≤ ⌈k / 2⌉` for `n = Fintype.card (ExampleVertex k)`. -/
theorem exampleDigraph_floor_sqrt_le_ceil (k : ℕ) :
    Nat.floor (Real.sqrt (Fintype.card (ExampleVertex k)) / 2) ≤ Nat.ceil ((k : ℝ) / 2) := by
  have hlt : Nat.floor (Real.sqrt (Fintype.card (ExampleVertex k)) / 2) <
      Nat.ceil ((k : ℝ) / 2) + 1 := by
    rw [Nat.floor_lt (by positivity)]
    have hk_le : (k : ℝ) / 2 ≤ (Nat.ceil ((k : ℝ) / 2) : ℝ) := Nat.le_ceil _
    have hbound : (k : ℝ) + 2 ≤ 2 * ((Nat.ceil ((k : ℝ) / 2) + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hcard_lt : (Fintype.card (ExampleVertex k) : ℝ) <
        (2 * ((Nat.ceil ((k : ℝ) / 2) + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [exampleDigraph_card_vertices, exampleVertexCard]
      have h1 : ((k ^ 2 + k - 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 + k := by
        exact_mod_cast Nat.sub_le (k ^ 2 + k) 1
      have h2 : (k : ℝ) ^ 2 + k < ((k : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have h3 : ((k : ℝ) + 2) ^ 2 ≤ (2 * ((Nat.ceil ((k : ℝ) / 2) + 1 : ℕ) : ℝ)) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      linarith
    have hsqrt_lt := (Real.sqrt_lt' (by positivity)).mpr hcard_lt; linarith
  omega

/-- For `k ≥ 4` and any distinct `i ≠ j`, the directed distance in `exampleDigraph k` from `v_i`
to `v_j` is at least `⌈k / 2⌉ + 1` (equivalently `⌈(ℓ + 1) / k⌉`). -/
theorem exampleDigraph_edist_ge {k : ℕ} (hk : 4 ≤ k) {i j : Fin (exampleEll k)} (hij : i ≠ j) :
    ((Nat.ceil ((k : ℝ) / 2) + 1 : ℕ) : ℕ∞) ≤ (exampleDigraph k).edist (.inr i) (.inr j) := by
  rw [Digraph.edist_def, le_iInf_iff]; intro p; norm_cast
  have hbound : exampleEll k + 1 ≤ p.length * k := by
    have hlen : p.vertices.length - 1 = p.length := by
      have h := @Quiver.Path.vertices_length (ExampleVertex k) ⟨(exampleDigraph k).AdjHom⟩
        (.inr i) (.inr j) p
      change p.vertices.length = p.length + 1 at h; omega
    rw [← hlen]
    exact chain_inr_to_inr_length_bound hk p.vertices.length p.vertices i j rfl
      ((exampleDigraph k).isChain_vertices p)
      (@Quiver.Path.vertices_head? (ExampleVertex k) ⟨(exampleDigraph k).AdjHom⟩ _ _ p)
      p.vertices_getLast? hij
  rw [← exampleDigraph_ceil_ell_add_one_div_eq (by omega : 1 ≤ k)]
  refine Nat.ceil_le.mpr ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [div_le_iff₀ hk_pos]; exact_mod_cast hbound

/-- For `k ≥ 4` and any `p < ⌈k / 2⌉ + 1`, `(exampleDigraph k).powerGraph p` admits no directed
Hamilton cycle. -/
theorem exampleDigraph_powerGraph_not_hasDirectedHamiltonCycle {k p : ℕ} (hk : 4 ≤ k)
    (hp : p < Nat.ceil ((k : ℝ) / 2) + 1) :
    ¬ ((exampleDigraph k).powerGraph p).HasDirectedHamiltonCycle := by
  intro hham; obtain ⟨ψ, hψ⟩ := Digraph.hasDirectedHamiltonCycle_iff.mp hham
  have h3 := two_mul_lt_exampleEll hk
  have : NeZero (Fintype.card (ExampleVertex k)) := ⟨by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega⟩
  let S : Finset (ZMod (Fintype.card (ExampleVertex k))) :=
    Finset.univ.filter fun t ↦ (ψ t).isRight
  let T : Finset (ZMod (Fintype.card (ExampleVertex k))) :=
    Finset.univ.filter fun t ↦ (ψ t).isLeft
  have hcardS : exampleEll k ≤ #S := by
    calc exampleEll k = #(Finset.univ : Finset (Fin (exampleEll k))) := (Finset.card_fin _).symm
      _ ≤ #S := Finset.card_le_card_of_injOn (fun i ↦ ψ.symm (.inr i))
        (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩))
        (fun _ _ _ _ h ↦ Sum.inr.inj (ψ.symm.injective h))
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun t htS htT ↦ by
    cases h : ψ t <;> simp_all [S, T]
  have hsum_le : #S + #T ≤ (exampleEll k - 1) + exampleEll k := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq
      (by rw [ZMod.card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin])
  have hex_right : ∃ t ∈ S, (ψ (t + 1)).isRight := by
    by_contra hno; push Not at hno
    have hsub : #S ≤ #T := Finset.card_le_card_of_injOn (fun t ↦ t + 1)
      (fun t ht ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hnr := hno t ht; cases hw : ψ (t + 1) <;> simp_all⟩))
      (fun _ _ _ _ heq ↦ add_right_cancel heq)
    omega
  obtain ⟨t, htS, ht1⟩ := hex_right
  have hadj := hψ t; rw [Digraph.powerGraph_adj] at hadj
  cases hpt : ψ t with
  | inl _ => simp [S, hpt] at htS
  | inr i =>
    cases hpt1 : ψ (t + 1) with
    | inl _ => simp [hpt1] at ht1
    | inr j =>
      rw [hpt, hpt1] at hadj
      have hle := (exampleDigraph_edist_ge hk (fun h ↦ hadj.1 (congrArg Sum.inr h))).trans hadj.2
      norm_cast at hle; omega

/-- For `k ≥ 4`, the `⌊√n / 2⌋`-th power of `exampleDigraph k` admits no directed Hamilton
cycle. -/
theorem exampleDigraph_powerGraph_floor_sqrt_not_hasDirectedHamiltonCycle {k : ℕ} (hk : 4 ≤ k) :
    ¬ ((exampleDigraph k).powerGraph
      (Nat.floor (Real.sqrt (Fintype.card (ExampleVertex k)) / 2))).HasDirectedHamiltonCycle :=
  exampleDigraph_powerGraph_not_hasDirectedHamiltonCycle hk
    (Nat.lt_succ_of_le (exampleDigraph_floor_sqrt_le_ceil k))

/-- Infinite family of lower-bound digraphs: for every `N : ℕ`, there exists `n ≥ N` and a
minimally Eulerian digraph `D : Digraph (Fin n)` such that `D.powerGraph p` has no directed
Hamilton cycle for any `p ≤ ⌊√n / 2⌋`. -/
theorem exists_infinite_minimallyEulerian_powerGraph_not_hamiltonian (N : ℕ) :
    ∃ (n : ℕ) (D : Digraph (Fin n)),
      N ≤ n ∧ D.IsMinimallyEulerian ∧
        ∀ p ≤ Nat.floor (Real.sqrt n / 2), ¬ (D.powerGraph p).HasDirectedHamiltonCycle := by
  let k : ℕ := max 4 N
  have hk4 : 4 ≤ k := le_max_left 4 N; have hkN : N ≤ k := le_max_right 4 N
  have hn_card : exampleEll k - 1 + exampleEll k = exampleVertexCard k := by
    have hcard := exampleDigraph_card_vertices k
    rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard
  let e : ExampleVertex k ≃ Fin (exampleVertexCard k) := finSumFinEquiv.trans (finCongr hn_card)
  let D : Digraph (Fin (exampleVertexCard k)) := (exampleDigraph k).mapEquiv e
  let φ : (exampleDigraph k).Iso D := (exampleDigraph k).isoMapEquiv e
  refine ⟨exampleVertexCard k, D, ?_,
    φ.isMinimallyEulerian_iff.mp (exampleDigraph_isMinimallyEulerian hk4), fun p hp hham ↦ ?_⟩
  · have hsq : k ≤ k ^ 2 := Nat.le_self_pow (by omega) k
    have hk1 : 1 ≤ k ^ 2 := by nlinarith
    dsimp [exampleVertexCard]; omega
  · have hfl := exampleDigraph_floor_sqrt_le_ceil k
    rw [exampleDigraph_card_vertices] at hfl
    exact exampleDigraph_powerGraph_not_hasDirectedHamiltonCycle hk4 (by omega)
      ((φ.powerGraph p).hasDirectedHamiltonCycle_iff.mpr hham)

/-- Explicit verification of the smallest family member `k = 4` (`n = 19` vertices, `46` arcs,
`⌊√19 / 2⌋ = 2`, `⌈4 / 2⌉ + 1 = 3`, minimally Eulerian, and `(exampleDigraph 4).powerGraph 2`
non-Hamiltonian). -/
theorem exampleDigraph_fin4_witness :
    Fintype.card (ExampleVertex 4) = 19 ∧ (exampleDigraph 4).arcCount = 46 ∧
      (exampleDigraph 4).IsMinimallyEulerian ∧
      Nat.floor (Real.sqrt (Fintype.card (ExampleVertex 4)) / 2) = 2 ∧
      Nat.ceil ((4 : ℝ) / 2) + 1 = 3 ∧
      ¬ ((exampleDigraph 4).powerGraph 2).HasDirectedHamiltonCycle := by
  have hcard : Fintype.card (ExampleVertex 4) = 19 := by
    rw [exampleDigraph_card_vertices, exampleVertexCard]; norm_num
  have harc : (exampleDigraph 4).arcCount = 46 := by
    rw [exampleDigraph_arcCount (by omega)]; norm_num
  have hfl : Nat.floor (Real.sqrt (Fintype.card (ExampleVertex 4)) / 2) = 2 := by
    rw [hcard]
    refine le_antisymm ?_ (Nat.le_floor ?_)
    · have hlt : Nat.floor (Real.sqrt (19 : ℕ) / 2) < 3 := by
        rw [Nat.floor_lt (by positivity)]
        have hs : Real.sqrt (19 : ℕ) < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
        norm_num at *; linarith
      omega
    · have hs : (4 : ℝ) ≤ Real.sqrt (19 : ℕ) := by
        rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
        exact Real.sqrt_le_sqrt (by norm_num)
      norm_num at *; linarith
  have hceil : Nat.ceil ((4 : ℝ) / 2) + 1 = 3 := by
    have : Nat.ceil ((4 : ℝ) / 2) = 2 := le_antisymm (Nat.ceil_le.mpr (by norm_num))
      (Nat.lt_ceil.mpr (by norm_num))
    omega
  exact ⟨hcard, harc, exampleDigraph_isMinimallyEulerian (by omega), hfl, hceil,
    hfl ▸ exampleDigraph_powerGraph_floor_sqrt_not_hasDirectedHamiltonCycle (by omega)⟩

end DistanceAndNonHamiltonicity

end Papers.arxiv_2210_10259
