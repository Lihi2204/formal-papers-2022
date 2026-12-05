module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Saari, "Inherent Symmetries of
   graphs, paths, and Traveling Salesperson Problems", arXiv:2204.11987 (v1),
   https://arxiv.org/abs/2204.11987. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11987.EdgeBases
public import Papers.arxiv_2204_11987.WeightedWalks

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Symmetric Closed-Path Independence, Vertex Potentials, and Star Bases

This module formalizes symmetric closed-path independence (`IsClosedPathIndependentS`), its
characterization via additive vertex potentials $\omega : V \to \mathbb{R}$ and four-vertex
exchange identities, and the star basis $\{\mathbf{B}_j^n\}_{j \in V}$ of the $n$-dimensional
subspace $\mathbb{CPI}_S^n \le \mathbb{G}_S^n$, from Section 3.0 of Donald Saari, *Inherent
Symmetries of graphs, paths, and Traveling Salesperson Problems* (`arXiv:2204.11987v1`, under
standard Lean axioms).

## Main declarations

- **Symmetric closed-path independence and vertex potentials**: `IsClosedPathIndependentS`,
  `walkLength_closed_add_weights`, `walkLength_add_weights`, `walkLength_add_weights_count`,
  `walkLength_isCycle_add_weights`, `walkLength_isHamiltonianCycle_add_weights`,
  `eq_of_add_weights_eq`, `exists_vertexWeights_of_isClosedPathIndependentS`,
  `isClosedPathIndependentS_iff_exists_vertexWeights`, `isClosedPathIndependentS_iff_fourTuple`,
  `existsUnique_vertexWeights_of_isClosedPathIndependentS`.
- **Subspace $\mathbb{CPI}_S^n$ and star basis**: `cpiSubmoduleS`,
  `mem_cpiSubmoduleS_iff_isClosedPathIndependentS`, `starBasisFunS`, `starBasisVecS`,
  `starBasisS`, `finrank_cpiSubmoduleS`.

## Source correspondence

Corresponding results in `main.tex` (`arXiv:2204.11987v1`):
-  (L1143): `IsClosedPathIndependentS`,
  `isClosedPathIndependentS_iff_fourTuple`.
-  (L1145–1148, proof L2588–2593): `walkLength_closed_add_weights`,
  `walkLength_add_weights`, `walkLength_add_weights_count`, `walkLength_isCycle_add_weights`,
  `walkLength_isHamiltonianCycle_add_weights`, `eq_of_add_weights_eq`,
  `exists_vertexWeights_of_isClosedPathIndependentS`,
  `isClosedPathIndependentS_iff_exists_vertexWeights`,
  `existsUnique_vertexWeights_of_isClosedPathIndependentS`.
-  (L1160–1162, proof L2596–2597): `cpiSubmoduleS`,
  `mem_cpiSubmoduleS_iff_isClosedPathIndependentS`, `starBasisFunS`, `starBasisVecS`,
  `starBasisS`, `finrank_cpiSubmoduleS`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_11987

open WeightedGraph

/-! ### Private Helpers -/

private lemma nodup_three_iff {α : Type*} (a b c : α) :
    [a, b, c].Nodup ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c := by simp [List.nodup_cons, and_assoc]

private lemma nodup_four_iff {α : Type*} (a b c d : α) :
    [a, b, c, d].Nodup ↔ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  simp [List.nodup_cons, or_comm, and_assoc]

private lemma exists_pair_ne_of_three_le {V : Type*} [Fintype V] (hn : 3 ≤ Fintype.card V)
    (i : V) : ∃ j k : V, [i, j, k].Nodup := by
  classical
  have hc : 1 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega
  obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp hc; rw [Finset.mem_erase] at hj hk
  exact ⟨j, k, (nodup_three_iff i j k).mpr ⟨hj.1.symm, hk.1.symm, hjk⟩⟩

private lemma coe_sum_apply {ι V : Type*} [Fintype ι] (c : ι → ℝ)
    (f : ι → EuclideanSpace ℝ (V × V)) (a b : V) :
    (∑ s : ι, c s • f s) (a, b) = ∑ s : ι, c s * f s (a, b) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp
  | @insert _ _ hx ih => simp [Finset.sum_insert hx, ih]

private lemma sum_list_map_eq_sum_count {V : Type*} [Fintype V] [DecidableEq V]
    (l : List V) (ω : V → ℝ) : (l.map ω).sum = ∑ a : V, (l.count a : ℝ) * ω a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hc : ∀ a : V, (((x :: xs).count a : ℕ) : ℝ) * ω a =
        (xs.count a : ℝ) * ω a + if a = x then ω a else 0 := fun a ↦ by
      by_cases hax : a = x
      · subst hax; simp [List.count_cons_self, add_mul]
      · simp [Ne.symm hax, hax]
    simp_rw [hc, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]; simp [add_comm]

/-! ### Closed-Path Independence and Additive Vertex Potentials -/

section SymmetricCPI
variable {V : Type*}

/-- An edge weight $w$ is symmetrically closed-path independent if any two simple cycles in
`(⊤ : SimpleGraph V)` visiting the same vertex set have equal weighted length. -/
@[expose] def IsClosedPathIndependentS (w : V → V → ℝ) : Prop :=
  ∀ ⦃u v : V⦄ (p : (⊤ : SimpleGraph V).Walk u u) (q : (⊤ : SimpleGraph V).Walk v v),
    p.IsCycle → q.IsCycle →
      (let _ := Classical.decEq V; p.support.toFinset = q.support.toFinset) →
      walkLength w p = walkLength w q

lemma isClosedPathIndependentS_def (w : V → V → ℝ) : IsClosedPathIndependentS w =
    ∀ ⦃u v : V⦄ (p : (⊤ : SimpleGraph V).Walk u u) (q : (⊤ : SimpleGraph V).Walk v v),
      p.IsCycle → q.IsCycle →
        (let _ := Classical.decEq V; p.support.toFinset = q.support.toFinset) →
        walkLength w p = walkLength w q := rfl

lemma isClosedPathIndependentS_iff [DecidableEq V] (w : V → V → ℝ) : IsClosedPathIndependentS w ↔
    ∀ ⦃u v : V⦄ (p : (⊤ : SimpleGraph V).Walk u u) (q : (⊤ : SimpleGraph V).Walk v v),
      p.IsCycle → q.IsCycle → p.support.toFinset = q.support.toFinset →
        walkLength w p = walkLength w q := by
  simp only [isClosedPathIndependentS_def, Finset.ext_iff, List.mem_toFinset]

private lemma walkLength_eq_sum_dropLast_add_tail {w : V → V → ℝ} {ω : V → ℝ}
    (hw : ∀ i j : V, i ≠ j → w i j = ω i + ω j) {u v : V} (p : (⊤ : SimpleGraph V).Walk u v) :
    walkLength w p = (p.support.dropLast.map ω).sum + (p.support.tail.map ω).sum := by
  rw [walkLength_def, ← SimpleGraph.Walk.map_fst_darts p, ← SimpleGraph.Walk.map_snd_darts p]
  induction p.darts with
  | nil => simp
  | cons d ds ih => simp only [List.map_cons, List.sum_cons, hw _ _ d.adj, ih]; ring

/-- When $w(i, j) = \omega(i) + \omega(j)$ for distinct $i, j$, the weighted length of any closed
walk $p$ equals $2$ times the sum of $\omega$ along `p.support.tail`. -/
theorem walkLength_closed_add_weights {w : V → V → ℝ} {ω : V → ℝ}
    (hw : ∀ i j : V, i ≠ j → w i j = ω i + ω j) {u : V} (p : (⊤ : SimpleGraph V).Walk u u) :
    walkLength w p = 2 * (p.support.tail.map ω).sum := by
  rw [walkLength_eq_sum_dropLast_add_tail hw p,
    (p.tail_support_perm_dropLast_support.map ω).sum_eq]; ring

/-- When $w(i, j) = \omega(i) + \omega(j)$ for distinct $i, j$, the weighted length of a non-nil
walk $p$ from $u$ to $v$ equals $\omega(u) + \omega(v)$ plus $2$ times the interior vertex-weight
sum along `p.support.tail.dropLast`. -/
theorem walkLength_add_weights {w : V → V → ℝ} {ω : V → ℝ}
    (hw : ∀ i j : V, i ≠ j → w i j = ω i + ω j) {u v : V}
    (p : (⊤ : SimpleGraph V).Walk u v) (hp : ¬p.Nil) :
    walkLength w p = ω u + ω v + 2 * (p.support.tail.dropLast.map ω).sum := by
  cases p with
  | nil => exact (hp .nil).elim
  | @cons _ x _ _ q =>
    have hne : q.support ≠ [] := SimpleGraph.Walk.support_ne_nil q
    have hqsum : (q.support.map ω).sum = (q.support.dropLast.map ω).sum + ω v := by
      conv_lhs => rw [← List.dropLast_append_getLast hne, SimpleGraph.Walk.getLast_support q]
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
    rw [walkLength_eq_sum_dropLast_add_tail hw,
      show (SimpleGraph.Walk.cons (G := (⊤ : SimpleGraph V)) ‹_› q).support.dropLast =
        u :: q.support.dropLast from
        (SimpleGraph.Walk.support_cons _ q) ▸ List.dropLast_cons_of_ne_nil hne]
    simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.map_cons, List.sum_cons, hqsum]
    ring

/-- Multiplicity form of `walkLength_add_weights`, summing interior visit counts over $V$. -/
theorem walkLength_add_weights_count [Fintype V] [DecidableEq V] {w : V → V → ℝ} {ω : V → ℝ}
    (hw : ∀ i j : V, i ≠ j → w i j = ω i + ω j) {u v : V}
    (p : (⊤ : SimpleGraph V).Walk u v) (hp : ¬p.Nil) :
    walkLength w p = ω u + ω v + 2 * ∑ a : V, (p.support.tail.dropLast.count a : ℝ) * ω a := by
  rw [walkLength_add_weights hw p hp, sum_list_map_eq_sum_count]

/-- Under $w(i, j) = \omega(i) + \omega(j)$ off the diagonal, the length of any simple cycle $p$
equals $2 \sum_{a \in p.\mathrm{support}} \omega(a)$. -/
theorem walkLength_isCycle_add_weights [DecidableEq V] {w : V → V → ℝ} {ω : V → ℝ}
    (hw : ∀ i j : V, i ≠ j → w i j = ω i + ω j) {u : V}
    (p : (⊤ : SimpleGraph V).Walk u u) (hp : p.IsCycle) :
    walkLength w p = 2 * ∑ a ∈ p.support.toFinset, ω a := by
  have hfin : p.support.tail.toFinset = p.support.toFinset := by
    ext x; simp only [List.mem_toFinset, SimpleGraph.Walk.mem_support_iff]
    exact ⟨Or.inr, fun h ↦ h.elim (fun hx ↦ hx ▸ SimpleGraph.Walk.end_mem_tail_support hp.not_nil)
      id⟩
  rw [walkLength_closed_add_weights hw p, ← hfin, List.sum_toFinset _ hp.support_nodup]

/-- Under $w(i, j) = \omega(i) + \omega(j)$ off the diagonal, every Hamiltonian cycle has weighted
length $2 \sum_{v \in V} \omega(v)$. -/
theorem walkLength_isHamiltonianCycle_add_weights [Fintype V] [DecidableEq V] {w : V → V → ℝ}
    {ω : V → ℝ} (hw : ∀ i j : V, i ≠ j → w i j = ω i + ω j) {u : V}
    (p : (⊤ : SimpleGraph V).Walk u u) (hp : p.IsHamiltonianCycle) :
    walkLength w p = 2 * ∑ v : V, ω v := by
  rw [walkLength_isCycle_add_weights hw p hp.isCycle,
    Finset.eq_univ_iff_forall.mpr fun v ↦ List.mem_toFinset.mpr (hp.mem_support v)]

/-- Additive vertex potentials are uniquely determined by their off-diagonal pairwise sums whenever
$3 \le |V|$. -/
theorem eq_of_add_weights_eq [Fintype V] (hn : 3 ≤ Fintype.card V) {ω₁ ω₂ : V → ℝ}
    (h : ∀ i j : V, i ≠ j → ω₁ i + ω₁ j = ω₂ i + ω₂ j) : ω₁ = ω₂ := by
  ext i; obtain ⟨j, k, hijk⟩ := exists_pair_ne_of_three_le hn i
  obtain ⟨hij, hik, hjk⟩ := (nodup_three_iff i j k).mp hijk
  linarith [h i j hij, h i k hik, h j k hjk]

private lemma fourTuple_of_isClosedPathIndependentS {w : V → V → ℝ}
    (hw : IsSymEdgeField w) (hcpi : IsClosedPathIndependentS w) {a b c d : V}
    (hpair : [a, b, c, d].Nodup) : w a b + w c d = w a c + w b d := by
  classical
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := (nodup_four_iff a b c d).mp hpair
  have hlen := (isClosedPathIndependentS_iff w).mp hcpi
    (completeFourCycle a b c d hab hbc hcd had.symm)
    (completeFourCycle a c b d hac hbc.symm hbd had.symm)
    (isCycle_completeFourCycle a b c d hab hbc hcd had.symm hac hbd)
    (isCycle_completeFourCycle a c b d hac hbc.symm hbd had.symm hab hcd) (by
      rw [support_toFinset_completeFourCycle, support_toFinset_completeFourCycle]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  simp only [walkLength_completeFourCycle, hw.1 c b] at hlen; linarith

private lemma exists_vertexWeights_of_fourTuple [Fintype V] (hn : 4 ≤ Fintype.card V)
    {w : V → V → ℝ} (hw : IsSymEdgeField w)
    (h4 : ∀ a b c d : V, [a, b, c, d].Nodup → w a b + w c d = w a c + w b d) :
    ∃ ω : V → ℝ, ∀ i j : V, i ≠ j → w i j = ω i + ω j := by
  classical
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨v₁, v₂, h012⟩ := exists_pair_ne_of_three_le (by omega) v₀
  obtain ⟨h01, h02, h12⟩ := (nodup_three_iff v₀ v₁ v₂).mp h012
  let ω₀ : ℝ := (1 / 2 : ℝ) * (w v₀ v₁ + w v₀ v₂ - w v₁ v₂)
  refine ⟨fun x ↦ if x = v₀ then ω₀ else w v₀ x - ω₀, fun i j hij ↦ ?_⟩
  by_cases hi0 : i = v₀; · subst hi0; simp [hij.symm]
  by_cases hj0 : j = v₀; · subst hj0; simp [hi0, hw.1]
  have hsw : ∀ a b x, [v₀, x, b, a].Nodup → w v₀ x + w a b = w v₀ b + w a x := fun a b x h ↦ by
    have := h4 v₀ x b a h; rw [hw.1 b a, hw.1 x a] at this; exact this
  have hv1 : ∀ x, x ≠ v₀ → x ≠ v₁ → x ≠ v₂ → w v₀ x + w v₁ v₂ = w v₀ v₂ + w v₁ x :=
    fun x hx0 hx1 hx2 ↦ hsw v₁ v₂ x
      ((nodup_four_iff _ _ _ _).mpr ⟨hx0.symm, h02, h01, hx2, hx1, h12.symm⟩)
  have hv2 : ∀ x, x ≠ v₀ → x ≠ v₁ → x ≠ v₂ → w v₀ x + w v₁ v₂ = w v₀ v₁ + w v₂ x :=
    fun x hx0 hx1 hx2 ↦ by
      rw [hw.1 v₁ v₂]
      exact hsw v₂ v₁ x ((nodup_four_iff _ _ _ _).mpr ⟨hx0.symm, h01, h02, hx1, hx2, h12⟩)
  simp only [hi0, hj0, ↓reduceIte, ω₀]
  by_cases hi1 : i = v₁
  · by_cases hj2 : j = v₂; · rw [hi1, hj2]; ring
    · rw [hi1]; linarith [hv1 j hj0 (fun h ↦ hij (hi1.trans h.symm)) hj2]
  by_cases hi2 : i = v₂
  · by_cases hj1 : j = v₁; · rw [hi2, hj1, hw.1 v₂ v₁]; ring
    · rw [hi2]; linarith [hv2 j hj0 hj1 (fun h ↦ hij (hi2.trans h.symm))]
  by_cases hj1 : j = v₁; · rw [hj1, hw.1 i v₁]; linarith [hv1 i hi0 hi1 hi2]
  by_cases hj2 : j = v₂; · rw [hj2, hw.1 i v₂]; linarith [hv2 i hi0 hi1 hi2]
  have h2 := h4 v₀ v₁ j i ((nodup_four_iff _ _ _ _).mpr
    ⟨h01, Ne.symm hj0, Ne.symm hi0, fun h ↦ hj1 h.symm, fun h ↦ hi1 h.symm, hij.symm⟩)
  rw [hw.1 j i] at h2; linarith [hv1 i hi0 hi1 hi2]

/-- Every symmetrically closed-path independent symmetric edge field on $4 \le |V|$ vertices admits
vertex weights $\omega : V \to \mathbb{R}$ with $w(i, j) = \omega(i) + \omega(j)$ for $i \ne j$. -/
theorem exists_vertexWeights_of_isClosedPathIndependentS [Fintype V] (hn : 4 ≤ Fintype.card V)
    {w : V → V → ℝ} (hw : IsSymEdgeField w) (hcpi : IsClosedPathIndependentS w) :
    ∃ ω : V → ℝ, ∀ i j : V, i ≠ j → w i j = ω i + ω j := exists_vertexWeights_of_fourTuple hn hw
    fun _ _ _ _ h ↦ fourTuple_of_isClosedPathIndependentS hw hcpi h

/-- For $4 \le |V|$ and symmetric zero-diagonal $w$, symmetric closed-path independence holds if
and only if $w$ arises from additive vertex weights off the diagonal. -/
theorem isClosedPathIndependentS_iff_exists_vertexWeights [Fintype V] (hn : 4 ≤ Fintype.card V)
    {w : V → V → ℝ} (hw : IsSymEdgeField w) :
    IsClosedPathIndependentS w ↔ ∃ ω : V → ℝ, ∀ i j : V, i ≠ j → w i j = ω i + ω j := by
  refine ⟨exists_vertexWeights_of_isClosedPathIndependentS hn hw, fun ⟨ω, hω⟩ ↦ ?_⟩
  classical
  rw [isClosedPathIndependentS_iff]; intro u v p q hp hq hsupp
  rw [walkLength_isCycle_add_weights hω p hp, walkLength_isCycle_add_weights hω q hq, hsupp]

/-- For $4 \le |V|$ and symmetric zero-diagonal $w$, symmetric closed-path independence is
equivalent to the four-vertex identity $w(a, b) + w(c, d) = w(a, c) + w(b, d)$ on distinct
quadruples. -/
theorem isClosedPathIndependentS_iff_fourTuple [Fintype V] (hn : 4 ≤ Fintype.card V)
    {w : V → V → ℝ} (hw : IsSymEdgeField w) : IsClosedPathIndependentS w ↔
      ∀ a b c d : V, [a, b, c, d].Nodup → w a b + w c d = w a c + w b d :=
  ⟨fun h _ _ _ _ hpair ↦ fourTuple_of_isClosedPathIndependentS hw h hpair, fun h4 ↦
    (isClosedPathIndependentS_iff_exists_vertexWeights hn hw).mpr
      (exists_vertexWeights_of_fourTuple hn hw h4)⟩

/-- Existence and uniqueness of additive vertex weights for a symmetrically closed-path independent
symmetric edge field when $4 \le |V|$. -/
theorem existsUnique_vertexWeights_of_isClosedPathIndependentS [Fintype V]
    (hn : 4 ≤ Fintype.card V) {w : V → V → ℝ} (hw : IsSymEdgeField w)
    (hcpi : IsClosedPathIndependentS w) :
    ∃! ω : V → ℝ, ∀ i j : V, i ≠ j → w i j = ω i + ω j := by
  obtain ⟨ω, hω⟩ := exists_vertexWeights_of_isClosedPathIndependentS hn hw hcpi
  exact ⟨ω, hω, fun ω' hω' ↦ eq_of_add_weights_eq (by omega) fun i j hij ↦ by
    rw [← hω' i j hij, ← hω i j hij]⟩

end SymmetricCPI

/-! ### The Subspace $\mathbb{CPI}_S^n$ and Star Basis -/

section CpiSubmoduleS
variable {V : Type*}

/-- Subspace $\mathbb{CPI}_S^n \le \mathbb{G}_S^n$ of symmetric zero-diagonal edge fields generated
by additive vertex weights $p(i, j) = \omega(i) + \omega(j)$ for $i \ne j$. -/
@[expose] def cpiSubmoduleS (V : Type*) : Submodule ℝ (EuclideanSpace ℝ (V × V)) where
  carrier := {p | p ∈ symEdgeSubmodule V ∧ ∃ ω : V → ℝ, ∀ i j : V, i ≠ j → p (i, j) = ω i + ω j}
  zero_mem' := ⟨Submodule.zero_mem _, 0, fun _ _ _ ↦ by simp⟩
  add_mem' := fun ⟨hp, ω₁, h₁⟩ ⟨hq, ω₂, h₂⟩ ↦ ⟨Submodule.add_mem _ hp hq, ω₁ + ω₂,
    fun i j hij ↦ by simp only [PiLp.add_apply, Pi.add_apply, h₁ i j hij, h₂ i j hij]; ring⟩
  smul_mem' := fun c _ ⟨hp, ω, hω⟩ ↦ ⟨Submodule.smul_mem _ c hp, c • ω,
    fun i j hij ↦ by simp only [PiLp.smul_apply, smul_eq_mul, Pi.smul_apply, hω i j hij]; ring⟩

lemma cpiSubmoduleS_def : (cpiSubmoduleS V : Set (EuclideanSpace ℝ (V × V))) =
    {p | p ∈ symEdgeSubmodule V ∧ ∃ ω : V → ℝ, ∀ i j : V, i ≠ j → p (i, j) = ω i + ω j} := rfl

@[simp, grind =] lemma mem_cpiSubmoduleS_iff {p : EuclideanSpace ℝ (V × V)} :
    p ∈ cpiSubmoduleS V ↔
      p ∈ symEdgeSubmodule V ∧ ∃ ω : V → ℝ, ∀ i j : V, i ≠ j → p (i, j) = ω i + ω j := Iff.rfl

lemma cpiSubmoduleS_le_symEdgeSubmodule : cpiSubmoduleS V ≤ symEdgeSubmodule V := fun _ hp ↦ hp.1

/-- For $4 \le |V|$, a symmetric edge field lies in `cpiSubmoduleS V` if and only if it satisfies
`IsClosedPathIndependentS`. -/
theorem mem_cpiSubmoduleS_iff_isClosedPathIndependentS [Fintype V] (hn : 4 ≤ Fintype.card V)
    {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ symEdgeSubmodule V) :
    p ∈ cpiSubmoduleS V ↔ IsClosedPathIndependentS (fun i j ↦ p (i, j)) := by
  rw [mem_cpiSubmoduleS_iff, and_iff_right hp,
    isClosedPathIndependentS_iff_exists_vertexWeights hn (isSymEdgeField_curry_of_mem hp)]

/-- The star basis function $\mathbf{B}_j^n$ assigning weight $1$ to every non-loop edge incident
to vertex $j$ and $0$ elsewhere. -/
@[expose] noncomputable def starBasisFunS (j a b : V) : ℝ := by
  classical exact if a = b then 0 else if a = j ∨ b = j then 1 else 0

lemma starBasisFunS_def (j a b : V) : starBasisFunS j a b =
    by classical exact if a = b then 0 else if a = j ∨ b = j then 1 else 0 := rfl

lemma starBasisFunS_eq_ite [DecidableEq V] (j a b : V) :
    starBasisFunS j a b = if a = b then 0 else if a = j ∨ b = j then 1 else 0 := by
  classical
  rw [starBasisFunS_def]; convert rfl

lemma starBasisFunS_eq_add (j : V) {a b : V} (hab : a ≠ b) : starBasisFunS j a b =
    (by classical exact (if a = j then (1 : ℝ) else 0) + (if b = j then 1 else 0)) := by
  classical
  rw [starBasisFunS_eq_ite]
  by_cases ha : a = j; · subst ha; simp [hab, hab.symm]
  by_cases hb : b = j; · subst hb; simp [hab]
  simp [hab, ha, hb]

lemma isSymEdgeField_starBasisFunS (j : V) : IsSymEdgeField (starBasisFunS j) := by
  classical
  refine ⟨fun a b ↦ ?_, fun a ↦ by simp [starBasisFunS_eq_ite]⟩
  simp only [starBasisFunS_eq_ite]
  by_cases hab : a = b; · subst hab; simp
  · have hba : b ≠ a := Ne.symm hab; simp [hab, hba, or_comm]

lemma sum_smul_starBasisFunS [Fintype V] (ω : V → ℝ) {a b : V} (hab : a ≠ b) :
    ∑ j : V, ω j * starBasisFunS j a b = ω a + ω b := by
  classical
  have hterm : ∀ j : V, ω j * starBasisFunS j a b =
      (if a = j then ω j else 0) + (if b = j then ω j else 0) :=
    fun j ↦ by rw [starBasisFunS_eq_add j hab]; split_ifs <;> ring
  simp [hterm, Finset.sum_add_distrib]

/-- The star basis vector $\mathbf{B}_j^n$ viewed as an element of `cpiSubmoduleS V`. -/
@[expose] noncomputable def starBasisVecS (j : V) : cpiSubmoduleS V := by
  classical
  exact ⟨edgeVec (starBasisFunS j),
    ⟨edgeVec_mem_symEdgeSubmodule (isSymEdgeField_starBasisFunS j),
      fun v ↦ if v = j then 1 else 0, fun a b hab ↦ by
        simpa [edgeVec_apply, eq_comm] using starBasisFunS_eq_add j hab⟩⟩

lemma starBasisVecS_def (j : V) :
    (starBasisVecS j : EuclideanSpace ℝ (V × V)) = edgeVec (starBasisFunS j) := rfl

@[simp, grind =] lemma starBasisVecS_apply (j a b : V) :
    (starBasisVecS j : EuclideanSpace ℝ (V × V)) (a, b) = starBasisFunS j a b := rfl

/-- Linear independence of the star family $\{\mathbf{B}_j^n\}_{j \in V}$ when $3 \le |V|$. -/
theorem linearIndependent_starBasisVecS [Fintype V] (hn : 3 ≤ Fintype.card V) :
    LinearIndependent ℝ (starBasisVecS (V := V)) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hzero : (fun _ : V ↦ (0 : ℝ)) = c := by
    refine eq_of_add_weights_eq hn fun a b hab ↦ ?_
    have hpt := congrArg (fun x : cpiSubmoduleS V ↦ (x : EuclideanSpace ℝ (V × V)) (a, b)) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero,
      PiLp.zero_apply] at hpt
    rw [coe_sum_apply c (fun j ↦ (starBasisVecS j : EuclideanSpace ℝ (V × V))) a b] at hpt
    simp_rw [starBasisVecS_apply] at hpt; rw [sum_smul_starBasisFunS c hab] at hpt; linarith
  exact fun j ↦ (congrFun hzero j).symm

/-- The star vectors $\{\mathbf{B}_j^n\}_{j \in V}$ span `cpiSubmoduleS V` on any finite vertex
type. -/
theorem span_starBasisVecS_eq_top [Finite V] :
    Submodule.span ℝ (Set.range (starBasisVecS (V := V))) = ⊤ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [eq_top_iff]; intro p _; obtain ⟨hp_sym, ω, hω⟩ := p.2
  have hrep : p = ∑ j : V, ω j • starBasisVecS j := by
    ext ⟨a, b⟩; rw [Submodule.coe_sum]
    change _ = (∑ j : V, ω j • (starBasisVecS j : EuclideanSpace ℝ (V × V))) (a, b)
    rw [coe_sum_apply]; simp_rw [starBasisVecS_apply]
    by_cases hab : a = b; · subst hab; simp [hp_sym.2 a, starBasisFunS_eq_ite]
    · rw [hω a b hab, sum_smul_starBasisFunS ω hab]
  rw [hrep]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Explicit star basis $\{\mathbf{B}_j^n\}_{j \in V}$ of `cpiSubmoduleS V` when $3 \le |V|$. -/
noncomputable def starBasisS [Fintype V] (hn : 3 ≤ Fintype.card V) :
    Module.Basis V ℝ (cpiSubmoduleS V) :=
  Module.Basis.mk (linearIndependent_starBasisVecS hn) span_starBasisVecS_eq_top.ge

@[simp] lemma starBasisS_apply [Fintype V] (hn : 3 ≤ Fintype.card V) (j : V) :
    starBasisS hn j = starBasisVecS j := by rw [starBasisS, Module.Basis.coe_mk]

/-- Dimension formula $\dim(\mathbb{CPI}_S^n) = |V|$ for $3 \le |V|$. -/
theorem finrank_cpiSubmoduleS [Fintype V] (hn : 3 ≤ Fintype.card V) :
    Module.finrank ℝ (cpiSubmoduleS V) = Fintype.card V :=
  Module.finrank_eq_card_basis (starBasisS hn)

end CpiSubmoduleS

end Papers.arxiv_2204_11987
