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

public import Papers.arxiv_2204_11987.AsymmetricDecomposition
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Hamiltonian Cycles, Sources, Sinks, and Incomplete Graphs in $\mathbb{G}_A^n$

This module formalizes source and sink properties across $\mathbb{G}_A^n$, $\mathbb{ST}_A^n$, and
$\mathbb{C}_A^n$, arc-sign properties of extremal Hamiltonian cycles in $\mathbb{C}_A^n$ (proving
$n = 4$ and an explicit $n = 5$ counterexample), and walk-length reductions for incomplete
skew-symmetric graphs from Sections 2.3–2.4 of Donald Saari, *Inherent Symmetries of graphs,
paths, and Traveling Salesperson Problems* (`arXiv:2204.11987v1`, under standard Lean axioms).

## Main declarations

- **Sources and sinks**: `IsStrictPosSource`, `IsStrictPosSink`, `IsStrictNegSource`,
  `IsStrictNegSink`, `IsPosSource`, `IsPosSink`, `IsNegSource`, `IsNegSink`,
  `exists_pos_and_neg_of_mem_cyclicSubmoduleA`, `not_isPosSource_of_mem_cyclicSubmoduleA`,
  `not_isPosSink_of_mem_cyclicSubmoduleA`, `not_isNegSource_of_mem_cyclicSubmoduleA`,
  `not_isNegSink_of_mem_cyclicSubmoduleA`, `not_isStrictPosSource_of_mem_cyclicSubmoduleA`,
  `exists_strictSource_and_sink_in_skewEdgeSubmodule`,
  `exists_nontrivial_cyclic_strictSource_and_sink_in_skewEdgeSubmodule`,
  `existsUnique_strictSource_and_sink_of_mem_stronglyTransitive`.
- **Extremal Hamiltonian cycles in $\mathbb{C}_A^n$**:
  `nonneg_darts_of_longest_hamiltonian_cyclicSubmoduleA_card_four`,
  `nonpos_darts_of_shortest_hamiltonian_cyclicSubmoduleA_card_four`, `counterexampleCyclicA5`,
  `thm4IsGood_n5_counterexample`.
- **Incomplete skew-symmetric graphs**: `zeroCompletionA`, `zeroCompletionA_apply_of_adj`,
  `zeroCompletionA_mem_skewEdgeSubmodule`, `walkLength_closed_incompleteA`,
  `walkLength_incompleteA`.

## Source correspondence

Corresponding results in `main.tex` (`arXiv:2204.11987v1`):
-  (L864–865, proof L2582–2586):
  `nonneg_darts_of_longest_hamiltonian_cyclicSubmoduleA_card_four`,
  `nonpos_darts_of_shortest_hamiltonian_cyclicSubmoduleA_card_four`,
  `not_isPosSource_of_mem_cyclicSubmoduleA`, `not_isPosSink_of_mem_cyclicSubmoduleA`,
  `not_isStrictPosSource_of_mem_cyclicSubmoduleA`, `not_isStrictPosSink_of_mem_cyclicSubmoduleA`,
  `exists_strictSource_and_sink_in_skewEdgeSubmodule`,
  `exists_nontrivial_cyclic_strictSource_and_sink_in_skewEdgeSubmodule`,
  `existsUnique_strictSource_and_sink_of_mem_stronglyTransitive`.
-  (L1018–1022): `zeroCompletionA`,
  `zeroCompletionA_mem_skewEdgeSubmodule`, `walkLength_closed_incompleteA`,
  `walkLength_incompleteA`.

## Formalization Notes

 (L864–865, proof L2586) states that for $n = 4, 5$, the longest and
shortest Hamiltonian tours in $\mathcal{G}^n_{A, \mathrm{cyclic}} \in \mathbb{C}_A^n$ have all
nonnegative and all nonpositive arc costs, respectively. This holds for $n = 4$, whereas for
$n = 5$ the off-diagonally nonzero cyclic graph `counterexampleCyclicA5` in
`cyclicSubmoduleA (Fin 5)` has maximum Hamiltonian tour length $13$ (and minimum $-13$), and every
Hamiltonian cycle attaining $13$ (respectively, $-13$) traverses a strictly negative
(respectively, strictly positive) arc (`thm4IsGood_n5_counterexample`).
-/

public section
namespace Papers.arxiv_2204_11987
open WeightedGraph

/-! ### Sources and Sinks in $\mathbb{G}_A^n$, $\mathbb{ST}_A^n$, and $\mathbb{C}_A^n$ -/

section SourceSinkDefs
variable {V : Type*}

/-- Vertex `v` is a strict positive source for `w` if `0 < w v k` for every `k ≠ v`. -/
@[expose] def IsStrictPosSource (w : V → V → ℝ) (v : V) : Prop := ∀ k : V, k ≠ v → 0 < w v k
lemma isStrictPosSource_def (w : V → V → ℝ) (v : V) :
    IsStrictPosSource w v = ∀ k : V, k ≠ v → 0 < w v k := rfl
@[simp] lemma isStrictPosSource_iff (w : V → V → ℝ) (v : V) :
    IsStrictPosSource w v ↔ ∀ k : V, k ≠ v → 0 < w v k := Iff.rfl
/-- Vertex `v` is a strict positive sink for `w` if `0 < w k v` for every `k ≠ v`. -/
@[expose] def IsStrictPosSink (w : V → V → ℝ) (v : V) : Prop := ∀ k : V, k ≠ v → 0 < w k v
lemma isStrictPosSink_def (w : V → V → ℝ) (v : V) :
    IsStrictPosSink w v = ∀ k : V, k ≠ v → 0 < w k v := rfl
@[simp] lemma isStrictPosSink_iff (w : V → V → ℝ) (v : V) :
    IsStrictPosSink w v ↔ ∀ k : V, k ≠ v → 0 < w k v := Iff.rfl
/-- Vertex `v` is a strict negative source for `w` if `w v k < 0` for every `k ≠ v`. -/
@[expose] def IsStrictNegSource (w : V → V → ℝ) (v : V) : Prop := ∀ k : V, k ≠ v → w v k < 0
lemma isStrictNegSource_def (w : V → V → ℝ) (v : V) :
    IsStrictNegSource w v = ∀ k : V, k ≠ v → w v k < 0 := rfl
@[simp] lemma isStrictNegSource_iff (w : V → V → ℝ) (v : V) :
    IsStrictNegSource w v ↔ ∀ k : V, k ≠ v → w v k < 0 := Iff.rfl
/-- Vertex `v` is a strict negative sink for `w` if `w k v < 0` for every `k ≠ v`. -/
@[expose] def IsStrictNegSink (w : V → V → ℝ) (v : V) : Prop := ∀ k : V, k ≠ v → w k v < 0
lemma isStrictNegSink_def (w : V → V → ℝ) (v : V) :
    IsStrictNegSink w v = ∀ k : V, k ≠ v → w k v < 0 := rfl
@[simp] lemma isStrictNegSink_iff (w : V → V → ℝ) (v : V) :
    IsStrictNegSink w v ↔ ∀ k : V, k ≠ v → w k v < 0 := Iff.rfl
/-- Vertex `v` is a nontrivial nonnegative source for `w` if all outgoing arcs `w v k` (`k ≠ v`)
are nonnegative and at least one is nonzero. -/
@[expose] def IsPosSource (w : V → V → ℝ) (v : V) : Prop :=
  (∃ k : V, k ≠ v ∧ w v k ≠ 0) ∧ ∀ k : V, k ≠ v → 0 ≤ w v k
lemma isPosSource_def (w : V → V → ℝ) (v : V) :
    IsPosSource w v = ((∃ k : V, k ≠ v ∧ w v k ≠ 0) ∧ ∀ k : V, k ≠ v → 0 ≤ w v k) := rfl
@[simp] lemma isPosSource_iff (w : V → V → ℝ) (v : V) :
    IsPosSource w v ↔ (∃ k : V, k ≠ v ∧ w v k ≠ 0) ∧ ∀ k : V, k ≠ v → 0 ≤ w v k := Iff.rfl
/-- Vertex `v` is a nontrivial nonnegative sink for `w` if all incoming arcs `w k v` (`k ≠ v`)
are nonnegative and at least one is nonzero. -/
@[expose] def IsPosSink (w : V → V → ℝ) (v : V) : Prop :=
  (∃ k : V, k ≠ v ∧ w k v ≠ 0) ∧ ∀ k : V, k ≠ v → 0 ≤ w k v
lemma isPosSink_def (w : V → V → ℝ) (v : V) :
    IsPosSink w v = ((∃ k : V, k ≠ v ∧ w k v ≠ 0) ∧ ∀ k : V, k ≠ v → 0 ≤ w k v) := rfl
@[simp] lemma isPosSink_iff (w : V → V → ℝ) (v : V) :
    IsPosSink w v ↔ (∃ k : V, k ≠ v ∧ w k v ≠ 0) ∧ ∀ k : V, k ≠ v → 0 ≤ w k v := Iff.rfl
/-- Vertex `v` is a nontrivial nonpositive source for `w` if all outgoing arcs `w v k` (`k ≠ v`)
are nonpositive and at least one is nonzero. -/
@[expose] def IsNegSource (w : V → V → ℝ) (v : V) : Prop :=
  (∃ k : V, k ≠ v ∧ w v k ≠ 0) ∧ ∀ k : V, k ≠ v → w v k ≤ 0
lemma isNegSource_def (w : V → V → ℝ) (v : V) :
    IsNegSource w v = ((∃ k : V, k ≠ v ∧ w v k ≠ 0) ∧ ∀ k : V, k ≠ v → w v k ≤ 0) := rfl
@[simp] lemma isNegSource_iff (w : V → V → ℝ) (v : V) :
    IsNegSource w v ↔ (∃ k : V, k ≠ v ∧ w v k ≠ 0) ∧ ∀ k : V, k ≠ v → w v k ≤ 0 := Iff.rfl
/-- Vertex `v` is a nontrivial nonpositive sink for `w` if all incoming arcs `w k v` (`k ≠ v`)
are nonpositive and at least one is nonzero. -/
@[expose] def IsNegSink (w : V → V → ℝ) (v : V) : Prop :=
  (∃ k : V, k ≠ v ∧ w k v ≠ 0) ∧ ∀ k : V, k ≠ v → w k v ≤ 0
lemma isNegSink_def (w : V → V → ℝ) (v : V) :
    IsNegSink w v = ((∃ k : V, k ≠ v ∧ w k v ≠ 0) ∧ ∀ k : V, k ≠ v → w k v ≤ 0) := rfl
@[simp] lemma isNegSink_iff (w : V → V → ℝ) (v : V) :
    IsNegSink w v ↔ (∃ k : V, k ≠ v ∧ w k v ≠ 0) ∧ ∀ k : V, k ≠ v → w k v ≤ 0 := Iff.rfl

/-- Skew-symmetry exchanges strict positive sinks and strict negative sources. -/
theorem isStrictPosSink_iff_isStrictNegSource {w : V → V → ℝ} (hw : IsSkewEdgeField w) (v : V) :
    IsStrictPosSink w v ↔ IsStrictNegSource w v := by
  refine ⟨fun h k hkv ↦ ?_, fun h k hkv ↦ ?_⟩ <;> linarith [h k hkv, hw k v]
/-- Skew-symmetry exchanges strict positive sources and strict negative sinks. -/
theorem isStrictPosSource_iff_isStrictNegSink {w : V → V → ℝ} (hw : IsSkewEdgeField w) (v : V) :
    IsStrictPosSource w v ↔ IsStrictNegSink w v := by
  refine ⟨fun h k hkv ↦ ?_, fun h k hkv ↦ ?_⟩ <;> linarith [h k hkv, hw v k]
/-- Skew-symmetry exchanges nontrivial nonnegative sinks and nontrivial nonpositive sources. -/
theorem isPosSink_iff_isNegSource {w : V → V → ℝ} (hw : IsSkewEdgeField w) (v : V) :
    IsPosSink w v ↔ IsNegSource w v :=
  ⟨fun ⟨⟨k, hkv, hne⟩, hle⟩ ↦ ⟨⟨k, hkv, fun h0 ↦ hne (by rw [hw k v, h0, neg_zero])⟩,
      fun j hjv ↦ by linarith [hle j hjv, hw j v]⟩,
    fun ⟨⟨k, hkv, hne⟩, hle⟩ ↦ ⟨⟨k, hkv, fun h0 ↦ hne (by rw [hw v k, h0, neg_zero])⟩,
      fun j hjv ↦ by linarith [hle j hjv, hw j v]⟩⟩
/-- Skew-symmetry exchanges nontrivial nonnegative sources and nontrivial nonpositive sinks. -/
theorem isPosSource_iff_isNegSink {w : V → V → ℝ} (hw : IsSkewEdgeField w) (v : V) :
    IsPosSource w v ↔ IsNegSink w v :=
  ⟨fun ⟨⟨k, hkv, hne⟩, hle⟩ ↦ ⟨⟨k, hkv, fun h0 ↦ hne (by rw [hw v k, h0, neg_zero])⟩,
      fun j hjv ↦ by linarith [hle j hjv, hw v j]⟩,
    fun ⟨⟨k, hkv, hne⟩, hle⟩ ↦ ⟨⟨k, hkv, fun h0 ↦ hne (by rw [hw k v, h0, neg_zero])⟩,
      fun j hjv ↦ by linarith [hle j hjv, hw v j]⟩⟩

private lemma isStrictPosSource_unique_of_isSkew {w : V → V → ℝ} (hw : IsSkewEdgeField w)
    {u₁ u₂ : V} (h₁ : IsStrictPosSource w u₁) (h₂ : IsStrictPosSource w u₂) : u₁ = u₂ := by
  by_contra hne; linarith [h₁ u₂ (Ne.symm hne), h₂ u₁ hne, hw u₁ u₂]
private lemma isStrictPosSink_unique_of_isSkew {w : V → V → ℝ} (hw : IsSkewEdgeField w)
    {u₁ u₂ : V} (h₁ : IsStrictPosSink w u₁) (h₂ : IsStrictPosSink w u₂) : u₁ = u₂ := by
  by_contra hne; linarith [h₁ u₂ (Ne.symm hne), h₂ u₁ hne, hw u₁ u₂]
end SourceSinkDefs

section SourceSinkResults
variable {V : Type*} [Fintype V]

private lemma sum_row_eq_zero_of_mem_cyclicSubmoduleA {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ cyclicSubmoduleA V) (v : V) : ∑ k : V, p (v, k) = 0 := by
  have hb := bordaScoreA_eq_zero_of_mem_cyclicSubmoduleA hp v; rw [bordaScoreA_def] at hb
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero V _ ⟨v⟩)
  exact (mul_eq_zero.mp hb).resolve_left (one_div_ne_zero hn)

/-- Any vertex `v` of `p ∈ cyclicSubmoduleA V` with at least one nonzero incident arc has both a
strictly positive outgoing arc and a strictly negative outgoing arc. -/
theorem exists_pos_and_neg_of_mem_cyclicSubmoduleA {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ cyclicSubmoduleA V) {v : V} (hne : ∃ k : V, p (v, k) ≠ 0) :
    (∃ k : V, k ≠ v ∧ 0 < p (v, k)) ∧ (∃ k : V, k ≠ v ∧ p (v, k) < 0) := by
  have hsum := sum_row_eq_zero_of_mem_cyclicSubmoduleA hp v
  have hdiag := mem_skewEdgeSubmodule_diag_eq_zero hp.2 v; obtain ⟨k₀, hk₀⟩ := hne
  refine ⟨?_, ?_⟩ <;> by_contra hno <;> push Not at hno
  · have hnn : ∀ k ∈ (Finset.univ : Finset V), 0 ≤ -p (v, k) := fun k _ ↦ by
      by_cases hkv : k = v; · subst hkv; simp [hdiag]
      · linarith [hno k hkv]
    exact hk₀ (neg_eq_zero.mp (((Finset.sum_eq_zero_iff_of_nonneg hnn).mp
      (by rw [Finset.sum_neg_distrib, hsum, neg_zero])) k₀ (Finset.mem_univ k₀)))
  · have hnn : ∀ k ∈ (Finset.univ : Finset V), 0 ≤ p (v, k) := fun k _ ↦ by
      by_cases hkv : k = v; · subst hkv; simp [hdiag]
      · exact hno k hkv
    exact hk₀ ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum k₀ (Finset.mem_univ k₀))

/-- No element of `cyclicSubmoduleA V` admits a nontrivial nonnegative source. -/
theorem not_isPosSource_of_mem_cyclicSubmoduleA {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ cyclicSubmoduleA V) (v : V) : ¬IsPosSource (fun a b ↦ p (a, b)) v := by
  rintro ⟨⟨k₀, _, hk₀⟩, hle⟩
  obtain ⟨_, k, hkv, hneg⟩ := exists_pos_and_neg_of_mem_cyclicSubmoduleA hp ⟨k₀, hk₀⟩
  linarith [hle k hkv]
/-- No element of `cyclicSubmoduleA V` admits a nontrivial nonpositive source. -/
theorem not_isNegSource_of_mem_cyclicSubmoduleA {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ cyclicSubmoduleA V) (v : V) : ¬IsNegSource (fun a b ↦ p (a, b)) v := by
  rintro ⟨⟨k₀, _, hk₀⟩, hle⟩
  obtain ⟨⟨k, hkv, hpos⟩, _⟩ := exists_pos_and_neg_of_mem_cyclicSubmoduleA hp ⟨k₀, hk₀⟩
  linarith [hle k hkv]
/-- No element of `cyclicSubmoduleA V` admits a nontrivial nonnegative sink. -/
theorem not_isPosSink_of_mem_cyclicSubmoduleA {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ cyclicSubmoduleA V) (v : V) : ¬IsPosSink (fun a b ↦ p (a, b)) v :=
  (isPosSink_iff_isNegSource (isSkewEdgeField_curry_of_mem hp.2) v).mp.mt
    (not_isNegSource_of_mem_cyclicSubmoduleA hp v)
/-- No element of `cyclicSubmoduleA V` admits a nontrivial nonpositive sink. -/
theorem not_isNegSink_of_mem_cyclicSubmoduleA {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ cyclicSubmoduleA V) (v : V) : ¬IsNegSink (fun a b ↦ p (a, b)) v :=
  (isPosSource_iff_isNegSink (isSkewEdgeField_curry_of_mem hp.2) v).mpr.mt
    (not_isPosSource_of_mem_cyclicSubmoduleA hp v)
/-- For `2 ≤ Fintype.card V`, no element of `cyclicSubmoduleA V` has a strict positive source. -/
theorem not_isStrictPosSource_of_mem_cyclicSubmoduleA (hcard : 2 ≤ Fintype.card V)
    {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ cyclicSubmoduleA V) (v : V) :
    ¬IsStrictPosSource (fun a b ↦ p (a, b)) v := fun h ↦
  let ⟨k, hkv⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
  not_isPosSource_of_mem_cyclicSubmoduleA hp v ⟨⟨k, hkv, (h k hkv).ne'⟩, fun j hjv ↦ (h j hjv).le⟩
/-- For `2 ≤ Fintype.card V`, no element of `cyclicSubmoduleA V` has a strict positive sink. -/
theorem not_isStrictPosSink_of_mem_cyclicSubmoduleA (hcard : 2 ≤ Fintype.card V)
    {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ cyclicSubmoduleA V) (v : V) :
    ¬IsStrictPosSink (fun a b ↦ p (a, b)) v := fun h ↦
  let ⟨k, hkv⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
  not_isPosSink_of_mem_cyclicSubmoduleA hp v ⟨⟨k, hkv, (h k hkv).ne'⟩, fun j hjv ↦ (h j hjv).le⟩
/-- For `2 ≤ Fintype.card V`, no element of `cyclicSubmoduleA V` has a strict negative source. -/
theorem not_isStrictNegSource_of_mem_cyclicSubmoduleA (hcard : 2 ≤ Fintype.card V)
    {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ cyclicSubmoduleA V) (v : V) :
    ¬IsStrictNegSource (fun a b ↦ p (a, b)) v :=
  (isStrictPosSink_iff_isStrictNegSource (isSkewEdgeField_curry_of_mem hp.2) v).mpr.mt
    (not_isStrictPosSink_of_mem_cyclicSubmoduleA hcard hp v)
/-- For `2 ≤ Fintype.card V`, no element of `cyclicSubmoduleA V` has a strict negative sink. -/
theorem not_isStrictNegSink_of_mem_cyclicSubmoduleA (hcard : 2 ≤ Fintype.card V)
    {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ cyclicSubmoduleA V) (v : V) :
    ¬IsStrictNegSink (fun a b ↦ p (a, b)) v :=
  (isStrictPosSource_iff_isStrictNegSink (isSkewEdgeField_curry_of_mem hp.2) v).mpr.mt
    (not_isStrictPosSource_of_mem_cyclicSubmoduleA hcard hp v)

private lemma finEquiv_endpoints (hcard : 2 ≤ Fintype.card V) (e : V ≃ Fin (Fintype.card V)) :
    e.symm ⟨0, by omega⟩ ≠ e.symm ⟨Fintype.card V - 1, by omega⟩ ∧
      (∀ k : V, k ≠ e.symm ⟨0, by omega⟩ → (1 : ℝ) ≤ ((e k : ℕ) : ℝ)) ∧
      (∀ k : V, k ≠ e.symm ⟨Fintype.card V - 1, by omega⟩ →
        ((e k : ℕ) : ℝ) + 1 ≤ ((Fintype.card V - 1 : ℕ) : ℝ)) := by
  refine ⟨fun h ↦ ?_, fun k hku ↦ ?_, fun k hkv ↦ ?_⟩
  · have hv := congrArg (fun x : Fin _ ↦ x.1) ((e.apply_symm_apply _).symm.trans
      ((congrArg e h).trans (e.apply_symm_apply _))); dsimp only at hv; omega
  · exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hku <| e.injective <| by
      rw [e.apply_symm_apply]; exact Fin.ext h0
  · have hkn : (e k).1 ≠ Fintype.card V - 1 := fun hn1 ↦ hkv <| e.injective <| by
      rw [e.apply_symm_apply]; exact Fin.ext hn1
    exact_mod_cast (show (e k).1 + 1 ≤ Fintype.card V - 1 by have := (e k).2; omega)

/-- For `2 ≤ Fintype.card V`, `skewEdgeSubmodule V` contains an element with both a strict
positive source (strict negative sink) and a distinct strict positive sink (strict negative
source). -/
theorem exists_strictSource_and_sink_in_skewEdgeSubmodule (hcard : 2 ≤ Fintype.card V) :
    ∃ (p : EuclideanSpace ℝ (V × V)) (u v : V), p ∈ skewEdgeSubmodule V ∧ u ≠ v ∧
      IsStrictPosSource (fun a b ↦ p (a, b)) u ∧ IsStrictPosSink (fun a b ↦ p (a, b)) v ∧
      IsStrictNegSink (fun a b ↦ p (a, b)) u ∧ IsStrictNegSource (fun a b ↦ p (a, b)) v := by
  let e := Fintype.equivFin V; obtain ⟨huv, hk_ge1, hk_le⟩ := finEquiv_endpoints hcard e
  let p : EuclideanSpace ℝ (V × V) := edgeVec fun i j ↦ ((e j : ℕ) : ℝ) - ((e i : ℕ) : ℝ)
  have hp : p ∈ skewEdgeSubmodule V := edgeVec_mem_skewEdgeSubmodule fun _ _ ↦ by ring
  let u : V := e.symm ⟨0, by omega⟩; let v : V := e.symm ⟨Fintype.card V - 1, by omega⟩
  have hsrc : IsStrictPosSource (fun a b ↦ p (a, b)) u := fun k hku ↦ by
    have hs : p (u, k) = ((e k : ℕ) : ℝ) := by simp [p, u, e.apply_symm_apply]
    change 0 < p (u, k); rw [hs]; linarith [hk_ge1 k hku]
  have hsnk : IsStrictPosSink (fun a b ↦ p (a, b)) v := fun k hkv ↦ by
    have hs : p (k, v) = ((Fintype.card V - 1 : ℕ) : ℝ) - ((e k : ℕ) : ℝ) := by
      simp [p, v, e.apply_symm_apply]
    change 0 < p (k, v); rw [hs]; linarith [hk_le k hkv]
  have hw := isSkewEdgeField_curry_of_mem hp
  exact ⟨p, u, v, hp, huv, hsrc, hsnk, (isStrictPosSource_iff_isStrictNegSink hw u).mp hsrc,
    (isStrictPosSink_iff_isStrictNegSource hw v).mp hsnk⟩

/-- For `4 ≤ Fintype.card V`, `skewEdgeSubmodule V` contains a non-strongly-transitive element
possessing strict positive and negative sources and sinks. -/
theorem exists_nontrivial_cyclic_strictSource_and_sink_in_skewEdgeSubmodule
    (hcard : 4 ≤ Fintype.card V) :
    ∃ (p : EuclideanSpace ℝ (V × V)) (u v : V),
      p ∈ skewEdgeSubmodule V ∧ p ∉ stronglyTransitiveSubmodule V ∧ u ≠ v ∧
      IsStrictPosSource (fun a b ↦ p (a, b)) u ∧ IsStrictPosSink (fun a b ↦ p (a, b)) v ∧
      IsStrictNegSink (fun a b ↦ p (a, b)) u ∧ IsStrictNegSource (fun a b ↦ p (a, b)) v := by
  classical
  let e := Fintype.equivFin V; obtain ⟨huv, hk_ge1, hk_le⟩ := finEquiv_endpoints (by omega) e
  let s : EuclideanSpace ℝ (V × V) := edgeVec fun i j ↦ 10 * (((e j : ℕ) : ℝ) - ((e i : ℕ) : ℝ))
  let c : cyclicSubmoduleA V :=
    threeCycleVecA (e.symm ⟨1, by omega⟩) (e.symm ⟨2, by omega⟩) (e.symm ⟨3, by omega⟩)
  let p : EuclideanSpace ℝ (V × V) := s + c
  have hs_st : s ∈ stronglyTransitiveSubmodule V :=
    ⟨edgeVec_mem_skewEdgeSubmodule fun _ _ ↦ by ring,
      fun _ _ _ ↦ by simp only [s, edgeVec_apply]; ring⟩
  have hp : p ∈ skewEdgeSubmodule V := Submodule.add_mem _ hs_st.1 c.2.2
  have hnot_st : p ∉ stronglyTransitiveSubmodule V := fun hp_st ↦ by
    have hbot : (c : EuclideanSpace ℝ (V × V)) ∈
        stronglyTransitiveSubmodule V ⊓ cyclicSubmoduleA V :=
      ⟨(add_sub_cancel_left s (c : EuclideanSpace ℝ (V × V))) ▸ Submodule.sub_mem _ hp_st hs_st,
        c.2⟩
    rw [stronglyTransitiveSubmodule_inf_cyclicSubmoduleA, Submodule.mem_bot] at hbot
    exact threeCycleVecA_ne_zero (fun h ↦ by simpa using congrArg e h)
      (fun h ↦ by simpa using congrArg e h) (fun h ↦ by simpa using congrArg e h)
      (Subtype.ext hbot)
  have hcyc_bdd : ∀ a b : V, (-3 : ℝ) ≤ (c : EuclideanSpace ℝ (V × V)) (a, b) := fun a b ↦ by
    rw [threeCycleVecA_apply, threeCycleFunA_eq_ite]; split_ifs <;> norm_num
  let u : V := e.symm ⟨0, by omega⟩; let v : V := e.symm ⟨Fintype.card V - 1, by omega⟩
  have hsrc : IsStrictPosSource (fun a b ↦ p (a, b)) u := fun k hku ↦ by
    have hs : s (u, k) = 10 * ((e k : ℕ) : ℝ) := by simp [s, u, e.apply_symm_apply]
    change 0 < p (u, k); rw [PiLp.add_apply, hs]; linarith [hk_ge1 k hku, hcyc_bdd u k]
  have hsnk : IsStrictPosSink (fun a b ↦ p (a, b)) v := fun k hkv ↦ by
    have hs : s (k, v) = 10 * (((Fintype.card V - 1 : ℕ) : ℝ) - ((e k : ℕ) : ℝ)) := by
      simp [s, v, e.apply_symm_apply]
    change 0 < p (k, v); rw [PiLp.add_apply, hs]; linarith [hk_le k hkv, hcyc_bdd k v]
  have hw := isSkewEdgeField_curry_of_mem hp
  exact ⟨p, u, v, hp, hnot_st, huv, hsrc, hsnk,
    (isStrictPosSource_iff_isStrictNegSink hw u).mp hsrc,
    (isStrictPosSink_iff_isStrictNegSource hw v).mp hsnk⟩

/-- Every strongly transitive skew-symmetric edge field on at least two vertices with all
off-diagonal entries nonzero has unique strict positive and negative sources and sinks. -/
theorem existsUnique_strictSource_and_sink_of_mem_stronglyTransitive
    (hcard : 2 ≤ Fintype.card V) {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ stronglyTransitiveSubmodule V) (hne : ∀ i j : V, i ≠ j → p (i, j) ≠ 0) :
    (∃! v : V, IsStrictPosSource (fun a b ↦ p (a, b)) v) ∧
    (∃! v : V, IsStrictPosSink (fun a b ↦ p (a, b)) v) ∧
    (∃! v : V, IsStrictNegSource (fun a b ↦ p (a, b)) v) ∧
    (∃! v : V, IsStrictNegSink (fun a b ↦ p (a, b)) v) := by
  let s : V → ℝ := bordaScoreA (fun a b ↦ p (a, b))
  have hp_eq : ∀ i j : V, p (i, j) = s i - s j := fun i j ↦
    (congrArg (· (i, j)) (cpiPartA_of_mem_stronglyTransitive hp).symm).trans
      (cpiPartA_apply hp.1 i j)
  have hinj : Function.Injective s := fun i j hij ↦ by
    by_contra hne_ij; exact hne i j hne_ij (by rw [hp_eq i j, hij, sub_self])
  have hne_univ : (Finset.univ : Finset V).Nonempty := by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega); exact Finset.univ_nonempty
  obtain ⟨vmax, _, hvmax⟩ := Finset.exists_max_image Finset.univ s hne_univ
  obtain ⟨vmin, _, hvmin⟩ := Finset.exists_min_image Finset.univ s hne_univ
  have hw := isSkewEdgeField_curry_of_mem hp.1
  have hpos_src : IsStrictPosSource (fun a b ↦ p (a, b)) vmax := fun k hkv ↦ by
    have hlt := lt_of_le_of_ne (hvmax k (Finset.mem_univ k)) (hinj.ne hkv)
    dsimp only; rw [hp_eq vmax k]; linarith
  have hpos_snk : IsStrictPosSink (fun a b ↦ p (a, b)) vmin := fun k hkv ↦ by
    have hlt := lt_of_le_of_ne (hvmin k (Finset.mem_univ k)) (hinj.ne hkv.symm)
    dsimp only; rw [hp_eq k vmin]; linarith
  have hu_src : ∃! v : V, IsStrictPosSource (fun a b ↦ p (a, b)) v :=
    ⟨vmax, hpos_src, fun u hu ↦ isStrictPosSource_unique_of_isSkew hw hu hpos_src⟩
  have hu_snk : ∃! v : V, IsStrictPosSink (fun a b ↦ p (a, b)) v :=
    ⟨vmin, hpos_snk, fun u hu ↦ isStrictPosSink_unique_of_isSkew hw hu hpos_snk⟩
  exact ⟨hu_src, hu_snk, by simp_rw [← isStrictPosSink_iff_isStrictNegSource hw]; exact hu_snk,
    by simp_rw [← isStrictPosSource_iff_isStrictNegSink hw]; exact hu_src⟩
end SourceSinkResults

/-! ### Longest and Shortest Hamiltonian Cycles in $\mathbb{C}_A^n$ ($n = 4$ and $n = 5$) -/

section HamiltonianCardFour
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On a 4-vertex graph, every dart of a maximum-length Hamiltonian cycle in `cyclicSubmoduleA V`
has nonnegative weight. -/
theorem nonneg_darts_of_longest_hamiltonian_cyclicSubmoduleA_card_four
    (hcard : Fintype.card V = 4) {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ cyclicSubmoduleA V)
    {u : V} {c : (⊤ : SimpleGraph V).Walk u u} (hc : c.IsHamiltonianCycle)
    (hmax : ∀ (v : V) (c' : (⊤ : SimpleGraph V).Walk v v), c'.IsHamiltonianCycle →
      walkLength (fun a b ↦ p (a, b)) c' ≤ walkLength (fun a b ↦ p (a, b)) c)
    {d : (⊤ : SimpleGraph V).Dart} (hd : d ∈ c.darts) : 0 ≤ p (d.fst, d.snd) := by
  have hlen : c.length = 4 := hc.length_eq.trans hcard
  rcases c with _ | @⟨_, v₁, _, h01, c₁⟩; · simp at hlen
  rcases c₁ with _ | @⟨_, v₂, _, h12, c₂⟩; · simp at hlen
  rcases c₂ with _ | @⟨_, v₃, _, h23, c₃⟩; · simp at hlen
  rcases c₃ with _ | @⟨_, _, _, h30, c₄⟩; · simp at hlen
  rcases c₄ with _ | ⟨_, _⟩; swap; · simp at hlen
  have hnd := hc.isCycle.support_nodup
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true] at hnd
  have hv12 : v₁ ≠ v₂ := fun h ↦ hnd.1 (Or.inl h)
  have hv13 : v₁ ≠ v₃ := fun h ↦ hnd.1 (Or.inr (Or.inl h))
  have hv1u : v₁ ≠ u := fun h ↦ hnd.1 (Or.inr (Or.inr h))
  have hv23 : v₂ ≠ v₃ := fun h ↦ hnd.2.1 (Or.inl h)
  have hv2u : v₂ ≠ u := fun h ↦ hnd.2.1 (Or.inr h); have hv3u : v₃ ≠ u := hnd.2.2.1
  have huniv : (Finset.univ : Finset V) = {u, v₁, v₂, v₃} := by
    ext x; have hx := hc.mem_support x
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; tauto
  have hrow : ∀ x : V, p (x, u) + p (x, v₁) + p (x, v₂) + p (x, v₃) = 0 := fun x ↦ by
    have hs := sum_row_eq_zero_of_mem_cyclicSubmoduleA hp x
    rw [huniv, Finset.sum_insert (by simp [hv1u.symm, hv2u.symm, hv3u.symm]),
      Finset.sum_insert (by simp [hv12, hv13]), Finset.sum_insert (by simp [hv23]),
      Finset.sum_singleton] at hs; linarith
  have hsk := mem_skewEdgeSubmodule_iff.mp hp.2
  have hdiag := mem_skewEdgeSubmodule_diag_eq_zero hp.2
  have hmk : ∀ (x y z t : V) (hxy : x ≠ y) (hyz : y ≠ z) (hzt : z ≠ t) (htx : t ≠ x),
      x ≠ z → y ≠ t → p (x, y) + p (y, z) + p (z, t) + p (t, x) ≤
        p (u, v₁) + p (v₁, v₂) + p (v₂, v₃) + p (v₃, u) := by
    intro x y z t hxy hyz hzt htx hxz hyt
    have hle := hmax x _ (SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
      ⟨isCycle_completeFourCycle x y z t hxy hyz hzt htx hxz hyt, hcard.symm⟩)
    rw [walkLength_completeFourCycle] at hle
    simpa only [walkLength_cons, walkLength_nil, add_zero, add_assoc] using hle
  have hb1 := hmk u v₁ v₃ v₂ hv1u.symm hv13 hv23.symm hv2u hv3u.symm hv12
  have hb2 := hmk u v₂ v₃ v₁ hv2u.symm hv23 hv13.symm hv1u hv3u.symm hv12.symm
  have hb3 := hmk u v₂ v₁ v₃ hv2u.symm hv12.symm hv13 hv3u hv1u.symm hv23
  have hb4 := hmk u v₃ v₁ v₂ hv3u.symm hv13.symm hv12 hv2u hv1u.symm hv23.symm
  have hr0 := hrow u; have hr1 := hrow v₁; have hr2 := hrow v₂
  simp only [SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;>
    linarith [hdiag u, hdiag v₁, hdiag v₂, hsk v₃ u, hsk v₁ u, hsk v₂ u, hsk v₂ v₁, hsk v₃ v₁,
      hsk v₃ v₂]

/-- On a 4-vertex graph, every dart of a minimum-length Hamiltonian cycle in `cyclicSubmoduleA V`
has nonpositive weight. -/
theorem nonpos_darts_of_shortest_hamiltonian_cyclicSubmoduleA_card_four
    (hcard : Fintype.card V = 4) {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ cyclicSubmoduleA V)
    {u : V} {c : (⊤ : SimpleGraph V).Walk u u} (hc : c.IsHamiltonianCycle)
    (hmin : ∀ (v : V) (c' : (⊤ : SimpleGraph V).Walk v v), c'.IsHamiltonianCycle →
      walkLength (fun a b ↦ p (a, b)) c ≤ walkLength (fun a b ↦ p (a, b)) c')
    {d : (⊤ : SimpleGraph V).Dart} (hd : d ∈ c.darts) : p (d.fst, d.snd) ≤ 0 := by
  simpa using nonneg_darts_of_longest_hamiltonian_cyclicSubmoduleA_card_four hcard
    (Submodule.neg_mem _ hp) hc (fun v c' hc' ↦ by
      have hfn : (fun a b ↦ (-p) (a, b)) = -fun a b ↦ p (a, b) := rfl
      rw [hfn, walkLength_neg, walkLength_neg]; exact neg_le_neg (hmin v c' hc')) hd
end HamiltonianCardFour

section CounterexampleFin5

/-- Explicit skew-symmetric cyclic edge vector on `Fin 5` with all off-diagonal entries nonzero
whose extremal Hamiltonian tours necessarily traverse an arc of the opposite sign. -/
@[expose] def counterexampleCyclicA5 : EuclideanSpace ℝ (Fin 5 × Fin 5) :=
  edgeVec fun i j ↦ match i.1, j.1 with
    | 0, 1 => -5 | 0, 2 => 3  | 0, 3 => 4  | 0, 4 => -2
    | 1, 0 => 5  | 1, 2 => -3 | 1, 3 => -1 | 1, 4 => -1
    | 2, 0 => -3 | 2, 1 => 3  | 2, 3 => -1 | 2, 4 => 1
    | 3, 0 => -4 | 3, 1 => 1  | 3, 2 => 1  | 3, 4 => 2
    | 4, 0 => 2  | 4, 1 => 1  | 4, 2 => -1 | 4, 3 => -2
    | _, _ => 0

private def counterexampleMaxTourA5 : (⊤ : SimpleGraph (Fin 5)).Walk 0 0 :=
  .cons (by decide : (0 : Fin 5) ≠ 3) (.cons (by decide : (3 : Fin 5) ≠ 4)
    (.cons (by decide : (4 : Fin 5) ≠ 2) (.cons (by decide : (2 : Fin 5) ≠ 1)
      (.cons (by decide : (1 : Fin 5) ≠ 0) .nil))))
private lemma isHamiltonianCycle_counterexampleMaxTourA5 :
    counterexampleMaxTourA5.IsHamiltonianCycle := by
  refine SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, rfl⟩
  rw [SimpleGraph.Walk.isCycle_def]
  exact ⟨⟨by decide⟩, by simp [counterexampleMaxTourA5], by decide⟩
private lemma walk_fin5_five_step {u v : Fin 5} (q : (⊤ : SimpleGraph (Fin 5)).Walk u v)
    (hlen : q.length = 5) :
    ∃ (v₁ v₂ v₃ v₄ : Fin 5) (h01 : (⊤ : SimpleGraph (Fin 5)).Adj u v₁)
      (h12 : (⊤ : SimpleGraph (Fin 5)).Adj v₁ v₂) (h23 : (⊤ : SimpleGraph (Fin 5)).Adj v₂ v₃)
      (h34 : (⊤ : SimpleGraph (Fin 5)).Adj v₃ v₄) (h40 : (⊤ : SimpleGraph (Fin 5)).Adj v₄ v),
      q = .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h40 .nil)))) := by
  rcases q with _ | @⟨_, v₁, _, h01, c₁⟩; · simp at hlen
  rcases c₁ with _ | @⟨_, v₂, _, h12, c₂⟩; · simp at hlen
  rcases c₂ with _ | @⟨_, v₃, _, h23, c₃⟩; · simp at hlen
  rcases c₃ with _ | @⟨_, v₄, _, h34, c₄⟩; · simp at hlen
  rcases c₄ with _ | @⟨_, _, _, h40, c₅⟩; · simp at hlen
  rcases c₅ with _ | ⟨_, _⟩; · exact ⟨v₁, v₂, v₃, v₄, h01, h12, h23, h34, h40, rfl⟩
  · simp at hlen
private lemma counterexampleCyclicA5_tour_bound {v₁ v₂ v₃ v₄ : Fin 5}
    (hnd : ([v₁, v₂, v₃, v₄, (0 : Fin 5)] : List (Fin 5)).Nodup) :
    counterexampleCyclicA5 (0, v₁) + counterexampleCyclicA5 (v₁, v₂) +
      counterexampleCyclicA5 (v₂, v₃) + counterexampleCyclicA5 (v₃, v₄) +
      counterexampleCyclicA5 (v₄, 0) ≤ 12 ∨ (v₁ = 3 ∧ v₂ = 4 ∧ v₃ = 2 ∧ v₄ = 1) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    and_true, not_or] at hnd
  rcases hnd with ⟨⟨hv12, hv13, hv14, hv10⟩, ⟨hv23, hv24, hv20⟩, ⟨hv34, hv30⟩, hv40⟩
  fin_cases v₁ <;> dsimp only at * <;> try contradiction
  all_goals fin_cases v₂ <;> dsimp only at * <;> try contradiction
  all_goals fin_cases v₃ <;> dsimp only at * <;> try contradiction
  all_goals fin_cases v₄ <;> dsimp only at * <;> try contradiction
  all_goals simp only [counterexampleCyclicA5, edgeVec_apply, Fin.ext_iff]; norm_num
private lemma counterexampleCyclicA5_le_thirteen_and_neg_dart {v : Fin 5}
    {c : (⊤ : SimpleGraph (Fin 5)).Walk v v} (hc : c.IsHamiltonianCycle) :
    walkLength (fun a b ↦ counterexampleCyclicA5 (a, b)) c ≤ 13 ∧
      (walkLength (fun a b ↦ counterexampleCyclicA5 (a, b)) c = 13 →
        ∃ d ∈ c.darts, counterexampleCyclicA5 (d.fst, d.snd) < 0) := by
  have h0 : (0 : Fin 5) ∈ c.support := hc.mem_support 0
  have hc₀ : (c.rotate 0 h0).IsHamiltonianCycle := hc.rotate h0
  have hwl : walkLength (fun a b ↦ counterexampleCyclicA5 (a, b)) (c.rotate 0 h0) =
      walkLength (fun a b ↦ counterexampleCyclicA5 (a, b)) c := walkLength_rotate _ c 0 h0
  have hmem_dart : ∀ d, d ∈ (c.rotate 0 h0).darts → d ∈ c.darts := fun d hd ↦
    (c.rotate_darts 0 h0).mem_iff.mp hd
  obtain ⟨v₁, v₂, v₃, v₄, h01, h12, h23, h34, h40, hc₀_eq⟩ :=
    walk_fin5_five_step (c.rotate 0 h0) hc₀.length_eq
  rw [hc₀_eq] at hc₀ hwl hmem_dart
  have hsum : walkLength (fun a b ↦ counterexampleCyclicA5 (a, b)) c =
      counterexampleCyclicA5 (0, v₁) + counterexampleCyclicA5 (v₁, v₂) +
      counterexampleCyclicA5 (v₂, v₃) + counterexampleCyclicA5 (v₃, v₄) +
      counterexampleCyclicA5 (v₄, 0) := by
    rw [← hwl]; simp only [walkLength_cons, walkLength_nil, add_zero]; ring
  rcases counterexampleCyclicA5_tour_bound hc₀.isCycle.support_nodup with
    hle12 | ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨by linarith, fun _ ↦ by linarith⟩
  · refine ⟨by rw [hsum]; simp only [counterexampleCyclicA5, edgeVec_apply]; norm_num, fun _ ↦ ?_⟩
    let d₀ : (⊤ : SimpleGraph (Fin 5)).Dart := ⟨(4, 2), h23⟩
    exact ⟨d₀, hmem_dart d₀ (by simp [d₀]), by
      simp only [d₀, counterexampleCyclicA5, edgeVec_apply]; norm_num⟩

/-- Counterexample at $n = 5$: `counterexampleCyclicA5` lies in `cyclicSubmoduleA (Fin 5)` with
every off-diagonal entry nonzero, achieves maximum Hamiltonian cycle length `13` (and minimum
`-13`), and every Hamiltonian cycle attaining `13` (respectively, `-13`) contains a dart of
strictly negative (respectively, strictly positive) weight. -/
theorem thm4IsGood_n5_counterexample :
    counterexampleCyclicA5 ∈ cyclicSubmoduleA (Fin 5) ∧
    (∀ i j : Fin 5, i ≠ j → counterexampleCyclicA5 (i, j) ≠ 0) ∧
    (∃ c : (⊤ : SimpleGraph (Fin 5)).Walk 0 0, c.IsHamiltonianCycle ∧
      walkLength (fun a b ↦ counterexampleCyclicA5 (a, b)) c = 13) ∧
    (∀ (v : Fin 5) (c' : (⊤ : SimpleGraph (Fin 5)).Walk v v), c'.IsHamiltonianCycle →
      walkLength (fun a b ↦ counterexampleCyclicA5 (a, b)) c' ≤ 13) ∧
    (∀ (v : Fin 5) (c : (⊤ : SimpleGraph (Fin 5)).Walk v v), c.IsHamiltonianCycle →
      walkLength (fun a b ↦ counterexampleCyclicA5 (a, b)) c = 13 →
      ∃ d ∈ c.darts, counterexampleCyclicA5 (d.fst, d.snd) < 0) ∧
    (∀ (v : Fin 5) (c' : (⊤ : SimpleGraph (Fin 5)).Walk v v), c'.IsHamiltonianCycle →
      -13 ≤ walkLength (fun a b ↦ counterexampleCyclicA5 (a, b)) c') ∧
    (∀ (v : Fin 5) (c : (⊤ : SimpleGraph (Fin 5)).Walk v v), c.IsHamiltonianCycle →
      walkLength (fun a b ↦ counterexampleCyclicA5 (a, b)) c = -13 →
      ∃ d ∈ c.darts, 0 < counterexampleCyclicA5 (d.fst, d.snd)) := by
  have hp_skew : counterexampleCyclicA5 ∈ skewEdgeSubmodule (Fin 5) := by
    rw [mem_skewEdgeSubmodule_iff]; intro i j
    fin_cases i <;> fin_cases j <;> simp only [counterexampleCyclicA5, edgeVec_apply] <;> norm_num
  have hp_cyc : counterexampleCyclicA5 ∈ cyclicSubmoduleA (Fin 5) := by
    refine mem_cyclicSubmoduleA_of_bordaScoreA_eq_zero hp_skew fun j ↦ ?_
    rw [bordaScoreA_def, Fin.sum_univ_five]
    fin_cases j <;> simp only [counterexampleCyclicA5, edgeVec_apply] <;> norm_num
  have hoff : ∀ i j : Fin 5, i ≠ j → counterexampleCyclicA5 (i, j) ≠ 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only [counterexampleCyclicA5, edgeVec_apply] at * <;>
      first | contradiction | norm_num
  have hmax_witness : ∃ c : (⊤ : SimpleGraph (Fin 5)).Walk 0 0, c.IsHamiltonianCycle ∧
      walkLength (fun a b ↦ counterexampleCyclicA5 (a, b)) c = 13 :=
    ⟨counterexampleMaxTourA5, isHamiltonianCycle_counterexampleMaxTourA5, by
      simp only [counterexampleMaxTourA5, walkLength_cons, walkLength_nil,
        counterexampleCyclicA5, edgeVec_apply]; norm_num⟩
  refine ⟨hp_cyc, hoff, hmax_witness,
    fun v c' hc' ↦ (counterexampleCyclicA5_le_thirteen_and_neg_dart hc').1,
    fun v c hc h13 ↦ (counterexampleCyclicA5_le_thirteen_and_neg_dart hc).2 h13,
    fun v c' hc' ↦ ?_, fun v c hc hm13 ↦ ?_⟩
  · have hrev := (counterexampleCyclicA5_le_thirteen_and_neg_dart hc'.reverse).1
    rw [walkLength_reverse_of_isSkew (isSkewEdgeField_curry_of_mem hp_skew)] at hrev; linarith
  · have hrev13 : walkLength (fun a b ↦ counterexampleCyclicA5 (a, b)) c.reverse = 13 := by
      rw [walkLength_reverse_of_isSkew (isSkewEdgeField_curry_of_mem hp_skew), hm13]; norm_num
    obtain ⟨d, hd, hneg⟩ :=
      (counterexampleCyclicA5_le_thirteen_and_neg_dart hc.reverse).2 hrev13
    rw [SimpleGraph.Walk.darts_reverse, List.mem_reverse, List.mem_map] at hd
    obtain ⟨d', hd', rfl⟩ := hd
    have hsk := mem_skewEdgeSubmodule_iff.mp hp_skew d'.fst d'.snd
    change counterexampleCyclicA5 (d'.snd, d'.fst) < 0 at hneg; exact ⟨d', hd', by linarith⟩
end CounterexampleFin5

/-! ### Incomplete Skew-Symmetric Graphs -/

section ZeroCompletion
variable {V : Type*}

/-- Complete an edge weight `w` on `G : SimpleGraph V` to `EuclideanSpace ℝ (V × V)` by assigning
zero weight to all non-edges. -/
@[expose] def zeroCompletionA (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) :
    EuclideanSpace ℝ (V × V) := edgeVec fun i j ↦ if G.Adj i j then w i j else 0
lemma zeroCompletionA_def (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) :
    zeroCompletionA G w = edgeVec fun i j ↦ if G.Adj i j then w i j else 0 := rfl
@[simp] lemma zeroCompletionA_apply (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ)
    (i j : V) : zeroCompletionA G w (i, j) = if G.Adj i j then w i j else 0 := rfl
/-- On every admissible edge of `G`, `zeroCompletionA G w` agrees with `w`. -/
theorem zeroCompletionA_apply_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] (w : V → V → ℝ)
    {i j : V} (hadj : G.Adj i j) : zeroCompletionA G w (i, j) = w i j := by simp [hadj]
/-- If `w` is skew-symmetric on all edges of `G`, then `zeroCompletionA G w` lies in
`skewEdgeSubmodule V`. -/
theorem zeroCompletionA_mem_skewEdgeSubmodule {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} (hw : ∀ i j : V, G.Adj i j → w j i = -w i j) :
    zeroCompletionA G w ∈ skewEdgeSubmodule V := by
  refine edgeVec_mem_skewEdgeSubmodule fun i j ↦ ?_
  by_cases hadj : G.Adj i j
  · simp only [hadj, hadj.symm, ↓reduceIte]; linarith [hw j i hadj.symm]
  · simp [hadj, show ¬G.Adj j i from fun h ↦ hadj h.symm]
private lemma walkLength_eq_of_adj_agree {G : SimpleGraph V} {w w' : V → V → ℝ}
    (hagree : ∀ i j : V, G.Adj i j → w' i j = w i j) {j k : V} (q : G.Walk j k) :
    walkLength w q = walkLength w' q := by
  induction q with
  | nil => rfl
  | @cons a b _ hadj _ ih => rw [walkLength_cons, walkLength_cons, hagree a b hadj, ih]
end ZeroCompletion

section IncompleteWalkLengths
variable {V : Type*} [Fintype V]

/-- For any skew-symmetric completion `p ∈ skewEdgeSubmodule V` agreeing with `w` on all edges of
`G`, the weighted length of any walk `q : G.Walk j k` equals its cyclic walk length in
`cyclicPartA V p` plus the direct strongly transitive arc `(cpiPartA V p) (j, k)`. -/
theorem walkLength_incompleteA {G : SimpleGraph V} {w : V → V → ℝ}
    {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ skewEdgeSubmodule V)
    (hagree : ∀ i j : V, G.Adj i j → p (i, j) = w i j) {j k : V} (q : G.Walk j k) :
    walkLength w q =
      walkLength (fun a b ↦ (cyclicPartA V p : EuclideanSpace ℝ (V × V)) (a, b))
        (q.mapLe le_top) + (cpiPartA V p : EuclideanSpace ℝ (V × V)) (j, k) := by
  rw [walkLength_eq_of_adj_agree hagree q, ← walkLength_mapLe (fun a b ↦ p (a, b)) le_top q,
    walkLength_eq_cyclicPartA_add_cpiPartA hp (q.mapLe le_top)]

/-- For any skew-symmetric completion `p ∈ skewEdgeSubmodule V` agreeing with `w` on all edges of
`G`, the weighted length of any closed walk `c : G.Walk u u` equals its weighted length in
`cyclicPartA V p`. -/
theorem walkLength_closed_incompleteA {G : SimpleGraph V} {w : V → V → ℝ}
    {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ skewEdgeSubmodule V)
    (hagree : ∀ i j : V, G.Adj i j → p (i, j) = w i j) {u : V} (c : G.Walk u u) :
    walkLength w c =
      walkLength (fun a b ↦ (cyclicPartA V p : EuclideanSpace ℝ (V × V)) (a, b))
        (c.mapLe le_top) := by
  rw [walkLength_incompleteA hp hagree c,
    mem_skewEdgeSubmodule_diag_eq_zero (cpiPartA V p).2.1 u, add_zero]
end IncompleteWalkLengths

end Papers.arxiv_2204_11987
