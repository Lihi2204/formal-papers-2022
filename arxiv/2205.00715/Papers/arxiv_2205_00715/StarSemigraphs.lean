module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pralhad M. Shinde, "Adjacency Spectra of
   Semigraphs", arXiv:2205.00715, https://arxiv.org/abs/2205.00715. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00715.SemigraphMatrix

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectra of Star Semigraphs

This module formalizes Section 4 (*Spectra of Star Semigraphs*) of Pralhad M. Shinde,
*Adjacency Spectra of Semigraphs* (`arXiv:2205.00715v1`), under standard Lean axioms:

- **Spectrum bridges**: linear factorization of `G.adjMatrix.charpoly` over `ℝ` from
  `G.spectrumMultiset`, equality of `G.eigenvalueMultiplicity` with `Polynomial.rootMultiplicity`,
  and characterization of `G.largestEigenvalue` as the maximum of `G.spectrumMultiset`.
- **Type I star semigraphs (`starSemigraphTypeI n`, $S^3_{2, n}$)**: one central 3-edge `(1, 0, 2)`
  and `n` 2-edges `(0, k + 3)` on `Fin (n + 3)`. Includes connectedness, vertex/edge types and
  counts, the `(n + 3) × (n + 3)` adjacency matrix, characteristic polynomials at `n = 0` and
  `1 ≤ n`, and full eigenvalue multiset and multiplicities (including coalescence at `n = 12`).
- **Type II 3-uniform star semigraphs (`starSemigraphTypeII n`, $S^3_n$)**: `n` 3-edges
  `(2k + 1, 0, 2k + 2)` sharing middle vertex `0` on `Fin (2 * n + 1)`. Includes 3-uniformity,
  connectedness (`1 ≤ n`), vertex/edge types and counts, the `(2 * n + 1) × (2 * n + 1)` adjacency
  matrix, characteristic polynomial, closed-form spectrum and multiplicities (including coalescence
  at `n = 4`), and largest eigenvalue `1 + √(2n + 1)`.

## Main declarations

- `Papers.arxiv_2205_00715.Semigraph.charpoly_adjMatrix_eq_prod_spectrumMultiset`,
  `Papers.arxiv_2205_00715.Semigraph.eigenvalueMultiplicity_eq_rootMultiplicity`
- `Papers.arxiv_2205_00715.starSemigraphTypeI`,
  `Papers.arxiv_2205_00715.adjMatrix_starSemigraphTypeI_apply`,
  `Papers.arxiv_2205_00715.charpoly_adjMatrix_starSemigraphTypeI_zero`,
  `Papers.arxiv_2205_00715.charpoly_adjMatrix_starSemigraphTypeI`,
  `Papers.arxiv_2205_00715.spectrumMultiset_starSemigraphTypeI`
- `Papers.arxiv_2205_00715.starSemigraphTypeII`,
  `Papers.arxiv_2205_00715.adjMatrix_starSemigraphTypeII_apply`,
  `Papers.arxiv_2205_00715.charpoly_adjMatrix_starSemigraphTypeII`,
  `Papers.arxiv_2205_00715.spectrumMultiset_starSemigraphTypeII`,
  `Papers.arxiv_2205_00715.largestEigenvalue_starSemigraphTypeII`

## Source correspondence

- Section 4 spectrum definition (p. 12, lines 655–658):
  `Semigraph.splits_charpoly_adjMatrix`, `Semigraph.charpoly_adjMatrix_eq_prod_spectrumMultiset`,
  `Semigraph.eigenvalueMultiplicity_eq_rootMultiplicity`.
- Subsection 4.1, Lemma 4.2, and spectrum table (pp. 12–14, lines 659–793):
  `starSemigraphTypeI`, `adjMatrix_starSemigraphTypeI_apply`, `starTypeICubic`,
  `charpoly_adjMatrix_starSemigraphTypeI_zero`, `charpoly_adjMatrix_starSemigraphTypeI`,
  `spectrumMultiset_starSemigraphTypeI`, `eigenvalueMultiplicity_starSemigraphTypeI_zero`,
  `eigenvalueMultiplicity_starSemigraphTypeI_neg_two`.
- Subsection 4.2, Lemma 4.3, and spectrum table (pp. 14–16, lines 795–881):
  `starSemigraphTypeII`, `adjMatrix_starSemigraphTypeII_apply`,
  `charpoly_adjMatrix_starSemigraphTypeII`, `spectrumMultiset_starSemigraphTypeII`,
  `eigenvalueMultiplicity_starSemigraphTypeII_add_sqrt`,
  `eigenvalueMultiplicity_starSemigraphTypeII_two`,
  `eigenvalueMultiplicity_starSemigraphTypeII_neg_two`,
  `eigenvalueMultiplicity_starSemigraphTypeII_sub_sqrt`,
  `largestEigenvalue_starSemigraphTypeII`.

## Formalization Notes

None in the mathematical theorems of Section 4. Prose line 792 has a minor display typo omitting
`\lambda` in the linear term of the cubic factor (printed with `\lambda` in Lemma 4.2 on lines 711
and 788). In the spectrum arrays on lines 791 and 880, columns coalesce at `n = 12` for
$S^3_{2, n}$ (multiplicity `2` at `-2`) and at `n = 4` for $S^3_n$ (multiplicity `5` at `-2`).
-/

public section

open Polynomial
open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2205_00715

/-! ### 1. General Spectrum and Characteristic Polynomial Bridges -/

namespace Semigraph

section SpectrumBridges

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The characteristic polynomial of the real adjacency matrix of any finite semigraph splits
completely over `ℝ`. -/
theorem splits_charpoly_adjMatrix (G : Semigraph V) : G.adjMatrix.charpoly.Splits := by
  rw [Polynomial.splits_iff_card_roots, ← G.spectrumMultiset_def, G.card_spectrumMultiset,
    Matrix.charpoly_natDegree_eq_dim]

/-- Monic linear factorization of `G.adjMatrix.charpoly` over `ℝ` in terms of
`G.spectrumMultiset`. -/
theorem charpoly_adjMatrix_eq_prod_spectrumMultiset (G : Semigraph V) :
    G.adjMatrix.charpoly = (G.spectrumMultiset.map fun μ ↦ X - C μ).prod := by
  rw [G.spectrumMultiset_def]
  exact G.splits_charpoly_adjMatrix.eq_prod_roots_of_monic (Matrix.charpoly_monic G.adjMatrix)

/-- The spectral multiplicity `G.eigenvalueMultiplicity μ` coincides with the algebraic root
multiplicity of `μ` in `G.adjMatrix.charpoly`. -/
theorem eigenvalueMultiplicity_eq_rootMultiplicity (G : Semigraph V) (μ : ℝ) :
    G.eigenvalueMultiplicity μ = G.adjMatrix.charpoly.rootMultiplicity μ := by
  rw [G.eigenvalueMultiplicity_def, G.spectrumMultiset_def, Polynomial.count_roots]

/-- The largest adjacency eigenvalue of a nonempty finite semigraph belongs to its spectrum
multiset. -/
theorem largestEigenvalue_mem_spectrumMultiset (G : Semigraph V) [Nonempty V] :
    G.largestEigenvalue ∈ G.spectrumMultiset := by
  rw [G.largestEigenvalue_def, G.spectrumMultiset_eq_map_eigenvalues]
  exact Multiset.mem_map_of_mem G.eigenvalues
    (Finset.mem_univ (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)))

/-- Every eigenvalue in `G.spectrumMultiset` is bounded above by `G.largestEigenvalue`. -/
theorem le_largestEigenvalue_of_mem_spectrumMultiset {G : Semigraph V} [Nonempty V] {μ : ℝ}
    (hμ : μ ∈ G.spectrumMultiset) : μ ≤ G.largestEigenvalue := by
  rw [G.spectrumMultiset_eq_map_eigenvalues, Multiset.mem_map] at hμ
  obtain ⟨i, _, rfl⟩ := hμ
  rw [G.largestEigenvalue_def]
  exact G.eigenvalues_antitone (Fin.zero_le i)

/-- Characterization of `G.largestEigenvalue` as the maximum element of `G.spectrumMultiset`. -/
theorem largestEigenvalue_eq_of_mem_of_forall_le {G : Semigraph V} [Nonempty V] {μ : ℝ}
    (hmem : μ ∈ G.spectrumMultiset) (hle : ∀ ν ∈ G.spectrumMultiset, ν ≤ μ) :
    G.largestEigenvalue = μ :=
  le_antisymm (hle _ G.largestEigenvalue_mem_spectrumMultiset)
    (G.le_largestEigenvalue_of_mem_spectrumMultiset hmem)

end SpectrumBridges

end Semigraph

/-! ### 2. Star Semigraphs of Type I (`starSemigraphTypeI`, $S^3_{2, n}$) -/

private lemma val_one_fin_add_three (n : ℕ) : (1 : Fin (n + 3)).1 = 1 := by
  change 1 % (n + 3) = 1; exact Nat.mod_eq_of_lt (by omega)

private lemma val_two_fin_add_three (n : ℕ) : (2 : Fin (n + 3)).1 = 2 := by
  change 2 % (n + 3) = 2; exact Nat.mod_eq_of_lt (by omega)

private lemma one_ne_zero_fin_add_three (n : ℕ) : (1 : Fin (n + 3)) ≠ 0 := by
  intro h; have hval := congrArg Fin.val h; rw [val_one_fin_add_three, Fin.val_zero] at hval; omega

private lemma zero_ne_two_fin_add_three (n : ℕ) : (0 : Fin (n + 3)) ≠ 2 := by
  intro h; have hval := congrArg Fin.val h; rw [Fin.val_zero, val_two_fin_add_three] at hval; omega

private lemma zero_ne_ray_fin_add_three (n : ℕ) (k : Fin n) :
    (0 : Fin (n + 3)) ≠ ⟨k.1 + 3, by omega⟩ := by
  intro h; have hval := congrArg Fin.val h; simp at hval

/-- Central 3-vertex edge `(1, 0, 2)` of `starSemigraphTypeI n`, having middle vertex `0` and end
vertices `1` and `2`. -/
def starTypeICentralEdge (n : ℕ) : SemigraphEdge (Fin (n + 3)) :=
  SemigraphEdge.tripleEdge 1 0 2
    (by intro h; have hv := congrArg Fin.val h;
        rw [val_one_fin_add_three, Fin.val_zero] at hv; omega)
    (by intro h; have hv := congrArg Fin.val h;
        rw [Fin.val_zero, val_two_fin_add_three] at hv; omega)
    (by intro h; have hv := congrArg Fin.val h;
        rw [val_one_fin_add_three, val_two_fin_add_three] at hv; omega)

/-- Definitional unfolding of `starTypeICentralEdge`. -/
theorem starTypeICentralEdge_def (n : ℕ) :
    starTypeICentralEdge n =
      SemigraphEdge.tripleEdge 1 0 2
        (by intro h; have hv := congrArg Fin.val h;
            rw [val_one_fin_add_three, Fin.val_zero] at hv; omega)
        (by intro h; have hv := congrArg Fin.val h;
            rw [Fin.val_zero, val_two_fin_add_three] at hv; omega)
        (by intro h; have hv := congrArg Fin.val h;
            rw [val_one_fin_add_three, val_two_fin_add_three] at hv; omega) := by
  rfl

/-- The `k`-th 2-vertex ray edge `(0, k + 3)` of `starSemigraphTypeI n`, incident on `0`. -/
def starTypeIRayEdge (n : ℕ) (k : Fin n) : SemigraphEdge (Fin (n + 3)) :=
  SemigraphEdge.pairEdge 0 ⟨k.1 + 3, by omega⟩
    (by intro h; have hv := congrArg Fin.val h; simp at hv)

/-- Definitional unfolding of `starTypeIRayEdge`. -/
theorem starTypeIRayEdge_def (n : ℕ) (k : Fin n) :
    starTypeIRayEdge n k =
      SemigraphEdge.pairEdge 0 ⟨k.1 + 3, by omega⟩
        (by intro h; have hv := congrArg Fin.val h; simp at hv) := by
  rfl

@[simp, grind =]
theorem mem_starTypeICentralEdge {n : ℕ} {v : Fin (n + 3)} :
    v ∈ starTypeICentralEdge n ↔ v = 1 ∨ v = 0 ∨ v = 2 := by
  rw [starTypeICentralEdge_def, SemigraphEdge.mem_tripleEdge]

@[simp, grind =]
theorem length_starTypeICentralEdge (n : ℕ) : (starTypeICentralEdge n).length = 3 := by
  rw [starTypeICentralEdge_def, SemigraphEdge.length_tripleEdge]

@[simp, grind =]
theorem isEndVertex_starTypeICentralEdge {n : ℕ} {v : Fin (n + 3)} :
    (starTypeICentralEdge n).IsEndVertex v ↔ v = 1 ∨ v = 2 := by
  rw [starTypeICentralEdge_def, SemigraphEdge.isEndVertex_tripleEdge]

@[simp, grind =]
theorem isMiddleVertex_starTypeICentralEdge {n : ℕ} {v : Fin (n + 3)} :
    (starTypeICentralEdge n).IsMiddleVertex v ↔ v = 0 := by
  rw [starTypeICentralEdge_def, SemigraphEdge.isMiddleVertex_tripleEdge]

@[simp, grind =]
theorem mem_starTypeIRayEdge {n : ℕ} {k : Fin n} {v : Fin (n + 3)} :
    v ∈ starTypeIRayEdge n k ↔ v = 0 ∨ v = ⟨k.1 + 3, by omega⟩ := by
  rw [starTypeIRayEdge_def, SemigraphEdge.mem_pairEdge]

@[simp, grind =]
theorem length_starTypeIRayEdge (n : ℕ) (k : Fin n) : (starTypeIRayEdge n k).length = 2 := by
  rw [starTypeIRayEdge_def, SemigraphEdge.length_pairEdge]

@[simp, grind =]
theorem isEndVertex_starTypeIRayEdge {n : ℕ} {k : Fin n} {v : Fin (n + 3)} :
    (starTypeIRayEdge n k).IsEndVertex v ↔ v = 0 ∨ v = ⟨k.1 + 3, by omega⟩ := by
  rw [starTypeIRayEdge_def, SemigraphEdge.isEndVertex_pairEdge]

@[simp]
theorem not_isMiddleVertex_starTypeIRayEdge {n : ℕ} (k : Fin n) (v : Fin (n + 3)) :
    ¬ (starTypeIRayEdge n k).IsMiddleVertex v := by
  rw [starTypeIRayEdge_def]; exact SemigraphEdge.not_isMiddleVertex_pairEdge _

theorem starTypeICentralEdge_ne_rayEdge (n : ℕ) (k : Fin n) :
    starTypeICentralEdge n ≠ starTypeIRayEdge n k := by
  intro h; have hlen := congrArg SemigraphEdge.length h; simp at hlen

theorem starTypeIRayEdge_injective (n : ℕ) : Function.Injective (starTypeIRayEdge n) := by
  intro k₁ k₂ h
  rw [starTypeIRayEdge_def, starTypeIRayEdge_def, SemigraphEdge.pairEdge_eq_iff] at h
  rcases h with ⟨_, h₂⟩ | ⟨h₁, _⟩
  · exact Fin.ext (by simpa using congrArg Fin.val h₂)
  · exact False.elim (zero_ne_ray_fin_add_three n k₂ h₁)

@[simp, grind =]
theorem starTypeIRayEdge_inj {n : ℕ} {k₁ k₂ : Fin n} :
    starTypeIRayEdge n k₁ = starTypeIRayEdge n k₂ ↔ k₁ = k₂ :=
  (starTypeIRayEdge_injective n).eq_iff

private lemma val_lt_three_of_mem_central {n : ℕ} {v : Fin (n + 3)}
    (hv : v ∈ starTypeICentralEdge n) : v.1 < 3 := by
  rcases mem_starTypeICentralEdge.mp hv with rfl | rfl | rfl
  · rw [val_one_fin_add_three]; omega
  · simp
  · rw [val_two_fin_add_three]; omega

private lemma inter_starTypeI_edges_eq_zero {n : ℕ} {e₁ e₂ : SemigraphEdge (Fin (n + 3))}
    (he₁ : e₁ ∈ insert (starTypeICentralEdge n) (Set.range (starTypeIRayEdge n)))
    (he₂ : e₂ ∈ insert (starTypeICentralEdge n) (Set.range (starTypeIRayEdge n)))
    (hne : e₁ ≠ e₂) :
    {v : Fin (n + 3) | v ∈ e₁ ∧ v ∈ e₂} = {0} := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hv₁, hv₂⟩
    rcases he₁ with rfl | ⟨k₁, rfl⟩ <;> rcases he₂ with rfl | ⟨k₂, rfl⟩
    · exact False.elim (hne rfl)
    · have hlt := val_lt_three_of_mem_central hv₁
      rcases mem_starTypeIRayEdge.mp hv₂ with rfl | rfl
      · rfl
      · simp at hlt
    · have hlt := val_lt_three_of_mem_central hv₂
      rcases mem_starTypeIRayEdge.mp hv₁ with rfl | rfl
      · rfl
      · simp at hlt
    · have hk : k₁ ≠ k₂ := fun hk ↦ hne (hk ▸ rfl)
      rcases mem_starTypeIRayEdge.mp hv₁ with rfl | rfl
      · rfl
      · rcases mem_starTypeIRayEdge.mp hv₂ with h | h
        · exact h
        · exact False.elim (hk (Fin.ext (by simpa using congrArg Fin.val h)))
  · rintro rfl
    exact ⟨by rcases he₁ with rfl | ⟨k₁, rfl⟩ <;> simp,
      by rcases he₂ with rfl | ⟨k₂, rfl⟩ <;> simp⟩

/-- Star semigraph of Type I (`S^3_{2, n}`) on `Fin (n + 3)`, having one central 3-vertex edge
`(1, 0, 2)` and `n` 2-vertex ray edges `(0, k + 3)` incident on the middle vertex `0`. -/
def starSemigraphTypeI (n : ℕ) : Semigraph (Fin (n + 3)) where
  edges := insert (starTypeICentralEdge n) (Set.range (starTypeIRayEdge n))
  inter_subsingleton := by
    intro e₁ he₁ e₂ he₂ hne
    rw [inter_starTypeI_edges_eq_zero he₁ he₂ hne]
    exact Set.subsingleton_singleton

/-- Definitional unfolding of `starSemigraphTypeI`. -/
theorem starSemigraphTypeI_def (n : ℕ) :
    (starSemigraphTypeI n).edges =
      insert (starTypeICentralEdge n) (Set.range (starTypeIRayEdge n)) := by
  rfl

/-- Characterization of edge membership in `starSemigraphTypeI n`. -/
@[simp, grind =]
theorem mem_edges_starSemigraphTypeI {n : ℕ} {e : SemigraphEdge (Fin (n + 3))} :
    e ∈ (starSemigraphTypeI n).edges ↔
      e = starTypeICentralEdge n ∨ ∃ k : Fin n, e = starTypeIRayEdge n k := by
  rw [starSemigraphTypeI_def, Set.mem_insert_iff, Set.mem_range]; tauto

/-- Any two distinct edges of `starSemigraphTypeI n` intersect exclusively in `{0}`. -/
theorem inter_edges_starSemigraphTypeI {n : ℕ} {e₁ e₂ : SemigraphEdge (Fin (n + 3))}
    (he₁ : e₁ ∈ (starSemigraphTypeI n).edges) (he₂ : e₂ ∈ (starSemigraphTypeI n).edges)
    (hne : e₁ ≠ e₂) :
    {v : Fin (n + 3) | v ∈ e₁ ∧ v ∈ e₂} = {0} :=
  inter_starTypeI_edges_eq_zero he₁ he₂ hne

private lemma exists_edge_mem_zero_starSemigraphTypeI (n : ℕ) (u : Fin (n + 3)) :
    ∃ e ∈ (starSemigraphTypeI n).edges, u ∈ e ∧ (0 : Fin (n + 3)) ∈ e := by
  by_cases hu : u.1 < 3
  · refine ⟨starTypeICentralEdge n, by simp, mem_starTypeICentralEdge.mpr ?_, by simp⟩
    have hcases : u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · exact Or.inr (Or.inl (Fin.ext h0))
    · exact Or.inl (Fin.ext (h1.trans (val_one_fin_add_three n).symm))
    · exact Or.inr (Or.inr (Fin.ext (h2.trans (val_two_fin_add_three n).symm)))
  · let k : Fin n := ⟨u.1 - 3, by omega⟩
    exact ⟨starTypeIRayEdge n k, by simp,
      mem_starTypeIRayEdge.mpr (Or.inr (Fin.ext (by simp [k]; omega))), by simp⟩

/-- For every `n : ℕ`, the star semigraph `starSemigraphTypeI n` is connected. -/
theorem connected_starSemigraphTypeI (n : ℕ) : (starSemigraphTypeI n).Connected := by
  rw [Semigraph.connected_iff]
  refine ⟨⟨0⟩, fun u v ↦ ?_⟩
  obtain ⟨eu, heu, hu, _⟩ := exists_edge_mem_zero_starSemigraphTypeI n u
  obtain ⟨ev, hev, hv, _⟩ := exists_edge_mem_zero_starSemigraphTypeI n v
  by_cases heq : eu = ev
  · subst heq
    exact ⟨[eu], by simp, fun e he ↦ (List.mem_singleton.mp he) ▸ heu,
      by simpa using hu, by simpa using hv, List.isChain_singleton _⟩
  · refine ⟨[eu, ev], by simp, ?_, by simpa using hu, by simpa using hv, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact heu
      · exact (List.mem_singleton.mp he') ▸ hev
    · rw [List.isChain_cons_cons, inter_edges_starSemigraphTypeI heu hev heq, Set.ncard_singleton]
      exact ⟨rfl, List.isChain_singleton _⟩

/-- In `starSemigraphTypeI 0`, the central vertex `0` is a pure middle vertex. -/
theorem isPureMiddleVertex_starSemigraphTypeI_zero :
    (starSemigraphTypeI 0).IsPureMiddleVertex 0 := by
  refine ⟨⟨starTypeICentralEdge 0, by simp, by simp⟩, fun e he _ ↦ ?_⟩
  rcases mem_edges_starSemigraphTypeI.mp he with rfl | ⟨k, _⟩
  · simp
  · exact Fin.elim0 k

/-- For `1 ≤ n`, the central vertex `0` of `starSemigraphTypeI n` is a middle-end vertex. -/
theorem isMiddleEndVertex_starSemigraphTypeI_zero {n : ℕ} (hn : 1 ≤ n) :
    (starSemigraphTypeI n).IsMiddleEndVertex 0 :=
  ⟨⟨starTypeICentralEdge n, by simp, by simp⟩, ⟨starTypeIRayEdge n ⟨0, hn⟩, by simp, by simp⟩⟩

/-- Every non-central vertex `v ≠ 0` of `starSemigraphTypeI n` is a pure end vertex. -/
theorem isPureEndVertex_starSemigraphTypeI_of_ne_zero {n : ℕ} {v : Fin (n + 3)} (hv : v ≠ 0) :
    (starSemigraphTypeI n).IsPureEndVertex v := by
  obtain ⟨ev, hev, hmem, _⟩ := exists_edge_mem_zero_starSemigraphTypeI n v
  refine ⟨⟨ev, hev, hmem⟩, fun e he hve ↦ ?_⟩
  rcases mem_edges_starSemigraphTypeI.mp he with rfl | ⟨k, rfl⟩
  · rcases mem_starTypeICentralEdge.mp hve with rfl | rfl | rfl
    · exact isEndVertex_starTypeICentralEdge.mpr (Or.inl rfl)
    · exact False.elim (hv rfl)
    · exact isEndVertex_starTypeICentralEdge.mpr (Or.inr rfl)
  · exact isEndVertex_starTypeIRayEdge.mpr (mem_starTypeIRayEdge.mp hve)

/-- Vertex `1` (`v₂`) is a pure end vertex of `starSemigraphTypeI n`. -/
theorem isPureEndVertex_starSemigraphTypeI_one (n : ℕ) :
    (starSemigraphTypeI n).IsPureEndVertex 1 :=
  isPureEndVertex_starSemigraphTypeI_of_ne_zero (one_ne_zero_fin_add_three n)

/-- Vertex `2` (`v₃`) is a pure end vertex of `starSemigraphTypeI n`. -/
theorem isPureEndVertex_starSemigraphTypeI_two (n : ℕ) :
    (starSemigraphTypeI n).IsPureEndVertex 2 :=
  isPureEndVertex_starSemigraphTypeI_of_ne_zero (zero_ne_two_fin_add_three n).symm

/-- Every ray vertex `⟨k.1 + 3, _⟩` (`v_{k+4}`) is a pure end vertex of `starSemigraphTypeI n`. -/
theorem isPureEndVertex_starSemigraphTypeI_ray (n : ℕ) (k : Fin n) :
    (starSemigraphTypeI n).IsPureEndVertex ⟨k.1 + 3, by omega⟩ :=
  isPureEndVertex_starSemigraphTypeI_of_ne_zero (zero_ne_ray_fin_add_three n k).symm

/-- The central 3-vertex edge of `starSemigraphTypeI n` is a full edge. -/
theorem isFullEdge_starTypeICentralEdge (n : ℕ) :
    (starSemigraphTypeI n).IsFullEdge (starTypeICentralEdge n) := by
  refine ⟨by simp, fun v hv ↦ ?_⟩
  rcases isEndVertex_starTypeICentralEdge.mp hv with rfl | rfl
  · exact isPureEndVertex_starSemigraphTypeI_one n
  · exact isPureEndVertex_starSemigraphTypeI_two n

/-- Every 2-vertex ray edge of `starSemigraphTypeI n` is a half edge with one partial half edge
(`IsHalfEdgeOne`). -/
theorem isHalfEdgeOne_starTypeIRayEdge (n : ℕ) (k : Fin n) :
    (starSemigraphTypeI n).IsHalfEdgeOne (starTypeIRayEdge n k) :=
  ⟨by simp, ⟨0, by simp, isMiddleEndVertex_starSemigraphTypeI_zero (by have := k.2; omega)⟩,
    ⟨⟨k.1 + 3, by omega⟩, by simp, isPureEndVertex_starSemigraphTypeI_ray n k⟩⟩

private lemma isHalfEdge_starTypeIRayEdge (n : ℕ) (k : Fin n) :
    (starSemigraphTypeI n).IsHalfEdge (starTypeIRayEdge n k) :=
  ((starSemigraphTypeI n).isHalfEdge_iff_isHalfEdgeOne_or_isHalfEdgeTwo _).mpr
    (Or.inl (isHalfEdgeOne_starTypeIRayEdge n k))

/-- Total number of edges (`m`) of `starSemigraphTypeI n` is `n + 1`. -/
@[simp]
theorem edgeCount_starSemigraphTypeI (n : ℕ) :
    (starSemigraphTypeI n).edgeCount = n + 1 := by
  have hnot : starTypeICentralEdge n ∉ Set.range (starTypeIRayEdge n) := by
    rintro ⟨k, hk⟩; exact starTypeICentralEdge_ne_rayEdge n k hk.symm
  rw [Semigraph.edgeCount_def, starSemigraphTypeI_def, Set.ncard_insert_of_notMem hnot,
    Set.ncard_range_of_injective (starTypeIRayEdge_injective n), Nat.card_fin, add_comm]

/-- Number of full edges (`m₁`) of `starSemigraphTypeI n` is `1`. -/
@[simp]
theorem fullEdgeCount_starSemigraphTypeI (n : ℕ) :
    (starSemigraphTypeI n).fullEdgeCount = 1 := by
  have hset : {e | (starSemigraphTypeI n).IsFullEdge e} = {starTypeICentralEdge n} := by
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hf ↦ ?_, fun h ↦ h ▸ isFullEdge_starTypeICentralEdge n⟩
    rcases mem_edges_starSemigraphTypeI.mp hf.1 with rfl | ⟨k, rfl⟩
    · rfl
    · exact False.elim ((starSemigraphTypeI n).isFullEdge_not_isHalfEdge _ hf
        (isHalfEdge_starTypeIRayEdge n k))
  rw [Semigraph.fullEdgeCount_def, hset, Set.ncard_singleton]

/-- Number of one-sided half edges (`m₃`) of `starSemigraphTypeI n` is `n`. -/
@[simp]
theorem halfEdgeOneCount_starSemigraphTypeI (n : ℕ) :
    (starSemigraphTypeI n).halfEdgeOneCount = n := by
  have hset : {e | (starSemigraphTypeI n).IsHalfEdgeOne e} = Set.range (starTypeIRayEdge n) := by
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_range]
    refine ⟨fun hh ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ isHalfEdgeOne_starTypeIRayEdge n k⟩
    rcases mem_edges_starSemigraphTypeI.mp hh.1 with rfl | ⟨k, rfl⟩
    · exact False.elim ((starSemigraphTypeI n).isFullEdge_not_isHalfEdge _
        (isFullEdge_starTypeICentralEdge n)
        (((starSemigraphTypeI n).isHalfEdge_iff_isHalfEdgeOne_or_isHalfEdgeTwo _).mpr (Or.inl hh)))
    · exact ⟨k, rfl⟩
  rw [Semigraph.halfEdgeOneCount_def, hset,
    Set.ncard_range_of_injective (starTypeIRayEdge_injective n), Nat.card_fin]

/-- Number of quarter edges (`m₂`) of `starSemigraphTypeI n` is `0`. -/
@[simp]
theorem quarterEdgeCount_starSemigraphTypeI (n : ℕ) :
    (starSemigraphTypeI n).quarterEdgeCount = 0 := by
  have h := (starSemigraphTypeI n).edgeCount_eq_add
  simp only [edgeCount_starSemigraphTypeI, fullEdgeCount_starSemigraphTypeI,
    halfEdgeOneCount_starSemigraphTypeI] at h
  omega

/-- Number of two-sided half edges (`m₄`) of `starSemigraphTypeI n` is `0`. -/
@[simp]
theorem halfEdgeTwoCount_starSemigraphTypeI (n : ℕ) :
    (starSemigraphTypeI n).halfEdgeTwoCount = 0 := by
  have h := (starSemigraphTypeI n).edgeCount_eq_add
  simp only [edgeCount_starSemigraphTypeI, fullEdgeCount_starSemigraphTypeI,
    halfEdgeOneCount_starSemigraphTypeI] at h
  omega

private lemma adjMatrix_starTypeICentralEdge {n : ℕ} {i j : Fin (n + 3)}
    (hi : i ∈ starTypeICentralEdge n) (hj : j ∈ starTypeICentralEdge n) (hij : i ≠ j) :
    (starSemigraphTypeI n).adjMatrix i j = ((starTypeICentralEdge n).dist i j : ℝ) := by
  classical
  have he : starTypeICentralEdge n ∈ (starSemigraphTypeI n).edges := by simp
  rw [(starSemigraphTypeI n).adjMatrix_of_mem_edge he hi hj hij]
  have hf := isFullEdge_starTypeICentralEdge n
  have hnq : ¬ (starSemigraphTypeI n).IsQuarterEdge (starTypeICentralEdge n) :=
    (starSemigraphTypeI n).isFullEdge_not_isQuarterEdge _ hf
  have hnp : ¬ (starSemigraphTypeI n).IsPartialHalfEdgeOf (starTypeICentralEdge n) i j :=
    fun hp ↦ (starSemigraphTypeI n).isFullEdge_not_isHalfEdge _ hf hp.1
  simp [hnq, hnp]

private lemma adjMatrix_starTypeIRayEdge (n : ℕ) (k : Fin n) :
    (starSemigraphTypeI n).adjMatrix 0 ⟨k.1 + 3, by omega⟩ = 1 / 2 := by
  classical
  have he : starTypeIRayEdge n k ∈ (starSemigraphTypeI n).edges := by simp
  have hh := isHalfEdge_starTypeIRayEdge n k
  have hnq : ¬ (starSemigraphTypeI n).IsQuarterEdge (starTypeIRayEdge n k) :=
    fun hq ↦ (starSemigraphTypeI n).isQuarterEdge_not_isHalfEdge _ hq hh
  have hph :
      (starSemigraphTypeI n).IsPartialHalfEdgeOf (starTypeIRayEdge n k) 0 ⟨k.1 + 3, by omega⟩ :=
    (starSemigraphTypeI n).isPartialHalfEdge_of_length_eq_two_of_isHalfEdge hh
      (length_starTypeIRayEdge n k) (isEndVertex_starTypeIRayEdge.mpr (Or.inl rfl))
      (isEndVertex_starTypeIRayEdge.mpr (Or.inr rfl)) (zero_ne_ray_fin_add_three n k)
  rw [(starSemigraphTypeI n).adjMatrix_of_mem_edge he (mem_starTypeIRayEdge.mpr (Or.inl rfl))
    (mem_starTypeIRayEdge.mpr (Or.inr rfl)) (zero_ne_ray_fin_add_three n k)]
  simp [hnq, hph]

private lemma adjMatrix_starTypeI_central_zero_one (n : ℕ) :
    (starSemigraphTypeI n).adjMatrix 0 1 = 1 := by
  rw [adjMatrix_starTypeICentralEdge (by simp) (by simp) (one_ne_zero_fin_add_three n).symm,
    starTypeICentralEdge_def, SemigraphEdge.dist_tripleEdge_second_first, Nat.cast_one]

private lemma adjMatrix_starTypeI_central_zero_two (n : ℕ) :
    (starSemigraphTypeI n).adjMatrix 0 2 = 1 := by
  rw [adjMatrix_starTypeICentralEdge (by simp) (by simp) (zero_ne_two_fin_add_three n),
    starTypeICentralEdge_def, SemigraphEdge.dist_tripleEdge_second_third, Nat.cast_one]

private lemma adjMatrix_starTypeI_central_one_two (n : ℕ) :
    (starSemigraphTypeI n).adjMatrix 1 2 = 2 := by
  have h12 : (1 : Fin (n + 3)) ≠ 2 := by
    intro h; have hv := congrArg Fin.val h
    rw [val_one_fin_add_three, val_two_fin_add_three] at hv; omega
  rw [adjMatrix_starTypeICentralEdge (by simp) (by simp) h12, starTypeICentralEdge_def,
    SemigraphEdge.dist_tripleEdge_first_third]
  norm_num

/-- Exact entrywise formula for the `(n + 3) × (n + 3)` adjacency matrix of
`starSemigraphTypeI n`. -/
theorem adjMatrix_starSemigraphTypeI_apply (n : ℕ) (i j : Fin (n + 3)) :
    (starSemigraphTypeI n).adjMatrix i j =
      if i = j then 0
      else if (i.1 = 0 ∧ (j.1 = 1 ∨ j.1 = 2)) ∨ (j.1 = 0 ∧ (i.1 = 1 ∨ i.1 = 2)) then 1
      else if (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) then 2
      else if (i.1 = 0 ∧ 3 ≤ j.1) ∨ (j.1 = 0 ∧ 3 ≤ i.1) then 1 / 2
      else 0 := by
  split_ifs with hij h1 h2 h3
  · exact hij ▸ (starSemigraphTypeI n).adjMatrix_self i
  · rcases h1 with ⟨hi0, hj1 | hj2⟩ | ⟨hj0, hi1 | hi2⟩
    · rw [(Fin.ext hi0 : i = 0), Fin.ext (hj1.trans (val_one_fin_add_three n).symm)]
      exact adjMatrix_starTypeI_central_zero_one n
    · rw [(Fin.ext hi0 : i = 0), Fin.ext (hj2.trans (val_two_fin_add_three n).symm)]
      exact adjMatrix_starTypeI_central_zero_two n
    · rw [(starSemigraphTypeI n).adjMatrix_comm, (Fin.ext hj0 : j = 0),
        Fin.ext (hi1.trans (val_one_fin_add_three n).symm)]
      exact adjMatrix_starTypeI_central_zero_one n
    · rw [(starSemigraphTypeI n).adjMatrix_comm, (Fin.ext hj0 : j = 0),
        Fin.ext (hi2.trans (val_two_fin_add_three n).symm)]
      exact adjMatrix_starTypeI_central_zero_two n
  · rcases h2 with ⟨hi1, hj2⟩ | ⟨hi2, hj1⟩
    · rw [Fin.ext (hi1.trans (val_one_fin_add_three n).symm),
        Fin.ext (hj2.trans (val_two_fin_add_three n).symm)]
      exact adjMatrix_starTypeI_central_one_two n
    · rw [(starSemigraphTypeI n).adjMatrix_comm,
        Fin.ext (hj1.trans (val_one_fin_add_three n).symm),
        Fin.ext (hi2.trans (val_two_fin_add_three n).symm)]
      exact adjMatrix_starTypeI_central_one_two n
  · rcases h3 with ⟨hi0, hj3⟩ | ⟨hj0, hi3⟩
    · obtain ⟨k, hk⟩ : ∃ k : Fin n, j.1 = k.1 + 3 := ⟨⟨j.1 - 3, by omega⟩, by simp; omega⟩
      rw [(Fin.ext hi0 : i = 0), (Fin.ext hk : j = ⟨k.1 + 3, by omega⟩)]
      exact adjMatrix_starTypeIRayEdge n k
    · obtain ⟨k, hk⟩ : ∃ k : Fin n, i.1 = k.1 + 3 := ⟨⟨i.1 - 3, by omega⟩, by simp; omega⟩
      rw [(starSemigraphTypeI n).adjMatrix_comm, (Fin.ext hj0 : j = 0),
        (Fin.ext hk : i = ⟨k.1 + 3, by omega⟩)]
      exact adjMatrix_starTypeIRayEdge n k
  · apply (starSemigraphTypeI n).adjMatrix_eq_zero_of_not_adj
    rintro ⟨_, e, he, hie, hje⟩
    have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    rcases mem_edges_starSemigraphTypeI.mp he with rfl | ⟨k, rfl⟩
    · have hi_lt := val_lt_three_of_mem_central hie
      have hj_lt := val_lt_three_of_mem_central hje
      omega
    · rcases mem_starTypeIRayEdge.mp hie with rfl | rfl <;>
        rcases mem_starTypeIRayEdge.mp hje with rfl | rfl
      · exact hij rfl
      · exact h3 (Or.inl ⟨rfl, by simp⟩)
      · exact h3 (Or.inr ⟨rfl, by simp⟩)
      · exact hij rfl

private def starTypeIEquiv (n : ℕ) : Fin 3 ⊕ Fin n ≃ Fin (n + 3) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 3 n))

private lemma val_starTypeIEquiv_inl (n : ℕ) (i : Fin 3) :
    (starTypeIEquiv n (Sum.inl i)).1 = i.1 := by simp [starTypeIEquiv]

private lemma val_starTypeIEquiv_inr (n : ℕ) (k : Fin n) :
    (starTypeIEquiv n (Sum.inr k)).1 = 3 + k.1 := by simp [starTypeIEquiv]; omega

private lemma eval_charpoly_starSemigraphTypeI_of_two_lt (n : ℕ) {t : ℝ} (ht : 2 < t) :
    ((starSemigraphTypeI n).adjMatrix.charpoly).eval t =
      t ^ n * (t ^ 3 - 6 * t - 4 - (n : ℝ) / (4 * t) * (t ^ 2 - 4)) := by
  have ht0 : t ≠ 0 := by linarith
  let M₁₁ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = j then t else if i = 0 ∨ j = 0 then -1 else -2
  let M₁₂ : Matrix (Fin 3) (Fin n) ℝ := Matrix.of fun i _ ↦ if i = 0 then -(1 / 2 : ℝ) else 0
  let M₂₁ : Matrix (Fin n) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j = 0 then -(1 / 2 : ℝ) else 0
  let D : Matrix (Fin n) (Fin n) ℝ := t • 1
  have hsub :
      (Matrix.scalar (Fin (n + 3)) t - (starSemigraphTypeI n).adjMatrix).submatrix
        (starTypeIEquiv n) (starTypeIEquiv n) = Matrix.fromBlocks M₁₁ M₁₂ M₂₁ D := by
    ext x y
    rcases x with i | k₁ <;> rcases y with j | k₂
    · simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, (starTypeIEquiv n).injective.eq_iff, Sum.inl.injEq,
        adjMatrix_starSemigraphTypeI_apply, val_starTypeIEquiv_inl, Matrix.fromBlocks_apply₁₁,
        M₁₁, Matrix.of_apply]
      fin_cases i <;> fin_cases j <;> simp
    · have hne : starTypeIEquiv n (Sum.inl i) ≠ starTypeIEquiv n (Sum.inr k₂) :=
        (starTypeIEquiv n).injective.ne (by simp)
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, hne, ↓reduceIte, adjMatrix_starSemigraphTypeI_apply,
        val_starTypeIEquiv_inl, val_starTypeIEquiv_inr, Matrix.fromBlocks_apply₁₂,
        M₁₂, Matrix.of_apply, zero_sub]
      fin_cases i <;> simp <;> omega
    · have hne : starTypeIEquiv n (Sum.inr k₁) ≠ starTypeIEquiv n (Sum.inl j) :=
        (starTypeIEquiv n).injective.ne (by simp)
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, hne, ↓reduceIte, adjMatrix_starSemigraphTypeI_apply,
        val_starTypeIEquiv_inl, val_starTypeIEquiv_inr, Matrix.fromBlocks_apply₂₁,
        M₂₁, Matrix.of_apply, zero_sub]
      fin_cases j <;> simp <;> omega
    · simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, (starTypeIEquiv n).injective.eq_iff, Sum.inr.injEq,
        adjMatrix_starSemigraphTypeI_apply, val_starTypeIEquiv_inr, Matrix.fromBlocks_apply₂₂,
        D, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hk : k₁ = k₂
      · subst hk; simp
      · have h2 : ¬ ((3 + k₁.1 = 1 ∧ 3 + k₂.1 = 2) ∨ (3 + k₁.1 = 2 ∧ 3 + k₂.1 = 1)) := by omega
        simp [hk, h2]
  let Dinv : Matrix (Fin n) (Fin n) ℝ := t⁻¹ • 1
  have hDinv_left : Dinv * D = 1 := by
    change (t⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (t • 1) = 1
    rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ ht0, one_smul]
  have hDinv_right : D * Dinv = 1 := by
    change (t • (1 : Matrix (Fin n) (Fin n) ℝ)) * (t⁻¹ • 1) = 1
    rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ ht0, one_smul]
  have : Invertible D := ⟨Dinv, hDinv_left, hDinv_right⟩
  have hinvD : ⅟D = Dinv := invOf_eq_right_inv hDinv_right
  have hdetD : D.det = t ^ n := by simp [D, Fintype.card_fin]
  have hschur :
      M₁₁ - M₁₂ * ⅟D * M₂₁ =
        Matrix.of fun i j : Fin 3 ↦
          if i = 0 ∧ j = 0 then t - (n : ℝ) / (4 * t) else M₁₁ i j := by
    rw [hinvD]
    ext i j
    change M₁₁ i j - (M₁₂ * (t⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) * M₂₁) i j = _
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul, Matrix.of_apply]
    by_cases hij : i = 0 ∧ j = 0
    · rcases hij with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, M₁₁, M₁₂, M₂₁, Matrix.of_apply, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      ring
    · simp only [hij, ↓reduceIte]
      have hsum : ∑ k : Fin n, M₁₂ i k * M₂₁ k j = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hi0 : i = 0
        · have hj0 : j ≠ 0 := fun hj0 ↦ hij ⟨hi0, hj0⟩
          simp [M₂₁, hj0]
        · simp [M₁₂, hi0]
      rw [hsum, mul_zero, sub_zero]
  have hdetS :
      (Matrix.of fun i j : Fin 3 ↦
        if i = 0 ∧ j = 0 then t - (n : ℝ) / (4 * t) else M₁₁ i j).det =
        t ^ 3 - 6 * t - 4 - (n : ℝ) / (4 * t) * (t ^ 2 - 4) := by
    rw [Matrix.det_fin_three]
    simp only [M₁₁, Matrix.of_apply, Fin.isValue]
    norm_num
    ring
  rw [Matrix.eval_charpoly, ← Matrix.det_submatrix_equiv_self (starTypeIEquiv n), hsub,
    Matrix.det_fromBlocks₂₂, hdetD, hschur, hdetS]

/-- Characteristic polynomial of `starSemigraphTypeI 0` ($S^3_{2, 0}$):
`X ^ 3 - 6 * X - 4`. -/
theorem charpoly_adjMatrix_starSemigraphTypeI_zero :
    (starSemigraphTypeI 0).adjMatrix.charpoly = X ^ 3 - 6 * X - 4 := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Ioi_infinite (2 : ℝ)).mono fun t ht ↦ ?_
  simp only [Set.mem_Ioi] at ht
  simp [eval_charpoly_starSemigraphTypeI_of_two_lt 0 ht]

/-- Cubic factor `X ^ 3 - 2 * X ^ 2 - ((n + 8) / 4) * X + n / 2` appearing in the characteristic
polynomial of `starSemigraphTypeI n`. -/
noncomputable def starTypeICubic (n : ℕ) : ℝ[X] :=
  X ^ 3 - 2 * X ^ 2 - C (((n : ℝ) + 8) / 4) * X + C ((n : ℝ) / 2)

/-- Definitional unfolding of `starTypeICubic`. -/
theorem starTypeICubic_def (n : ℕ) :
    starTypeICubic n = X ^ 3 - 2 * X ^ 2 - C (((n : ℝ) + 8) / 4) * X + C ((n : ℝ) / 2) := by
  rfl

theorem monic_starTypeICubic (n : ℕ) : (starTypeICubic n).Monic := by
  rw [starTypeICubic_def]; monicity!

theorem natDegree_starTypeICubic (n : ℕ) : (starTypeICubic n).natDegree = 3 := by
  rw [starTypeICubic_def]; compute_degree!

theorem starTypeICubic_ne_zero (n : ℕ) : starTypeICubic n ≠ 0 :=
  (monic_starTypeICubic n).ne_zero

/-- Characteristic polynomial of the adjacency matrix of `starSemigraphTypeI n` ($S^3_{2, n}$) for
`1 ≤ n`. -/
theorem charpoly_adjMatrix_starSemigraphTypeI {n : ℕ} (hn : 1 ≤ n) :
    (starSemigraphTypeI n).adjMatrix.charpoly =
      X ^ (n - 1) * (X + 2) *
        (X ^ 3 - 2 * X ^ 2 - C (((n : ℝ) + 8) / 4) * X + C ((n : ℝ) / 2)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Ioi_infinite (2 : ℝ)).mono fun t ht ↦ ?_
  simp only [Set.mem_Ioi] at ht
  have ht0 : t ≠ 0 := by linarith
  simp only [Set.mem_ofPred_eq, eval_charpoly_starSemigraphTypeI_of_two_lt n ht,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_ofNat]
  have hpow : t ^ n = t ^ (n - 1) * t := by
    conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
  rw [hpow]
  field_simp
  ring

/-- Characteristic polynomial of `starSemigraphTypeI n` written in terms of `starTypeICubic n`. -/
theorem charpoly_adjMatrix_starSemigraphTypeI_eq_mul_cubic {n : ℕ} (hn : 1 ≤ n) :
    (starSemigraphTypeI n).adjMatrix.charpoly = X ^ (n - 1) * (X + 2) * starTypeICubic n := by
  rw [starTypeICubic_def, charpoly_adjMatrix_starSemigraphTypeI hn]

/-- Full eigenvalue multiset (spectrum with multiplicities) of `starSemigraphTypeI n` for
`1 ≤ n`: `n - 1` copies of `0`, `-2`, and the three real roots of `starTypeICubic n`. -/
theorem spectrumMultiset_starSemigraphTypeI {n : ℕ} (hn : 1 ≤ n) :
    (starSemigraphTypeI n).spectrumMultiset =
      Multiset.replicate (n - 1) 0 + {-2} + (starTypeICubic n).roots := by
  rw [(starSemigraphTypeI n).spectrumMultiset_def,
    charpoly_adjMatrix_starSemigraphTypeI_eq_mul_cubic hn]
  have hX2_eq : (X + 2 : ℝ[X]) = X - C (-2) := by ext k; rcases k with _ | _ | k <;> simp
  have hXpow : (X : ℝ[X]) ^ (n - 1) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hX2 : (X + 2 : ℝ[X]) ≠ 0 := hX2_eq ▸ Polynomial.X_sub_C_ne_zero (-2)
  have hcub : starTypeICubic n ≠ 0 := starTypeICubic_ne_zero n
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hXpow hX2) hcub),
    Polynomial.roots_mul (mul_ne_zero hXpow hX2), Polynomial.roots_pow, Polynomial.roots_X,
    hX2_eq, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

/-- For `1 ≤ n`, `starTypeICubic n` has three real roots (counted with multiplicity). -/
theorem card_roots_starTypeICubic {n : ℕ} (hn : 1 ≤ n) :
    (starTypeICubic n).roots.card = 3 := by
  have hcard := (starSemigraphTypeI n).card_spectrumMultiset
  rw [Fintype.card_fin, spectrumMultiset_starSemigraphTypeI hn, Multiset.card_add,
    Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton] at hcard
  omega

/-- For `1 ≤ n`, the cubic factor `starTypeICubic n` splits completely over `ℝ`. -/
theorem splits_starTypeICubic {n : ℕ} (hn : 1 ≤ n) : (starTypeICubic n).Splits := by
  rw [Polynomial.splits_iff_card_roots, card_roots_starTypeICubic hn, natDegree_starTypeICubic]

/-- For `1 ≤ n`, the eigenvalue `0` of `starSemigraphTypeI n` has exact multiplicity `n - 1`. -/
theorem eigenvalueMultiplicity_starSemigraphTypeI_zero {n : ℕ} (hn : 1 ≤ n) :
    (starSemigraphTypeI n).eigenvalueMultiplicity 0 = n - 1 := by
  rw [(starSemigraphTypeI n).eigenvalueMultiplicity_def, spectrumMultiset_starSemigraphTypeI hn,
    Multiset.count_add, Multiset.count_add, Multiset.count_replicate_self,
    Multiset.count_singleton]
  have hnot : (0 : ℝ) ∉ (starTypeICubic n).roots := by
    rw [Polynomial.mem_roots (starTypeICubic_ne_zero n), Polynomial.IsRoot.def, starTypeICubic_def]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hc0 : Multiset.count (0 : ℝ) (starTypeICubic n).roots = 0 :=
    Multiset.count_eq_zero.mpr hnot
  have hne : (0 : ℝ) ≠ -2 := by norm_num
  simp [hne, hc0]

/-- For `1 ≤ n` and `n ≠ 12`, the eigenvalue `-2` of `starSemigraphTypeI n` has multiplicity `1`. -/
theorem eigenvalueMultiplicity_starSemigraphTypeI_neg_two {n : ℕ} (hn : 1 ≤ n) (hne12 : n ≠ 12) :
    (starSemigraphTypeI n).eigenvalueMultiplicity (-2) = 1 := by
  rw [(starSemigraphTypeI n).eigenvalueMultiplicity_def, spectrumMultiset_starSemigraphTypeI hn,
    Multiset.count_add, Multiset.count_add, Multiset.count_replicate, Multiset.count_singleton_self]
  have hnot : (-2 : ℝ) ∉ (starTypeICubic n).roots := by
    rw [Polynomial.mem_roots (starTypeICubic_ne_zero n), Polynomial.IsRoot.def, starTypeICubic_def]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]
    intro heval
    have hnR : (n : ℝ) = 12 := by linarith
    exact hne12 (by exact_mod_cast hnR)
  have hc0 : Multiset.count (-2 : ℝ) (starTypeICubic n).roots = 0 :=
    Multiset.count_eq_zero.mpr hnot
  have hne0 : (0 : ℝ) ≠ -2 := by norm_num
  simp [hne0, hc0]

/-- At `n = 12`, `-2` is also a simple root of `starTypeICubic 12 = (X + 2)(X - 1)(X - 3)`, so
`-2` has eigenvalue multiplicity `2` in `starSemigraphTypeI 12`. -/
theorem eigenvalueMultiplicity_starSemigraphTypeI_twelve_neg_two :
    (starSemigraphTypeI 12).eigenvalueMultiplicity (-2) = 2 := by
  rw [(starSemigraphTypeI 12).eigenvalueMultiplicity_def,
    spectrumMultiset_starSemigraphTypeI (by omega)]
  have hfac : starTypeICubic 12 = (X - C (-2)) * ((X - C 1) * (X - C 3)) := by
    rw [starTypeICubic_def]
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ioi_infinite (2 : ℝ)).mono fun t _ ↦ ?_
    simp only [Set.mem_ofPred_eq, Nat.cast_ofNat, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_ofNat]
    ring
  have h1 : (X - C (-2) : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h2 : (X - C (1 : ℝ)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h3 : (X - C (3 : ℝ)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  rw [hfac, Polynomial.roots_mul (mul_ne_zero h1 (mul_ne_zero h2 h3)),
    Polynomial.roots_mul (mul_ne_zero h2 h3), Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp only [Multiset.count_add, Multiset.count_replicate, Multiset.count_singleton_self,
    Multiset.count_singleton]
  norm_num

/-! ### 3. 3-Uniform Star Semigraphs of Type II (`starSemigraphTypeII`, $S^3_n$) -/

private lemma left_ne_zero_starTypeII (n : ℕ) (k : Fin n) :
    (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * n + 1)) ≠ 0 := by
  intro h; have hv := congrArg Fin.val h; simp at hv

private lemma zero_ne_right_starTypeII (n : ℕ) (k : Fin n) :
    (0 : Fin (2 * n + 1)) ≠ ⟨2 * k.1 + 2, by omega⟩ := by
  intro h; have hv := congrArg Fin.val h; simp at hv

private lemma left_ne_right_starTypeII (n : ℕ) (k : Fin n) :
    (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨2 * k.1 + 2, by omega⟩ := by
  intro h; have hv := congrArg Fin.val h; simp at hv

/-- The `k`-th 3-vertex edge `(2k + 1, 0, 2k + 2)` of `starSemigraphTypeII n`, having middle vertex
`0` and end vertices `2k + 1` and `2k + 2`. -/
def starTypeIIEdge (n : ℕ) (k : Fin n) : SemigraphEdge (Fin (2 * n + 1)) :=
  SemigraphEdge.tripleEdge ⟨2 * k.1 + 1, by omega⟩ 0 ⟨2 * k.1 + 2, by omega⟩
    (by intro h; have hv := congrArg Fin.val h; simp at hv)
    (by intro h; have hv := congrArg Fin.val h; simp at hv)
    (by intro h; have hv := congrArg Fin.val h; simp at hv)

/-- Definitional unfolding of `starTypeIIEdge`. -/
theorem starTypeIIEdge_def (n : ℕ) (k : Fin n) :
    starTypeIIEdge n k =
      SemigraphEdge.tripleEdge ⟨2 * k.1 + 1, by omega⟩ 0 ⟨2 * k.1 + 2, by omega⟩
        (by intro h; have hv := congrArg Fin.val h; simp at hv)
        (by intro h; have hv := congrArg Fin.val h; simp at hv)
        (by intro h; have hv := congrArg Fin.val h; simp at hv) := by
  rfl

@[simp, grind =]
theorem mem_starTypeIIEdge {n : ℕ} {k : Fin n} {v : Fin (2 * n + 1)} :
    v ∈ starTypeIIEdge n k ↔
      v = ⟨2 * k.1 + 1, by omega⟩ ∨ v = 0 ∨ v = ⟨2 * k.1 + 2, by omega⟩ := by
  rw [starTypeIIEdge_def, SemigraphEdge.mem_tripleEdge]

@[simp, grind =]
theorem length_starTypeIIEdge (n : ℕ) (k : Fin n) : (starTypeIIEdge n k).length = 3 := by
  rw [starTypeIIEdge_def, SemigraphEdge.length_tripleEdge]

@[simp, grind =]
theorem isEndVertex_starTypeIIEdge {n : ℕ} {k : Fin n} {v : Fin (2 * n + 1)} :
    (starTypeIIEdge n k).IsEndVertex v ↔
      v = ⟨2 * k.1 + 1, by omega⟩ ∨ v = ⟨2 * k.1 + 2, by omega⟩ := by
  rw [starTypeIIEdge_def, SemigraphEdge.isEndVertex_tripleEdge]

@[simp, grind =]
theorem isMiddleVertex_starTypeIIEdge {n : ℕ} {k : Fin n} {v : Fin (2 * n + 1)} :
    (starTypeIIEdge n k).IsMiddleVertex v ↔ v = 0 := by
  rw [starTypeIIEdge_def, SemigraphEdge.isMiddleVertex_tripleEdge]

theorem starTypeIIEdge_injective (n : ℕ) : Function.Injective (starTypeIIEdge n) := by
  intro k₁ k₂ h
  rw [starTypeIIEdge_def, starTypeIIEdge_def, SemigraphEdge.tripleEdge_eq_iff] at h
  rcases h.2 with ⟨h₁, _⟩ | ⟨h₁, _⟩
  · have hval := congrArg Fin.val h₁; simp only at hval; exact Fin.ext (by omega)
  · have hval := congrArg Fin.val h₁; simp only at hval; omega

@[simp, grind =]
theorem starTypeIIEdge_inj {n : ℕ} {k₁ k₂ : Fin n} :
    starTypeIIEdge n k₁ = starTypeIIEdge n k₂ ↔ k₁ = k₂ :=
  (starTypeIIEdge_injective n).eq_iff

private lemma inter_starTypeII_edges_eq_zero {n : ℕ} {e₁ e₂ : SemigraphEdge (Fin (2 * n + 1))}
    (he₁ : e₁ ∈ Set.range (starTypeIIEdge n)) (he₂ : e₂ ∈ Set.range (starTypeIIEdge n))
    (hne : e₁ ≠ e₂) :
    {v : Fin (2 * n + 1) | v ∈ e₁ ∧ v ∈ e₂} = {0} := by
  rcases he₁ with ⟨k₁, rfl⟩
  rcases he₂ with ⟨k₂, rfl⟩
  have hk : k₁.1 ≠ k₂.1 := fun h ↦ hne (congrArg (starTypeIIEdge n) (Fin.ext h))
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_starTypeIIEdge]
  constructor
  · rintro ⟨hv₁, hv₂⟩
    have h₁ : v.1 = 2 * k₁.1 + 1 ∨ v.1 = 0 ∨ v.1 = 2 * k₁.1 + 2 := by
      rcases hv₁ with rfl | rfl | rfl <;> simp
    have h₂ : v.1 = 2 * k₂.1 + 1 ∨ v.1 = 0 ∨ v.1 = 2 * k₂.1 + 2 := by
      rcases hv₂ with rfl | rfl | rfl <;> simp
    apply Fin.ext
    rw [Fin.val_zero]
    omega
  · rintro rfl
    exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩

/-- 3-uniform star semigraph of Type II (`S^3_n`) on `Fin (2 * n + 1)`, consisting of `n`
3-vertex edges `(2k + 1, 0, 2k + 2)` sharing the central middle vertex `0`. -/
def starSemigraphTypeII (n : ℕ) : Semigraph (Fin (2 * n + 1)) where
  edges := Set.range (starTypeIIEdge n)
  inter_subsingleton := by
    intro e₁ he₁ e₂ he₂ hne
    rw [inter_starTypeII_edges_eq_zero he₁ he₂ hne]
    exact Set.subsingleton_singleton

/-- Definitional unfolding of `starSemigraphTypeII`. -/
theorem starSemigraphTypeII_def (n : ℕ) :
    (starSemigraphTypeII n).edges = Set.range (starTypeIIEdge n) := by
  rfl

/-- Characterization of edge membership in `starSemigraphTypeII n`. -/
@[simp, grind =]
theorem mem_edges_starSemigraphTypeII {n : ℕ} {e : SemigraphEdge (Fin (2 * n + 1))} :
    e ∈ (starSemigraphTypeII n).edges ↔ ∃ k : Fin n, e = starTypeIIEdge n k := by
  rw [starSemigraphTypeII_def, Set.mem_range]; tauto

/-- Any two distinct edges of `starSemigraphTypeII n` intersect exclusively in `{0}`. -/
theorem inter_edges_starSemigraphTypeII {n : ℕ} {e₁ e₂ : SemigraphEdge (Fin (2 * n + 1))}
    (he₁ : e₁ ∈ (starSemigraphTypeII n).edges) (he₂ : e₂ ∈ (starSemigraphTypeII n).edges)
    (hne : e₁ ≠ e₂) :
    {v : Fin (2 * n + 1) | v ∈ e₁ ∧ v ∈ e₂} = {0} :=
  inter_starTypeII_edges_eq_zero he₁ he₂ hne

/-- Every edge of `starSemigraphTypeII n` has length `3` (3-uniformity). -/
theorem length_eq_three_of_mem_starSemigraphTypeII {n : ℕ} {e : SemigraphEdge (Fin (2 * n + 1))}
    (he : e ∈ (starSemigraphTypeII n).edges) : e.length = 3 := by
  rcases mem_edges_starSemigraphTypeII.mp he with ⟨k, rfl⟩
  exact length_starTypeIIEdge n k

private lemma exists_edge_mem_zero_starSemigraphTypeII {n : ℕ} (hn : 1 ≤ n)
    (u : Fin (2 * n + 1)) :
    ∃ e ∈ (starSemigraphTypeII n).edges, u ∈ e ∧ (0 : Fin (2 * n + 1)) ∈ e := by
  by_cases hu0 : u.1 = 0
  · have hu : u = 0 := Fin.ext hu0
    subst hu
    exact ⟨starTypeIIEdge n ⟨0, hn⟩, by simp, by simp, by simp⟩
  · let k : Fin n := ⟨(u.1 - 1) / 2, by omega⟩
    refine ⟨starTypeIIEdge n k, by simp, ?_, by simp⟩
    rw [mem_starTypeIIEdge]
    by_cases hmod : (u.1 - 1) % 2 = 0
    · exact Or.inl (Fin.ext (by simp [k]; omega))
    · exact Or.inr (Or.inr (Fin.ext (by simp [k]; omega)))

/-- For `1 ≤ n`, the 3-uniform star semigraph `starSemigraphTypeII n` is connected. -/
theorem connected_starSemigraphTypeII {n : ℕ} (hn : 1 ≤ n) :
    (starSemigraphTypeII n).Connected := by
  rw [Semigraph.connected_iff]
  refine ⟨⟨0⟩, fun u v ↦ ?_⟩
  obtain ⟨eu, heu, hu, _⟩ := exists_edge_mem_zero_starSemigraphTypeII hn u
  obtain ⟨ev, hev, hv, _⟩ := exists_edge_mem_zero_starSemigraphTypeII hn v
  by_cases heq : eu = ev
  · subst heq
    exact ⟨[eu], by simp, fun e he ↦ (List.mem_singleton.mp he) ▸ heu,
      by simpa using hu, by simpa using hv, List.isChain_singleton _⟩
  · refine ⟨[eu, ev], by simp, ?_, by simpa using hu, by simpa using hv, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact heu
      · exact (List.mem_singleton.mp he') ▸ hev
    · rw [List.isChain_cons_cons, inter_edges_starSemigraphTypeII heu hev heq, Set.ncard_singleton]
      exact ⟨rfl, List.isChain_singleton _⟩

/-- For `1 ≤ n`, the central vertex `0` of `starSemigraphTypeII n` is a pure middle vertex. -/
theorem isPureMiddleVertex_starSemigraphTypeII_zero {n : ℕ} (hn : 1 ≤ n) :
    (starSemigraphTypeII n).IsPureMiddleVertex 0 := by
  refine ⟨⟨starTypeIIEdge n ⟨0, hn⟩, by simp, by simp⟩, fun e he _ ↦ ?_⟩
  rcases mem_edges_starSemigraphTypeII.mp he with ⟨k, rfl⟩; simp

/-- Every non-central vertex `i ≠ 0` of `starSemigraphTypeII n` is a pure end vertex. -/
theorem isPureEndVertex_starSemigraphTypeII_of_ne_zero {n : ℕ} {i : Fin (2 * n + 1)}
    (hi : i ≠ 0) :
    (starSemigraphTypeII n).IsPureEndVertex i := by
  have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
  obtain ⟨ei, hei, hmem, _⟩ := exists_edge_mem_zero_starSemigraphTypeII (by omega) i
  refine ⟨⟨ei, hei, hmem⟩, fun e he hie ↦ ?_⟩
  rcases mem_edges_starSemigraphTypeII.mp he with ⟨k, rfl⟩
  rcases mem_starTypeIIEdge.mp hie with rfl | rfl | rfl
  · exact isEndVertex_starTypeIIEdge.mpr (Or.inl rfl)
  · exact False.elim (hi rfl)
  · exact isEndVertex_starTypeIIEdge.mpr (Or.inr rfl)

/-- Every edge of `starSemigraphTypeII n` is a full edge. -/
theorem isFullEdge_starTypeIIEdge (n : ℕ) (k : Fin n) :
    (starSemigraphTypeII n).IsFullEdge (starTypeIIEdge n k) := by
  refine ⟨by simp, fun v hv ↦ ?_⟩
  rcases isEndVertex_starTypeIIEdge.mp hv with rfl | rfl
  · exact isPureEndVertex_starSemigraphTypeII_of_ne_zero (left_ne_zero_starTypeII n k)
  · exact isPureEndVertex_starSemigraphTypeII_of_ne_zero (zero_ne_right_starTypeII n k).symm

/-- Total number of edges (`m`) of `starSemigraphTypeII n` is `n`. -/
@[simp]
theorem edgeCount_starSemigraphTypeII (n : ℕ) :
    (starSemigraphTypeII n).edgeCount = n := by
  rw [Semigraph.edgeCount_def, starSemigraphTypeII_def,
    Set.ncard_range_of_injective (starTypeIIEdge_injective n), Nat.card_fin]

/-- Number of full edges (`m₁`) of `starSemigraphTypeII n` is `n`. -/
@[simp]
theorem fullEdgeCount_starSemigraphTypeII (n : ℕ) :
    (starSemigraphTypeII n).fullEdgeCount = n := by
  have hset : {e | (starSemigraphTypeII n).IsFullEdge e} = Set.range (starTypeIIEdge n) := by
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun hf ↦ by rcases mem_edges_starSemigraphTypeII.mp hf.1 with ⟨k, rfl⟩; exact ⟨k, rfl⟩,
      fun ⟨k, hk⟩ ↦ hk ▸ isFullEdge_starTypeIIEdge n k⟩
  rw [Semigraph.fullEdgeCount_def, hset,
    Set.ncard_range_of_injective (starTypeIIEdge_injective n), Nat.card_fin]

/-- Number of quarter edges (`m₂`) of `starSemigraphTypeII n` is `0`. -/
@[simp]
theorem quarterEdgeCount_starSemigraphTypeII (n : ℕ) :
    (starSemigraphTypeII n).quarterEdgeCount = 0 := by
  have h := (starSemigraphTypeII n).edgeCount_eq_add
  simp only [edgeCount_starSemigraphTypeII, fullEdgeCount_starSemigraphTypeII] at h; omega

/-- Number of one-sided half edges (`m₃`) of `starSemigraphTypeII n` is `0`. -/
@[simp]
theorem halfEdgeOneCount_starSemigraphTypeII (n : ℕ) :
    (starSemigraphTypeII n).halfEdgeOneCount = 0 := by
  have h := (starSemigraphTypeII n).edgeCount_eq_add
  simp only [edgeCount_starSemigraphTypeII, fullEdgeCount_starSemigraphTypeII] at h; omega

/-- Number of two-sided half edges (`m₄`) of `starSemigraphTypeII n` is `0`. -/
@[simp]
theorem halfEdgeTwoCount_starSemigraphTypeII (n : ℕ) :
    (starSemigraphTypeII n).halfEdgeTwoCount = 0 := by
  have h := (starSemigraphTypeII n).edgeCount_eq_add
  simp only [edgeCount_starSemigraphTypeII, fullEdgeCount_starSemigraphTypeII] at h; omega

private lemma adjMatrix_starTypeIIEdge {n : ℕ} (k : Fin n) {i j : Fin (2 * n + 1)}
    (hi : i ∈ starTypeIIEdge n k) (hj : j ∈ starTypeIIEdge n k) (hij : i ≠ j) :
    (starSemigraphTypeII n).adjMatrix i j = ((starTypeIIEdge n k).dist i j : ℝ) := by
  classical
  have he : starTypeIIEdge n k ∈ (starSemigraphTypeII n).edges := by simp
  rw [(starSemigraphTypeII n).adjMatrix_of_mem_edge he hi hj hij]
  have hf := isFullEdge_starTypeIIEdge n k
  have hnq : ¬ (starSemigraphTypeII n).IsQuarterEdge (starTypeIIEdge n k) :=
    (starSemigraphTypeII n).isFullEdge_not_isQuarterEdge _ hf
  have hnp : ¬ (starSemigraphTypeII n).IsPartialHalfEdgeOf (starTypeIIEdge n k) i j :=
    fun hp ↦ (starSemigraphTypeII n).isFullEdge_not_isHalfEdge _ hf hp.1
  simp [hnq, hnp]

private lemma adjMatrix_starTypeII_zero_ne {n : ℕ} {j : Fin (2 * n + 1)} (hj0 : j.1 ≠ 0) :
    (starSemigraphTypeII n).adjMatrix 0 j = 1 := by
  obtain ⟨k, hk⟩ : ∃ k : Fin n, (j.1 - 1) / 2 = k.1 := ⟨⟨(j.1 - 1) / 2, by omega⟩, rfl⟩
  by_cases hmod : (j.1 - 1) % 2 = 0
  · have hj_eq : j = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hj_eq, adjMatrix_starTypeIIEdge k (by simp) (by simp)
      (left_ne_zero_starTypeII n k).symm, starTypeIIEdge_def,
      SemigraphEdge.dist_tripleEdge_second_first, Nat.cast_one]
  · have hj_eq : j = ⟨2 * k.1 + 2, by omega⟩ := Fin.ext (by simp; omega)
    rw [hj_eq, adjMatrix_starTypeIIEdge k (by simp) (by simp) (zero_ne_right_starTypeII n k),
      starTypeIIEdge_def, SemigraphEdge.dist_tripleEdge_second_third, Nat.cast_one]

/-- Exact entrywise formula for the `(2 * n + 1) × (2 * n + 1)` adjacency matrix of
`starSemigraphTypeII n`. -/
theorem adjMatrix_starSemigraphTypeII_apply (n : ℕ) (i j : Fin (2 * n + 1)) :
    (starSemigraphTypeII n).adjMatrix i j =
      if i = j then 0
      else if (i.1 = 0 ∧ j.1 ≠ 0) ∨ (j.1 = 0 ∧ i.1 ≠ 0) then 1
      else if i.1 ≠ 0 ∧ j.1 ≠ 0 ∧ (i.1 - 1) / 2 = (j.1 - 1) / 2 then 2
      else 0 := by
  split_ifs with hij h1 h2
  · exact hij ▸ (starSemigraphTypeII n).adjMatrix_self i
  · rcases h1 with ⟨hi0, hj0⟩ | ⟨hj0, hi0⟩
    · rw [(Fin.ext hi0 : i = 0)]; exact adjMatrix_starTypeII_zero_ne hj0
    · rw [(starSemigraphTypeII n).adjMatrix_comm, (Fin.ext hj0 : j = 0)]
      exact adjMatrix_starTypeII_zero_ne hi0
  · rcases h2 with ⟨hi0, hj0, hdiv⟩
    have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    obtain ⟨k, hk⟩ : ∃ k : Fin n, (i.1 - 1) / 2 = k.1 := ⟨⟨(i.1 - 1) / 2, by omega⟩, rfl⟩
    by_cases hmod : (i.1 - 1) % 2 = 0
    · have hi_eq : i = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by simp; omega)
      have hj_eq : j = ⟨2 * k.1 + 2, by omega⟩ := Fin.ext (by simp; omega)
      rw [hi_eq, hj_eq, adjMatrix_starTypeIIEdge k (by simp) (by simp)
        (left_ne_right_starTypeII n k), starTypeIIEdge_def,
        SemigraphEdge.dist_tripleEdge_first_third]
      norm_num
    · have hi_eq : i = ⟨2 * k.1 + 2, by omega⟩ := Fin.ext (by simp; omega)
      have hj_eq : j = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hi_eq, hj_eq, adjMatrix_starTypeIIEdge k (by simp) (by simp)
        (left_ne_right_starTypeII n k).symm, starTypeIIEdge_def,
        SemigraphEdge.dist_tripleEdge_third_first]
      norm_num
  · apply (starSemigraphTypeII n).adjMatrix_eq_zero_of_not_adj
    rintro ⟨_, e, he, hie, hje⟩
    rcases mem_edges_starSemigraphTypeII.mp he with ⟨k, rfl⟩
    have hi_cases : i.1 = 2 * k.1 + 1 ∨ i.1 = 0 ∨ i.1 = 2 * k.1 + 2 := by
      rcases mem_starTypeIIEdge.mp hie with rfl | rfl | rfl <;> simp
    have hj_cases : j.1 = 2 * k.1 + 1 ∨ j.1 = 0 ∨ j.1 = 2 * k.1 + 2 := by
      rcases mem_starTypeIIEdge.mp hje with rfl | rfl | rfl <;> simp
    have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    omega

private def starTypeIIEquiv (n : ℕ) : Unit ⊕ (Fin 2 × Fin n) ≃ Fin (2 * n + 1) where
  toFun
    | Sum.inl () => ⟨0, by omega⟩
    | Sum.inr (b, k) => ⟨2 * k.1 + b.1 + 1, by omega⟩
  invFun x :=
    if hx : x.1 = 0 then Sum.inl ()
    else Sum.inr (⟨(x.1 - 1) % 2, by omega⟩, ⟨(x.1 - 1) / 2, by omega⟩)
  left_inv x := by
    rcases x with ⟨⟩ | ⟨b, k⟩
    · simp
    · have hne : 2 * k.1 + b.1 + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq]
      exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
  right_inv x := by
    by_cases hx : x.1 = 0
    · simp only [hx, ↓reduceDIte]; exact Fin.ext hx.symm
    · simp only [hx, ↓reduceDIte]; exact Fin.ext (by simp; omega)

private lemma eval_charpoly_starSemigraphTypeII_of_two_lt (n : ℕ) {t : ℝ} (ht : 2 < t) :
    ((starSemigraphTypeII n).adjMatrix.charpoly).eval t =
      (t ^ 2 - 4) ^ n * (t - (n : ℝ) * (2 * (t + 2) / (t ^ 2 - 4))) := by
  have ht4 : t ^ 2 - 4 ≠ 0 := by nlinarith
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then t else -2
  let Binv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ (if i = j then t else 2) / (t ^ 2 - 4)
  let M₁₁ : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ t
  let M₁₂ : Matrix Unit (Fin 2 × Fin n) ℝ := Matrix.of fun _ _ ↦ -1
  let M₂₁ : Matrix (Fin 2 × Fin n) Unit ℝ := Matrix.of fun _ _ ↦ -1
  let D : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ := Matrix.blockDiagonal fun _ : Fin n ↦ B
  have hsub :
      (Matrix.scalar (Fin (2 * n + 1)) t - (starSemigraphTypeII n).adjMatrix).submatrix
        (starTypeIIEquiv n) (starTypeIIEquiv n) = Matrix.fromBlocks M₁₁ M₁₂ M₂₁ D := by
    ext x y
    rcases x with ⟨⟩ | ⟨b₁, k₁⟩ <;> rcases y with ⟨⟩ | ⟨b₂, k₂⟩
    · simp [starTypeIIEquiv, M₁₁]
    · simp [Matrix.submatrix_apply, Matrix.scalar_apply,
        adjMatrix_starSemigraphTypeII_apply, starTypeIIEquiv, M₁₂]
    · simp [Matrix.submatrix_apply, Matrix.scalar_apply,
        adjMatrix_starSemigraphTypeII_apply, starTypeIIEquiv, M₂₁]
    · simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, (starTypeIIEquiv n).injective.eq_iff, Sum.inr.injEq, Prod.mk.injEq,
        adjMatrix_starSemigraphTypeII_apply, Matrix.fromBlocks_apply₂₂, D,
        Matrix.blockDiagonal_apply, B, Matrix.of_apply]
      have hu0 : (starTypeIIEquiv n (Sum.inr (b₁, k₁))).1 ≠ 0 := by simp [starTypeIIEquiv]
      have hv0 : (starTypeIIEquiv n (Sum.inr (b₂, k₂))).1 ≠ 0 := by simp [starTypeIIEquiv]
      have hdiv₁ : ((starTypeIIEquiv n (Sum.inr (b₁, k₁))).1 - 1) / 2 = k₁.1 := by
        simp [starTypeIIEquiv]; omega
      have hdiv₂ : ((starTypeIIEquiv n (Sum.inr (b₂, k₂))).1 - 1) / 2 = k₂.1 := by
        simp [starTypeIIEquiv]; omega
      by_cases hk : k₁ = k₂
      · subst hk
        by_cases hb : b₁ = b₂
        · subst hb; simp
        · simp [hb, hu0, hv0, hdiv₁, hdiv₂]
      · have hkv : k₁.1 ≠ k₂.1 := fun h ↦ hk (Fin.ext h)
        simp [hk, hu0, hv0, hdiv₁, hdiv₂, hkv]
  have hBinv_left : Binv * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Binv, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  have hBinv_right : B * Binv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Binv, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  let Dinv : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ :=
    Matrix.blockDiagonal fun _ : Fin n ↦ Binv
  have hDinv_left : Dinv * D = 1 := by
    change (Matrix.blockDiagonal fun _ : Fin n ↦ Binv) *
      (Matrix.blockDiagonal fun _ : Fin n ↦ B) = 1
    rw [← Matrix.blockDiagonal_mul]; simp only [hBinv_left]; exact Matrix.blockDiagonal_one
  have hDinv_right : D * Dinv = 1 := by
    change (Matrix.blockDiagonal fun _ : Fin n ↦ B) *
      (Matrix.blockDiagonal fun _ : Fin n ↦ Binv) = 1
    rw [← Matrix.blockDiagonal_mul]; simp only [hBinv_right]; exact Matrix.blockDiagonal_one
  have : Invertible D := ⟨Dinv, hDinv_left, hDinv_right⟩
  have hinvD : ⅟D = Dinv := invOf_eq_right_inv hDinv_right
  have hdetD : D.det = (t ^ 2 - 4) ^ n := by
    rw [Matrix.det_blockDiagonal]
    have hdetB : B.det = t ^ 2 - 4 := by
      rw [Matrix.det_fin_two]; simp only [B, Matrix.of_apply, Fin.isValue]; norm_num; ring
    simp [hdetB]
  have hquad : (M₁₂ * ⅟D * M₂₁) () () = (n : ℝ) * (2 * (t + 2) / (t ^ 2 - 4)) := by
    rw [hinvD]
    change (M₁₂ * (Matrix.blockDiagonal fun _ : Fin n ↦ Binv) * M₂₁) () () = _
    rw [Matrix.mul_apply]
    simp only [M₂₁, Matrix.of_apply, Matrix.mul_apply, M₁₂]
    have hsum1 :
        (∑ p : Fin 2 × Fin n,
          (∑ q : Fin 2 × Fin n,
            (-1 : ℝ) * Matrix.blockDiagonal (fun _ : Fin n ↦ Binv) q p) * (-1)) =
          ∑ p : Fin 2 × Fin n, ∑ q : Fin 2 × Fin n,
            Matrix.blockDiagonal (fun _ : Fin n ↦ Binv) q p := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hsum1, Fintype.sum_prod_type]
    have dinner : ∀ (i : Fin 2) (k : Fin n),
        (∑ q : Fin 2 × Fin n, Matrix.blockDiagonal (fun _ : Fin n ↦ Binv) q (i, k)) =
          ∑ j : Fin 2, Binv j i := by
      intro i k
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp [Matrix.blockDiagonal_apply]
      · intro k' _ hk'; simp [Matrix.blockDiagonal_apply, hk']
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    simp only [dinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Fin.sum_univ_two, Binv,
      Matrix.of_apply, Fin.isValue]
    norm_num
    ring
  rw [Matrix.eval_charpoly, ← Matrix.det_submatrix_equiv_self (starTypeIIEquiv n), hsub,
    Matrix.det_fromBlocks₂₂, hdetD, Matrix.det_unique, Matrix.sub_apply, hquad]
  simp [M₁₁]

/-- Characteristic polynomial of `starSemigraphTypeII 0` (`X`). -/
theorem charpoly_adjMatrix_starSemigraphTypeII_zero :
    (starSemigraphTypeII 0).adjMatrix.charpoly = X := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Ioi_infinite (2 : ℝ)).mono fun t ht ↦ ?_
  simp only [Set.mem_Ioi] at ht
  simp [eval_charpoly_starSemigraphTypeII_of_two_lt 0 ht]

/-- Characteristic polynomial of the adjacency matrix of `starSemigraphTypeII n` ($S^3_n$) for
`1 ≤ n`: `(X + 2) * (X ^ 2 - 4) ^ (n - 1) * (X ^ 2 - 2 * X - 2n)`. -/
theorem charpoly_adjMatrix_starSemigraphTypeII {n : ℕ} (hn : 1 ≤ n) :
    (starSemigraphTypeII n).adjMatrix.charpoly =
      (X + 2) * (X ^ 2 - 4) ^ (n - 1) * (X ^ 2 - 2 * X - C (2 * (n : ℝ))) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Ioi_infinite (2 : ℝ)).mono fun t ht ↦ ?_
  simp only [Set.mem_Ioi] at ht
  have ht4 : t ^ 2 - 4 ≠ 0 := by nlinarith
  simp only [Set.mem_ofPred_eq, eval_charpoly_starSemigraphTypeII_of_two_lt n ht,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]
  have hpow : (t ^ 2 - 4) ^ n = (t ^ 2 - 4) ^ (n - 1) * (t ^ 2 - 4) := by
    conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
  rw [hpow]
  field_simp
  ring

private lemma factor_charpoly_starSemigraphTypeII {n : ℕ} (hn : 1 ≤ n) :
    (starSemigraphTypeII n).adjMatrix.charpoly =
      (X - C (-2)) ^ n * (X - C 2) ^ (n - 1) *
        ((X - C (1 - Real.sqrt (2 * (n : ℝ) + 1))) *
          (X - C (1 + Real.sqrt (2 * (n : ℝ) + 1)))) := by
  rw [charpoly_adjMatrix_starSemigraphTypeII hn]
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Ioi_infinite (2 : ℝ)).mono fun t _ ↦ ?_
  have hsq : (Real.sqrt (2 * (n : ℝ) + 1)) ^ 2 = 2 * (n : ℝ) + 1 :=
    Real.sq_sqrt (by positivity)
  simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]
  have hlin : (t + 2) * (t ^ 2 - 4) ^ (n - 1) = (t - -2) ^ n * (t - 2) ^ (n - 1) := by
    have h4 : t ^ 2 - 4 = (t - -2) * (t - 2) := by ring
    rw [h4, mul_pow, ← mul_assoc, show (t + 2) * (t - -2) ^ (n - 1) = (t - -2) ^ n by
      conv_rhs => rw [show n = n - 1 + 1 by omega, pow_succ]
      ring]
  have hquad :
      t ^ 2 - 2 * t - 2 * (n : ℝ) =
        (t - (1 - Real.sqrt (2 * (n : ℝ) + 1))) * (t - (1 + Real.sqrt (2 * (n : ℝ) + 1))) := by
    linear_combination hsq
  rw [hlin, hquad]

/-- Closed-form eigenvalue multiset (spectrum with multiplicities) of `starSemigraphTypeII n`
($S^3_n$) for `1 ≤ n`: `n` copies of `-2`, `n - 1` copies of `2`, `1 - √(2n + 1)`, and
`1 + √(2n + 1)`. -/
theorem spectrumMultiset_starSemigraphTypeII {n : ℕ} (hn : 1 ≤ n) :
    (starSemigraphTypeII n).spectrumMultiset =
      Multiset.replicate n (-2) + Multiset.replicate (n - 1) 2 +
        {1 - Real.sqrt (2 * (n : ℝ) + 1), 1 + Real.sqrt (2 * (n : ℝ) + 1)} := by
  rw [(starSemigraphTypeII n).spectrumMultiset_def, factor_charpoly_starSemigraphTypeII hn]
  have h1 : (X - C (-2) : ℝ[X]) ^ n ≠ 0 := pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have h2 : (X - C (2 : ℝ)) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have h3 : (X - C (1 - Real.sqrt (2 * (n : ℝ) + 1))) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h4 : (X - C (1 + Real.sqrt (2 * (n : ℝ) + 1))) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h3 h4)),
    Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_mul (mul_ne_zero h3 h4),
    Polynomial.roots_pow, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp only [Multiset.nsmul_singleton, Multiset.singleton_add, Multiset.insert_eq_cons]

private lemma one_lt_sqrt_two_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    1 < Real.sqrt (2 * (n : ℝ) + 1) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (Real.lt_sqrt zero_le_one).mpr (by linarith)

private lemma eigenvalueMultiplicity_starSemigraphTypeII_eq {n : ℕ} (hn : 1 ≤ n) (μ : ℝ) :
    (starSemigraphTypeII n).eigenvalueMultiplicity μ =
      (if (-2 : ℝ) = μ then n else 0) + (if (2 : ℝ) = μ then n - 1 else 0) +
        ((if μ = 1 - Real.sqrt (2 * (n : ℝ) + 1) then 1 else 0) +
          (if μ = 1 + Real.sqrt (2 * (n : ℝ) + 1) then 1 else 0)) := by
  rw [(starSemigraphTypeII n).eigenvalueMultiplicity_def, spectrumMultiset_starSemigraphTypeII hn,
    Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
    Multiset.count_replicate, Multiset.count_cons, Multiset.count_singleton, add_comm (ite _ 1 0)]

/-- For `1 ≤ n`, the eigenvalue `1 + √(2n + 1)` of `starSemigraphTypeII n` has multiplicity `1`. -/
theorem eigenvalueMultiplicity_starSemigraphTypeII_add_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (starSemigraphTypeII n).eigenvalueMultiplicity (1 + Real.sqrt (2 * (n : ℝ) + 1)) = 1 := by
  have hs := one_lt_sqrt_two_mul_add_one hn
  rw [eigenvalueMultiplicity_starSemigraphTypeII_eq hn]
  have h1 : (-2 : ℝ) ≠ 1 + Real.sqrt (2 * (n : ℝ) + 1) := by linarith
  have h2 : (2 : ℝ) ≠ 1 + Real.sqrt (2 * (n : ℝ) + 1) := by linarith
  have h3 : 1 + Real.sqrt (2 * (n : ℝ) + 1) ≠ 1 - Real.sqrt (2 * (n : ℝ) + 1) := by linarith
  simp [h1, h2, h3]

/-- For `1 ≤ n`, the eigenvalue `2` of `starSemigraphTypeII n` has multiplicity `n - 1`. -/
theorem eigenvalueMultiplicity_starSemigraphTypeII_two {n : ℕ} (hn : 1 ≤ n) :
    (starSemigraphTypeII n).eigenvalueMultiplicity 2 = n - 1 := by
  have hs := one_lt_sqrt_two_mul_add_one hn
  rw [eigenvalueMultiplicity_starSemigraphTypeII_eq hn]
  have h1 : (-2 : ℝ) ≠ 2 := by norm_num
  have h2 : (2 : ℝ) ≠ 1 - Real.sqrt (2 * (n : ℝ) + 1) := by linarith
  have h3 : (2 : ℝ) ≠ 1 + Real.sqrt (2 * (n : ℝ) + 1) := by linarith
  simp [h1, h2, h3]

private lemma sub_sqrt_ne_neg_two_of_ne_four {n : ℕ} (hn4 : n ≠ 4) :
    1 - Real.sqrt (2 * (n : ℝ) + 1) ≠ -2 := by
  intro h
  have hs : Real.sqrt (2 * (n : ℝ) + 1) = 3 := by linarith
  have hsq : (Real.sqrt (2 * (n : ℝ) + 1)) ^ 2 = 2 * (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  rw [hs] at hsq
  have hnR : (n : ℝ) = 4 := by linarith
  exact hn4 (by exact_mod_cast hnR)

/-- For `1 ≤ n` and `n ≠ 4`, the eigenvalue `-2` of `starSemigraphTypeII n` has multiplicity `n`. -/
theorem eigenvalueMultiplicity_starSemigraphTypeII_neg_two {n : ℕ} (hn : 1 ≤ n) (hn4 : n ≠ 4) :
    (starSemigraphTypeII n).eigenvalueMultiplicity (-2) = n := by
  have hs := one_lt_sqrt_two_mul_add_one hn
  rw [eigenvalueMultiplicity_starSemigraphTypeII_eq hn]
  have h1 : (2 : ℝ) ≠ -2 := by norm_num
  have h2 : (-2 : ℝ) ≠ 1 - Real.sqrt (2 * (n : ℝ) + 1) :=
    (sub_sqrt_ne_neg_two_of_ne_four hn4).symm
  have h3 : (-2 : ℝ) ≠ 1 + Real.sqrt (2 * (n : ℝ) + 1) := by linarith
  simp [h1, h2, h3]

/-- For `1 ≤ n` and `n ≠ 4`, the eigenvalue `1 - √(2n + 1)` of `starSemigraphTypeII n` has
multiplicity `1`. -/
theorem eigenvalueMultiplicity_starSemigraphTypeII_sub_sqrt {n : ℕ} (hn : 1 ≤ n) (hn4 : n ≠ 4) :
    (starSemigraphTypeII n).eigenvalueMultiplicity (1 - Real.sqrt (2 * (n : ℝ) + 1)) = 1 := by
  have hs := one_lt_sqrt_two_mul_add_one hn
  rw [eigenvalueMultiplicity_starSemigraphTypeII_eq hn]
  have h1 : (-2 : ℝ) ≠ 1 - Real.sqrt (2 * (n : ℝ) + 1) :=
    (sub_sqrt_ne_neg_two_of_ne_four hn4).symm
  have h2 : (2 : ℝ) ≠ 1 - Real.sqrt (2 * (n : ℝ) + 1) := by linarith
  have h3 : 1 - Real.sqrt (2 * (n : ℝ) + 1) ≠ 1 + Real.sqrt (2 * (n : ℝ) + 1) := by linarith
  simp [h1, h2, h3]

/-- At `n = 4`, `1 - √(2n + 1) = -2`, so the eigenvalue `-2` of `starSemigraphTypeII 4` has
multiplicity `5`. -/
theorem eigenvalueMultiplicity_starSemigraphTypeII_four_neg_two :
    (starSemigraphTypeII 4).eigenvalueMultiplicity (-2) = 5 := by
  rw [eigenvalueMultiplicity_starSemigraphTypeII_eq (by omega)]
  have hsqrt : Real.sqrt (2 * ((4 : ℕ) : ℝ) + 1) = 3 := by
    rw [show 2 * ((4 : ℕ) : ℝ) + 1 = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  norm_num

/-- For `1 ≤ n`, the largest adjacency eigenvalue of `starSemigraphTypeII n` is
`1 + √(2n + 1)`. -/
theorem largestEigenvalue_starSemigraphTypeII {n : ℕ} (hn : 1 ≤ n) :
    (starSemigraphTypeII n).largestEigenvalue = 1 + Real.sqrt (2 * (n : ℝ) + 1) := by
  have hs := one_lt_sqrt_two_mul_add_one hn
  apply (starSemigraphTypeII n).largestEigenvalue_eq_of_mem_of_forall_le
  · rw [spectrumMultiset_starSemigraphTypeII hn]
    simp
  · intro ν hν
    rw [spectrumMultiset_starSemigraphTypeII hn, Multiset.mem_add, Multiset.mem_add] at hν
    rcases hν with (hrep1 | hrep2) | hpair
    · rw [Multiset.mem_replicate] at hrep1; linarith [hrep1.2]
    · rw [Multiset.mem_replicate] at hrep2; linarith [hrep2.2]
    · rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hpair
      rcases hpair with rfl | rfl <;> linarith

end Papers.arxiv_2205_00715
