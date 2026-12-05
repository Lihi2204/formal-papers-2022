module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani, "Regarding Equitable
   Colorability Defect of Hypergraphs", arXiv:2212.01358 (v1), https://arxiv.org/abs/2212.01358.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.GeneralizedKneser

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Sharpness at `⌊s / 2⌋` for Generalized Colorability Defects (Section 3)

This module formalizes Section 3 of Saeed Shaebani, *Regarding Equitable Colorability Defect of
Hypergraphs* (`arXiv:2212.01358v1`, `Regard.tex`, lines 394–488),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Disjoint-edge hypergraphs (`disjointEdgesHypergraph`)**: for `k` pairwise disjoint uniform
   hyperedges `A : Fin k → Set V` of size `m`, basic vertex/edge characterizations, uniformity,
   edge-cardinality threshold `HasEdgeEncardGt`, order `k * m`, size `k` (for `1 ≤ m`), and the
   exact generalized Kneser chromatic evaluation `χ(KG^2(F, t)) = k` via
   `Hypergraph.chromaticNumber_eq_ncard_of_all_pairs_edge`.
2. **Exact colorability defects (`le_genColorabilityDefect_disjointEdgesHypergraph`,
   `genEquitableColorabilityDefect_disjointEdgesHypergraph_le`)**: lower bound on `cd^2(F, l)` and
   matching equitable construction for `ecd^2(F, l)` giving `cd^2(F, l) = ecd^2(F, l) =
   k * (2 * l - s + 1)` when `l ≤ s` and `s ≤ 2 * l`.
3. **Theorem 3 and sharpness refutation (`theorem_three_sharpness_at_half`,
   `theorem_three_disprove_cd_gt_half`, `exists_counterexample_cd_with_gt_half`,
   `disprove_cd_with_gt_half`)**: for every `k, s : ℕ` (generalizing the paper's even positive
   `s`) and `l ∈ {⌊s / 2⌋ + 1, ..., s}`, constructs `F : Hypergraph ℕ` with `χ(KG^2(F, s)) = k`
   and `cd^2(F, l) = ecd^2(F, l) = k * (2 * l - s + 1)`, and proves that no threshold
   `x > ⌊s / 2⌋` can replace `⌊s / 2⌋` even in the weaker `cd^2` lower bound.

## Main declarations

- `Papers.arxiv_2212_01358.disjointEdgesHypergraph`,
  `Papers.arxiv_2212_01358.disjointEdgesHypergraph_isUniform`,
  `Papers.arxiv_2212_01358.disjointEdgesHypergraph_hasEdgeEncardGt`,
  `Papers.arxiv_2212_01358.disjointEdgesHypergraph_order`,
  `Papers.arxiv_2212_01358.disjointEdgesHypergraph_size`,
  `Papers.arxiv_2212_01358.chromaticNumber_genKneser_disjointEdgesHypergraph`,
  `Papers.arxiv_2212_01358.chromaticNum_genKneser_disjointEdgesHypergraph`: Section 3
  disjoint-edge hypergraphs and chromatic evaluation.
- `Papers.arxiv_2212_01358.le_genColorabilityDefect_disjointEdgesHypergraph`,
  `Papers.arxiv_2212_01358.genEquitableColorabilityDefect_disjointEdgesHypergraph_le`: lower and
  upper defect bounds.
- `Papers.arxiv_2212_01358.theorem_three_sharpness_at_half`,
  `Papers.arxiv_2212_01358.theorem_three_disprove_cd_gt_half`,
  `Papers.arxiv_2212_01358.exists_counterexample_cd_with_gt_half`,
  `Papers.arxiv_2212_01358.disprove_cd_with_gt_half`,
  `Papers.arxiv_2212_01358.theorem_three_even_four_witness`: Theorem 3 and sharpness refutations.

## Source correspondence

- `Regard.tex` lines 411–415: `theorem_three_disprove_cd_gt_half`,
  `exists_counterexample_cd_with_gt_half`, `disprove_cd_with_gt_half`.
- `Regard.tex` lines 417–488 (Theorem 3 and proof): `disjointEdgesHypergraph`,
  `chromaticNumber_genKneser_disjointEdgesHypergraph`,
  `le_genColorabilityDefect_disjointEdgesHypergraph`,
  `genEquitableColorabilityDefect_disjointEdgesHypergraph_le`,
  `theorem_three_sharpness_at_half`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_01358

open Hypergraph
open scoped Finset Function Hypergraph

/-! ### 1. Disjoint-Edge Uniform Hypergraphs and Generalized Kneser Chromatic Number -/

section DisjointEdgesHypergraph

variable {V : Type*} {k : ℕ}

/-- The hypergraph formed by an indexed family `A : Fin k → Set V` of vertex subsets, with vertex
set `⋃ i : Fin k, A i` and hyperedge set `Set.range A`. -/
def disjointEdgesHypergraph (A : Fin k → Set V) : Hypergraph V where
  vertexSet := ⋃ i : Fin k, A i
  edgeSet := Set.range A
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨i, rfl⟩
    exact Set.subset_iUnion A i

lemma disjointEdgesHypergraph_def (A : Fin k → Set V) :
    disjointEdgesHypergraph A =
      ⟨⋃ i : Fin k, A i, Set.range A, fun _ ⟨i, hi⟩ ↦ hi ▸ Set.subset_iUnion A i⟩ := by
  rfl

@[simp]
theorem disjointEdgesHypergraph_vertexSet (A : Fin k → Set V) :
    V(disjointEdgesHypergraph A) = ⋃ i : Fin k, A i := by
  rfl

/-- Explicit description of the hyperedge set of `disjointEdgesHypergraph A`. -/
theorem disjointEdgesHypergraph_edgeSet (A : Fin k → Set V) :
    E(disjointEdgesHypergraph A) = Set.range A := by
  rfl

@[simp, grind =]
theorem mem_disjointEdgesHypergraph_edgeSet_iff {A : Fin k → Set V} {e : Set V} :
    e ∈ E(disjointEdgesHypergraph A) ↔ ∃ i : Fin k, A i = e := by
  rfl

/-- If every `A i` is finite, then `disjointEdgesHypergraph A` has a finite vertex set. -/
theorem disjointEdgesHypergraph_finite_vertexSet {A : Fin k → Set V}
    (hAfin : ∀ i : Fin k, (A i).Finite) : V(disjointEdgesHypergraph A).Finite := by
  rw [disjointEdgesHypergraph_vertexSet]
  exact Set.finite_iUnion hAfin

/-- Every `disjointEdgesHypergraph A` has a finite hyperedge set. -/
theorem disjointEdgesHypergraph_finite_edgeSet (A : Fin k → Set V) :
    E(disjointEdgesHypergraph A).Finite := by
  rw [disjointEdgesHypergraph_edgeSet]
  exact Set.finite_range A

/-- If every `A i` is finite of cardinality `m`, then `disjointEdgesHypergraph A` is
`m`-uniform. -/
theorem disjointEdgesHypergraph_isUniform {m : ℕ} {A : Fin k → Set V}
    (hAcard : ∀ i : Fin k, (A i).Finite ∧ (A i).ncard = m) :
    (disjointEdgesHypergraph A).IsUniform m := by
  intro e he
  obtain ⟨i, rfl⟩ := (mem_disjointEdgesHypergraph_edgeSet_iff).mp he
  exact hAcard i

/-- If every `A i` is finite of cardinality `m` and `l < m`, then `disjointEdgesHypergraph A`
satisfies `HasEdgeEncardGt l`. -/
theorem disjointEdgesHypergraph_hasEdgeEncardGt {m l : ℕ} {A : Fin k → Set V}
    (hAcard : ∀ i : Fin k, (A i).Finite ∧ (A i).ncard = m) (hl : l < m) :
    (disjointEdgesHypergraph A).HasEdgeEncardGt l := by
  rw [hasEdgeEncardGt_iff_forall_lt_ncard fun _ he ↦
    ((mem_disjointEdgesHypergraph_edgeSet_iff).mp he).choose_spec ▸ (hAcard _).1]
  intro _ he
  obtain ⟨i, rfl⟩ := (mem_disjointEdgesHypergraph_edgeSet_iff).mp he
  rw [(hAcard i).2]
  exact hl

private lemma injective_of_pairwise_disjoint_ncard_pos {m : ℕ} {A : Fin k → Set V}
    (hAdisj : Pairwise (Disjoint on A)) (hAcard : ∀ i : Fin k, (A i).Finite ∧ (A i).ncard = m)
    (hm : 1 ≤ m) : Function.Injective A := by
  intro i j hEq
  by_contra hij
  have hdisj : Disjoint (A i) (A j) := hAdisj hij
  rw [hEq, disjoint_self, Set.bot_eq_empty] at hdisj
  have hcard := (hAcard j).2
  rw [hdisj, Set.ncard_empty] at hcard
  omega

private lemma ncard_iUnion_eq_mul_of_pairwise_disjoint {n : ℕ} {B : Fin k → Set V}
    (hBdisj : Pairwise (Disjoint on B)) (hBcard : ∀ i : Fin k, (B i).Finite ∧ (B i).ncard = n) :
    (⋃ i : Fin k, B i).ncard = k * n := by
  classical
  let F : Fin k → Finset V := fun i ↦ (hBcard i).1.toFinset
  have hFdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint F := by
    intro i _ j _ hij
    change Disjoint (F i) (F j)
    rw [← Finset.disjoint_coe]
    simpa [F] using hBdisj hij
  have hcoe : (↑(Finset.univ.biUnion F) : Set V) = ⋃ i : Fin k, B i := by
    ext x
    simp [F]
  rw [← hcoe, Set.ncard_coe_finset, Finset.card_biUnion hFdisj]
  have hterm : ∀ i : Fin k, (F i).card = n := fun i ↦ by
    rw [← Set.ncard_eq_toFinset_card _ (hBcard i).1, (hBcard i).2]
  simp [hterm]

private lemma ncard_iUnion_le_mul {n : ℕ} {B : Fin k → Set V}
    (hBcard : ∀ i : Fin k, (B i).Finite ∧ (B i).ncard ≤ n) :
    (⋃ i : Fin k, B i).ncard ≤ k * n := by
  calc
    (⋃ i : Fin k, B i).ncard ≤ ∑ i : Fin k, (B i).ncard := Set.ncard_iUnion_le_of_fintype B
    _ ≤ ∑ _i : Fin k, n := Finset.sum_le_sum fun i _ ↦ (hBcard i).2
    _ = k * n := by simp

/-- The order of `disjointEdgesHypergraph A` for `k` pairwise disjoint `m`-sets is `k * m`. -/
theorem disjointEdgesHypergraph_order {m : ℕ} {A : Fin k → Set V}
    (hAdisj : Pairwise (Disjoint on A)) (hAcard : ∀ i : Fin k, (A i).Finite ∧ (A i).ncard = m) :
    (disjointEdgesHypergraph A).order = k * m := by
  rw [order_def, disjointEdgesHypergraph_vertexSet]
  exact ncard_iUnion_eq_mul_of_pairwise_disjoint hAdisj hAcard

/-- The size of `disjointEdgesHypergraph A` for `k` pairwise disjoint `m`-sets (`1 ≤ m`) is
`k`. -/
theorem disjointEdgesHypergraph_size {m : ℕ} {A : Fin k → Set V}
    (hAdisj : Pairwise (Disjoint on A)) (hAcard : ∀ i : Fin k, (A i).Finite ∧ (A i).ncard = m)
    (hm : 1 ≤ m) : (disjointEdgesHypergraph A).size = k := by
  have hAinj : Function.Injective A :=
    injective_of_pairwise_disjoint_ncard_pos hAdisj hAcard hm
  rw [size_def, disjointEdgesHypergraph_edgeSet, ← Set.image_univ,
    Set.ncard_image_of_injective Set.univ hAinj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- For pairwise disjoint `m`-sets (`1 ≤ m`) and any threshold `t : ℕ`, every pair of distinct
hyperedges in `F = disjointEdgesHypergraph A` is disjoint, so `KG^2(F, t)` is complete on `E(F)`
and has extended chromatic number `(k : ℕ∞)`. -/
theorem chromaticNumber_genKneser_disjointEdgesHypergraph {m : ℕ} {A : Fin k → Set V}
    (hAdisj : Pairwise (Disjoint on A)) (hAcard : ∀ i : Fin k, (A i).Finite ∧ (A i).ncard = m)
    (hm : 1 ≤ m) (t : ℕ) :
    ((disjointEdgesHypergraph A).genKneserHypergraph 2 t).chromaticNumber = (k : ℕ∞) := by
  let F := disjointEdgesHypergraph A
  have hVfin : V(F.genKneserHypergraph 2 t).Finite := by
    rw [genKneserHypergraph_vertexSet]
    exact disjointEdgesHypergraph_finite_edgeSet A
  have hall : ∀ e₁ ∈ V(F.genKneserHypergraph 2 t), ∀ e₂ ∈ V(F.genKneserHypergraph 2 t),
      e₁ ≠ e₂ → ({e₁, e₂} : Set (Set V)) ∈ E(F.genKneserHypergraph 2 t) := by
    intro e₁ he₁ e₂ he₂ hne
    rw [genKneserHypergraph_vertexSet] at he₁ he₂
    rw [mem_genKneserHypergraph_edgeSet_iff]
    refine ⟨Set.pair_subset he₁ he₂, Set.toFinite _, Set.ncard_pair hne, ?_⟩
    obtain ⟨i, rfl⟩ := (mem_disjointEdgesHypergraph_edgeSet_iff).mp he₁
    obtain ⟨j, rfl⟩ := (mem_disjointEdgesHypergraph_edgeSet_iff).mp he₂
    have hij : i ≠ j := fun h ↦ hne (congrArg A h)
    have hdisj : Disjoint (A i) (A j) := hAdisj hij
    intro a ha b hb hab
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hab rfl).elim
    · rw [Set.mem_singleton_iff] at hb
      subst hb
      rw [hdisj.inter_eq]
      simp
    · rw [Set.mem_singleton_iff] at ha
      subst ha
      rw [hdisj.symm.inter_eq]
      simp
    · rw [Set.mem_singleton_iff] at ha hb
      exact (hab (ha.trans hb.symm)).elim
  have hchi := chromaticNumber_eq_ncard_of_all_pairs_edge hVfin
    (F.isUniform_genKneserHypergraph 2 t) hall
  have hVcard : V(F.genKneserHypergraph 2 t).ncard = k := by
    rw [genKneserHypergraph_vertexSet, ← size_def]
    exact disjointEdgesHypergraph_size hAdisj hAcard hm
  rwa [hVcard] at hchi

/-- Natural-number chromatic number `((disjointEdgesHypergraph A).genKneserHypergraph 2
t).chromaticNum = k`. -/
theorem chromaticNum_genKneser_disjointEdgesHypergraph {m : ℕ} {A : Fin k → Set V}
    (hAdisj : Pairwise (Disjoint on A)) (hAcard : ∀ i : Fin k, (A i).Finite ∧ (A i).ncard = m)
    (hm : 1 ≤ m) (t : ℕ) :
    ((disjointEdgesHypergraph A).genKneserHypergraph 2 t).chromaticNum = k := by
  let F := disjointEdgesHypergraph A
  have hVfin : V(F.genKneserHypergraph 2 t).Finite := by
    rw [genKneserHypergraph_vertexSet]
    exact disjointEdgesHypergraph_finite_edgeSet A
  have hVcard : V(F.genKneserHypergraph 2 t).ncard = k := by
    rw [genKneserHypergraph_vertexSet, ← size_def]
    exact disjointEdgesHypergraph_size hAdisj hAcard hm
  have hcol : (F.genKneserHypergraph 2 t).Colorable k := by
    rw [← hVcard]
    exact colorable_ncard_vertexSet_of_forall_two_le_ncard hVfin fun _ hF ↦
      (F.isUniform_genKneserHypergraph 2 t |>.ncard_eq hF).ge
  rw [← Nat.cast_inj (R := ℕ∞), hcol.cast_chromaticNum_eq]
  exact chromaticNumber_genKneser_disjointEdgesHypergraph hAdisj hAcard hm t

end DisjointEdgesHypergraph

/-! ### 2. Exact `2`-Colorability and Equitable Defects of `disjointEdgesHypergraph` -/

section DefectEvaluation

variable {V : Type*} {k m s l : ℕ}

/-- Lower bound on `cd^2(F, l)` for `k` pairwise disjoint `(m + 1)`-sets when `l ≤ m` and
`m ≤ 2 * l`: every `(2, l)`-coloring partition leaves at most `2 * k * (m - l)` vertices outside
`S`, forcing `k * (2 * l - m + 1) ≤ cd^2(F, l)`. -/
theorem le_genColorabilityDefect_disjointEdgesHypergraph {A : Fin k → Set V}
    (hAdisj : Pairwise (Disjoint on A))
    (hAcard : ∀ i : Fin k, (A i).Finite ∧ (A i).ncard = m + 1)
    (hl_ge : m ≤ 2 * l) (hl_le : l ≤ m) :
    k * (2 * l - m + 1) ≤ (disjointEdgesHypergraph A).genColorabilityDefect 2 l := by
  let F := disjointEdgesHypergraph A
  have hgt : F.HasEdgeEncardGt l :=
    disjointEdgesHypergraph_hasEdgeEncardGt hAcard (Nat.lt_succ_of_le hl_le)
  apply Hypergraph.le_genColorabilityDefect hgt
  intro S hS hgc
  rw [genColorableAfter_iff] at hgc
  obtain ⟨X, hXdisj, hXunion, hXno⟩ := hgc
  have hinter_le : ∀ (i : Fin k) (j : Fin 2), (A i ∩ X j).ncard ≤ m - l := by
    intro i j
    have hnot : ¬ (A i).AlmostSubset l (X j) := hXno (A i) ⟨i, rfl⟩ j
    rw [Set.almostSubset_iff_ncard (hAcard i).1, not_le] at hnot
    have hsum := Set.ncard_inter_add_ncard_sdiff_eq_ncard (A i) (X j) (hAcard i).1
    have hA_eq := (hAcard i).2
    omega
  have hVfin : V(F).Finite := disjointEdgesHypergraph_finite_vertexSet fun i ↦ (hAcard i).1
  have hXj_le : ∀ j : Fin 2, (X j).ncard ≤ k * (m - l) := by
    intro j
    have hXj_sub : X j ⊆ V(F) := fun x hx ↦ (hXunion ▸ Set.mem_iUnion.mpr ⟨j, hx⟩).1
    have hXj_eq : X j = ⋃ i : Fin k, (A i ∩ X j) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx⟩ ↦ hx⟩
      have hxV : x ∈ ⋃ i : Fin k, A i := by
        simpa [F, disjointEdgesHypergraph_vertexSet] using hXj_sub hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxV
      exact ⟨i, hi, hx⟩
    rw [hXj_eq]
    exact ncard_iUnion_le_mul fun i ↦ ⟨(hAcard i).1.inter_of_left _, hinter_le i j⟩
  have hX0fin : (X 0).Finite := hVfin.subset fun x hx ↦ (hXunion ▸ Set.mem_iUnion.mpr ⟨0, hx⟩).1
  have hX1fin : (X 1).Finite := hVfin.subset fun x hx ↦ (hXunion ▸ Set.mem_iUnion.mpr ⟨1, hx⟩).1
  have hVsdiff_eq : V(F) \ S = X 0 ∪ X 1 := by
    rw [← hXunion]
    ext x
    simp [Fin.exists_fin_two]
  have hdisj01 : Disjoint (X 0) (X 1) := hXdisj (by decide)
  have hVsdiff_le : (V(F) \ S).ncard ≤ 2 * (k * (m - l)) := by
    rw [hVsdiff_eq, Set.ncard_union_eq hdisj01 hX0fin hX1fin]
    have h0 := hXj_le 0
    have h1 := hXj_le 1
    omega
  have hsum_S : (V(F) \ S).ncard + S.ncard = V(F).ncard := by
    rw [Set.ncard_sdiff' hS hVfin, Nat.sub_add_cancel (Set.ncard_le_ncard hS hVfin)]
  have hVcard : V(F).ncard = k * (m + 1) := by
    rw [← order_def]
    exact disjointEdgesHypergraph_order hAdisj hAcard
  have hsplit : k * (m + 1) = 2 * (k * (m - l)) + k * (2 * l - m + 1) := by
    have hlin : m + 1 = 2 * (m - l) + (2 * l - m + 1) := by omega
    calc
      k * (m + 1) = k * (2 * (m - l) + (2 * l - m + 1)) := by rw [hlin]
      _ = 2 * (k * (m - l)) + k * (2 * l - m + 1) := by ring
  omega

/-- Upper bound on `ecd^2(F, l)` for `k` pairwise disjoint `(s + 1)`-sets when `l ≤ s` and
`s ≤ 2 * l`: selecting two disjoint `(s - l)`-subsets inside each `A i` constructs an equitable
`(2, l)`-coloring partition after deleting `k * (2 * l - s + 1)` vertices. -/
theorem genEquitableColorabilityDefect_disjointEdgesHypergraph_le {A : Fin k → Set V}
    (hAdisj : Pairwise (Disjoint on A))
    (hAcard : ∀ i : Fin k, (A i).Finite ∧ (A i).ncard = s + 1)
    (hl_ge : s ≤ 2 * l) (hl_le : l ≤ s) :
    (disjointEdgesHypergraph A).genEquitableColorabilityDefect 2 l ≤ k * (2 * l - s + 1) := by
  classical
  let F := disjointEdgesHypergraph A
  have hex_pair : ∀ i : Fin k, ∃ P : Set V × Set V,
      P.1 ⊆ A i ∧ P.2 ⊆ A i ∧ Disjoint P.1 P.2 ∧ P.1.Finite ∧ P.2.Finite ∧
        P.1.ncard = s - l ∧ P.2.ncard = s - l := by
    intro i
    have hfin := (hAcard i).1
    have hcard_finset : hfin.toFinset.card = s + 1 := by
      rw [← Set.ncard_eq_toFinset_card _ hfin, (hAcard i).2]
    have hle1 : s - l ≤ hfin.toFinset.card := by omega
    obtain ⟨B₁, hB₁sub, hB₁card⟩ := Finset.exists_subset_card_eq hle1
    have hcard_sdiff : (hfin.toFinset \ B₁).card = (s + 1) - (s - l) := by
      rw [Finset.card_sdiff_of_subset hB₁sub, hcard_finset, hB₁card]
    have hle2 : s - l ≤ (hfin.toFinset \ B₁).card := by omega
    obtain ⟨B₂, hB₂sub, hB₂card⟩ := Finset.exists_subset_card_eq hle2
    refine ⟨((B₁ : Set V), (B₂ : Set V)), ?_, ?_, ?_, B₁.finite_toSet, B₂.finite_toSet,
      ?_, ?_⟩
    · intro x hx
      exact hfin.mem_toFinset.mp (hB₁sub hx)
    · intro x hx
      exact hfin.mem_toFinset.mp (Finset.sdiff_subset (hB₂sub hx))
    · rw [Finset.disjoint_coe]
      exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ (Finset.mem_sdiff.mp (hB₂sub hx₂)).2 hx₁
    · simpa [Set.ncard_coe_finset] using hB₁card
    · simpa [Set.ncard_coe_finset] using hB₂card
  choose P hP₁sub hP₂sub hPdisj hP₁fin hP₂fin hP₁card hP₂card using hex_pair
  let A₁ : Fin k → Set V := fun i ↦ (P i).1
  let A₂ : Fin k → Set V := fun i ↦ (P i).2
  let Y : Fin 2 → Set V := fun j ↦ if j.val = 0 then ⋃ i : Fin k, A₁ i else ⋃ i : Fin k, A₂ i
  let S : Set V := V(F) \ (Y 0 ∪ Y 1)
  have hY0_eq : Y 0 = ⋃ i : Fin k, A₁ i := rfl
  have hY1_eq : Y 1 = ⋃ i : Fin k, A₂ i := by simp [Y]
  have hA₁disj : Pairwise (Disjoint on A₁) := fun i j hij ↦
    (hAdisj hij).mono (hP₁sub i) (hP₁sub j)
  have hA₂disj : Pairwise (Disjoint on A₂) := fun i j hij ↦
    (hAdisj hij).mono (hP₂sub i) (hP₂sub j)
  have hdisj01 : Disjoint (Y 0) (Y 1) := by
    rw [hY0_eq, hY1_eq, Set.disjoint_iUnion_left]
    intro i
    rw [Set.disjoint_iUnion_right]
    intro j
    by_cases hij : i = j
    · subst hij
      exact hPdisj i
    · exact (hAdisj hij).mono (hP₁sub i) (hP₂sub j)
  have hYdisj : Pairwise (Disjoint on Y) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact hdisj01
    · exact hdisj01.symm
    · exact (hab rfl).elim
  have hY0_sub : Y 0 ⊆ V(F) := by
    rw [hY0_eq, disjointEdgesHypergraph_vertexSet]
    exact Set.iUnion_mono hP₁sub
  have hY1_sub : Y 1 ⊆ V(F) := by
    rw [hY1_eq, disjointEdgesHypergraph_vertexSet]
    exact Set.iUnion_mono hP₂sub
  have hYunion : (⋃ j : Fin 2, Y j) = V(F) \ S := by
    have h01 : Y 0 ∪ Y 1 ⊆ V(F) := Set.union_subset hY0_sub hY1_sub
    have hcompl : V(F) \ (V(F) \ (Y 0 ∪ Y 1)) = Y 0 ∪ Y 1 := by
      ext x
      simp only [Set.mem_sdiff]
      exact ⟨fun ⟨hxV, hnx⟩ ↦ Classical.byContradiction fun hx ↦ hnx ⟨hxV, hx⟩,
        fun hx ↦ ⟨h01 hx, fun ⟨_, hx'⟩ ↦ hx' hx⟩⟩
    rw [show S = V(F) \ (Y 0 ∪ Y 1) from rfl, hcompl]
    ext x
    simp [Fin.exists_fin_two]
  have hY0_fin : (Y 0).Finite := by
    rw [hY0_eq]
    exact Set.finite_iUnion hP₁fin
  have hY1_fin : (Y 1).Finite := by
    rw [hY1_eq]
    exact Set.finite_iUnion hP₂fin
  have hY0_card : (Y 0).ncard = k * (s - l) := by
    rw [hY0_eq]
    exact ncard_iUnion_eq_mul_of_pairwise_disjoint hA₁disj fun i ↦ ⟨hP₁fin i, hP₁card i⟩
  have hY1_card : (Y 1).ncard = k * (s - l) := by
    rw [hY1_eq]
    exact ncard_iUnion_eq_mul_of_pairwise_disjoint hA₂disj fun i ↦ ⟨hP₂fin i, hP₂card i⟩
  have hY0_encard : (Y 0).encard = ((k * (s - l) : ℕ) : ℕ∞) := by
    rw [← hY0_card, hY0_fin.cast_ncard_eq]
  have hY1_encard : (Y 1).encard = ((k * (s - l) : ℕ) : ℕ∞) := by
    rw [← hY1_card, hY1_fin.cast_ncard_eq]
  have hbal : ∀ j₁ j₂ : Fin 2, (Y j₁).encard ≤ (Y j₂).encard + 1 := by
    intro j₁ j₂
    fin_cases j₁ <;> fin_cases j₂ <;> simp [hY0_encard, hY1_encard]
  have hno : ∀ e ∈ E(F), ∀ j : Fin 2, ¬ e.AlmostSubset l (Y j) := by
    intro e he j
    obtain ⟨i, rfl⟩ := (mem_disjointEdgesHypergraph_edgeSet_iff).mp he
    have hinter0 : A i ∩ Y 0 = A₁ i := by
      ext x
      simp only [Set.mem_inter_iff, hY0_eq, Set.mem_iUnion]
      refine ⟨fun ⟨hxAi, i', hxA₁i'⟩ ↦ ?_, fun hx ↦ ⟨hP₁sub i hx, i, hx⟩⟩
      by_cases hij : i' = i
      · exact hij ▸ hxA₁i'
      · exact (Set.disjoint_left.mp (hAdisj hij) (hP₁sub i' hxA₁i') hxAi).elim
    have hinter1 : A i ∩ Y 1 = A₂ i := by
      ext x
      simp only [Set.mem_inter_iff, hY1_eq, Set.mem_iUnion]
      refine ⟨fun ⟨hxAi, i', hxA₂i'⟩ ↦ ?_, fun hx ↦ ⟨hP₂sub i hx, i, hx⟩⟩
      by_cases hij : i' = i
      · exact hij ▸ hxA₂i'
      · exact (Set.disjoint_left.mp (hAdisj hij) (hP₂sub i' hxA₂i') hxAi).elim
    have hinter_card : (A i ∩ Y j).ncard = s - l := by
      fin_cases j <;> dsimp
      · rw [hinter0]
        exact hP₁card i
      · rw [hinter1]
        exact hP₂card i
    have hsum := Set.ncard_inter_add_ncard_sdiff_eq_ncard (A i) (Y j) (hAcard i).1
    have hA_eq := (hAcard i).2
    rw [Set.almostSubset_iff_ncard (hAcard i).1]
    omega
  have heq_after : F.GenEquitablyColorableAfter 2 l S := by
    rw [genEquitablyColorableAfter_iff]
    exact ⟨Y, hYdisj, hYunion, hbal, hno⟩
  have hVfin : V(F).Finite := disjointEdgesHypergraph_finite_vertexSet fun i ↦ (hAcard i).1
  have hScard : S.ncard = k * (2 * l - s + 1) := by
    have h01_sub : Y 0 ∪ Y 1 ⊆ V(F) := Set.union_subset hY0_sub hY1_sub
    have hsum_S : S.ncard + (Y 0 ∪ Y 1).ncard = V(F).ncard := by
      rw [show S = V(F) \ (Y 0 ∪ Y 1) from rfl, Set.ncard_sdiff' h01_sub hVfin,
        Nat.sub_add_cancel (Set.ncard_le_ncard h01_sub hVfin)]
    have h01_card : (Y 0 ∪ Y 1).ncard = 2 * (k * (s - l)) := by
      rw [Set.ncard_union_eq hdisj01 hY0_fin hY1_fin, hY0_card, hY1_card]
      ring
    have hVcard : V(F).ncard = k * (s + 1) := by
      rw [← order_def]
      exact disjointEdgesHypergraph_order hAdisj hAcard
    have hsplit : k * (s + 1) = 2 * (k * (s - l)) + k * (2 * l - s + 1) := by
      have hlin : s + 1 = 2 * (s - l) + (2 * l - s + 1) := by omega
      calc
        k * (s + 1) = k * (2 * (s - l) + (2 * l - s + 1)) := by rw [hlin]
        _ = 2 * (k * (s - l)) + k * (2 * l - s + 1) := by ring
    omega
  exact hScard ▸ genEquitableColorabilityDefect_le_ncard Set.sdiff_subset heq_after

end DefectEvaluation

/-! ### 3. Theorem 3 and Sharpness at `⌊s / 2⌋` -/

section TheoremThreeAndSharpness

private def blockFamily (k m : ℕ) : Fin k → Set ℕ :=
  fun i ↦ Set.Ico (i.val * m) ((i.val + 1) * m)

private lemma blockFamily_pairwise_disjoint (k m : ℕ) :
    Pairwise (Disjoint on blockFamily k m) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  simp only [blockFamily, Set.mem_Ico] at hxi hxj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · have hmul : (i.val + 1) * m ≤ j.val * m := Nat.mul_le_mul_right m hlt
    omega
  · have hmul : (j.val + 1) * m ≤ i.val * m := Nat.mul_le_mul_right m hlt
    omega

private lemma blockFamily_card (k m : ℕ) (i : Fin k) :
    (blockFamily k m i).Finite ∧ (blockFamily k m i).ncard = m := by
  refine ⟨Set.finite_Ico _ _, ?_⟩
  rw [blockFamily, ← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico]
  have hmul : (i.val + 1) * m = i.val * m + m := by ring
  omega

/-- Sharpness construction at `⌊s / 2⌋`: for every `k, s : ℕ`, there exists a finite hypergraph
`F` with `s < |e|` for all `e ∈ E(F)` and `χ(KG^2(F, s)) = k` such that for all
`l ∈ {⌊s / 2⌋ + 1, ..., s}`, `cd^2(F, l) = ecd^2(F, l) = k * (2 * l - s + 1)`. -/
theorem theorem_three_sharpness_at_half (k s : ℕ) :
    ∃ F : Hypergraph ℕ,
      V(F).Finite ∧
      F.HasEdgeEncardGt s ∧
      (F.genKneserHypergraph 2 s).chromaticNumber = (k : ℕ∞) ∧
      (F.genKneserHypergraph 2 s).chromaticNum = k ∧
      ∀ l ∈ Set.Icc (s / 2 + 1) s,
        F.genColorabilityDefect 2 l = k * (2 * l - s + 1) ∧
        F.genEquitableColorabilityDefect 2 l = k * (2 * l - s + 1) := by
  let A := blockFamily k (s + 1)
  let F := disjointEdgesHypergraph A
  have hAdisj := blockFamily_pairwise_disjoint k (s + 1)
  have hAcard := blockFamily_card k (s + 1)
  refine ⟨F, disjointEdgesHypergraph_finite_vertexSet fun i ↦ (hAcard i).1,
    disjointEdgesHypergraph_hasEdgeEncardGt hAcard (Nat.lt_succ_self s),
    chromaticNumber_genKneser_disjointEdgesHypergraph hAdisj hAcard (Nat.succ_pos s) s,
    chromaticNum_genKneser_disjointEdgesHypergraph hAdisj hAcard (Nat.succ_pos s) s,
    fun l hl ↦ ?_⟩
  obtain ⟨hl_ge_half, hl_le⟩ := hl
  have hl_ge : s ≤ 2 * l := by omega
  have hgt_l : F.HasEdgeEncardGt l :=
    disjointEdgesHypergraph_hasEdgeEncardGt hAcard (Nat.lt_succ_of_le hl_le)
  have hlow := le_genColorabilityDefect_disjointEdgesHypergraph hAdisj hAcard hl_ge hl_le
  have hmid := F.genColorabilityDefect_le_genEquitableColorabilityDefect (r := 2) hgt_l
  have hup := genEquitableColorabilityDefect_disjointEdgesHypergraph_le hAdisj hAcard hl_ge hl_le
  exact ⟨le_antisymm (hmid.trans hup) hlow, le_antisymm hup (hlow.trans hmid)⟩

private lemma ceil_natCast_div_two_sub_one (d : ℕ) :
    Nat.ceil ((d : ℚ) / ((2 : ℚ) - 1)) = d := by
  norm_num

/-- Direct refutation for thresholds `l ∈ {⌊s / 2⌋ + 1, ..., s}`: for every `1 ≤ k` and `s : ℕ`,
the disjoint-edge hypergraph `F` satisfies `F.HasEdgeEncardGt s`, `F.HasEdgeEncardGt l`, and
strictly violates `χ(KG^2(F, s)) ≥ ⌈cd^2(F, l) / (2 - 1)⌉` (and the equitable `ecd^2` bound). -/
theorem theorem_three_disprove_cd_gt_half {k s l : ℕ} (hk : 1 ≤ k)
    (hl : l ∈ Set.Icc (s / 2 + 1) s) :
    ∃ F : Hypergraph ℕ,
      V(F).Finite ∧
      F.HasEdgeEncardGt s ∧
      F.HasEdgeEncardGt l ∧
      (F.genKneserHypergraph 2 s).chromaticNumber = (k : ℕ∞) ∧
      (F.genKneserHypergraph 2 s).chromaticNum = k ∧
      (F.genKneserHypergraph 2 s).chromaticNumber <
        (Nat.ceil ((F.genColorabilityDefect 2 l : ℚ) / ((2 : ℚ) - 1)) : ℕ∞) ∧
      (F.genKneserHypergraph 2 s).chromaticNumber <
        (Nat.ceil ((F.genEquitableColorabilityDefect 2 l : ℚ) / ((2 : ℚ) - 1)) : ℕ∞) := by
  obtain ⟨F, hVfin, hgt_s, hchi, hchiNum, hdef⟩ := theorem_three_sharpness_at_half k s
  obtain ⟨hcd, hecd⟩ := hdef l hl
  obtain ⟨hl_ge, hl_le⟩ := hl
  have hgt_l : F.HasEdgeEncardGt l := hgt_s.anti hl_le
  have hmul_gt : k < k * (2 * l - s + 1) := by
    have hcoeff : 2 ≤ 2 * l - s + 1 := by omega
    nlinarith
  refine ⟨F, hVfin, hgt_s, hgt_l, hchi, hchiNum, ?_, ?_⟩
  · rw [hchi, hcd, ceil_natCast_div_two_sub_one, Nat.cast_lt]
    exact hmul_gt
  · rw [hchi, hecd, ceil_natCast_div_two_sub_one, Nat.cast_lt]
    exact hmul_gt

/-- Counterexample for every threshold `x > ⌊s / 2⌋`: for any `s, x : ℕ` with `s / 2 < x`, there
exists a finite hypergraph `F` with `s < |e|` and `x < |e|` for all `e ∈ E(F)` satisfying
`χ(KG^2(F, s)) < ⌈cd^2(F, x) / (2 - 1)⌉` (and hence also `< ⌈ecd^2(F, x) / (2 - 1)⌉`). -/
theorem exists_counterexample_cd_with_gt_half {s x : ℕ} (hx : s / 2 < x) :
    ∃ F : Hypergraph ℕ,
      V(F).Finite ∧
      F.HasEdgeEncardGt s ∧
      F.HasEdgeEncardGt x ∧
      (F.genKneserHypergraph 2 s).chromaticNumber <
        (Nat.ceil ((F.genColorabilityDefect 2 x : ℚ) / ((2 : ℚ) - 1)) : ℕ∞) ∧
      (F.genKneserHypergraph 2 s).chromaticNumber <
        (Nat.ceil ((F.genEquitableColorabilityDefect 2 x : ℚ) / ((2 : ℚ) - 1)) : ℕ∞) := by
  by_cases hxs : x ≤ s
  · obtain ⟨F, hVfin, hgt_s, hgt_x, _, _, hlt_cd, hlt_ecd⟩ :=
      theorem_three_disprove_cd_gt_half (k := 1) le_rfl ⟨hx, hxs⟩
    exact ⟨F, hVfin, hgt_s, hgt_x, hlt_cd, hlt_ecd⟩
  · have hsx : s < x := Nat.lt_of_not_ge hxs
    let A := blockFamily 1 (x + 1)
    let F := disjointEdgesHypergraph A
    have hAdisj := blockFamily_pairwise_disjoint 1 (x + 1)
    have hAcard := blockFamily_card 1 (x + 1)
    have hgt_x : F.HasEdgeEncardGt x :=
      disjointEdgesHypergraph_hasEdgeEncardGt hAcard (Nat.lt_succ_self x)
    have hgt_s : F.HasEdgeEncardGt s := hgt_x.anti hsx.le
    have hchi : (F.genKneserHypergraph 2 s).chromaticNumber = (1 : ℕ∞) := by
      simpa using
        chromaticNumber_genKneser_disjointEdgesHypergraph hAdisj hAcard (Nat.succ_pos x) s
    have hcd_ge : x + 1 ≤ F.genColorabilityDefect 2 x := by
      have hlow := le_genColorabilityDefect_disjointEdgesHypergraph hAdisj hAcard
        (m := x) (l := x) (by omega) le_rfl
      have hEq : 1 * (2 * x - x + 1) = x + 1 := by omega
      rwa [hEq] at hlow
    have hcd_le : F.genColorabilityDefect 2 x ≤ x + 1 := by
      have hord : F.order = x + 1 := by
        simpa using disjointEdgesHypergraph_order hAdisj hAcard
      exact hord ▸ F.genColorabilityDefect_le_order (r := 2) hgt_x
    have hcd_eq : F.genColorabilityDefect 2 x = x + 1 := le_antisymm hcd_le hcd_ge
    have hecd_ge : x + 1 ≤ F.genEquitableColorabilityDefect 2 x :=
      hcd_eq ▸ F.genColorabilityDefect_le_genEquitableColorabilityDefect (r := 2) hgt_x
    have hlt_cd : (F.genKneserHypergraph 2 s).chromaticNumber <
        (Nat.ceil ((F.genColorabilityDefect 2 x : ℚ) / ((2 : ℚ) - 1)) : ℕ∞) := by
      rw [hchi, ceil_natCast_div_two_sub_one, ← Nat.cast_one (R := ℕ∞), Nat.cast_lt]
      omega
    have hlt_ecd : (F.genKneserHypergraph 2 s).chromaticNumber <
        (Nat.ceil ((F.genEquitableColorabilityDefect 2 x : ℚ) / ((2 : ℚ) - 1)) : ℕ∞) := by
      rw [hchi, ceil_natCast_div_two_sub_one, ← Nat.cast_one (R := ℕ∞), Nat.cast_lt]
      omega
    exact ⟨F, disjointEdgesHypergraph_finite_vertexSet fun i ↦ (hAcard i).1, hgt_s, hgt_x,
      hlt_cd, hlt_ecd⟩

/-- Refutation of all thresholds strictly above `⌊s / 2⌋`: for any `s, x : ℕ` with `s / 2 < x`,
neither `χ(KG^2(F, s)) ≥ ⌈cd^2(F, x) / (2 - 1)⌉` nor the stronger `ecd^2` inequality holds across
all finite hypergraphs `F` with edge sizes exceeding `s` and `x`. -/
theorem disprove_cd_with_gt_half {s x : ℕ} (hx : s / 2 < x) :
    ¬ (∀ F : Hypergraph ℕ, V(F).Finite → F.HasEdgeEncardGt s → F.HasEdgeEncardGt x →
        (Nat.ceil ((F.genColorabilityDefect 2 x : ℚ) / ((2 : ℚ) - 1)) : ℕ∞) ≤
          (F.genKneserHypergraph 2 s).chromaticNumber) ∧
    ¬ (∀ F : Hypergraph ℕ, V(F).Finite → F.HasEdgeEncardGt s → F.HasEdgeEncardGt x →
        (Nat.ceil ((F.genEquitableColorabilityDefect 2 x : ℚ) / ((2 : ℚ) - 1)) : ℕ∞) ≤
          (F.genKneserHypergraph 2 s).chromaticNumber) := by
  obtain ⟨F, hVfin, hgt_s, hgt_x, hlt_cd, hlt_ecd⟩ := exists_counterexample_cd_with_gt_half hx
  exact ⟨fun h ↦ hlt_cd.not_ge (h F hVfin hgt_s hgt_x),
    fun h ↦ hlt_ecd.not_ge (h F hVfin hgt_s hgt_x)⟩

/-- Concrete non-degenerate even-`s` witness (`k = 2, s = 4`): `Set.Icc (4 / 2 + 1) 4 = {3, 4}`
has two distinct thresholds above `s / 2 = 2`, and `F` has `χ(KG^2(F, 4)) = 2`,
`cd^2(F, 3) = ecd^2(F, 3) = 6`, and `cd^2(F, 4) = ecd^2(F, 4) = 10`. -/
theorem theorem_three_even_four_witness :
    Even 4 ∧ 0 < 4 ∧
      ∃ F : Hypergraph ℕ,
        V(F).Finite ∧ F.HasEdgeEncardGt 4 ∧
          (F.genKneserHypergraph 2 4).chromaticNumber = 2 ∧
          F.genColorabilityDefect 2 3 = 6 ∧
          F.genEquitableColorabilityDefect 2 3 = 6 ∧
          F.genColorabilityDefect 2 4 = 10 ∧
          F.genEquitableColorabilityDefect 2 4 = 10 := by
  refine ⟨by decide, by decide, ?_⟩
  obtain ⟨F, hV, hgt, hchi, -, hdef⟩ := theorem_three_sharpness_at_half 2 4
  have h3 := hdef 3 ⟨by decide, by decide⟩
  have h4 := hdef 4 ⟨by decide, by decide⟩
  exact ⟨F, hV, hgt, hchi, h3.1, h3.2, h4.1, h4.2⟩

end TheoremThreeAndSharpness

end Papers.arxiv_2212_01358
