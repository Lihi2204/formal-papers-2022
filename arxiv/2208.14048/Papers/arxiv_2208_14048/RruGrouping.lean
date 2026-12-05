module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yang Cao, Pan Wang, Kang Zheng, Xianghu Liang, Dongjie Liu, Mengting Lou, Jing Jin, Qixing Wang,
Dongming Wang, Yongming Huang, Xiaohu You, and Jiangzhou Wang, "Experimental Performance Evaluation
of Cell-free Massive MIMO Systems Using COTS RRU with OTA Reciprocity Calibration and Phase
Synchronization", arXiv:2208.14048 (v1), https://arxiv.org/abs/2208.14048. Original paper copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Interleaved RRU Grouping via Balanced Minimum-Cut Bipartition (`arXiv:2208.14048v1`)

Formalization of the balanced bipartition minimum-cut optimization model and its equivalent
binary-variable genetic-algorithm formulation for remote radio unit (RRU) grouping in cell-free
massive MIMO over-the-air reciprocity calibration
(`Experimental.tex`, ).

## Main declarations

* `Papers.arxiv_2208_14048.isBalancedBipartition`,
  `Papers.arxiv_2208_14048.isBalancedBipartition_def`,
  `Papers.arxiv_2208_14048.isBalancedBipartition_iff`,
  `Papers.arxiv_2208_14048.isBalancedBipartition_symm`:
  balanced bipartitions `(P, Q)` of a finite RRU set `T` (`P ∪ Q = T`, `Disjoint P Q`, and
  `||P| - |Q|| ≤ 1`).
* `Papers.arxiv_2208_14048.bipartitionCutWeight`,
  `Papers.arxiv_2208_14048.bipartitionCutWeight_def`,
  `Papers.arxiv_2208_14048.bipartitionCutWeight_symm`: inter-group distance cut weight
  `∑ p ∈ P, ∑ q ∈ Q, d p q` and its symmetry for symmetric distance weights.
* `Papers.arxiv_2208_14048.isBalancedBipartition_card_add`,
  `Papers.arxiv_2208_14048.isBalancedBipartition_card_even`,
  `Papers.arxiv_2208_14048.isBalancedBipartition_card_odd`,
  `Papers.arxiv_2208_14048.exists_isBalancedBipartition`:
  cardinality identities for even and odd RRU counts and constructive existence of a balanced
  bipartition for every finite RRU set `T`.
* `Papers.arxiv_2208_14048.binaryBipartitionCut`,
  `Papers.arxiv_2208_14048.binaryBipartitionCut_def`,
  `Papers.arxiv_2208_14048.isBalancedBinaryAssignment`,
  `Papers.arxiv_2208_14048.isBalancedBinaryAssignment_def`,
  `Papers.arxiv_2208_14048.binaryBipartitionCut_eq_bipartitionCutWeight`,
  `Papers.arxiv_2208_14048.isBalancedBinaryAssignment_iff_exists_bipartition`: exact equivalence
  between balanced bipartitions of `T` and balanced binary decision vectors `x : ι → ℝ`.
* `Papers.arxiv_2208_14048.exists_min_bipartitionCutWeight`,
  `Papers.arxiv_2208_14048.exists_min_binaryBipartitionCut`:
  existence of a globally minimum-cut balanced bipartition and equivalent optimal binary
  assignment for any finite RRU set `T` and inter-RRU weight function `d`.
* `Papers.arxiv_2208_14048.prototype_interleaved_grouping_witness`: four-RRU linear deployment
  witness on `Fin 4` showing that interleaved grouping `{0, 2}` and `{1, 3}` is balanced and
  achieves cut weight `6 < 8` compared to contiguous grouping `{0, 1}` and `{2, 3}`.

## Source correspondence

* `Experimental.tex`, Section II-A (, lines 73–86).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_14048

section BipartitionDefs

variable {ι : Type*}

/-- A pair of finite sets `(P, Q)` is a balanced bipartition of `T` if `P ∪ Q = T`, `P` and `Q`
are disjoint, and their cardinalities differ by at most `1`. -/
@[expose] def isBalancedBipartition [DecidableEq ι] (T P Q : Finset ι) : Prop :=
  P ∪ Q = T ∧ Disjoint P Q ∧ Int.natAbs ((P.card : ℤ) - (Q.card : ℤ)) ≤ 1

/-- Definitional expansion of `isBalancedBipartition`. -/
theorem isBalancedBipartition_def [DecidableEq ι] (T P Q : Finset ι) :
    isBalancedBipartition T P Q =
      (P ∪ Q = T ∧ Disjoint P Q ∧ Int.natAbs ((P.card : ℤ) - (Q.card : ℤ)) ≤ 1) :=
  rfl

/-- Characterization of a balanced bipartition in terms of empty intersection. -/
@[simp, grind =]
theorem isBalancedBipartition_iff [DecidableEq ι] (T P Q : Finset ι) :
    isBalancedBipartition T P Q ↔
      P ∪ Q = T ∧ P ∩ Q = ∅ ∧ Int.natAbs ((P.card : ℤ) - (Q.card : ℤ)) ≤ 1 := by
  rw [isBalancedBipartition_def, Finset.disjoint_iff_inter_eq_empty]

/-- Total inter-group weight (cut weight) between two RRU subsets `P` and `Q` under weight
function `d`. -/
@[expose] def bipartitionCutWeight (d : ι → ι → ℝ) (P Q : Finset ι) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ Q, d p q

/-- Definitional expansion of `bipartitionCutWeight`. -/
theorem bipartitionCutWeight_def (d : ι → ι → ℝ) (P Q : Finset ι) :
    bipartitionCutWeight d P Q = ∑ p ∈ P, ∑ q ∈ Q, d p q :=
  rfl

/-- Cut weight with an empty first group vanishes. -/
@[simp]
theorem bipartitionCutWeight_empty_left (d : ι → ι → ℝ) (Q : Finset ι) :
    bipartitionCutWeight d ∅ Q = 0 := by
  simp [bipartitionCutWeight_def]

/-- Cut weight with an empty second group vanishes. -/
@[simp]
theorem bipartitionCutWeight_empty_right (d : ι → ι → ℝ) (P : Finset ι) :
    bipartitionCutWeight d P ∅ = 0 := by
  simp [bipartitionCutWeight_def]

/-- Cut weight between two singleton RRU groups `{p}` and `{q}` equals `d p q`. -/
@[simp]
theorem bipartitionCutWeight_singleton (d : ι → ι → ℝ) (p q : ι) :
    bipartitionCutWeight d {p} {q} = d p q := by
  simp [bipartitionCutWeight_def]

/-- Binary-variable objective `∑ p ∈ T, ∑ q ∈ T, d p q * x p * (1 - x q)` encoding the cut weight
between the `x = 1` group and the `x = 0` group. -/
@[expose] def binaryBipartitionCut (d : ι → ι → ℝ) (T : Finset ι) (x : ι → ℝ) : ℝ :=
  ∑ p ∈ T, ∑ q ∈ T, d p q * x p * (1 - x q)

/-- Definitional expansion of `binaryBipartitionCut`. -/
theorem binaryBipartitionCut_def (d : ι → ι → ℝ) (T : Finset ι) (x : ι → ℝ) :
    binaryBipartitionCut d T x = ∑ p ∈ T, ∑ q ∈ T, d p q * x p * (1 - x q) :=
  rfl

/-- Binary-variable cut objective over the empty RRU set vanishes. -/
@[simp]
theorem binaryBipartitionCut_empty (d : ι → ι → ℝ) (x : ι → ℝ) :
    binaryBipartitionCut d ∅ x = 0 := by
  simp [binaryBipartitionCut_def]

/-- Binary-variable cut objective for the all-zero assignment vanishes. -/
@[simp]
theorem binaryBipartitionCut_zero (d : ι → ι → ℝ) (T : Finset ι) :
    binaryBipartitionCut d T 0 = 0 := by
  simp [binaryBipartitionCut_def]

/-- Binary-variable cut objective for the all-one assignment vanishes. -/
@[simp]
theorem binaryBipartitionCut_one (d : ι → ι → ℝ) (T : Finset ι) :
    binaryBipartitionCut d T 1 = 0 := by
  simp [binaryBipartitionCut_def]

section ClassicalAssignment

attribute [local instance] Classical.dec

/-- A real-valued vector `x : ι → ℝ` is a balanced binary assignment on `T` if every entry on `T`
takes values in `{0, 1}` and the count of `1`-entries differs from `|T| / 2` by at most `1/2`, i.e.,
`|2 * |{t ∈ T | x t = 1}| - |T|| ≤ 1`. -/
@[expose] def isBalancedBinaryAssignment (T : Finset ι) (x : ι → ℝ) : Prop :=
  (∀ t ∈ T, x t = 0 ∨ x t = 1) ∧
    Int.natAbs (2 * (∑ t ∈ T, if x t = 1 then (1 : ℤ) else 0) - (T.card : ℤ)) ≤ 1

/-- Definitional expansion of `isBalancedBinaryAssignment`. -/
theorem isBalancedBinaryAssignment_def (T : Finset ι) (x : ι → ℝ) :
    isBalancedBinaryAssignment T x =
      ((∀ t ∈ T, x t = 0 ∨ x t = 1) ∧
        Int.natAbs (2 * (∑ t ∈ T, if x t = 1 then (1 : ℤ) else 0) - (T.card : ℤ)) ≤ 1) :=
  rfl

/-- Characterization of a balanced binary assignment on a finite RRU set `T`. -/
@[simp, grind =]
theorem isBalancedBinaryAssignment_iff (T : Finset ι) (x : ι → ℝ) :
    isBalancedBinaryAssignment T x ↔
      (∀ t ∈ T, x t = 0 ∨ x t = 1) ∧
        Int.natAbs (2 * (∑ t ∈ T, if x t = 1 then (1 : ℤ) else 0) - (T.card : ℤ)) ≤ 1 :=
  Iff.rfl

end ClassicalAssignment

end BipartitionDefs

section BipartitionProperties

variable {ι : Type*}

/-- Symmetry of balanced bipartitions under swapping the two RRU groups `P` and `Q`. -/
theorem isBalancedBipartition_symm [DecidableEq ι] (T P Q : Finset ι) :
    isBalancedBipartition T P Q ↔ isBalancedBipartition T Q P := by
  rw [isBalancedBipartition_def, isBalancedBipartition_def, Finset.union_comm P Q,
    disjoint_comm]
  have habs :
      Int.natAbs ((P.card : ℤ) - (Q.card : ℤ)) = Int.natAbs ((Q.card : ℤ) - (P.card : ℤ)) := by
    rw [← Int.natAbs_neg, neg_sub]
  rw [habs]

/-- Symmetry of the inter-group cut weight when the distance matrix `d` is symmetric. -/
theorem bipartitionCutWeight_symm {d : ι → ι → ℝ} (hd : ∀ p q, d p q = d q p)
    (P Q : Finset ι) :
    bipartitionCutWeight d P Q = bipartitionCutWeight d Q P := by
  rw [bipartitionCutWeight_def, bipartitionCutWeight_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun p hp ↦ ?_
  exact hd p q

/-- The cardinalities of a balanced bipartition `(P, Q)` of `T` sum to `T.card`. -/
theorem isBalancedBipartition_card_add [DecidableEq ι] {T P Q : Finset ι}
    (h : isBalancedBipartition T P Q) :
    P.card + Q.card = T.card := by
  rw [← h.1, Finset.card_union_of_disjoint h.2.1]

/-- When `T.card` is even, both groups of any balanced bipartition have equal cardinality
`T.card / 2`. -/
theorem isBalancedBipartition_card_even [DecidableEq ι] {T P Q : Finset ι}
    (h : isBalancedBipartition T P Q) (heven : Even T.card) :
    2 * P.card = T.card ∧ 2 * Q.card = T.card := by
  have hadd : P.card + Q.card = T.card := isBalancedBipartition_card_add h
  have hbal : Int.natAbs ((P.card : ℤ) - (Q.card : ℤ)) ≤ 1 := h.2.2
  rcases heven with ⟨m, hm⟩
  omega

/-- When `T.card` is odd, the two groups of any balanced bipartition have cardinalities differing
by `1`, with one group of size `(T.card + 1) / 2` and the other of size `(T.card - 1) / 2`. -/
theorem isBalancedBipartition_card_odd [DecidableEq ι] {T P Q : Finset ι}
    (h : isBalancedBipartition T P Q) (hodd : Odd T.card) :
    (2 * P.card = T.card + 1 ∧ 2 * Q.card + 1 = T.card) ∨
      (2 * P.card + 1 = T.card ∧ 2 * Q.card = T.card + 1) := by
  have hadd : P.card + Q.card = T.card := isBalancedBipartition_card_add h
  have hbal : Int.natAbs ((P.card : ℤ) - (Q.card : ℤ)) ≤ 1 := h.2.2
  rcases hodd with ⟨m, hm⟩
  omega

/-- Every finite set of RRUs `T` admits at least one balanced bipartition `(P, Q)`, establishing
non-vacuity of the feasible region for both even and odd RRU counts. -/
theorem exists_isBalancedBipartition [DecidableEq ι] (T : Finset ι) :
    ∃ P Q : Finset ι, isBalancedBipartition T P Q := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨∅, ∅, ?_⟩
    simp
  | insert a s ha ih =>
    rcases ih with ⟨P, Q, hunion, hdisj, hbal⟩
    have haP : a ∉ P := fun hmem ↦ ha (hunion ▸ Finset.mem_union_left Q hmem)
    have haQ : a ∉ Q := fun hmem ↦ ha (hunion ▸ Finset.mem_union_right P hmem)
    by_cases hle : P.card ≤ Q.card
    · refine ⟨insert a P, Q, ?_, ?_, ?_⟩
      · rw [Finset.insert_union, hunion]
      · exact Finset.disjoint_insert_left.mpr ⟨haQ, hdisj⟩
      · rw [Finset.card_insert_of_notMem haP]
        omega
    · refine ⟨P, insert a Q, ?_, ?_, ?_⟩
      · rw [Finset.union_insert, hunion]
      · exact Finset.disjoint_insert_right.mpr ⟨haP, hdisj⟩
      · rw [Finset.card_insert_of_notMem haQ]
        omega

/-- Equivalence between the continuous binary-variable cut objective `binaryBipartitionCut d T x`
and the set-based cut weight `bipartitionCutWeight d P Q` whenever `(P, Q)` partitions `T` and `x`
takes value `1` on `P` and `0` on `Q`. -/
theorem binaryBipartitionCut_eq_bipartitionCutWeight
    [DecidableEq ι] (d : ι → ι → ℝ) {T P Q : Finset ι} {x : ι → ℝ}
    (hunion : P ∪ Q = T) (hdisj : Disjoint P Q)
    (hxP : ∀ p ∈ P, x p = 1) (hxQ : ∀ q ∈ Q, x q = 0) :
    binaryBipartitionCut d T x = bipartitionCutWeight d P Q := by
  rw [binaryBipartitionCut_def, bipartitionCutWeight_def, ← hunion, Finset.sum_union hdisj]
  have hP : ∑ p ∈ P, ∑ q ∈ P ∪ Q, d p q * x p * (1 - x q) = ∑ p ∈ P, ∑ q ∈ Q, d p q := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.sum_union hdisj]
    have h1 : ∑ q ∈ P, d p q * x p * (1 - x q) = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by simp [hxP q hq]
    have h2 : ∑ q ∈ Q, d p q * x p * (1 - x q) = ∑ q ∈ Q, d p q :=
      Finset.sum_congr rfl fun q hq ↦ by simp [hxP p hp, hxQ q hq]
    rw [h1, h2, zero_add]
  have hQ : ∑ p ∈ Q, ∑ q ∈ P ∪ Q, d p q * x p * (1 - x q) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by simp [hxQ p hp]
  rw [hP, hQ, add_zero]

/-- Exact correspondence between balanced binary assignments `x : ι → ℝ` on `T` and balanced
bipartitions `(P, Q)` of `T` assigning `1` on `P` and `0` on `Q`. -/
theorem isBalancedBinaryAssignment_iff_exists_bipartition
    [DecidableEq ι] (T : Finset ι) (x : ι → ℝ) :
    isBalancedBinaryAssignment T x ↔
      ∃ P Q : Finset ι, isBalancedBipartition T P Q ∧
        (∀ p ∈ P, x p = 1) ∧ (∀ q ∈ Q, x q = 0) := by
  classical
  rw [isBalancedBinaryAssignment_def]
  constructor
  · rintro ⟨hxbin, hxbal⟩
    let P := T.filter (fun t ↦ x t = 1)
    let Q := T.filter (fun t ↦ x t = 0)
    have hunion : P ∪ Q = T := by
      ext t
      simp only [P, Q, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
      · intro ht
        rcases hxbin t ht with h0 | h1
        · exact Or.inr ⟨ht, h0⟩
        · exact Or.inl ⟨ht, h1⟩
    have hdisj : Disjoint P Q := by
      rw [Finset.disjoint_left]
      intro t ht1 ht0
      simp only [P, Q, Finset.mem_filter] at ht1 ht0
      rw [ht1.2] at ht0
      exact one_ne_zero ht0.2
    have hcard : P.card + Q.card = T.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hsum : (∑ t ∈ T, if x t = 1 then (1 : ℤ) else 0) = (P.card : ℤ) := by
      rw [← Finset.sum_filter]
      simp [P]
    have hsub :
        (P.card : ℤ) - (Q.card : ℤ) =
          2 * (∑ t ∈ T, if x t = 1 then (1 : ℤ) else 0) - (T.card : ℤ) := by
      omega
    refine ⟨P, Q, ⟨hunion, hdisj, ?_⟩, ?_, ?_⟩
    · rw [hsub]
      exact hxbal
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro q hq
      exact (Finset.mem_filter.mp hq).2
  · rintro ⟨P, Q, hPQ, hxP, hxQ⟩
    have hunion : P ∪ Q = T := hPQ.1
    have hdisj : Disjoint P Q := hPQ.2.1
    have hbal : Int.natAbs ((P.card : ℤ) - (Q.card : ℤ)) ≤ 1 := hPQ.2.2
    have hadd : P.card + Q.card = T.card := isBalancedBipartition_card_add hPQ
    refine ⟨?_, ?_⟩
    · intro t ht
      rw [← hunion, Finset.mem_union] at ht
      rcases ht with hp | hq
      · exact Or.inr (hxP t hp)
      · exact Or.inl (hxQ t hq)
    · have hsum : (∑ t ∈ T, if x t = 1 then (1 : ℤ) else 0) = (P.card : ℤ) := by
        rw [← hunion, Finset.sum_union hdisj]
        have hsumP : ∑ p ∈ P, (if x p = 1 then (1 : ℤ) else 0) = (P.card : ℤ) := by
          have hcongr :
              ∑ p ∈ P, (if x p = 1 then (1 : ℤ) else 0) = ∑ p ∈ P, (1 : ℤ) :=
            Finset.sum_congr rfl fun p hp ↦ by simp [hxP p hp]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsumQ : ∑ q ∈ Q, (if x q = 1 then (1 : ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun q hq ↦ by simp [hxQ q hq]
        rw [hsumP, hsumQ, add_zero]
      have hsub :
          2 * (∑ t ∈ T, if x t = 1 then (1 : ℤ) else 0) - (T.card : ℤ) =
            (P.card : ℤ) - (Q.card : ℤ) := by
        omega
      rw [hsub]
      exact hbal

/-- Existence of a globally optimal balanced bipartition minimizing `bipartitionCutWeight d P Q`
over all balanced bipartitions `(P, Q)` of a finite RRU set `T`. -/
theorem exists_min_bipartitionCutWeight [DecidableEq ι]
    (T : Finset ι) (d : ι → ι → ℝ) :
    ∃ PStar QStar : Finset ι,
      isBalancedBipartition T PStar QStar ∧
        ∀ P Q : Finset ι, isBalancedBipartition T P Q →
          bipartitionCutWeight d PStar QStar ≤ bipartitionCutWeight d P Q := by
  classical
  let candidates : Finset (Finset ι × Finset ι) :=
    (T.powerset ×ˢ T.powerset).filter (fun pq ↦ isBalancedBipartition T pq.1 pq.2)
  have hmem_iff : ∀ P Q : Finset ι, (P, Q) ∈ candidates ↔ isBalancedBipartition T P Q := by
    intro P Q
    simp only [candidates, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hPT, hQT⟩, hbal⟩
      exact hbal
    · intro hbal
      refine ⟨⟨?_, ?_⟩, hbal⟩
      · exact hbal.1 ▸ Finset.subset_union_left
      · exact hbal.1 ▸ Finset.subset_union_right
  obtain ⟨P₀, Q₀, hPQ₀⟩ := exists_isBalancedBipartition T
  have hne : candidates.Nonempty := ⟨(P₀, Q₀), (hmem_iff P₀ Q₀).mpr hPQ₀⟩
  obtain ⟨⟨PStar, QStar⟩, hStar_mem, hStar_min⟩ :=
    Finset.exists_min_image candidates (fun pq ↦ bipartitionCutWeight d pq.1 pq.2) hne
  refine ⟨PStar, QStar, (hmem_iff PStar QStar).mp hStar_mem, fun P Q hPQ ↦ ?_⟩
  exact hStar_min (P, Q) ((hmem_iff P Q).mpr hPQ)

/-- Existence of a globally optimal balanced binary assignment minimizing
`binaryBipartitionCut d T x` over all balanced binary assignments `x : ι → ℝ` on `T`. -/
theorem exists_min_binaryBipartitionCut (T : Finset ι) (d : ι → ι → ℝ) :
    ∃ xStar : ι → ℝ,
      isBalancedBinaryAssignment T xStar ∧
        ∀ x : ι → ℝ, isBalancedBinaryAssignment T x →
          binaryBipartitionCut d T xStar ≤ binaryBipartitionCut d T x := by
  classical
  obtain ⟨PStar, QStar, hPQStar, hmin⟩ := exists_min_bipartitionCutWeight T d
  let xStar : ι → ℝ := fun t ↦ if t ∈ PStar then 1 else 0
  have hxStarP : ∀ p ∈ PStar, xStar p = 1 := fun p hp ↦ by simp [xStar, hp]
  have hxStarQ : ∀ q ∈ QStar, xStar q = 0 := fun q hq ↦ by
    simp [xStar, Finset.disjoint_right.mp hPQStar.2.1 hq]
  have hxStarBal : isBalancedBinaryAssignment T xStar :=
    (isBalancedBinaryAssignment_iff_exists_bipartition T xStar).mpr
      ⟨PStar, QStar, hPQStar, hxStarP, hxStarQ⟩
  have hcutStar : binaryBipartitionCut d T xStar = bipartitionCutWeight d PStar QStar :=
    binaryBipartitionCut_eq_bipartitionCutWeight d hPQStar.1 hPQStar.2.1 hxStarP hxStarQ
  refine ⟨xStar, hxStarBal, fun x hx ↦ ?_⟩
  obtain ⟨P, Q, hPQ, hxP, hxQ⟩ :=
    (isBalancedBinaryAssignment_iff_exists_bipartition T x).mp hx
  rw [hcutStar, binaryBipartitionCut_eq_bipartitionCutWeight d hPQ.1 hPQ.2.1 hxP hxQ]
  exact hmin P Q hPQ

/-- Four-RRU linear deployment witness on `Fin 4` with `d p q = |(p : ℝ) - (q : ℝ)|`:
both the interleaved grouping `({0, 2}, {1, 3})` and the contiguous grouping `({0, 1}, {2, 3})`
are balanced bipartitions, and the interleaved grouping achieves strictly smaller cut weight (`6`)
than the contiguous grouping (`8`). -/
theorem prototype_interleaved_grouping_witness :
    let d : Fin 4 → Fin 4 → ℝ := fun p q ↦ |(p : ℝ) - (q : ℝ)|
    isBalancedBipartition Finset.univ ({0, 2} : Finset (Fin 4)) {1, 3} ∧
      isBalancedBipartition Finset.univ ({0, 1} : Finset (Fin 4)) {2, 3} ∧
      bipartitionCutWeight d {0, 2} {1, 3} = 6 ∧
      bipartitionCutWeight d {0, 1} {2, 3} = 8 ∧
      bipartitionCutWeight d {0, 2} {1, 3} < bipartitionCutWeight d {0, 1} {2, 3} := by
  intro d
  have hbInter : isBalancedBipartition Finset.univ ({0, 2} : Finset (Fin 4)) {1, 3} := by
    rw [isBalancedBipartition_iff]
    decide
  have hbContig : isBalancedBipartition Finset.univ ({0, 1} : Finset (Fin 4)) {2, 3} := by
    rw [isBalancedBipartition_iff]
    decide
  have hcutInter : bipartitionCutWeight d {0, 2} {1, 3} = 6 := by
    rw [bipartitionCutWeight_def]
    simp only [d, Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton, Fin.isValue,
      not_false_eq_true, Fin.reduceEq]
    norm_num
  have hcutContig : bipartitionCutWeight d {0, 1} {2, 3} = 8 := by
    rw [bipartitionCutWeight_def]
    simp only [d, Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton, Fin.isValue,
      not_false_eq_true, Fin.reduceEq]
    norm_num
  refine ⟨hbInter, hbContig, hcutInter, hcutContig, ?_⟩
  linarith

end BipartitionProperties

end Papers.arxiv_2208_14048

end
