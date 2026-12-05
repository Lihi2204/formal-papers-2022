module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Wang, "On an existence problem of
   periodic points in intervals whose images cover themselves", arXiv:2205.07225v1,
   https://arxiv.org/abs/2205.07225. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interval Covering Families, Discrete Convex Hulls, and Characteristic Sequences

This module defines the topological and combinatorial objects underlying Yihan Wang's study
(`arXiv:2205.07225v1`) of periodic points in interval covering families on $\mathbb{R}$ and their
discretizations via finite set-valued maps and transitive permutations, formalized under standard
Lean axioms:

1. **Compact real intervals and continuous interval covering families**: `IsClosedInterval`
   characterizes nonempty compact convex subsets $[a, b] \subseteq \mathbb{R}$,
   `IsIntervalCovering` expresses the Bogatyi--Shavgulidze self-covering condition
   $\bigcup_i I_i \subseteq f(\bigcup_i I_i)$ for a continuous map $f : \mathbb{R} \to \mathbb{R}$,
   and `IntervalCoveringConjecture` states the existence of a periodic point of period at most $k$
   in $\bigcup_i I_i$.
2. **Discrete convex hulls, discrete covering operators, and contiguous partitions**:
   `discreteHull` forms the order-interval hull $[\min S, \max S]$ in `Fin n`, `convStep` iterates
   discrete image convexification $A \mapsto \mathrm{conv}(F(A))$, `IsDiscreteSurjective` states
   $\bigcup_x F(x) = \mathrm{Fin}\,n$, `IsContiguousPartition` and `partitionOfBounds` give both
   axiomatic and cut-bound descriptions of contiguous order partitions of `Fin n`, and
   `DiscreteCoveringConjecture` formulates the discrete pair-return conjecture.
3. **Transitive permutations, characteristic sequences, and associated digraphs**:
   `IsTransitivePerm` characterizes single-cycle permutations on `Fin n`, `convPerm` specializes
   `convStep` to singleton permutation images, `adjPair` packages adjacent pairs $\{i, i + 1\}$,
   `charNumber` and `charSeq` define the return times $m_i$ and their nondecreasing rearrangement
   $m'_1 \le \cdots \le m'_{n - 1}$, `CharacteristicSequenceConjecture` states $m'_i \le i$, and
   `PermGraphAdj` defines the associated directed graph on adjacent pairs.
4. **Non-vacuity sanity checks**: concrete verification on a genuine disjoint two-interval covering
   family on $\mathbb{R}$ having minimal period $2$ (no fixed point in the union) and on the
   transitive $3$-cycle $0 \mapsto 1 \mapsto 2 \mapsto 0$ on `Fin 3`.

## Main declarations

- `Papers.arxiv_2205_07225.IsClosedInterval`,
  `Papers.arxiv_2205_07225.isClosedInterval_iff_isCompact_convex_nonempty`,
  `Papers.arxiv_2205_07225.IsIntervalCovering`,
  `Papers.arxiv_2205_07225.IntervalCoveringConjecture`,
  `Papers.arxiv_2205_07225.exists_iterate_eq_self_le_iff_minimalPeriod`: compact intervals,
  continuous interval covering families, and the periodic-point conjecture.
- `Papers.arxiv_2205_07225.discreteHull`, `Papers.arxiv_2205_07225.convStep`,
  `Papers.arxiv_2205_07225.IsDiscreteSurjective`,
  `Papers.arxiv_2205_07225.IsContiguousPartition`,
  `Papers.arxiv_2205_07225.partitionOfBounds`,
  `Papers.arxiv_2205_07225.isContiguousPartition_iff_exists_bounds`,
  `Papers.arxiv_2205_07225.DiscreteCoveringConjecture`: discrete convex-hull dynamics and
  contiguous partitions.
- `Papers.arxiv_2205_07225.IsTransitivePerm`, `Papers.arxiv_2205_07225.convPerm`,
  `Papers.arxiv_2205_07225.adjPair`, `Papers.arxiv_2205_07225.exists_convPerm_return`,
  `Papers.arxiv_2205_07225.charNumber`, `Papers.arxiv_2205_07225.charSeq`,
  `Papers.arxiv_2205_07225.charSeq_le_iff_card_le`,
  `Papers.arxiv_2205_07225.CharacteristicSequenceConjecture`,
  `Papers.arxiv_2205_07225.PermGraphAdj`: transitive permutations, characteristic numbers and
  sequences, and the associated directed graph.

## Source correspondence

- `main.tex` (`arXiv:2205.07225v1`):
  - Section 1, Definition 1.1: `IsClosedInterval`, `IsIntervalCovering`.
  - Section 1, Conjecture 1.2: `IntervalCoveringConjecture`,
    `exists_iterate_eq_self_le_iff_minimalPeriod`.
  - Section 1, Conjecture 1.4: `discreteHull`, `convStep`, `IsDiscreteSurjective`,
    `IsContiguousPartition`, `partitionOfBounds`, `DiscreteCoveringConjecture`.
  - Section 1, Definition 1.6: `IsTransitivePerm`, `convPerm`, `adjPair`, `charNumber`, `charSeq`.
  - Section 1, Conjecture 1.7: `CharacteristicSequenceConjecture`.
  - Section 3 (pre-Proposition 3.5 digraph $\Gamma_f$): `PermGraphAdj`.
  - Section 3, Example 3.7(1) ($n = 3$): `cycleThree`, `charNumber_cycleThree_zero`,
    `charNumber_cycleThree_one`, `charSeq_cycleThree_zero`, `charSeq_cycleThree_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07225

/-! ### 1. Compact real intervals and continuous interval covering families -/

/-- A subset $s \subseteq \mathbb{R}$ is a nonempty compact closed interval if $s = [a, b]$ for
some endpoints $a \le b$. -/
def IsClosedInterval (s : Set ℝ) : Prop :=
  ∃ a b : ℝ, a ≤ b ∧ s = Set.Icc a b

/-- Definitional unfolding of `IsClosedInterval`. -/
lemma isClosedInterval_def (s : Set ℝ) :
    IsClosedInterval s = (∃ a b : ℝ, a ≤ b ∧ s = Set.Icc a b) :=
  rfl

/-- Equivalence characterization of `IsClosedInterval`. -/
@[simp, grind =]
lemma isClosedInterval_iff {s : Set ℝ} :
    IsClosedInterval s ↔ ∃ a b : ℝ, a ≤ b ∧ s = Set.Icc a b :=
  Iff.rfl

/-- Any interval $[a, b] \subseteq \mathbb{R}$ with $a \le b$ satisfies `IsClosedInterval`. -/
theorem isClosedInterval_Icc {a b : ℝ} (h : a ≤ b) : IsClosedInterval (Set.Icc a b) :=
  ⟨a, b, h, rfl⟩

/-- Every closed interval satisfying `IsClosedInterval` is nonempty. -/
theorem IsClosedInterval.nonempty {s : Set ℝ} (hs : IsClosedInterval s) : s.Nonempty := by
  rcases hs with ⟨a, b, hab, rfl⟩
  exact Set.nonempty_Icc.mpr hab

/-- Every closed interval satisfying `IsClosedInterval` is compact. -/
theorem IsClosedInterval.isCompact {s : Set ℝ} (hs : IsClosedInterval s) : IsCompact s := by
  rcases hs with ⟨a, b, _, rfl⟩
  exact isCompact_Icc

/-- Every closed interval satisfying `IsClosedInterval` is closed in $\mathbb{R}$. -/
theorem IsClosedInterval.isClosed {s : Set ℝ} (hs : IsClosedInterval s) : IsClosed s :=
  hs.isCompact.isClosed

/-- Every closed interval satisfying `IsClosedInterval` is convex over $\mathbb{R}$. -/
theorem IsClosedInterval.convex {s : Set ℝ} (hs : IsClosedInterval s) : Convex ℝ s := by
  rcases hs with ⟨a, b, _, rfl⟩
  exact convex_Icc a b

/-- Every closed interval satisfying `IsClosedInterval` is order-connected. -/
theorem IsClosedInterval.ordConnected {s : Set ℝ} (hs : IsClosedInterval s) : s.OrdConnected := by
  rcases hs with ⟨a, b, _, rfl⟩
  exact Set.ordConnected_Icc

/-- Topological-convex characterization of `IsClosedInterval`: a subset of $\mathbb{R}$ is a
nonempty closed interval $[a, b]$ ($a \le b$) if and only if it is compact, convex, and nonempty. -/
theorem isClosedInterval_iff_isCompact_convex_nonempty {s : Set ℝ} :
    IsClosedInterval s ↔ IsCompact s ∧ Convex ℝ s ∧ s.Nonempty := by
  refine ⟨fun hs ↦ ⟨hs.isCompact, hs.convex, hs.nonempty⟩, ?_⟩
  rintro ⟨hcomp, hconv, hne⟩
  have hbddB : BddBelow s := hcomp.bddBelow
  have hbddA : BddAbove s := hcomp.bddAbove
  have ha_mem : sInf s ∈ s := hcomp.isClosed.csInf_mem hne hbddB
  have hb_mem : sSup s ∈ s := hcomp.isClosed.csSup_mem hne hbddA
  refine ⟨sInf s, sSup s, csInf_le hbddB hb_mem, Set.Subset.antisymm ?_ ?_⟩
  · exact fun x hx ↦ ⟨csInf_le hbddB hx, le_csSup hbddA hx⟩
  · intro x ⟨hax, hxb⟩
    rcases eq_or_lt_of_le (csInf_le hbddB hb_mem) with heq | hlt
    · have hx_eq : x = sInf s := by linarith
      exact hx_eq ▸ ha_mem
    · have hsub : 0 < sSup s - sInf s := sub_pos.mpr hlt
      have hw₁ : 0 ≤ (sSup s - x) / (sSup s - sInf s) :=
        div_nonneg (sub_nonneg.mpr hxb) hsub.le
      have hw₂ : 0 ≤ (x - sInf s) / (sSup s - sInf s) :=
        div_nonneg (sub_nonneg.mpr hax) hsub.le
      have hw_sum : (sSup s - x) / (sSup s - sInf s) + (x - sInf s) / (sSup s - sInf s) = 1 := by
        rw [← add_div, sub_add_sub_cancel, div_self hsub.ne']
      have hmem := hconv ha_mem hb_mem hw₁ hw₂ hw_sum
      have hcomb :
          ((sSup s - x) / (sSup s - sInf s)) • sInf s +
            ((x - sInf s) / (sSup s - sInf s)) • sSup s = x := by
        simp only [smul_eq_mul]
        have hne_zero : sSup s - sInf s ≠ 0 := hsub.ne'
        field_simp [hne_zero]
        ring
      rwa [hcomb] at hmem

/-- A pair $(I, f)$ consisting of $k$ subsets $I : \mathrm{Fin}\,k \to \mathcal{P}(\mathbb{R})$ and
a map $f : \mathbb{R} \to \mathbb{R}$ is a continuous interval covering family if $f$ is continuous,
each $I_i$ is a nonempty compact closed interval $[a_i, b_i]$, and the union $\bigcup_i I_i$ is
contained in its image $f(\bigcup_i I_i)$. -/
def IsIntervalCovering {k : ℕ} (I : Fin k → Set ℝ) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ (∀ i, IsClosedInterval (I i)) ∧ ⋃ i, I i ⊆ f '' (⋃ i, I i)

/-- Definitional unfolding of `IsIntervalCovering`. -/
lemma isIntervalCovering_def {k : ℕ} (I : Fin k → Set ℝ) (f : ℝ → ℝ) :
    IsIntervalCovering I f =
      (Continuous f ∧ (∀ i, IsClosedInterval (I i)) ∧ ⋃ i, I i ⊆ f '' (⋃ i, I i)) :=
  rfl

/-- Equivalence characterization of `IsIntervalCovering`. -/
@[simp, grind =]
lemma isIntervalCovering_iff {k : ℕ} {I : Fin k → Set ℝ} {f : ℝ → ℝ} :
    IsIntervalCovering I f ↔
      Continuous f ∧ (∀ i, IsClosedInterval (I i)) ∧ ⋃ i, I i ⊆ f '' (⋃ i, I i) :=
  Iff.rfl

/-- Continuity of $f$ extracted from `IsIntervalCovering`. -/
theorem IsIntervalCovering.continuous {k : ℕ} {I : Fin k → Set ℝ} {f : ℝ → ℝ}
    (h : IsIntervalCovering I f) : Continuous f :=
  h.1

/-- Closed-interval property of the $i$-th member extracted from `IsIntervalCovering`. -/
theorem IsIntervalCovering.isClosedInterval {k : ℕ} {I : Fin k → Set ℝ} {f : ℝ → ℝ}
    (h : IsIntervalCovering I f) (i : Fin k) : IsClosedInterval (I i) :=
  h.2.1 i

/-- Self-covering inclusion $\bigcup_i I_i \subseteq f(\bigcup_i I_i)$ extracted from
`IsIntervalCovering`. -/
theorem IsIntervalCovering.subset_image {k : ℕ} {I : Fin k → Set ℝ} {f : ℝ → ℝ}
    (h : IsIntervalCovering I f) : ⋃ i, I i ⊆ f '' (⋃ i, I i) :=
  h.2.2

/-- The Bogatyi--Shavgulidze interval covering conjecture: for every $k \ge 1$ and every continuous
interval covering family $(I_1, \dots, I_k; f)$ on $\mathbb{R}$, there exists a point
$x_0 \in \bigcup_i I_i$ and an iterate $1 \le l \le k$ such that $f^{[l]}(x_0) = x_0$. -/
def IntervalCoveringConjecture : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (I : Fin k → Set ℝ) (f : ℝ → ℝ), IsIntervalCovering I f →
    ∃ x₀ ∈ ⋃ i, I i, ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀

/-- Definitional unfolding of `IntervalCoveringConjecture`. -/
lemma intervalCoveringConjecture_def :
    IntervalCoveringConjecture =
      (∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (I : Fin k → Set ℝ) (f : ℝ → ℝ), IsIntervalCovering I f →
        ∃ x₀ ∈ ⋃ i, I i, ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀) :=
  rfl

/-- Equivalence characterization of `IntervalCoveringConjecture`. -/
lemma intervalCoveringConjecture_iff :
    IntervalCoveringConjecture ↔
      ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (I : Fin k → Set ℝ) (f : ℝ → ℝ), IsIntervalCovering I f →
        ∃ x₀ ∈ ⋃ i, I i, ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀ :=
  Iff.rfl

/-- A point $x$ is fixed by some positive iterate $1 \le l \le k$ of $f$ if and only if its minimal
period `Function.minimalPeriod f x` is positive and at most $k$. -/
theorem exists_iterate_eq_self_le_iff_minimalPeriod {X : Type*} {f : X → X} {x : X} {k : ℕ} :
    (∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x = x) ↔
      1 ≤ Function.minimalPeriod f x ∧ Function.minimalPeriod f x ≤ k := by
  constructor
  · rintro ⟨l, hl1, hlk, hfl⟩
    have hper : Function.IsPeriodicPt f l x := hfl
    have hl_pos : 0 < l := by omega
    exact ⟨hper.minimalPeriod_pos hl_pos, (hper.minimalPeriod_le hl_pos).trans hlk⟩
  · rintro ⟨hm1, hmk⟩
    exact ⟨Function.minimalPeriod f x, hm1, hmk, Function.iterate_minimalPeriod⟩

/-! ### 2. Discrete convex hulls, discrete covering operators, and contiguous partitions -/

/-- Discrete order-interval convex hull in `Fin n`: maps a nonempty finite set $S$ to the closed
interval $[\min S, \max S]$, and maps $\emptyset$ to $\emptyset$. -/
def discreteHull {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n) :=
  if h : S.Nonempty then Finset.Icc (S.min' h) (S.max' h) else ∅

/-- Definitional unfolding of `discreteHull`. -/
lemma discreteHull_def {n : ℕ} (S : Finset (Fin n)) :
    discreteHull S = if h : S.Nonempty then Finset.Icc (S.min' h) (S.max' h) else ∅ :=
  rfl

/-- The discrete convex hull of the empty set is empty. -/
@[simp]
theorem discreteHull_empty {n : ℕ} : discreteHull (∅ : Finset (Fin n)) = ∅ := by
  simp [discreteHull]

/-- For a nonempty set $S \subseteq \mathrm{Fin}\,n$, `discreteHull S` is the closed interval
`Finset.Icc (S.min' h) (S.max' h)`. -/
theorem discreteHull_of_nonempty {n : ℕ} {S : Finset (Fin n)} (h : S.Nonempty) :
    discreteHull S = Finset.Icc (S.min' h) (S.max' h) := by
  simp [discreteHull, h]

/-- The discrete convex hull of a singleton $\{x\}$ is $\{x\}$. -/
@[simp]
theorem discreteHull_singleton {n : ℕ} (x : Fin n) :
    discreteHull ({x} : Finset (Fin n)) = {x} := by
  simp [discreteHull]

/-- Every finite subset $S \subseteq \mathrm{Fin}\,n$ is contained in `discreteHull S`. -/
theorem subset_discreteHull {n : ℕ} (S : Finset (Fin n)) : S ⊆ discreteHull S := by
  intro x hx
  have h : S.Nonempty := ⟨x, hx⟩
  rw [discreteHull_of_nonempty h, Finset.mem_Icc]
  exact ⟨S.min'_le x hx, S.le_max' x hx⟩

/-- Monotonicity of `discreteHull` with respect to subset inclusion. -/
theorem discreteHull_mono {n : ℕ} {S T : Finset (Fin n)} (h : S ⊆ T) :
    discreteHull S ⊆ discreteHull T := by
  by_cases hS : S.Nonempty
  · have hT : T.Nonempty := hS.mono h
    rw [discreteHull_of_nonempty hS, discreteHull_of_nonempty hT]
    refine Finset.Icc_subset_Icc ?_ ?_
    · exact T.min'_le _ (h (S.min'_mem hS))
    · exact T.le_max' _ (h (S.max'_mem hS))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, discreteHull_empty]
    exact Finset.empty_subset _

/-- Membership characterization of `discreteHull`: $x \in \mathrm{discreteHull}(S)$ if and only if
$x$ lies between two elements $a, b \in S$. -/
theorem mem_discreteHull_iff {n : ℕ} {S : Finset (Fin n)} {x : Fin n} :
    x ∈ discreteHull S ↔ ∃ a ∈ S, ∃ b ∈ S, a ≤ x ∧ x ≤ b := by
  constructor
  · intro hx
    rw [discreteHull_def] at hx
    split_ifs at hx with hS
    · rw [Finset.mem_Icc] at hx
      exact ⟨S.min' hS, S.min'_mem hS, S.max' hS, S.max'_mem hS, hx.1, hx.2⟩
    · simp at hx
  · rintro ⟨a, ha, b, hb, hax, hxb⟩
    have hS : S.Nonempty := ⟨a, ha⟩
    rw [discreteHull_of_nonempty hS, Finset.mem_Icc]
    exact ⟨(S.min'_le a ha).trans hax, hxb.trans (S.le_max' b hb)⟩

/-- Idempotence of `discreteHull`: taking the discrete convex hull twice does not add elements. -/
@[simp]
theorem discreteHull_idem {n : ℕ} (S : Finset (Fin n)) :
    discreteHull (discreteHull S) = discreteHull S := by
  refine Finset.Subset.antisymm ?_ (subset_discreteHull _)
  intro x hx
  rw [mem_discreteHull_iff] at hx ⊢
  rcases hx with ⟨a, ha, b, hb, hax, hxb⟩
  rcases mem_discreteHull_iff.mp ha with ⟨a', ha', _, _, ha'a, _⟩
  rcases mem_discreteHull_iff.mp hb with ⟨_, _, b', hb', _, hbb'⟩
  exact ⟨a', ha', b', hb', ha'a.trans hax, hxb.trans hbb'⟩

/-- `discreteHull S` is nonempty if and only if $S$ is nonempty. -/
theorem nonempty_discreteHull_iff {n : ℕ} {S : Finset (Fin n)} :
    (discreteHull S).Nonempty ↔ S.Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    rcases mem_discreteHull_iff.mp hx with ⟨a, ha, -⟩
    exact ⟨a, ha⟩
  · exact fun hS ↦ hS.mono (subset_discreteHull S)

/-- One-step discrete convexified image operator
$\mathrm{conv}_F(A) = \mathrm{conv}(\bigcup_{x \in A} F(x))$ associated to a set-valued map
$F : \mathrm{Fin}\,n \to \mathrm{Finset}(\mathrm{Fin}\,n)$. -/
def convStep {n : ℕ} (F : Fin n → Finset (Fin n)) (A : Finset (Fin n)) : Finset (Fin n) :=
  discreteHull (A.biUnion F)

/-- Definitional unfolding of `convStep`. -/
lemma convStep_def {n : ℕ} (F : Fin n → Finset (Fin n)) (A : Finset (Fin n)) :
    convStep F A = discreteHull (A.biUnion F) :=
  rfl

/-- Applying `convStep` to the empty set yields the empty set. -/
@[simp]
theorem convStep_empty {n : ℕ} (F : Fin n → Finset (Fin n)) : convStep F ∅ = ∅ := by
  simp [convStep]

/-- Monotonicity of `convStep F` in the input set $A$. -/
theorem convStep_mono {n : ℕ} {F : Fin n → Finset (Fin n)} {A B : Finset (Fin n)} (h : A ⊆ B) :
    convStep F A ⊆ convStep F B :=
  discreteHull_mono (Finset.biUnion_subset_biUnion_of_subset_left F h)

/-- Joint monotonicity of iterated `convStep` in both the set-valued map $F$ and the initial set
$A$. -/
theorem iterate_convStep_mono_map {n : ℕ} {F₁ F₂ : Fin n → Finset (Fin n)}
    {A₁ A₂ : Finset (Fin n)} {l : ℕ} (hF : ∀ i, F₁ i ⊆ F₂ i) (hA : A₁ ⊆ A₂) :
    (convStep F₁)^[l] A₁ ⊆ (convStep F₂)^[l] A₂ := by
  induction l with
  | zero => exact hA
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine discreteHull_mono fun y hy ↦ ?_
    rw [Finset.mem_biUnion] at hy ⊢
    rcases hy with ⟨i, hi, hyi⟩
    exact ⟨i, ih hi, hF i hyi⟩

/-- Monotonicity of the $l$-fold iterate `(convStep F)^[l]` in the initial set $A$. -/
theorem iterate_convStep_mono {n : ℕ} {F : Fin n → Finset (Fin n)} {A B : Finset (Fin n)} {l : ℕ}
    (h : A ⊆ B) : (convStep F)^[l] A ⊆ (convStep F)^[l] B :=
  iterate_convStep_mono_map (fun _ ↦ Finset.Subset.rfl) h

/-- A discrete set-valued map $F : \mathrm{Fin}\,n \to \mathrm{Finset}(\mathrm{Fin}\,n)$ is
surjective in the covering sense if $\bigcup_{x \in \mathrm{Fin}\,n} F(x) = \mathrm{Fin}\,n$. -/
def IsDiscreteSurjective {n : ℕ} (F : Fin n → Finset (Fin n)) : Prop :=
  Finset.univ.biUnion F = Finset.univ

/-- Definitional unfolding of `IsDiscreteSurjective`. -/
lemma isDiscreteSurjective_def {n : ℕ} (F : Fin n → Finset (Fin n)) :
    IsDiscreteSurjective F = (Finset.univ.biUnion F = Finset.univ) :=
  rfl

/-- Pointwise characterization of `IsDiscreteSurjective`: every $y \in \mathrm{Fin}\,n$ belongs to
$F(x)$ for at least one $x \in \mathrm{Fin}\,n$. -/
@[simp, grind =]
lemma isDiscreteSurjective_iff {n : ℕ} {F : Fin n → Finset (Fin n)} :
    IsDiscreteSurjective F ↔ ∀ y : Fin n, ∃ x : Fin n, y ∈ F x := by
  simp [IsDiscreteSurjective, Finset.ext_iff]

/-- A family $P : \mathrm{Fin}\,k \to \mathrm{Finset}(\mathrm{Fin}\,n)$ is a contiguous order
partition of `Fin n` if each block $P_j$ is nonempty and discrete-convex, blocks are strictly
ordered by index ($j_1 < j_2 \implies \forall x \in P_{j_1},\, \forall y \in P_{j_2},\, x < y$), and
$\bigcup_j P_j = \mathrm{Fin}\,n$. -/
def IsContiguousPartition {n k : ℕ} (P : Fin k → Finset (Fin n)) : Prop :=
  (∀ j, (P j).Nonempty) ∧
    (∀ j, discreteHull (P j) = P j) ∧
    (∀ ⦃j₁ j₂⦄, j₁ < j₂ → ∀ x ∈ P j₁, ∀ y ∈ P j₂, x < y) ∧
    Finset.univ.biUnion P = Finset.univ

/-- Definitional unfolding of `IsContiguousPartition`. -/
lemma isContiguousPartition_def {n k : ℕ} (P : Fin k → Finset (Fin n)) :
    IsContiguousPartition P =
      ((∀ j, (P j).Nonempty) ∧
        (∀ j, discreteHull (P j) = P j) ∧
        (∀ ⦃j₁ j₂⦄, j₁ < j₂ → ∀ x ∈ P j₁, ∀ y ∈ P j₂, x < y) ∧
        Finset.univ.biUnion P = Finset.univ) :=
  rfl

/-- Equivalence characterization of `IsContiguousPartition`. -/
@[simp, grind =]
lemma isContiguousPartition_iff {n k : ℕ} {P : Fin k → Finset (Fin n)} :
    IsContiguousPartition P ↔
      (∀ j, (P j).Nonempty) ∧
        (∀ j, discreteHull (P j) = P j) ∧
        (∀ ⦃j₁ j₂⦄, j₁ < j₂ → ∀ x ∈ P j₁, ∀ y ∈ P j₂, x < y) ∧
        Finset.univ.biUnion P = Finset.univ :=
  Iff.rfl

/-- Distinct blocks of a contiguous partition are disjoint. -/
theorem IsContiguousPartition.disjoint {n k : ℕ} {P : Fin k → Finset (Fin n)}
    (hP : IsContiguousPartition P) ⦃j₁ j₂ : Fin k⦄ (h : j₁ ≠ j₂) :
    Disjoint (P j₁) (P j₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact lt_irrefl x (hP.2.2.1 hlt x hx₁ x hx₂)
  · exact lt_irrefl x (hP.2.2.1 hgt x hx₂ x hx₁)

/-- When $n \ge 1$, any contiguous partition of `Fin n` into $k$ blocks satisfies
$1 \le k \le n$. -/
theorem IsContiguousPartition.le_of_nonempty {n k : ℕ} {P : Fin k → Finset (Fin n)}
    (hn : 1 ≤ n) (hP : IsContiguousPartition P) : 1 ≤ k ∧ k ≤ n := by
  have hmem : (⟨0, hn⟩ : Fin n) ∈ Finset.univ.biUnion P := by
    rw [hP.2.2.2]
    exact Finset.mem_univ _
  rcases Finset.mem_biUnion.mp hmem with ⟨j₀, _, _⟩
  have hj₀ : j₀.1 < k := j₀.isLt
  have hk1 : 1 ≤ k := by omega
  have hcard : ∑ j : Fin k, (P j).card = n := by
    have hdisj : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint P :=
      fun _ _ _ _ hij ↦ hP.disjoint hij
    calc
      ∑ j : Fin k, (P j).card = (Finset.univ.biUnion P).card :=
        (Finset.card_biUnion hdisj).symm
      _ = (Finset.univ : Finset (Fin n)).card := by rw [hP.2.2.2]
      _ = n := Finset.card_fin n
  have hle_sum : k ≤ ∑ j : Fin k, (P j).card := by
    calc
      k = ∑ _j : Fin k, 1 := by simp
      _ ≤ ∑ j : Fin k, (P j).card :=
        Finset.sum_le_sum fun j _ ↦ Finset.one_le_card.mpr (hP.1 j)
  exact ⟨hk1, hcard ▸ hle_sum⟩

/-- Order-convexity of each block in a contiguous partition: if $a, b \in P_j$ and $a \le x \le b$,
then $x \in P_j$. -/
theorem IsContiguousPartition.mem_of_le_of_le {n k : ℕ} {P : Fin k → Finset (Fin n)}
    (hP : IsContiguousPartition P) {j : Fin k} {a b x : Fin n}
    (ha : a ∈ P j) (hb : b ∈ P j) (hax : a ≤ x) (hxb : x ≤ b) : x ∈ P j := by
  rw [← hP.2.1 j, mem_discreteHull_iff]
  exact ⟨a, ha, b, hb, hax, hxb⟩

/-- Cut-bound constructor for contiguous partitions of `Fin n`: given cut points
$b : \mathrm{Fin}(k + 1) \to \mathbb{N}$, the $j$-th block consists of all $x \in \mathrm{Fin}\,n$
with $b(j) \le x < b(j + 1)$. -/
def partitionOfBounds {n k : ℕ} (b : Fin (k + 1) → ℕ) (j : Fin k) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n ↦ b j.castSucc ≤ x.1 ∧ x.1 < b j.succ)

/-- Definitional unfolding of `partitionOfBounds`. -/
lemma partitionOfBounds_def {n k : ℕ} (b : Fin (k + 1) → ℕ) (j : Fin k) :
    partitionOfBounds b j =
      Finset.univ.filter (fun x : Fin n ↦ b j.castSucc ≤ x.1 ∧ x.1 < b j.succ) :=
  rfl

/-- Membership in `partitionOfBounds b j` is given by $b(j) \le x < b(j + 1)$. -/
@[simp, grind =]
lemma mem_partitionOfBounds_iff {n k : ℕ} {b : Fin (k + 1) → ℕ} {j : Fin k} {x : Fin n} :
    x ∈ partitionOfBounds b j ↔ b j.castSucc ≤ x.1 ∧ x.1 < b j.succ := by
  simp [partitionOfBounds]

/-- Any strictly increasing cut sequence $0 = b_0 < b_1 < \cdots < b_k = n$ induces a contiguous
order partition of `Fin n` via `partitionOfBounds`. -/
theorem isContiguousPartition_partitionOfBounds {n k : ℕ} {b : Fin (k + 1) → ℕ}
    (hb : StrictMono b) (hb0 : b 0 = 0) (hbk : b (Fin.last k) = n) :
    IsContiguousPartition (partitionOfBounds (n := n) b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    have hlt : b j.castSucc < b j.succ := hb Fin.castSucc_lt_succ
    have hle : b j.succ ≤ n := hbk ▸ hb.monotone (Fin.le_last j.succ)
    refine ⟨⟨b j.castSucc, by omega⟩, ?_⟩
    simp [hlt]
  · intro j
    refine Finset.Subset.antisymm ?_ (subset_discreteHull _)
    intro x hx
    rcases mem_discreteHull_iff.mp hx with ⟨u, hu, v, hv, hux, hxv⟩
    rw [mem_partitionOfBounds_iff] at hu hv ⊢
    exact ⟨hu.1.trans hux, lt_of_le_of_lt hxv hv.2⟩
  · intro j₁ j₂ hj x hx y hy
    rw [mem_partitionOfBounds_iff] at hx hy
    have hsucc_le : j₁.succ ≤ j₂.castSucc := by
      rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      exact Nat.succ_le_of_lt hj
    rw [Fin.lt_def]
    exact lt_of_lt_of_le (lt_of_lt_of_le hx.2 (hb.monotone hsucc_le)) hy.1
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, mem_partitionOfBounds_iff]
    let U : Finset (Fin (k + 1)) := Finset.univ.filter (fun m : Fin (k + 1) ↦ x.1 < b m)
    have hU_mem_last : Fin.last k ∈ U := by
      simp [U, hbk, x.isLt]
    have hU : U.Nonempty := ⟨Fin.last k, hU_mem_last⟩
    let m₀ : Fin (k + 1) := U.min' hU
    have hm₀_mem : m₀ ∈ U := U.min'_mem hU
    have hm₀_lt : x.1 < b m₀ := (Finset.mem_filter.mp hm₀_mem).2
    have hm₀_ne : m₀ ≠ 0 := by
      intro h0
      rw [h0, hb0] at hm₀_lt
      exact Nat.not_lt_zero x.1 hm₀_lt
    let j : Fin k := m₀.pred hm₀_ne
    have hj_succ : j.succ = m₀ := Fin.succ_pred m₀ hm₀_ne
    refine ⟨j, ?_, hj_succ ▸ hm₀_lt⟩
    by_contra hnot
    push Not at hnot
    have hcast_mem : j.castSucc ∈ U := by
      simp [U, hnot]
    have hmin_le : m₀ ≤ j.castSucc := U.min'_le j.castSucc hcast_mem
    rw [← hj_succ] at hmin_le
    exact (not_le_of_gt Fin.castSucc_lt_succ) hmin_le

/-- For $n \ge 1$ and $k \ge 1$, a family $P : \mathrm{Fin}\,k \to \mathrm{Finset}(\mathrm{Fin}\,n)$
is a contiguous order partition if and only if $P = \mathrm{partitionOfBounds}(b)$ for some strictly
increasing sequence $b : \mathrm{Fin}(k + 1) \to \mathbb{N}$ with $b(0) = 0$ and $b(k) = n$. -/
theorem isContiguousPartition_iff_exists_bounds {n k : ℕ} {P : Fin k → Finset (Fin n)}
    (hn : 1 ≤ n) (hk : 1 ≤ k) :
    IsContiguousPartition P ↔
      ∃ b : Fin (k + 1) → ℕ,
        StrictMono b ∧ b 0 = 0 ∧ b (Fin.last k) = n ∧ P = partitionOfBounds b := by
  refine ⟨fun hP ↦ ?_, ?_⟩
  · let b : Fin (k + 1) → ℕ := fun m ↦
      if hm : m.1 < k then ((P ⟨m.1, hm⟩).min' (hP.1 ⟨m.1, hm⟩)).1 else n
    have hb_cast : ∀ j : Fin k, b j.castSucc = ((P j).min' (hP.1 j)).1 := by
      intro j
      simp [b, Fin.val_castSucc, j.isLt]
    have hb0 : b 0 = 0 := by
      have h0k : 0 < k := hk
      have hcast0 : (⟨0, h0k⟩ : Fin k).castSucc = 0 := by ext; simp
      have h0_eq : b 0 = ((P ⟨0, h0k⟩).min' (hP.1 ⟨0, h0k⟩)).1 := by
        rw [← hcast0, hb_cast]
      have hz_mem : (⟨0, hn⟩ : Fin n) ∈ Finset.univ.biUnion P := by
        rw [hP.2.2.2]
        exact Finset.mem_univ _
      rcases Finset.mem_biUnion.mp hz_mem with ⟨r, _, hr⟩
      have hr0 : r = ⟨0, h0k⟩ := by
        by_contra hne
        have hr_ne : r.1 ≠ 0 := fun hval ↦ hne (Fin.ext hval)
        have hpos : (⟨0, h0k⟩ : Fin k) < r := by
          change 0 < r.1
          exact Nat.pos_of_ne_zero hr_ne
        rcases hP.1 ⟨0, h0k⟩ with ⟨u, hu⟩
        have hlt := hP.2.2.1 hpos u hu ⟨0, hn⟩ hr
        exact Nat.not_lt_zero u.1 hlt
      rw [hr0] at hr
      have hmin_le : ((P ⟨0, h0k⟩).min' (hP.1 ⟨0, h0k⟩)).1 ≤ 0 :=
        (P ⟨0, h0k⟩).min'_le ⟨0, hn⟩ hr
      omega
    have hbk : b (Fin.last k) = n := by
      simp [b]
    have hb_mono : StrictMono b := by
      refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_
      rw [hb_cast j]
      by_cases hj : j.1 + 1 < k
      · have hsucc : b j.succ = ((P ⟨j.1 + 1, hj⟩).min' (hP.1 ⟨j.1 + 1, hj⟩)).1 := by
          simp [b, Fin.val_succ, hj]
        rw [hsucc]
        have hj_lt : j < ⟨j.1 + 1, hj⟩ := by
          simp [Fin.lt_def]
        exact hP.2.2.1 hj_lt _ ((P j).min'_mem (hP.1 j)) _
          ((P ⟨j.1 + 1, hj⟩).min'_mem (hP.1 ⟨j.1 + 1, hj⟩))
      · have hsucc : b j.succ = n := by
          simp [b, Fin.val_succ, hj]
        rw [hsucc]
        exact ((P j).min' (hP.1 j)).isLt
    have hP_bounds : ∀ j : Fin k, ∀ x ∈ P j, b j.castSucc ≤ x.1 ∧ x.1 < b j.succ := by
      intro j x hx
      refine ⟨?_, ?_⟩
      · rw [hb_cast j]
        exact (P j).min'_le x hx
      · by_cases hj : j.1 + 1 < k
        · have hsucc : b j.succ = ((P ⟨j.1 + 1, hj⟩).min' (hP.1 ⟨j.1 + 1, hj⟩)).1 := by
            simp [b, Fin.val_succ, hj]
          rw [hsucc]
          have hj_lt : j < ⟨j.1 + 1, hj⟩ := by
            simp [Fin.lt_def]
          exact hP.2.2.1 hj_lt x hx _ ((P ⟨j.1 + 1, hj⟩).min'_mem (hP.1 ⟨j.1 + 1, hj⟩))
        · have hsucc : b j.succ = n := by
            simp [b, Fin.val_succ, hj]
          rw [hsucc]
          exact x.isLt
    refine ⟨b, hb_mono, hb0, hbk, ?_⟩
    funext j
    ext x
    rw [mem_partitionOfBounds_iff]
    refine ⟨hP_bounds j x, fun ⟨hlo, hhi⟩ ↦ ?_⟩
    have hx_univ : x ∈ Finset.univ.biUnion P := by
      rw [hP.2.2.2]
      exact Finset.mem_univ x
    rcases Finset.mem_biUnion.mp hx_univ with ⟨r, _, hxr⟩
    have hr_bounds := hP_bounds r x hxr
    rcases lt_trichotomy r j with hrj | rfl | hjr
    · have hsucc_le : r.succ ≤ j.castSucc := by
        rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
        exact Nat.succ_le_of_lt hrj
      have := lt_of_lt_of_le hr_bounds.2 (hb_mono.monotone hsucc_le)
      omega
    · exact hxr
    · have hsucc_le : j.succ ≤ r.castSucc := by
        rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
        exact Nat.succ_le_of_lt hjr
      have := lt_of_lt_of_le hhi (hb_mono.monotone hsucc_le)
      omega
  · rintro ⟨b, hb, hb0, hbk, rfl⟩
    exact isContiguousPartition_partitionOfBounds hb hb0 hbk

/-- The discrete covering conjecture: for every $n, k \ge 1$, every discrete surjective map
$F : \mathrm{Fin}\,n \to \mathrm{Finset}(\mathrm{Fin}\,n)$, and every contiguous partition
$P : \mathrm{Fin}\,k \to \mathrm{Finset}(\mathrm{Fin}\,n)$, some block $P_j$ contains elements
$r, s \in P_j$ such that $\{r, s\} \subseteq (\mathrm{convStep}\,F)^{[l]}(\{r, s\})$ for some
$1 \le l \le k$. -/
def DiscreteCoveringConjecture : Prop :=
  ∀ ⦃n k : ℕ⦄, 1 ≤ n → 1 ≤ k →
    ∀ (F : Fin n → Finset (Fin n)) (P : Fin k → Finset (Fin n)),
      IsDiscreteSurjective F → IsContiguousPartition P →
        ∃ j : Fin k, ∃ r ∈ P j, ∃ s ∈ P j, ∃ l,
          1 ≤ l ∧ l ≤ k ∧ ({r, s} : Finset (Fin n)) ⊆ (convStep F)^[l] {r, s}

/-- Definitional unfolding of `DiscreteCoveringConjecture`. -/
lemma discreteCoveringConjecture_def :
    DiscreteCoveringConjecture =
      (∀ ⦃n k : ℕ⦄, 1 ≤ n → 1 ≤ k →
        ∀ (F : Fin n → Finset (Fin n)) (P : Fin k → Finset (Fin n)),
          IsDiscreteSurjective F → IsContiguousPartition P →
            ∃ j : Fin k, ∃ r ∈ P j, ∃ s ∈ P j, ∃ l,
              1 ≤ l ∧ l ≤ k ∧ ({r, s} : Finset (Fin n)) ⊆ (convStep F)^[l] {r, s}) :=
  rfl

/-- Equivalence characterization of `DiscreteCoveringConjecture`. -/
lemma discreteCoveringConjecture_iff :
    DiscreteCoveringConjecture ↔
      ∀ ⦃n k : ℕ⦄, 1 ≤ n → 1 ≤ k →
        ∀ (F : Fin n → Finset (Fin n)) (P : Fin k → Finset (Fin n)),
          IsDiscreteSurjective F → IsContiguousPartition P →
            ∃ j : Fin k, ∃ r ∈ P j, ∃ s ∈ P j, ∃ l,
              1 ≤ l ∧ l ≤ k ∧ ({r, s} : Finset (Fin n)) ⊆ (convStep F)^[l] {r, s} :=
  Iff.rfl

/-! ### 3. Transitive permutations, characteristic sequences, and associated digraphs -/

/-- A permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$ is transitive if its iterates act
transitively on `Fin n`, i.e., every pair $x, y \in \mathrm{Fin}\,n$ is connected by some iterate
$\sigma^{[m]}(x) = y$. -/
def IsTransitivePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ x y : Fin n, ∃ m : ℕ, (σ^[m]) x = y

/-- Definitional unfolding of `IsTransitivePerm`. -/
lemma isTransitivePerm_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsTransitivePerm σ = (∀ x y : Fin n, ∃ m : ℕ, (σ^[m]) x = y) :=
  rfl

/-- Equivalence characterization of `IsTransitivePerm`. -/
@[simp, grind =]
lemma isTransitivePerm_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    IsTransitivePerm σ ↔ ∀ x y : Fin n, ∃ m : ℕ, (σ^[m]) x = y :=
  Iff.rfl

/-- Every point $x \in \mathrm{Fin}\,n$ has minimal period $n$ under a transitive permutation
$\sigma$. -/
theorem IsTransitivePerm.minimalPeriod_eq {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : IsTransitivePerm σ) (x : Fin n) : Function.minimalPeriod σ x = n := by
  let d := Function.minimalPeriod σ x
  have hord_pos : 0 < orderOf σ := orderOf_pos σ
  have hper_ord : Function.IsPeriodicPt σ (orderOf σ) x := by
    change (σ^[orderOf σ]) x = x
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
  have hd_pos : 0 < d := hper_ord.minimalPeriod_pos hord_pos
  have hper_d : Function.IsPeriodicPt σ d x := Function.isPeriodicPt_minimalPeriod σ x
  have hmod : ∀ m : ℕ, (σ^[m]) x = (σ^[m % d]) x := by
    intro m
    conv_lhs => rw [← Nat.mod_add_div m d]
    rw [Function.iterate_add_apply]
    have hmul : Function.IsPeriodicPt σ (d * (m / d)) x := hper_d.mul_const (m / d)
    change (σ^[m % d]) ((σ^[d * (m / d)]) x) = (σ^[m % d]) x
    rw [hmul.eq]
  let g : Fin d → Fin n := fun k ↦ (σ^[k.1]) x
  have hg_surj : Function.Surjective g := by
    intro y
    rcases hσ x y with ⟨m, hm⟩
    refine ⟨⟨m % d, Nat.mod_lt m hd_pos⟩, ?_⟩
    dsimp [g]
    rw [← hmod m, hm]
  have hg_inj : Function.Injective g := by
    intro k₁ k₂ hk
    dsimp [g] at hk
    wlog hle : k₁.1 ≤ k₂.1 generalizing k₁ k₂
    · exact (this hk.symm (le_of_not_ge hle)).symm
    have hsub : (σ^[k₂.1]) x = (σ^[k₁.1]) ((σ^[k₂.1 - k₁.1]) x) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle]
    have hfix : (σ^[k₂.1 - k₁.1]) x = x :=
      σ.injective.iterate k₁.1 (hsub ▸ hk.symm)
    by_cases heq : k₁.1 = k₂.1
    · exact Fin.ext heq
    · have hdiff_pos : 0 < k₂.1 - k₁.1 := by omega
      have hmin_le : d ≤ k₂.1 - k₁.1 :=
        Function.IsPeriodicPt.minimalPeriod_le hdiff_pos hfix
      omega
  have hcard := Fintype.card_of_bijective ⟨hg_inj, hg_surj⟩
  simpa [d] using hcard

/-- For a transitive permutation $\sigma$ on `Fin n`, $\sigma^{[n]}(x) = x$ for all $x$. -/
theorem IsTransitivePerm.iterate_self_eq {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : IsTransitivePerm σ) (x : Fin n) : (σ^[n]) x = x := by
  have hper := Function.iterate_minimalPeriod (f := σ) (x := x)
  rwa [hσ.minimalPeriod_eq x] at hper

/-- No positive iterate $1 \le l < n$ of a transitive permutation on `Fin n` has a fixed point. -/
theorem IsTransitivePerm.iterate_ne_self {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : IsTransitivePerm σ) {x : Fin n} {l : ℕ} (hl1 : 1 ≤ l) (hln : l < n) :
    (σ^[l]) x ≠ x := by
  intro hfix
  have hle : Function.minimalPeriod σ x ≤ l :=
    Function.IsPeriodicPt.minimalPeriod_le (by omega) hfix
  rw [hσ.minimalPeriod_eq x] at hle
  omega

/-- Discrete convexified image operator $\mathrm{conv}_\sigma(A) = \mathrm{conv}(\sigma(A))$
associated to a permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$. -/
def convPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) → Finset (Fin n) :=
  convStep (fun x ↦ {σ x})

/-- Definitional unfolding of `convPerm`. -/
lemma convPerm_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    convPerm σ = convStep (fun x ↦ {σ x}) :=
  rfl

/-- `convPerm σ A` coincides with the discrete convex hull of the direct image `A.image σ`. -/
theorem convPerm_eq_discreteHull_image {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    convPerm σ A = discreteHull (A.image σ) := by
  rw [convPerm, convStep]
  congr 1
  ext y
  simp [eq_comm]

/-- The $m$-th iterate image `A.image (σ^[m])` is always contained in `(convPerm σ)^[m] A`. -/
theorem image_iterate_subset_iterate_convPerm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Finset (Fin n)) (m : ℕ) : A.image (σ^[m]) ⊆ (convPerm σ)^[m] A := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hcomp : A.image (σ^[m + 1]) = (A.image (σ^[m])).image σ := by
      rw [Function.iterate_succ', Finset.image_image]
    rw [hcomp, Function.iterate_succ_apply', convPerm_eq_discreteHull_image]
    exact (Finset.image_subset_image ih).trans (subset_discreteHull _)

/-- The $i$-th adjacent pair $A_i = \{i, i + 1\} \subseteq \mathrm{Fin}\,n$ for
$i \in \mathrm{Fin}(n - 1)$. -/
def adjPair {n : ℕ} (i : Fin (n - 1)) : Finset (Fin n) :=
  {⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩}

/-- Definitional unfolding of `adjPair`. -/
lemma adjPair_def {n : ℕ} (i : Fin (n - 1)) :
    adjPair i = {⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩} :=
  rfl

/-- Membership characterization of `adjPair i`. -/
@[simp, grind =]
theorem mem_adjPair_iff {n : ℕ} {i : Fin (n - 1)} {x : Fin n} :
    x ∈ adjPair i ↔ x = ⟨i.1, by omega⟩ ∨ x = ⟨i.1 + 1, by omega⟩ := by
  simp [adjPair]

/-- Every adjacent pair `adjPair i` is nonempty. -/
theorem adjPair_nonempty {n : ℕ} (i : Fin (n - 1)) : (adjPair i).Nonempty :=
  ⟨⟨i.1, by omega⟩, by simp⟩

/-- Every adjacent pair `adjPair i` has cardinality $2$. -/
@[simp]
theorem card_adjPair {n : ℕ} (i : Fin (n - 1)) : (adjPair i).card = 2 := by
  rw [adjPair, Finset.card_pair]
  simp [Fin.ext_iff]

/-- Every permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$ admits a positive iterate
$m \ge 1$ such that `adjPair i ⊆ (convPerm σ)^[m] (adjPair i)`. -/
theorem exists_convPerm_return {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1)) :
    ∃ m, 1 ≤ m ∧ adjPair i ⊆ (convPerm σ)^[m] (adjPair i) := by
  refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
  have hid : (σ^[orderOf σ] : Fin n → Fin n) = id := by
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one, Equiv.Perm.coe_one]
  calc
    adjPair i = (adjPair i).image (σ^[orderOf σ]) := by simp [hid]
    _ ⊆ (convPerm σ)^[orderOf σ] (adjPair i) :=
      image_iterate_subset_iterate_convPerm σ (adjPair i) (orderOf σ)

/-- The $i$-th characteristic number $m_i(\sigma)$ of a permutation
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$, defined as the least positive integer $m \ge 1$ such
that `adjPair i ⊆ (convPerm σ)^[m] (adjPair i)`. -/
noncomputable def charNumber {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1)) : ℕ :=
  Nat.find (exists_convPerm_return σ i)

/-- Definitional unfolding of `charNumber`. -/
lemma charNumber_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1)) :
    charNumber σ i = Nat.find (exists_convPerm_return σ i) :=
  rfl

/-- Every characteristic number `charNumber σ i` is at least $1$. -/
theorem charNumber_pos {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1)) :
    1 ≤ charNumber σ i :=
  (Nat.find_spec (exists_convPerm_return σ i)).1

/-- At step `charNumber σ i`, `(convPerm σ)^[charNumber σ i] (adjPair i)` covers `adjPair i`. -/
theorem charNumber_spec {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1)) :
    adjPair i ⊆ (convPerm σ)^[charNumber σ i] (adjPair i) :=
  (Nat.find_spec (exists_convPerm_return σ i)).2

/-- Minimality upper bound for `charNumber`: if $m \ge 1$ and `(convPerm σ)^[m] (adjPair i)` covers
`adjPair i`, then `charNumber σ i ≤ m`. -/
theorem charNumber_le_of_subset {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin (n - 1)} {m : ℕ}
    (hm : 1 ≤ m) (hsub : adjPair i ⊆ (convPerm σ)^[m] (adjPair i)) :
    charNumber σ i ≤ m :=
  Nat.find_min' (exists_convPerm_return σ i) ⟨hm, hsub⟩

/-- No positive iterate $1 \le m < \mathrm{charNumber}\,\sigma\,i$ covers `adjPair i`. -/
theorem not_subset_of_lt_charNumber {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin (n - 1)} {m : ℕ}
    (hm : 1 ≤ m) (hlt : m < charNumber σ i) :
    ¬ adjPair i ⊆ (convPerm σ)^[m] (adjPair i) :=
  fun hsub ↦ not_le_of_gt hlt (charNumber_le_of_subset hm hsub)

/-- Exact characterization of `charNumber σ i = m` as the least positive return iterate for
`adjPair i` under `convPerm σ`. -/
theorem charNumber_eq_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin (n - 1)} {m : ℕ} :
    charNumber σ i = m ↔
      1 ≤ m ∧ adjPair i ⊆ (convPerm σ)^[m] (adjPair i) ∧
        ∀ l, 1 ≤ l → l < m → ¬ adjPair i ⊆ (convPerm σ)^[l] (adjPair i) := by
  constructor
  · rintro rfl
    exact ⟨charNumber_pos σ i, charNumber_spec σ i,
      fun _ hl1 hlt ↦ not_subset_of_lt_charNumber hl1 hlt⟩
  · rintro ⟨hm1, hsub, hmin⟩
    have hle : charNumber σ i ≤ m := charNumber_le_of_subset hm1 hsub
    by_contra hne
    exact hmin (charNumber σ i) (charNumber_pos σ i) (lt_of_le_of_ne hle hne)
      (charNumber_spec σ i)

/-- For a transitive permutation $\sigma$ on `Fin n`, every characteristic number is at most $n$. -/
theorem charNumber_le_of_isTransitivePerm {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : IsTransitivePerm σ) (i : Fin (n - 1)) : charNumber σ i ≤ n := by
  have hi : i.1 < n - 1 := i.isLt
  have hn : 1 ≤ n := by omega
  refine charNumber_le_of_subset hn ?_
  have hid : (σ^[n] : Fin n → Fin n) = id := funext hσ.iterate_self_eq
  calc
    adjPair i = (adjPair i).image (σ^[n]) := by simp [hid]
    _ ⊆ (convPerm σ)^[n] (adjPair i) := image_iterate_subset_iterate_convPerm σ (adjPair i) n

/-- The characteristic sequence $m'_0 \le m'_1 \le \cdots \le m'_{n - 2}$ of a permutation
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$, obtained by sorting `charNumber σ` in nondecreasing
order via `Tuple.sort`. -/
noncomputable def charSeq {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin (n - 1) → ℕ :=
  charNumber σ ∘ Tuple.sort (charNumber σ)

/-- Definitional unfolding of `charSeq`. -/
lemma charSeq_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    charSeq σ = charNumber σ ∘ Tuple.sort (charNumber σ) :=
  rfl

/-- The characteristic sequence `charSeq σ` is monotone nondecreasing. -/
theorem monotone_charSeq {n : ℕ} (σ : Equiv.Perm (Fin n)) : Monotone (charSeq σ) :=
  Tuple.monotone_sort (charNumber σ)

/-- `charSeq σ` is a permutation rearrangement of `charNumber σ`. -/
theorem exists_perm_charSeq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ π : Equiv.Perm (Fin (n - 1)), charSeq σ = charNumber σ ∘ π :=
  ⟨Tuple.sort (charNumber σ), rfl⟩

/-- Uniqueness of the monotone rearrangement: any permutation $\pi$ making `charNumber σ ∘ π`
monotone yields `charSeq σ`. -/
theorem charSeq_eq_of_monotone_comp {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (π : Equiv.Perm (Fin (n - 1))) (hmono : Monotone (charNumber σ ∘ π)) :
    charSeq σ = charNumber σ ∘ π :=
  Tuple.unique_monotone (monotone_charSeq σ) hmono

/-- Bidirectional counting characterization of the sorted characteristic sequence:
$\mathrm{charSeq}\,\sigma\,k \le B$ holds if and only if at least $k + 1$ indices
$i \in \mathrm{Fin}(n - 1)$ satisfy $\mathrm{charNumber}\,\sigma\,i \le B$. -/
theorem charSeq_le_iff_card_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin (n - 1)) (B : ℕ) :
    charSeq σ k ≤ B ↔
      k.1 + 1 ≤ (Finset.univ.filter (fun i : Fin (n - 1) ↦ charNumber σ i ≤ B)).card := by
  have hsort := (Tuple.lt_card_le_iff_apply_le_of_monotone (a := B) (j := k)
    (monotone_charSeq σ)).symm
  have hcard :
      (Finset.univ.filter (fun j : Fin (n - 1) ↦ charSeq σ j ≤ B)).card =
        (Finset.univ.filter (fun i : Fin (n - 1) ↦ charNumber σ i ≤ B)).card := by
    refine Finset.card_bij (fun j _ ↦ Tuple.sort (charNumber σ) j) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, hj.2⟩
    · intro j₁ _ j₂ _ heq
      exact (Tuple.sort (charNumber σ)).injective heq
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨(Tuple.sort (charNumber σ)).symm i, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [charSeq] using hi.2
  rw [hsort, hcard]
  omega

/-- The characteristic sequence conjecture: for every $n \ge 1$ and every transitive permutation
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$, the sorted characteristic sequence satisfies
$m'_i \le i + 1$ (in $0$-indexed `Fin (n - 1)` coordinates, i.e. $m'_r \le r$ for
$1 \le r \le n - 1$). -/
def CharacteristicSequenceConjecture : Prop :=
  ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ σ : Equiv.Perm (Fin n), IsTransitivePerm σ →
    ∀ i : Fin (n - 1), charSeq σ i ≤ i.1 + 1

/-- Definitional unfolding of `CharacteristicSequenceConjecture`. -/
lemma characteristicSequenceConjecture_def :
    CharacteristicSequenceConjecture =
      (∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ σ : Equiv.Perm (Fin n), IsTransitivePerm σ →
        ∀ i : Fin (n - 1), charSeq σ i ≤ i.1 + 1) :=
  rfl

/-- Equivalence characterization of `CharacteristicSequenceConjecture`. -/
lemma characteristicSequenceConjecture_iff :
    CharacteristicSequenceConjecture ↔
      ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ σ : Equiv.Perm (Fin n), IsTransitivePerm σ →
        ∀ i : Fin (n - 1), charSeq σ i ≤ i.1 + 1 :=
  Iff.rfl

/-- Directed adjacency relation of the permutation digraph $\Gamma_\sigma$ on vertices
$\mathrm{Fin}(n - 1)$: there is a directed edge $i \to j$ if and only if
`adjPair j ⊆ convPerm σ (adjPair i)`. -/
def PermGraphAdj {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin (n - 1)) : Prop :=
  adjPair j ⊆ convPerm σ (adjPair i)

/-- Definitional unfolding of `PermGraphAdj`. -/
lemma permGraphAdj_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin (n - 1)) :
    PermGraphAdj σ i j = (adjPair j ⊆ convPerm σ (adjPair i)) :=
  rfl

/-- Equivalence characterization of `PermGraphAdj`. -/
@[simp, grind =]
lemma permGraphAdj_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {i j : Fin (n - 1)} :
    PermGraphAdj σ i j ↔ adjPair j ⊆ convPerm σ (adjPair i) :=
  Iff.rfl

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

/-- Disjoint two-interval family $I_0 = [0, 1]$, $I_1 = [2, 3]$ on $\mathbb{R}$. -/
def twoIntervalFamily (i : Fin 2) : Set ℝ :=
  if i.1 = 0 then Set.Icc 0 1 else Set.Icc 2 3

/-- Involution $f(x) = 3 - x$ exchanging $[0, 1]$ and $[2, 3]$ without fixing any point of their
union. -/
def swapReflectionMap (x : ℝ) : ℝ :=
  3 - x

/-- `(twoIntervalFamily, swapReflectionMap)` is a genuine continuous two-interval covering family on
$\mathbb{R}$, has no fixed point in $I_0 \cup I_1$, and admits period-$2$ points in
$I_0 \cup I_1$. -/
theorem isIntervalCovering_twoIntervalFamily :
    IsIntervalCovering twoIntervalFamily swapReflectionMap ∧
      (∀ x ∈ ⋃ i, twoIntervalFamily i, swapReflectionMap x ≠ x) ∧
      ∃ x₀ ∈ ⋃ i, twoIntervalFamily i, Function.minimalPeriod swapReflectionMap x₀ = 2 := by
  have hcont : Continuous swapReflectionMap :=
    continuous_const.sub continuous_id
  refine ⟨⟨hcont, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact isClosedInterval_Icc (by norm_num : (0 : ℝ) ≤ 1)
    · exact isClosedInterval_Icc (by norm_num : (2 : ℝ) ≤ 3)
  · intro x hx
    refine ⟨3 - x, ?_, by simp [swapReflectionMap]⟩
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    fin_cases i
    · change x ∈ Set.Icc (0 : ℝ) 1 at hi
      rcases hi with ⟨h0, h1⟩
      refine Set.mem_iUnion.mpr ⟨1, ?_⟩
      change 3 - x ∈ Set.Icc (2 : ℝ) 3
      exact ⟨by linarith, by linarith⟩
    · change x ∈ Set.Icc (2 : ℝ) 3 at hi
      rcases hi with ⟨h2, h3⟩
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change 3 - x ∈ Set.Icc (0 : ℝ) 1
      exact ⟨by linarith, by linarith⟩
  · intro x hx hfix
    have hx_val : x = 3 / 2 := by
      simp only [swapReflectionMap] at hfix
      linarith
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    fin_cases i
    · change x ∈ Set.Icc (0 : ℝ) 1 at hi
      rcases hi with ⟨_, h1⟩
      linarith
    · change x ∈ Set.Icc (2 : ℝ) 3 at hi
      rcases hi with ⟨h2, _⟩
      linarith
  · refine ⟨0, Set.mem_iUnion.mpr ⟨0, by simp [twoIntervalFamily]⟩, ?_⟩
    have hper2 : Function.IsPeriodicPt swapReflectionMap 2 (0 : ℝ) := by
      change swapReflectionMap (swapReflectionMap 0) = 0
      norm_num [swapReflectionMap]
    have hle : Function.minimalPeriod swapReflectionMap (0 : ℝ) ≤ 2 :=
      hper2.minimalPeriod_le (by omega)
    have hpos : 0 < Function.minimalPeriod swapReflectionMap (0 : ℝ) :=
      hper2.minimalPeriod_pos (by omega)
    have hne1 : Function.minimalPeriod swapReflectionMap (0 : ℝ) ≠ 1 := by
      intro h1
      have hfix : swapReflectionMap^[1] (0 : ℝ) = 0 :=
        h1 ▸ Function.iterate_minimalPeriod (f := swapReflectionMap) (x := (0 : ℝ))
      norm_num [swapReflectionMap] at hfix
    omega

/-- The transitive $3$-cycle $0 \mapsto 1 \mapsto 2 \mapsto 0$ on `Fin 3`. -/
def cycleThree : Equiv.Perm (Fin 3) :=
  finRotate 3

/-- `cycleThree` is a transitive permutation on `Fin 3`. -/
theorem isTransitivePerm_cycleThree : IsTransitivePerm cycleThree := by
  intro x y
  fin_cases x <;> fin_cases y
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩

/-- For the $3$-cycle $0 \mapsto 1 \mapsto 2 \mapsto 0$, the first adjacent pair $\{0, 1\}$ has
characteristic number $m_0 = 2$. -/
theorem charNumber_cycleThree_zero : charNumber cycleThree 0 = 2 := by
  rw [charNumber_eq_iff]
  refine ⟨by omega, by decide, fun l hl1 hlt ↦ ?_⟩
  have hl_eq : l = 1 := by omega
  subst hl_eq
  decide

/-- For the $3$-cycle $0 \mapsto 1 \mapsto 2 \mapsto 0$, the second adjacent pair $\{1, 2\}$ has
characteristic number $m_1 = 1$. -/
theorem charNumber_cycleThree_one : charNumber cycleThree 1 = 1 := by
  rw [charNumber_eq_iff]
  refine ⟨by omega, by decide, fun l hl1 hlt ↦ by omega⟩

/-- The sorted characteristic sequence of `cycleThree` has initial value $m'_0 = 1$. -/
theorem charSeq_cycleThree_zero : charSeq cycleThree 0 = 1 := by
  have hle : charSeq cycleThree 0 ≤ 1 := by
    rw [charSeq_le_iff_card_le]
    have hmem : (1 : Fin 2) ∈ Finset.univ.filter (fun i : Fin 2 ↦ charNumber cycleThree i ≤ 1) := by
      simp [charNumber_cycleThree_one]
    exact Finset.one_le_card.mpr ⟨1, hmem⟩
  have hpos : 1 ≤ charSeq cycleThree 0 := charNumber_pos cycleThree _
  omega

/-- The sorted characteristic sequence of `cycleThree` has second value $m'_1 = 2$. -/
theorem charSeq_cycleThree_one : charSeq cycleThree 1 = 2 := by
  have hle : charSeq cycleThree 1 ≤ 2 := by
    rw [charSeq_le_iff_card_le]
    have hall : Finset.univ.filter (fun i : Fin 2 ↦ charNumber cycleThree i ≤ 2) = Finset.univ := by
      ext i
      fin_cases i <;> simp [charNumber_cycleThree_zero, charNumber_cycleThree_one]
    simp [hall]
  have hnot1 : ¬ charSeq cycleThree 1 ≤ 1 := by
    rw [charSeq_le_iff_card_le]
    have hsub : Finset.univ.filter (fun i : Fin 2 ↦ charNumber cycleThree i ≤ 1) = {1} := by
      ext i
      fin_cases i <;> simp [charNumber_cycleThree_zero, charNumber_cycleThree_one]
    simp [hsub]
  omega

/-- Digraph sanity check on `cycleThree`: there is a directed edge $0 \to 1$ but no self-loop
$0 \to 0$. -/
theorem permGraphAdj_cycleThree :
    PermGraphAdj cycleThree 0 1 ∧ ¬ PermGraphAdj cycleThree 0 0 := by
  rw [permGraphAdj_iff, permGraphAdj_iff]
  exact ⟨by decide, by decide⟩

end Papers.arxiv_2205_07225
