module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gulgowski, Piotr Kasprzak, Piotr
   Maćkowiak, "Compactness in Lipschitz spaces and around", arXiv:2205.04543,
   https://arxiv.org/abs/2205.04543, DOI: https://doi.org/10.4064/sm221020-16-3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.UniformSpace.Equicontinuity

import Mathlib.Analysis.Normed.Group.Completion
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Sequences

/-!
# Precompactness in Normed Spaces, Bounded Function Spaces, and Continuous Function Spaces

This module formalizes the preliminary characterizations of precompactness and relative
compactness, the abstract equinormed precompactness criterion with respect to a directed
norm-recovering family of seminorms, and the resulting compactness criteria for the space
$B(X, E)$ of bounded mappings and its subspace $C(X, E)$ of bounded continuous mappings taking
values in a normed space $E$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_04543.totallyBounded_iff_isCompact_completion`,
  `Papers.arxiv_2205_04543.totallyBounded_iff_forall_seq_has_cauchy_subseq`,
  `Papers.arxiv_2205_04543.isCompact_closure_iff_forall_seq_has_tendsto_subseq`,
  `Papers.arxiv_2205_04543.totallyBounded_iff_isCompact_closure`: characterizations of
  precompactness and relative compactness in metric spaces.
* `Papers.arxiv_2205_04543.IsSupSeminormFamily`,
  `Papers.arxiv_2205_04543.IsDirectedSeminormFamily`, `Papers.arxiv_2205_04543.IsEquinormed`,
  `Papers.arxiv_2205_04543.IsSeminormCauchySeq`,
  `Papers.arxiv_2205_04543.totallyBounded_iff_sub_isEquinormed_and_subseq_cauchy`,
  `Papers.arxiv_2205_04543.isBounded_of_sub_isEquinormed_and_subseq_cauchy`: abstract
  equinormed precompactness criterion and automatic norm boundedness.
* `Papers.arxiv_2205_04543.evalSection`, `Papers.arxiv_2205_04543.totalSection`,
  `Papers.arxiv_2205_04543.SatisfiesConditionB`,
  `Papers.arxiv_2205_04543.SatisfiesConditionDS`, `Papers.arxiv_2205_04543.finsetSupSeminorm`,
  `Papers.arxiv_2205_04543.totallyBounded_bxe_iff`,
  `Papers.arxiv_2205_04543.isCompact_closure_bxe_iff`,
  `Papers.arxiv_2205_04543.conditionDS_and_sections_iff_conditionB_sub_and_totalSection`,
  `Papers.arxiv_2205_04543.isCompact_closure_bxe_finiteDimensional_iff`: precompactness and
  relative compactness criteria in $B(X, E)$ (`lp (fun _ : X ↦ E) ∞`).
* `Papers.arxiv_2205_04543.bcfToLp`, `Papers.arxiv_2205_04543.totallyBounded_cxe_iff`,
  `Papers.arxiv_2205_04543.satisfiesConditionB_cxe_iff_closed`,
  `Papers.arxiv_2205_04543.satisfiesConditionB_cxe_iff_open`,
  `Papers.arxiv_2205_04543.satisfiesConditionDS_cxe_iff_closed`,
  `Papers.arxiv_2205_04543.satisfiesConditionDS_cxe_iff_open`,
  `Papers.arxiv_2205_04543.satisfiesConditionDS_cxe_iff_conditionB_sub`,
  `Papers.arxiv_2205_04543.totallyBounded_cxe_finiteDimensional_iff`,
  `Papers.arxiv_2205_04543.totallyBounded_cxe_compactSpace_iff`,
  `Papers.arxiv_2205_04543.IsMetricEquicontinuous`,
  `Papers.arxiv_2205_04543.totallyBounded_cxe_compactMetric_iff`: precompactness criteria,
  open/closed cover regularity, and the Arzelà–Ascoli theorem in $C(X, E)$ (`X →ᵇ E`).

## Source correspondence

* §2.1: `totallyBounded_iff_isCompact_completion`,
  `totallyBounded_iff_forall_seq_has_cauchy_subseq`,
  `isCompact_closure_iff_forall_seq_has_tendsto_subseq`, `totallyBounded_iff_isCompact_closure`.
* §2.2 (Conditions (A1)–(A2), Theorem 1, Remark 2): `IsSupSeminormFamily`,
  `IsDirectedSeminormFamily`, `IsEquinormed`, `IsSeminormCauchySeq`,
  `totallyBounded_iff_sub_isEquinormed_and_subseq_cauchy`,
  `totallyBounded_iff_sub_isEquinormed_and_subseq_cauchy_seminorm`,
  `isBounded_of_sub_isEquinormed_and_subseq_cauchy`.
* §3.1 (Equation (1), Definition 3 (Condition (B)), Theorem 4, Remark 5, Lemmas 6–8):
  `finsetSupSeminorm`, `SatisfiesConditionB`, `totallyBounded_bxe_iff`, `isCompact_closure_bxe_iff`,
  `exists_subseq_cauchy_finsetSupSeminorm_of_conditionB`, `isEquinormed_sub_of_conditionB`,
  `conditionB_sub_and_totallyBounded_evalSection_of_isEquinormed`.
* §3.2 (Condition (DS), Proposition 11, Theorem 12): `SatisfiesConditionDS`,
  `conditionDS_and_sections_iff_conditionB_sub_and_totalSection`,
  `isCompact_closure_bxe_finiteDimensional_iff`, `isCompact_closure_bxe_pi_iff`,
  `isCompact_closure_bxe_euclideanSpace_iff`.
* §4 (Theorems 13, 17, 20, Corollary 15, Remarks 14, 18, 19): `bcfToLp`,
  `totallyBounded_cxe_iff`, `satisfiesConditionB_cxe_iff_closed`,
  `satisfiesConditionB_cxe_iff_open`, `satisfiesConditionDS_cxe_iff_closed`,
  `satisfiesConditionDS_cxe_iff_open`, `satisfiesConditionDS_cxe_iff_conditionB_sub`,
  `totallyBounded_cxe_finiteDimensional_iff`, `totallyBounded_cxe_pi_iff`,
  `totallyBounded_cxe_euclideanSpace_iff`,
  `totallyBounded_cxe_finiteDimensional_iff_bounded_sections`,
  `totallyBounded_cxe_finiteDimensional_iff_isBounded`, `totallyBounded_cxe_compactSpace_iff`,
  `IsMetricEquicontinuous`, `totallyBounded_cxe_compactMetric_iff`,
  `totallyBounded_cxe_compactMetric_iff_equicontinuous`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise Uniformity

namespace Papers.arxiv_2205_04543

/-! ### Precompactness and relative compactness in metric spaces -/

section Precompactness

variable {X : Type*} [MetricSpace X]

private theorem tendsto_subseq_of_approx {Y : Type*} [PseudoMetricSpace Y]
    {u a : ℕ → Y} (hd : ∀ n : ℕ, dist (u n) (a n) < 1 / (n + 1 : ℝ))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {z : Y} (hz : Tendsto (a ∘ φ) atTop (𝓝 z)) :
    Tendsto (u ∘ φ) atTop (𝓝 z) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hz (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hk₂ : N₂ ≤ φ k := (le_of_max_le_right hk).trans (hφ.id_le k)
  have hdist₁ : dist (u (φ k)) (a (φ k)) < ε / 2 :=
    (hd (φ k)).trans (lt_of_le_of_lt (by gcongr) hN₂)
  calc
    dist (u (φ k)) z ≤ dist (u (φ k)) (a (φ k)) + dist (a (φ k)) z := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdist₁ (hN₁ k (le_of_max_le_left hk))
    _ = ε := add_halves ε

/-- A subset of a metric space is precompact (totally bounded) if and only if its uniform
completion is compact. -/
theorem totallyBounded_iff_isCompact_completion (A : Set X) :
    TotallyBounded A ↔ CompactSpace (UniformSpace.Completion ↥A) := by
  rw [← isCompact_univ_iff, isCompact_iff_totallyBounded_isComplete]
  have hd : DenseRange ((↑) : ↥A → UniformSpace.Completion ↥A) :=
    UniformSpace.Completion.denseRange_coe
  have hui : IsUniformInducing ((↑) : ↥A → UniformSpace.Completion ↥A) :=
    UniformSpace.Completion.isUniformInducing_coe ↥A
  have hsub : TotallyBounded A ↔ TotallyBounded (Set.univ : Set ↥A) := by
    simpa using totallyBounded_image_iff isUniformEmbedding_subtype_val.isUniformInducing
      (s := Set.univ)
  have hcoe : TotallyBounded (Set.range ((↑) : ↥A → UniformSpace.Completion ↥A)) ↔
      TotallyBounded (Set.univ : Set ↥A) := by
    simpa [Set.image_univ] using totallyBounded_image_iff hui (s := Set.univ)
  refine ⟨fun hA ↦ ⟨?_, isComplete_univ⟩, fun ⟨huniv, _⟩ ↦ ?_⟩
  · rw [← hd.closure_range, totallyBounded_closure, hcoe]
    exact hsub.mp hA
  · rw [← hd.closure_range, totallyBounded_closure, hcoe] at huniv
    exact hsub.mpr huniv

/-- A subset of a metric space is precompact (totally bounded) if and only if every sequence in
the subset admits a Cauchy subsequence. -/
theorem totallyBounded_iff_forall_seq_has_cauchy_subseq (A : Set X) :
    TotallyBounded A ↔
      ∀ u : ℕ → X, (∀ n, u n ∈ A) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (u ∘ φ) := by
  rw [totallyBounded_iff_isCompact_completion, compactSpace_iff_seqCompactSpace]
  constructor
  · intro _ u hu
    let v : ℕ → UniformSpace.Completion ↥A := fun n ↦ ((⟨u n, hu n⟩ : ↥A) : _)
    obtain ⟨_, φ, hφ, hlim⟩ := SeqCompactSpace.tendsto_subseq v
    refine ⟨φ, hφ, ?_⟩
    simpa only [v, Metric.cauchySeq_iff, Function.comp_apply,
      UniformSpace.Completion.dist_eq, Subtype.dist_eq] using hlim.cauchySeq
  · intro hseq
    refine ⟨fun x _ ↦ ?_⟩
    have hd : ∀ n : ℕ,
        ∃ a : ↥A, dist (x n) (a : UniformSpace.Completion ↥A) < 1 / (n + 1 : ℝ) :=
      fun n ↦ Metric.mem_closure_range_iff.mp
        (UniformSpace.Completion.denseRange_coe (x n)) _ (by positivity)
    choose a ha using hd
    obtain ⟨φ, hφ, hcauchy⟩ := hseq (fun n ↦ (a n).1) (fun n ↦ (a n).2)
    have hc_coe : CauchySeq (fun k ↦ ((a (φ k) : ↥A) : UniformSpace.Completion ↥A)) := by
      simpa only [Metric.cauchySeq_iff, Function.comp_apply,
        UniformSpace.Completion.dist_eq, Subtype.dist_eq] using hcauchy
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc_coe
    exact ⟨z, Set.mem_univ z, φ, hφ,
      tendsto_subseq_of_approx (a := fun n ↦ (a n : UniformSpace.Completion ↥A)) ha hφ hz⟩

/-- A subset of a metric space is relatively compact (its closure is compact) if and only if every
sequence in the subset admits a subsequence converging in the ambient space. -/
theorem isCompact_closure_iff_forall_seq_has_tendsto_subseq (A : Set X) :
    IsCompact (closure A) ↔
      ∀ u : ℕ → X, (∀ n, u n ∈ A) → ∃ x : X, ∃ φ : ℕ → ℕ,
        StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) := by
  rw [isCompact_iff_isSeqCompact]
  constructor
  · intro hcomp u hu
    obtain ⟨x, _, φ, hφ, hlim⟩ := hcomp (fun n ↦ subset_closure (hu n))
    exact ⟨x, φ, hφ, hlim⟩
  · intro hseq u hu
    have hd : ∀ n : ℕ, ∃ a ∈ A, dist (u n) a < 1 / (n + 1 : ℝ) :=
      fun n ↦ Metric.mem_closure_iff.mp (hu n) _ (by positivity)
    choose a haA had using hd
    obtain ⟨x, φ, hφ, hlim⟩ := hseq a haA
    have hxcl : x ∈ closure A :=
      isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ subset_closure (haA (φ k)))
    exact ⟨x, hxcl, φ, hφ, tendsto_subseq_of_approx had hφ hlim⟩

/-- In a complete metric space, precompactness (total boundedness) coincides with relative
compactness (compactness of the closure). -/
theorem totallyBounded_iff_isCompact_closure [CompleteSpace X] (A : Set X) :
    TotallyBounded A ↔ IsCompact (closure A) :=
  ⟨fun h ↦ (totallyBounded_closure.mpr h).isCompact_of_isClosed isClosed_closure,
   fun h ↦ totallyBounded_closure.mp h.totallyBounded⟩

end Precompactness

/-! ### Abstract compactness criterion for equinormed sets -/

section AbstractCriterion

variable {I E : Type*} [NormedAddCommGroup E]

/-- A family of seminorms `p` on a normed additive group `E` recovers the norm as its pointwise
least upper bound: `‖x‖ = sup_i p_i(x)` for every `x : E`. -/
def IsSupSeminormFamily (p : I → AddGroupSeminorm E) : Prop :=
  ∀ x : E, IsLUB (Set.range fun i ↦ p i x) ‖x‖

/-- Unfolding characterization of `IsSupSeminormFamily`. -/
theorem isSupSeminormFamily_def (p : I → AddGroupSeminorm E) :
    IsSupSeminormFamily p ↔ ∀ x : E, IsLUB (Set.range fun i ↦ p i x) ‖x‖ :=
  Iff.rfl

/-- Every seminorm in a norm-recovering family is pointwise bounded above by the norm. -/
theorem IsSupSeminormFamily.apply_le_norm {p : I → AddGroupSeminorm E}
    (hp : IsSupSeminormFamily p) (i : I) (x : E) : p i x ≤ ‖x‖ :=
  (hp x).1 ⟨i, rfl⟩

/-- On a nonempty index type, `IsSupSeminormFamily p` is equivalent to the pointwise conditional
supremum identity `‖x‖ = ⨆ i, p i x`. -/
theorem isSupSeminormFamily_iff_norm_eq_ciSup [Nonempty I] (p : I → AddGroupSeminorm E) :
    IsSupSeminormFamily p ↔ ∀ x : E, ‖x‖ = ⨆ i, p i x := by
  refine ⟨fun hp x ↦ ((hp x).csSup_eq (Set.range_nonempty _)).symm, fun h x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · have hr : (Set.range fun i ↦ p i 0) = {0} := by
      ext r
      simp only [Set.mem_range, map_zero, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hr⟩ ↦ hr.symm, fun hr ↦ ⟨Classical.arbitrary I, hr.symm⟩⟩
    rw [hr, norm_zero]
    exact isLUB_singleton
  · have hbdd : BddAbove (Set.range fun i ↦ p i x) := by
      by_contra hnb
      have hsup : ⨆ i, p i x = 0 := by rw [iSup, Real.sSup_of_not_bddAbove hnb]
      linarith [h x, norm_pos_iff.mpr hx]
    rw [h x]
    exact isLUB_ciSup hbdd

/-- A family of seminorms `p` on `E` is directed if any two seminorms in the family are pointwise
dominated by a third seminorm in the family. -/
def IsDirectedSeminormFamily (p : I → AddGroupSeminorm E) : Prop :=
  ∀ i j : I, ∃ k : I, ∀ x : E, p i x ≤ p k x ∧ p j x ≤ p k x

/-- Unfolding characterization of `IsDirectedSeminormFamily`. -/
theorem isDirectedSeminormFamily_def (p : I → AddGroupSeminorm E) :
    IsDirectedSeminormFamily p ↔
      ∀ i j : I, ∃ k : I, ∀ x : E, p i x ≤ p k x ∧ p j x ≤ p k x :=
  Iff.rfl

/-- Any nonempty finite subfamily of a directed seminorm family is pointwise dominated by a single
member of the family. -/
theorem IsDirectedSeminormFamily.exists_nonempty_finset_upperBound
    {p : I → AddGroupSeminorm E} (hp : IsDirectedSeminormFamily p) {s : Finset I}
    (hs : s.Nonempty) : ∃ k : I, ∀ i ∈ s, ∀ x : E, p i x ≤ p k x := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, fun i hi x ↦ by rw [Finset.mem_singleton.mp hi]⟩
  | cons a t _ _ ih =>
    obtain ⟨k₀, hk₀⟩ := ih
    obtain ⟨k, hk⟩ := hp a k₀
    refine ⟨k, fun i hi x ↦ ?_⟩
    rcases Finset.mem_cons.mp hi with rfl | hit
    · exact (hk x).1
    · exact (hk₀ i hit x).trans (hk x).2

/-- Any finite subfamily of a directed seminorm family on a nonempty index set is pointwise
dominated by a single member of the family. -/
theorem IsDirectedSeminormFamily.exists_finset_upperBound [Nonempty I]
    {p : I → AddGroupSeminorm E} (hp : IsDirectedSeminormFamily p) (s : Finset I) :
    ∃ k : I, ∀ i ∈ s, ∀ x : E, p i x ≤ p k x := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨Classical.arbitrary I, fun _ hi ↦ absurd hi (Finset.notMem_empty _)⟩
  · exact hp.exists_nonempty_finset_upperBound hs

/-- A subset `A` of `E` is equinormed with respect to a seminorm family `p` if for every `ε > 0`
there is an index `k` such that `‖x‖ ≤ ε + p k x` uniformly for all `x ∈ A`. -/
def IsEquinormed (p : I → AddGroupSeminorm E) (A : Set E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : I, ∀ x ∈ A, ‖x‖ ≤ ε + p k x

/-- Unfolding characterization of `IsEquinormed`. -/
theorem isEquinormed_def (p : I → AddGroupSeminorm E) (A : Set E) :
    IsEquinormed p A ↔ ∀ ε : ℝ, 0 < ε → ∃ k : I, ∀ x ∈ A, ‖x‖ ≤ ε + p k x :=
  Iff.rfl

/-- A sequence `u : ℕ → E` is Cauchy with respect to an additive group seminorm `q`. -/
def IsSeminormCauchySeq (q : AddGroupSeminorm E) (u : ℕ → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, q (u m - u n) < ε

/-- Unfolding characterization of `IsSeminormCauchySeq`. -/
theorem isSeminormCauchySeq_def (q : AddGroupSeminorm E) (u : ℕ → E) :
    IsSeminormCauchySeq q u ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, q (u m - u n) < ε :=
  Iff.rfl

/-- Non-strict inequality characterization of `IsSeminormCauchySeq`. -/
theorem isSeminormCauchySeq_iff_le (q : AddGroupSeminorm E) (u : ℕ → E) :
    IsSeminormCauchySeq q u ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, q (u m - u n) ≤ ε :=
  ⟨fun h ε hε ↦ let ⟨N, hN⟩ := h ε hε; ⟨N, fun m hm n hn ↦ (hN m hm n hn).le⟩,
   fun h ε hε ↦ let ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
     ⟨N, fun m hm n hn ↦ (hN m hm n hn).trans_lt (half_lt_self hε)⟩⟩

private theorem isSeminormCauchySeq_bdd (q : AddGroupSeminorm E) {u : ℕ → E}
    (hu : IsSeminormCauchySeq q u) : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, q (u n) ≤ M := by
  obtain ⟨N, hN⟩ := hu 1 zero_lt_one
  let B : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    (fun k ↦ q (u k))
  have hB0 : 0 ≤ B := (apply_nonneg q (u 0)).trans <|
    Finset.le_sup' (fun k ↦ q (u k)) (Finset.mem_range.mpr (Nat.zero_lt_succ N))
  refine ⟨B + 1, by linarith, fun n ↦ ?_⟩
  by_cases hn : n ≤ N
  · linarith [Finset.le_sup' (fun k ↦ q (u k)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))]
  · push Not at hn
    have htri : q (u n) ≤ q (u n - u N) + q (u N) := by
      simpa [sub_add_cancel] using map_add_le_add q (u n - u N) (u N)
    have hUN : q (u N) ≤ B :=
      Finset.le_sup' (fun k ↦ q (u k)) (Finset.mem_range.mpr (Nat.lt_succ_self N))
    linarith [hN n hn.le N le_rfl]

private theorem totallyBounded_sub {F : Type*} [NormedAddCommGroup F] {A : Set F}
    (hA : TotallyBounded A) : TotallyBounded (A - A) := by
  rw [Metric.totallyBounded_iff] at hA ⊢
  intro ε hε
  obtain ⟨t, htf, htsub⟩ := hA (ε / 2) (half_pos hε)
  refine ⟨t - t, htf.sub htf, fun z hz ↦ ?_⟩
  rcases Set.mem_sub.mp hz with ⟨a, ha, b, hb, rfl⟩
  obtain ⟨y₁, hy₁t, hay₁⟩ := Set.mem_iUnion₂.mp (htsub ha)
  obtain ⟨y₂, hy₂t, hby₂⟩ := Set.mem_iUnion₂.mp (htsub hb)
  rw [Metric.mem_ball, dist_eq_norm] at hay₁ hby₂
  refine Set.mem_iUnion₂.mpr ⟨y₁ - y₂, Set.sub_mem_sub hy₁t hy₂t, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  calc
    ‖a - b - (y₁ - y₂)‖ = ‖(a - y₁) - (b - y₂)‖ := by abel_nf
    _ ≤ ‖a - y₁‖ + ‖b - y₂‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hay₁ hby₂
    _ = ε := add_halves ε

/-- Abstract precompactness criterion: in a normed space equipped with a norm-recovering directed
family of seminorms, a nonempty subset `A` is precompact if and only if `A - A` is equinormed and
every sequence in `A` admits a subsequence that is Cauchy in each seminorm. -/
theorem totallyBounded_iff_sub_isEquinormed_and_subseq_cauchy
    {p : I → AddGroupSeminorm E} (hp₁ : IsSupSeminormFamily p)
    (hp₂ : IsDirectedSeminormFamily p) {A : Set E} (hA : A.Nonempty) :
    TotallyBounded A ↔
      IsEquinormed p (A - A) ∧
        ∀ u : ℕ → E, (∀ n, u n ∈ A) →
          ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i : I, IsSeminormCauchySeq (p i) (u ∘ φ) := by
  have hI : Nonempty I := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have hmem : (-1 : ℝ) ∈ upperBounds (Set.range fun i ↦ p i 0) := by
      rintro _ ⟨i, _⟩
      exact hne.elim i
    have h0 : ‖(0 : E)‖ ≤ -1 := (hp₁ 0).2 hmem
    rw [norm_zero] at h0
    norm_num at h0
  constructor
  · intro hAtb
    refine ⟨?_, ?_⟩
    · intro ε hε
      obtain ⟨t, htf, htsub⟩ :=
        Metric.totallyBounded_iff.mp (totallyBounded_sub hAtb) (ε / 3) (by positivity)
      have htne : t.Nonempty := by
        obtain ⟨a₀, ha₀⟩ := hA
        have h0mem : (0 : E) ∈ A - A := sub_self a₀ ▸ Set.sub_mem_sub ha₀ ha₀
        obtain ⟨y, hyt, _⟩ := Set.mem_iUnion₂.mp (htsub h0mem)
        exact ⟨y, hyt⟩
      have hchoose : ∀ y : t, ∃ i : I, ‖(y : E)‖ - ε / 3 < p i (y : E) := by
        intro y
        have hlt : ‖(y : E)‖ - ε / 3 < sSup (Set.range fun i ↦ p i (y : E)) := by
          rw [(hp₁ (y : E)).csSup_eq (Set.range_nonempty _)]
          linarith
        obtain ⟨_, ⟨i, rfl⟩, hi⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt
        exact ⟨i, hi⟩
      choose idx hidx using hchoose
      classical
      let s : Finset I := htf.toFinset.attach.image (fun y ↦ idx ⟨y.1, htf.mem_toFinset.mp y.2⟩)
      have hsne : s.Nonempty := by
        obtain ⟨y₀, hy₀⟩ := htne
        exact ⟨idx ⟨y₀, hy₀⟩, Finset.mem_image.mpr
          ⟨⟨y₀, htf.mem_toFinset.mpr hy₀⟩, Finset.mem_attach _ _, rfl⟩⟩
      obtain ⟨k, hk⟩ := hp₂.exists_nonempty_finset_upperBound hsne
      refine ⟨k, fun x hx ↦ ?_⟩
      obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.mp (htsub hx)
      rw [Metric.mem_ball, dist_eq_norm] at hxy
      have hy_mem : idx ⟨y, hyt⟩ ∈ s :=
        Finset.mem_image.mpr ⟨⟨y, htf.mem_toFinset.mpr hyt⟩, Finset.mem_attach _ _, rfl⟩
      have hpy : ‖y‖ - ε / 3 < p k y := (hidx ⟨y, hyt⟩).trans_le (hk _ hy_mem y)
      have htri_norm : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
        simpa [sub_add_cancel] using norm_add_le (x - y) y
      have htri_semi : p k y ≤ p k (y - x) + p k x := by
        simpa [sub_add_cancel] using map_add_le_add (p k) (y - x) x
      have hdiff_semi : p k (y - x) ≤ ‖x - y‖ := by
        rw [← norm_neg (x - y), neg_sub]
        exact hp₁.apply_le_norm k (y - x)
      linarith
    · intro u hu
      obtain ⟨φ, hφ, hcauchy⟩ :=
        (totallyBounded_iff_forall_seq_has_cauchy_subseq A).mp hAtb u hu
      refine ⟨φ, hφ, fun i ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy ε hε
      refine ⟨N, fun m hm n hn ↦ (hp₁.apply_le_norm i _).trans_lt ?_⟩
      simpa [Function.comp_apply, dist_eq_norm] using hN m hm n hn
  · rintro ⟨hequi, hseq⟩
    rw [totallyBounded_iff_forall_seq_has_cauchy_subseq]
    intro u hu
    obtain ⟨φ, hφ, hcsemi⟩ := hseq u hu
    refine ⟨φ, hφ, Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := hequi (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := hcsemi k (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hnorm := hk _ (Set.sub_mem_sub (hu (φ m)) (hu (φ n)))
    have hsemi : p k (u (φ m) - u (φ n)) < ε / 2 := hN m hm n hn
    rw [Function.comp_apply, Function.comp_apply, dist_eq_norm]
    linarith

/-- Module-seminorm specialization of the abstract precompactness criterion. -/
theorem totallyBounded_iff_sub_isEquinormed_and_subseq_cauchy_seminorm
    {𝕜 : Type*} [SeminormedRing 𝕜] [SMul 𝕜 E]
    (q : I → Seminorm 𝕜 E)
    (hq₁ : IsSupSeminormFamily (fun i ↦ (q i).toAddGroupSeminorm))
    (hq₂ : IsDirectedSeminormFamily (fun i ↦ (q i).toAddGroupSeminorm))
    {A : Set E} (hA : A.Nonempty) :
    TotallyBounded A ↔
      IsEquinormed (fun i ↦ (q i).toAddGroupSeminorm) (A - A) ∧
        ∀ u : ℕ → E, (∀ n, u n ∈ A) →
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
            ∀ i : I, IsSeminormCauchySeq (q i).toAddGroupSeminorm (u ∘ φ) :=
  totallyBounded_iff_sub_isEquinormed_and_subseq_cauchy hq₁ hq₂ hA

/-- Any subset `A` whose algebraic difference `A - A` is equinormed and whose sequences admit
seminorm-Cauchy subsequences is automatically bounded in norm. -/
theorem isBounded_of_sub_isEquinormed_and_subseq_cauchy
    {p : I → AddGroupSeminorm E} {A : Set E}
    (hequi : IsEquinormed p (A - A))
    (hseq : ∀ u : ℕ → E, (∀ n, u n ∈ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i : I, IsSeminormCauchySeq (p i) (u ∘ φ)) :
    Bornology.IsBounded A := by
  by_contra hnb
  rw [Metric.isBounded_iff_subset_closedBall (0 : E)] at hnb
  push Not at hnb
  have hex : ∀ n : ℕ, ∃ y ∈ A, (n : ℝ) < ‖y‖ := by
    intro n
    obtain ⟨y, hyA, hyn⟩ := Set.not_subset.mp (hnb n)
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hyn
    exact ⟨y, hyA, hyn⟩
  choose y hyA hyn using hex
  obtain ⟨φ, hφ, hcsemi⟩ := hseq y hyA
  obtain ⟨j, hj⟩ := hequi 1 zero_lt_one
  obtain ⟨M, _, hM⟩ := isSeminormCauchySeq_bdd (p j) (hcsemi j)
  dsimp only [Function.comp_apply] at hM
  obtain ⟨K, hK⟩ := exists_nat_gt (1 + 2 * M + ‖y (φ 0)‖)
  have h1 := hj _ (Set.sub_mem_sub (hyA (φ K)) (hyA (φ 0)))
  have h2 : p j (y (φ K) - y (φ 0)) ≤ 2 * M :=
    (map_sub_le_add (p j) _ _).trans (by linarith [hM K, hM 0])
  have h3 : ‖y (φ K)‖ ≤ ‖y (φ K) - y (φ 0)‖ + ‖y (φ 0)‖ := by
    simpa [sub_add_cancel] using norm_add_le (y (φ K) - y (φ 0)) (y (φ 0))
  have h4 : (K : ℝ) ≤ (φ K : ℝ) := by exact_mod_cast hφ.id_le K
  linarith [hyn (φ K)]

end AbstractCriterion

/-! ### Evaluation sections, Condition (B), Condition (DS), and compactness in $B(X, E)$ -/

section EvaluationAndConditions

/-- The evaluation section `A(x) = {f x | f ∈ A}` of a set `A` of functions at a point `x`. -/
def evalSection {X E F : Type*} [CoeFun F (fun _ ↦ X → E)] (A : Set F) (x : X) : Set E :=
  (fun f : F ↦ (f : X → E) x) '' A

/-- Unfolding equation for `evalSection`. -/
theorem evalSection_def {X E F : Type*} [CoeFun F (fun _ ↦ X → E)] (A : Set F) (x : X) :
    evalSection A x = (fun f : F ↦ (f : X → E) x) '' A :=
  rfl

@[simp, grind =]
theorem mem_evalSection {X E F : Type*} [CoeFun F (fun _ ↦ X → E)] {A : Set F} {x : X} {e : E} :
    e ∈ evalSection A x ↔ ∃ f ∈ A, f x = e :=
  Iff.rfl

/-- The total evaluation range `A(X) = ⋃ x, A(x)` of a set `A` of functions. -/
def totalSection {X E F : Type*} [CoeFun F (fun _ ↦ X → E)] (A : Set F) : Set E :=
  ⋃ x : X, evalSection A x

/-- Unfolding equation for `totalSection`. -/
theorem totalSection_def {X E F : Type*} [CoeFun F (fun _ ↦ X → E)] (A : Set F) :
    totalSection A = ⋃ x : X, evalSection A x :=
  rfl

@[simp, grind =]
theorem mem_totalSection {X E F : Type*} [CoeFun F (fun _ ↦ X → E)] {A : Set F} {e : E} :
    e ∈ totalSection A ↔ ∃ x : X, ∃ f ∈ A, f x = e := by
  simp [totalSection]

/-- Every pointwise evaluation section `A(x)` is contained in the total evaluation range `A(X)`. -/
theorem evalSection_subset_totalSection {X E F : Type*} [CoeFun F (fun _ ↦ X → E)]
    (A : Set F) (x : X) : evalSection A x ⊆ totalSection A :=
  Set.subset_iUnion (evalSection A) x

/-- Condition (B): for every `ε > 0`, `X` admits a finite cover on each piece of which the scalar
norm oscillation `|‖f x‖ - ‖f y‖|` is uniformly at most `ε` across `f ∈ A`. -/
def SatisfiesConditionB {X E F : Type*} [NormedAddCommGroup E] [CoeFun F (fun _ ↦ X → E)]
    (A : Set F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set X),
    (⋃ i, U i) = Set.univ ∧
      ∀ i : Fin N, ∀ x ∈ U i, ∀ y ∈ U i, ∀ f ∈ A, |‖f x‖ - ‖f y‖| ≤ ε

/-- Unfolding characterization of `SatisfiesConditionB`. -/
theorem satisfiesConditionB_def {X E F : Type*} [NormedAddCommGroup E] [CoeFun F (fun _ ↦ X → E)]
    (A : Set F) :
    SatisfiesConditionB A ↔
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set X),
        (⋃ i, U i) = Set.univ ∧
          ∀ i : Fin N, ∀ x ∈ U i, ∀ y ∈ U i, ∀ f ∈ A, |‖f x‖ - ‖f y‖| ≤ ε :=
  Iff.rfl

/-- Condition (DS): for every `ε > 0`, `X` admits a finite cover by nonempty subsets on each piece
of which the vector oscillation `‖f x - f y‖` is uniformly at most `ε` across `f ∈ A`. -/
def SatisfiesConditionDS {X E F : Type*} [NormedAddCommGroup E] [CoeFun F (fun _ ↦ X → E)]
    (A : Set F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set X),
    (∀ i, (U i).Nonempty) ∧ (⋃ i, U i) = Set.univ ∧
      ∀ i : Fin N, ∀ x ∈ U i, ∀ y ∈ U i, ∀ f ∈ A, ‖f x - f y‖ ≤ ε

/-- Unfolding characterization of `SatisfiesConditionDS`. -/
theorem satisfiesConditionDS_def {X E F : Type*} [NormedAddCommGroup E] [CoeFun F (fun _ ↦ X → E)]
    (A : Set F) :
    SatisfiesConditionDS A ↔
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set X),
        (∀ i, (U i).Nonempty) ∧ (⋃ i, U i) = Set.univ ∧
          ∀ i : Fin N, ∀ x ∈ U i, ∀ y ∈ U i, ∀ f ∈ A, ‖f x - f y‖ ≤ ε :=
  Iff.rfl

/-- In `SatisfiesConditionDS`, the nonemptiness requirement on the pieces of the finite cover can
be dropped because empty pieces can be filtered out without affecting the union. -/
theorem satisfiesConditionDS_iff_exists_cover {X E F : Type*} [NormedAddCommGroup E]
    [CoeFun F (fun _ ↦ X → E)] (A : Set F) :
    SatisfiesConditionDS A ↔
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set X),
        (⋃ i, U i) = Set.univ ∧
          ∀ i : Fin N, ∀ x ∈ U i, ∀ y ∈ U i, ∀ f ∈ A, ‖f x - f y‖ ≤ ε := by
  refine ⟨fun h ε hε ↦ let ⟨N, U, _, hcov, hosc⟩ := h ε hε; ⟨N, U, hcov, hosc⟩, fun h ε hε ↦ ?_⟩
  obtain ⟨N, U, hcov, hosc⟩ := h ε hε
  classical
  let S := {i : Fin N // (U i).Nonempty}
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  refine ⟨Fintype.card S, fun j ↦ U (e.symm j).1, fun j ↦ (e.symm j).2, ?_,
    fun j x hx y hy f hf ↦ hosc (e.symm j).1 x hx y hy f hf⟩
  refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
  exact Set.mem_iUnion.mpr ⟨e ⟨i, ⟨x, hxi⟩⟩, by simpa using hxi⟩

/-- Condition (DS) implies Condition (B) by the reverse triangle inequality. -/
theorem SatisfiesConditionDS.satisfiesConditionB {X E F : Type*} [NormedAddCommGroup E]
    [CoeFun F (fun _ ↦ X → E)] {A : Set F} (h : SatisfiesConditionDS A) :
    SatisfiesConditionB A := fun ε hε ↦
  let ⟨N, U, _, hcov, hosc⟩ := h ε hε
  ⟨N, U, hcov, fun i x hx y hy f hf ↦ (abs_norm_sub_norm_le _ _).trans (hosc i x hx y hy f hf)⟩

/-- Condition (DS) is preserved under `A - A` for any function carrier whose subtraction evaluates
pointwise. -/
theorem SatisfiesConditionDS.sub_of_coe_sub {X E F : Type*} [NormedAddCommGroup E]
    [Sub F] [CoeFun F (fun _ ↦ X → E)]
    (hcoe : ∀ (f g : F) (x : X), (f - g) x = f x - g x)
    {A : Set F} (h : SatisfiesConditionDS A) : SatisfiesConditionDS (A - A) := by
  intro ε hε
  obtain ⟨N, U, hne, hcov, hosc⟩ := h (ε / 2) (half_pos hε)
  refine ⟨N, U, hne, hcov, fun i x hx y hy z hz ↦ ?_⟩
  rcases Set.mem_sub.mp hz with ⟨f, hf, g, hg, rfl⟩
  rw [hcoe, hcoe]
  calc
    ‖(f x - g x) - (f y - g y)‖ = ‖(f x - f y) - (g x - g y)‖ := by abel_nf
    _ ≤ ‖f x - f y‖ + ‖g x - g y‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hosc i x hx y hy f hf) (hosc i x hx y hy g hg)
    _ = ε := add_halves ε

/-- Condition (DS) is preserved under taking the algebraic difference `A - A` in `B(X, E)`. -/
theorem SatisfiesConditionDS.sub {X E : Type*} [NormedAddCommGroup E]
    {A : Set (lp (fun _ : X ↦ E) ∞)} (h : SatisfiesConditionDS A) :
    SatisfiesConditionDS (A - A) :=
  h.sub_of_coe_sub (fun _ _ _ ↦ rfl)

/-- Condition (DS) is preserved under taking the algebraic difference `A - A` in `C(X, E)`. -/
theorem SatisfiesConditionDS.sub_bcf {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    {A : Set (X →ᵇ E)} (h : SatisfiesConditionDS A) :
    SatisfiesConditionDS (A - A) :=
  h.sub_of_coe_sub (fun _ _ _ ↦ rfl)

end EvaluationAndConditions

section BoundedFunctions

variable {X E : Type*} [NormedAddCommGroup E]

/-- The type of nonempty finite subsets of `X`, indexing the finite-supremum seminorms on
`B(X, E)`. -/
abbrev NonemptyFinset (X : Type*) : Type _ :=
  {Y : Finset X // Y.Nonempty}

instance instNonemptyNonemptyFinset [Nonempty X] : Nonempty (NonemptyFinset X) :=
  ⟨⟨{Classical.arbitrary X}, Finset.singleton_nonempty _⟩⟩

/-- The finite-subset supremum seminorm `‖f‖_Y = sup_{x ∈ Y} ‖f x‖` on `B(X, E)`. -/
noncomputable def finsetSupSeminorm (Y : NonemptyFinset X) :
    AddGroupSeminorm (lp (fun _ : X ↦ E) ∞) where
  toFun f := Y.1.sup' Y.2 (fun x ↦ ‖f x‖)
  map_zero' := by simp
  add_le' f g := Finset.sup'_le Y.2 _ fun x hx ↦
    (norm_add_le (f x) (g x)).trans <|
      add_le_add (Finset.le_sup' (fun z ↦ ‖f z‖) hx) (Finset.le_sup' (fun z ↦ ‖g z‖) hx)
  neg' f := by simp only [lp.coeFn_neg, Pi.neg_apply, norm_neg]

@[simp, grind =]
theorem finsetSupSeminorm_apply (Y : NonemptyFinset X) (f : lp (fun _ : X ↦ E) ∞) :
    finsetSupSeminorm Y f = Y.1.sup' Y.2 (fun x ↦ ‖f x‖) :=
  rfl

/-- When `X` is nonempty, the family `finsetSupSeminorm` recovers the supremum norm on `B(X, E)`. -/
theorem isSupSeminormFamily_finsetSupSeminorm [Nonempty X] :
    IsSupSeminormFamily (finsetSupSeminorm (X := X) (E := E)) := by
  intro f
  refine ⟨?_, fun b hb ↦ (lp.isLUB_norm f).2 ?_⟩
  · rintro _ ⟨Y, rfl⟩
    exact Finset.sup'_le Y.2 _ fun x _ ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero f x
  · rintro _ ⟨x, rfl⟩
    let Y : NonemptyFinset X := ⟨{x}, Finset.singleton_nonempty x⟩
    simpa [Y] using hb ⟨Y, rfl⟩

/-- The family `finsetSupSeminorm` of finite-subset supremum seminorms is directed. -/
theorem isDirectedSeminormFamily_finsetSupSeminorm :
    IsDirectedSeminormFamily (finsetSupSeminorm (X := X) (E := E)) := by
  classical
  intro Y₁ Y₂
  refine ⟨⟨Y₁.1 ∪ Y₂.1, Y₁.2.mono Finset.subset_union_left⟩, fun f ↦ ⟨?_, ?_⟩⟩
  · exact Finset.sup'_le Y₁.2 _ fun x hx ↦
      Finset.le_sup' (fun z ↦ ‖f z‖) (Finset.mem_union_left _ hx)
  · exact Finset.sup'_le Y₂.2 _ fun x hx ↦
      Finset.le_sup' (fun z ↦ ‖f z‖) (Finset.mem_union_right _ hx)

/-- If `A - A` satisfies Condition (B) and every evaluation section `A(x)` is precompact, then
every sequence in `A` admits a subsequence that is Cauchy in every `finsetSupSeminorm`. -/
theorem exists_subseq_cauchy_finsetSupSeminorm_of_conditionB
    {A : Set (lp (fun _ : X ↦ E) ∞)}
    (hB : SatisfiesConditionB (A - A))
    (hsec : ∀ x : X, TotallyBounded (evalSection A x))
    (u : ℕ → lp (fun _ : X ↦ E) ∞) (hu : ∀ n, u n ∈ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ Y : NonemptyFinset X, IsSeminormCauchySeq (finsetSupSeminorm Y) (u ∘ φ) := by
  choose Nm Um hUm_cov hUm_osc using fun m : ℕ ↦ hB (1 / (m + 1 : ℝ)) (by positivity)
  let Idx := {p : Σ m : ℕ, Fin (Nm m) // (Um p.1 p.2).Nonempty}
  let pt : Idx → X := fun q ↦ q.2.some
  have hpt_mem : ∀ q : Idx, pt q ∈ Um q.1.1 q.1.2 := fun q ↦ q.2.some_mem
  let K : Idx → Set (UniformSpace.Completion E) :=
    fun q ↦ closure (((↑) : E → UniformSpace.Completion E) '' evalSection A (pt q))
  have hK_comp : ∀ q : Idx, IsCompact (K q) := fun q ↦
    (totallyBounded_closure.mpr <|
      (hsec (pt q)).image (UniformSpace.Completion.uniformContinuous_coe E)).isCompact_of_isClosed
      isClosed_closure
  let v : ℕ → Idx → UniformSpace.Completion E :=
    fun n q ↦ ((u n (pt q) : E) : UniformSpace.Completion E)
  have hv_mem : ∀ n : ℕ, v n ∈ Set.pi Set.univ K :=
    fun n q _ ↦ subset_closure ⟨u n (pt q), ⟨u n, hu n, rfl⟩, rfl⟩
  obtain ⟨L, _, φ, hφ, hlim⟩ := (isCompact_univ_pi hK_comp).tendsto_subseq hv_mem
  have hpt_cauchy : ∀ x : X, CauchySeq (fun k ↦ u (φ k) x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp ((hUm_cov m).symm ▸ Set.mem_univ x)
    let q : Idx := ⟨⟨m, j⟩, ⟨x, hxj⟩⟩
    have hc_q : CauchySeq (fun k ↦ u (φ k) (pt q)) := by
      simpa only [v, Metric.cauchySeq_iff, Function.comp_apply,
        UniformSpace.Completion.dist_eq] using ((tendsto_pi_nhds.mp hlim) q).cauchySeq
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hc_q (ε / 2) (half_pos hε)
    refine ⟨N₀, fun k hk l hl ↦ ?_⟩
    have hosc_kl := hUm_osc m j x hxj (pt q) (hpt_mem q) _ (Set.sub_mem_sub (hu (φ k)) (hu (φ l)))
    have hosc_lt : ‖u (φ k) x - u (φ l) x‖ - ‖u (φ k) (pt q) - u (φ l) (pt q)‖ < ε / 2 :=
      ((le_abs_self _).trans hosc_kl).trans_lt hm
    have hpt_lt : ‖u (φ k) (pt q) - u (φ l) (pt q)‖ < ε / 2 := by
      simpa [dist_eq_norm] using hN₀ k hk l hl
    rw [dist_eq_norm]
    linarith
  refine ⟨φ, hφ, fun Y ε hε ↦ ?_⟩
  choose Nx hNx using fun x : Y.1 ↦ Metric.cauchySeq_iff.mp (hpt_cauchy x.1) ε hε
  refine ⟨Y.1.attach.sup Nx, fun k hk l hl ↦ (Finset.sup'_lt_iff Y.2).mpr fun x hx ↦ ?_⟩
  have hle : Nx ⟨x, hx⟩ ≤ Y.1.attach.sup Nx := Finset.le_sup (Finset.mem_attach Y.1 ⟨x, hx⟩)
  simpa [dist_eq_norm] using hNx ⟨x, hx⟩ k (hle.trans hk) l (hle.trans hl)

/-- If `X` is nonempty and `A - A` satisfies Condition (B), then `A - A` is equinormed with
respect to `finsetSupSeminorm`. -/
theorem isEquinormed_sub_of_conditionB [Nonempty X]
    {A : Set (lp (fun _ : X ↦ E) ∞)} (hB : SatisfiesConditionB (A - A)) :
    IsEquinormed (finsetSupSeminorm (X := X) (E := E)) (A - A) := by
  classical
  intro ε hε
  obtain ⟨N, U, hcov, hosc⟩ := hB (ε / 2) (half_pos hε)
  let s : Finset (Fin N) := Finset.univ.filter (fun j ↦ (U j).Nonempty)
  have hsne : s.Nonempty := by
    let x₀ : X := Classical.arbitrary X
    obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x₀)
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, ⟨x₀, hj₀⟩⟩⟩
  let pt : ∀ j ∈ s, X := fun j hj ↦ (Finset.mem_filter.mp hj).2.some
  have hpt : ∀ (j : Fin N) (hj : j ∈ s), pt j hj ∈ U j :=
    fun j hj ↦ (Finset.mem_filter.mp hj).2.some_mem
  let Yset : Finset X := s.attach.image (fun j ↦ pt j.1 j.2)
  have hYne : Yset.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hsne
    exact ⟨pt j₀ hj₀, Finset.mem_image.mpr ⟨⟨j₀, hj₀⟩, Finset.mem_attach s ⟨j₀, hj₀⟩, rfl⟩⟩
  refine ⟨⟨Yset, hYne⟩, fun z hz ↦ ?_⟩
  have hlt_sup : ‖z‖ - ε / 2 < sSup (Set.range fun x : X ↦ ‖z x‖) := by
    rw [(lp.isLUB_norm z).csSup_eq (Set.range_nonempty _)]
    linarith
  obtain ⟨_, ⟨xstar, rfl⟩, hxstar⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt_sup
  obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ xstar)
  have hjs : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨xstar, hxj⟩⟩
  have hosc_j := hosc j xstar hxj (pt j hjs) (hpt j hjs) z hz
  have hpt_Y : pt j hjs ∈ Yset :=
    Finset.mem_image.mpr ⟨⟨j, hjs⟩, Finset.mem_attach s ⟨j, hjs⟩, rfl⟩
  have hle_sup : ‖z (pt j hjs)‖ ≤ finsetSupSeminorm ⟨Yset, hYne⟩ z :=
    Finset.le_sup' (fun x ↦ ‖z x‖) hpt_Y
  have hdiff : ‖z xstar‖ - ‖z (pt j hjs)‖ ≤ ε / 2 := (le_abs_self _).trans hosc_j
  linarith

private theorem totallyBounded_imp_conditionB_sub_and_sections
    {A : Set (lp (fun _ : X ↦ E) ∞)} (hAtb : TotallyBounded A) :
    SatisfiesConditionB (A - A) ∧ ∀ x : X, TotallyBounded (evalSection A x) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · intro ε hε
    obtain ⟨t, htf, htsub⟩ :=
      Metric.totallyBounded_iff.mp (totallyBounded_sub hAtb) (ε / 4) (by positivity)
    classical
    let F := htf.toFinset
    let eqv : F ≃ Fin F.card := F.equivFin
    let hfn : Fin F.card → lp (fun _ : X ↦ E) ∞ := fun k ↦ (eqv.symm k).1
    let R : ℝ≥0 := Finset.univ.sup (fun k : Fin F.card ↦ ‖hfn k‖₊)
    let G : X → Fin F.card → ℝ := fun x k ↦ ‖hfn k x‖
    have hG_mem : ∀ x : X, G x ∈ Set.pi Set.univ (fun _ : Fin F.card ↦ Set.Icc (0 : ℝ) R) := by
      intro x k _
      refine ⟨norm_nonneg _, (lp.norm_apply_le_norm ENNReal.top_ne_zero (hfn k) x).trans ?_⟩
      exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j ↦ ‖hfn j‖₊) (Finset.mem_univ k))
    have hcube_tb : TotallyBounded (Set.pi Set.univ (fun _ : Fin F.card ↦ Set.Icc (0 : ℝ) R)) :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).totallyBounded
    obtain ⟨S, hSf, hSsub⟩ := Metric.totallyBounded_iff.mp hcube_tb (ε / 4) (by positivity)
    let Sfin := hSf.toFinset
    let eqS : Sfin ≃ Fin Sfin.card := Sfin.equivFin
    let U : Fin Sfin.card → Set X := fun i ↦ G ⁻¹' Metric.ball (eqS.symm i).1 (ε / 4)
    refine ⟨Sfin.card, U, Set.eq_univ_iff_forall.mpr fun x ↦ ?_, ?_⟩
    · obtain ⟨c, hcS, hxc⟩ := Set.mem_iUnion₂.mp (hSsub (hG_mem x))
      exact Set.mem_iUnion.mpr ⟨eqS ⟨c, hSf.mem_toFinset.mpr hcS⟩, by simpa [U] using hxc⟩
    · intro i x hx y hy z hz
      change |‖z x‖ - ‖z y‖| ≤ ε
      obtain ⟨w, hwt, hzw⟩ := Set.mem_iUnion₂.mp (htsub hz)
      rw [Metric.mem_ball, dist_eq_norm] at hzw
      let k : Fin F.card := eqv ⟨w, htf.mem_toFinset.mpr hwt⟩
      have hhk : hfn k = w := by simp [hfn, k]
      have hzx : |‖z x‖ - ‖w x‖| ≤ ε / 4 :=
        (abs_norm_sub_norm_le (z x) (w x)).trans <|
          (lp.norm_apply_le_norm ENNReal.top_ne_zero (z - w) x).trans hzw.le
      have hzy : |‖z y‖ - ‖w y‖| ≤ ε / 4 :=
        (abs_norm_sub_norm_le (z y) (w y)).trans <|
          (lp.norm_apply_le_norm ENNReal.top_ne_zero (z - w) y).trans hzw.le
      have hx' : dist (G x) (eqS.symm i).1 < ε / 4 := hx
      have hy' : dist (G y) (eqS.symm i).1 < ε / 4 := hy
      have hxyG : dist (G x) (G y) < ε / 2 :=
        (dist_triangle_right _ _ (eqS.symm i).1).trans_lt (by linarith)
      have hwxy : |‖w x‖ - ‖w y‖| ≤ ε / 2 := by
        rw [← hhk]
        exact (Real.dist_eq (G x k) (G y k) ▸ dist_le_pi_dist (G x) (G y) k).trans hxyG.le
      rw [abs_le] at hzx hzy hwxy ⊢
      constructor <;> linarith
  · have hlip : LipschitzWith 1 (fun f : lp (fun _ : X ↦ E) ∞ ↦ f x) :=
      LipschitzWith.mk_one fun f g ↦ by
        simpa [dist_eq_norm] using lp.norm_apply_le_norm ENNReal.top_ne_zero (f - g) x
    exact hAtb.image hlip.uniformContinuous

/-- If `A - A` is equinormed with respect to `finsetSupSeminorm` and every sequence in a nonempty
subset `A ⊆ B(X, E)` admits a subsequence Cauchy in every `finsetSupSeminorm`, then `A - A`
satisfies Condition (B) and every evaluation section `A(x)` is precompact. -/
theorem conditionB_sub_and_totallyBounded_evalSection_of_isEquinormed [Nonempty X]
    {A : Set (lp (fun _ : X ↦ E) ∞)} (hA : A.Nonempty)
    (hequi : IsEquinormed (finsetSupSeminorm (X := X) (E := E)) (A - A))
    (hseq : ∀ u : ℕ → lp (fun _ : X ↦ E) ∞, (∀ n, u n ∈ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ Y : NonemptyFinset X, IsSeminormCauchySeq (finsetSupSeminorm Y) (u ∘ φ)) :
    SatisfiesConditionB (A - A) ∧ ∀ x : X, TotallyBounded (evalSection A x) :=
  totallyBounded_imp_conditionB_sub_and_sections <|
    (totallyBounded_iff_sub_isEquinormed_and_subseq_cauchy
      isSupSeminormFamily_finsetSupSeminorm
      isDirectedSeminormFamily_finsetSupSeminorm hA).mpr ⟨hequi, hseq⟩

/-- Precompactness criterion in `B(X, E)`: a nonempty subset `A` of `B(X, E)` is precompact if and
only if `A - A` satisfies Condition (B) and every section `A(x)` is precompact in `E`. -/
theorem totallyBounded_bxe_iff {A : Set (lp (fun _ : X ↦ E) ∞)} (hA : A.Nonempty) :
    TotallyBounded A ↔
      SatisfiesConditionB (A - A) ∧ ∀ x : X, TotallyBounded (evalSection A x) := by
  refine ⟨totallyBounded_imp_conditionB_sub_and_sections, fun ⟨hB, hsec⟩ ↦ ?_⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact (show A.Subsingleton from fun _ _ _ _ ↦ by ext x; exact hX.elim x).totallyBounded
  · exact (totallyBounded_iff_sub_isEquinormed_and_subseq_cauchy
      isSupSeminormFamily_finsetSupSeminorm
      isDirectedSeminormFamily_finsetSupSeminorm hA).mpr
      ⟨isEquinormed_sub_of_conditionB hB,
       exists_subseq_cauchy_finsetSupSeminorm_of_conditionB hB hsec⟩

/-- Relative compactness criterion in `B(X, E)` when `E` is a Banach space: a nonempty subset `A`
is relatively compact if and only if `A - A` satisfies Condition (B) and all sections `A(x)` are
precompact. -/
theorem isCompact_closure_bxe_iff [CompleteSpace E]
    {A : Set (lp (fun _ : X ↦ E) ∞)} (hA : A.Nonempty) :
    IsCompact (closure A) ↔
      SatisfiesConditionB (A - A) ∧ ∀ x : X, TotallyBounded (evalSection A x) := by
  rw [← totallyBounded_iff_isCompact_closure, totallyBounded_bxe_iff hA]

private theorem totallyBounded_univ_pi_const {K : ℕ} {B : Set E} (hB : TotallyBounded B) :
    TotallyBounded (Set.pi Set.univ (fun _ : Fin K ↦ B)) := by
  rw [Metric.totallyBounded_iff] at hB ⊢
  intro ε hε
  obtain ⟨t, htf, htsub⟩ := hB ε hε
  classical
  let Tfin : Finset (Fin K → E) := Fintype.piFinset (fun _ : Fin K ↦ htf.toFinset)
  refine ⟨(Tfin : Set (Fin K → E)), Tfin.finite_toSet, fun p hp ↦ ?_⟩
  have hcoord : ∀ l : Fin K, ∃ c ∈ htf.toFinset, dist (p l) c < ε := fun l ↦ by
    obtain ⟨c, hct, hpc⟩ := Set.mem_iUnion₂.mp (htsub (hp l (Set.mem_univ l)))
    exact ⟨c, htf.mem_toFinset.mpr hct, hpc⟩
  choose c hc_mem hpc using hcoord
  refine Set.mem_iUnion₂.mpr ⟨c, by simpa [Tfin] using Fintype.mem_piFinset.mpr hc_mem, ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  exact hpc

/-- Equivalence between Condition (DS) with precompact sections and Condition (B) on `A - A` with
precompact total evaluation range `A(X)` for a nonempty subset `A ⊆ B(X, E)`. -/
theorem conditionDS_and_sections_iff_conditionB_sub_and_totalSection
    {A : Set (lp (fun _ : X ↦ E) ∞)} (hA : A.Nonempty) :
    (SatisfiesConditionDS A ∧ ∀ x : X, TotallyBounded (evalSection A x)) ↔
      (SatisfiesConditionB (A - A) ∧ TotallyBounded (totalSection A)) := by
  constructor
  · rintro ⟨hDS, hsec⟩
    refine ⟨hDS.sub.satisfiesConditionB, Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, U, hne, hcov, hosc⟩ := hDS (ε / 2) (half_pos hε)
    let pt : Fin N → X := fun i ↦ (hne i).some
    have hpt : ∀ i : Fin N, pt i ∈ U i := fun i ↦ (hne i).some_mem
    choose S hSf hSsub using fun i : Fin N ↦
      Metric.totallyBounded_iff.mp (hsec (pt i)) (ε / 2) (half_pos hε)
    refine ⟨⋃ i : Fin N, S i, Set.finite_iUnion hSf, fun v hv ↦ ?_⟩
    obtain ⟨x, f, hfA, rfl⟩ := mem_totalSection.mp hv
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
    obtain ⟨e, heS, hdist_e⟩ := Set.mem_iUnion₂.mp (hSsub i ⟨f, hfA, rfl⟩)
    refine Set.mem_iUnion₂.mpr ⟨e, Set.mem_iUnion.mpr ⟨i, heS⟩, ?_⟩
    rw [Metric.mem_ball] at hdist_e ⊢
    calc
      dist (f x) e ≤ dist (f x) (f (pt i)) + dist (f (pt i)) e := dist_triangle _ _ _
      _ = ‖f x - f (pt i)‖ + dist (f (pt i)) e := by rw [dist_eq_norm]
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (hosc i x hxi (pt i) (hpt i) f hfA) hdist_e
      _ = ε := add_halves ε
  · rintro ⟨hB, htot⟩
    have hsec : ∀ x : X, TotallyBounded (evalSection A x) :=
      fun x ↦ htot.subset (evalSection_subset_totalSection A x)
    refine ⟨satisfiesConditionDS_iff_exists_cover A |>.mpr fun ε hε ↦ ?_, hsec⟩
    have hAtb : TotallyBounded A := (totallyBounded_bxe_iff hA).mpr ⟨hB, hsec⟩
    obtain ⟨t, ht_sub_A, htf, htsub⟩ :=
      Metric.finite_approx_of_totallyBounded hAtb (ε / 3) (by positivity)
    classical
    let F := htf.toFinset
    let eqF : F ≃ Fin F.card := F.equivFin
    let gfn : Fin F.card → lp (fun _ : X ↦ E) ∞ := fun l ↦ (eqF.symm l).1
    have hgfn_A : ∀ l : Fin F.card, gfn l ∈ A :=
      fun l ↦ ht_sub_A (htf.mem_toFinset.mp (eqF.symm l).2)
    let G : X → Fin F.card → E := fun x l ↦ gfn l x
    have hG_mem : ∀ x : X, G x ∈ Set.pi Set.univ (fun _ : Fin F.card ↦ totalSection A) :=
      fun x l _ ↦ mem_totalSection.mpr ⟨x, gfn l, hgfn_A l, rfl⟩
    obtain ⟨S, hSf, hSsub⟩ :=
      Metric.totallyBounded_iff.mp (totallyBounded_univ_pi_const htot) (ε / 6) (by positivity)
    let Sfin := hSf.toFinset
    let eqS : Sfin ≃ Fin Sfin.card := Sfin.equivFin
    let U : Fin Sfin.card → Set X := fun i ↦ G ⁻¹' Metric.ball (eqS.symm i).1 (ε / 6)
    refine ⟨Sfin.card, U, Set.eq_univ_iff_forall.mpr fun x ↦ ?_, ?_⟩
    · obtain ⟨c, hcS, hxc⟩ := Set.mem_iUnion₂.mp (hSsub (hG_mem x))
      exact Set.mem_iUnion.mpr ⟨eqS ⟨c, hSf.mem_toFinset.mpr hcS⟩, by simpa [U] using hxc⟩
    · intro i x hx y hy f hfA
      change ‖f x - f y‖ ≤ ε
      obtain ⟨w, hwt, hfw⟩ := Set.mem_iUnion₂.mp (htsub hfA)
      rw [Metric.mem_ball, dist_eq_norm] at hfw
      let l : Fin F.card := eqF ⟨w, htf.mem_toFinset.mpr hwt⟩
      have hgl : gfn l = w := by simp [gfn, l]
      have hfx : ‖f x - w x‖ ≤ ε / 3 :=
        (lp.norm_apply_le_norm ENNReal.top_ne_zero (f - w) x).trans hfw.le
      have hfy : ‖w y - f y‖ ≤ ε / 3 := by
        rw [norm_sub_rev]
        exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (f - w) y).trans hfw.le
      have hx' : dist (G x) (eqS.symm i).1 < ε / 6 := hx
      have hy' : dist (G y) (eqS.symm i).1 < ε / 6 := hy
      have hxyG : dist (G x) (G y) < ε / 3 :=
        (dist_triangle_right _ _ (eqS.symm i).1).trans_lt (by linarith)
      have hwxy : ‖w x - w y‖ ≤ ε / 3 := by
        rw [← dist_eq_norm, ← hgl]
        exact (dist_le_pi_dist (G x) (G y) l).trans hxyG.le
      calc
        ‖f x - f y‖ = ‖(f x - w x) + (w x - w y) + (w y - f y)‖ := by abel_nf
        _ ≤ ‖f x - w x‖ + ‖w x - w y‖ + ‖w y - f y‖ := norm_add₃_le
        _ ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add (add_le_add hfx hwxy) hfy
        _ = ε := by ring

private theorem isBounded_totalSection_of_isBounded_lp
    {A : Set (lp (fun _ : X ↦ E) ∞)} (hAbdd : Bornology.IsBounded A) :
    Bornology.IsBounded (totalSection A) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : lp (fun _ : X ↦ E) ∞)).mp hAbdd
  refine (Metric.isBounded_iff_subset_closedBall (0 : E)).mpr ⟨R, fun e he ↦ ?_⟩
  obtain ⟨x, f, hfA, rfl⟩ := mem_totalSection.mp he
  have hfR : ‖f‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hfA
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (lp.norm_apply_le_norm ENNReal.top_ne_zero f x).trans hfR

/-- Finite-dimensional Dunford–Schwartz criterion in `B(X, E)`: when `E` is finite-dimensional
over `𝕜` (`ℝ` or `ℂ`), a nonempty subset `A` of `B(X, E)` is relatively compact if and only if
`A` is bounded and satisfies Condition (DS). -/
theorem isCompact_closure_bxe_finiteDimensional_iff
    {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {A : Set (lp (fun _ : X ↦ E) ∞)} (hA : A.Nonempty) :
    IsCompact (closure A) ↔ Bornology.IsBounded A ∧ SatisfiesConditionDS A := by
  have _ : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  rw [isCompact_closure_bxe_iff hA]
  constructor
  · rintro ⟨hB, hsec⟩
    have hAbdd : Bornology.IsBounded A := ((totallyBounded_bxe_iff hA).mpr ⟨hB, hsec⟩).isBounded
    have htot_tb : TotallyBounded (totalSection A) := totallyBounded_closure.mp
      (isBounded_totalSection_of_isBounded_lp hAbdd).isCompact_closure.totallyBounded
    exact ⟨hAbdd,
      ((conditionDS_and_sections_iff_conditionB_sub_and_totalSection hA).mpr ⟨hB, htot_tb⟩).1⟩
  · rintro ⟨hAbdd, hDS⟩
    have htot_tb : TotallyBounded (totalSection A) := totallyBounded_closure.mp
      (isBounded_totalSection_of_isBounded_lp hAbdd).isCompact_closure.totallyBounded
    exact ⟨hDS.sub.satisfiesConditionB,
      fun x ↦ htot_tb.subset (evalSection_subset_totalSection A x)⟩

/-- Concrete specialization of the finite-dimensional `B(X, E)` relative compactness criterion to
`E = Fin n → 𝕜` (`𝕜^n` with supremum norm). -/
theorem isCompact_closure_bxe_pi_iff
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Set (lp (fun _ : X ↦ Fin n → 𝕜) ∞)} (hA : A.Nonempty) :
    IsCompact (closure A) ↔ Bornology.IsBounded A ∧ SatisfiesConditionDS A :=
  isCompact_closure_bxe_finiteDimensional_iff (𝕜 := 𝕜) hA

/-- Concrete specialization of the finite-dimensional `B(X, E)` relative compactness criterion to
`EuclideanSpace 𝕜 (Fin n)` (`𝕜^n` with Euclidean norm). -/
theorem isCompact_closure_bxe_euclideanSpace_iff
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Set (lp (fun _ : X ↦ EuclideanSpace 𝕜 (Fin n)) ∞)} (hA : A.Nonempty) :
    IsCompact (closure A) ↔ Bornology.IsBounded A ∧ SatisfiesConditionDS A :=
  isCompact_closure_bxe_finiteDimensional_iff (𝕜 := 𝕜) hA

end BoundedFunctions

/-! ### Compactness criteria and Arzelà–Ascoli in $C(X, E)$ -/

section ContinuousFunctions

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]

/-- Canonical isometric additive-group embedding of `C(X, E)` (`X →ᵇ E`) into `B(X, E)`
(`lp (fun _ : X ↦ E) ∞`). -/
def bcfToLp : (X →ᵇ E) →+ lp (fun _ : X ↦ E) ∞ where
  toFun f := ⟨⇑f, memℓp_infty ⟨‖f‖, by rintro _ ⟨x, rfl⟩; exact f.norm_coe_le_norm x⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem bcfToLp_apply (f : X →ᵇ E) (x : X) : bcfToLp f x = f x :=
  rfl

@[simp]
theorem coe_bcfToLp (f : X →ᵇ E) : (bcfToLp f : X → E) = ⇑f :=
  rfl

/-- The canonical inclusion `bcfToLp : (X →ᵇ E) →+ lp (fun _ : X ↦ E) ∞` is an isometry. -/
theorem isometry_bcfToLp : Isometry (bcfToLp (X := X) (E := E)) := by
  refine AddMonoidHomClass.isometry_of_norm bcfToLp fun f ↦ le_antisymm ?_ ?_
  · exact lp.norm_le_of_forall_le (norm_nonneg f) fun x ↦ f.norm_coe_le_norm x
  · exact (BoundedContinuousFunction.norm_le (norm_nonneg (bcfToLp f))).mpr fun x ↦
      lp.norm_apply_le_norm ENNReal.top_ne_zero (bcfToLp f) x

@[simp]
theorem norm_bcfToLp (f : X →ᵇ E) : ‖bcfToLp f‖ = ‖f‖ :=
  isometry_bcfToLp.norm_map_of_map_zero (map_zero bcfToLp) f

/-- Open-cover variant of Condition (B) on a topological space `X`. -/
def SatisfiesConditionBOpen {F : Type*} [CoeFun F (fun _ ↦ X → E)] (A : Set F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set X),
    (∀ i, IsOpen (U i)) ∧ (⋃ i, U i) = Set.univ ∧
      ∀ i : Fin N, ∀ x ∈ U i, ∀ y ∈ U i, ∀ f ∈ A, |‖f x‖ - ‖f y‖| ≤ ε

/-- Unfolding characterization of `SatisfiesConditionBOpen`. -/
theorem satisfiesConditionBOpen_def {F : Type*} [CoeFun F (fun _ ↦ X → E)] (A : Set F) :
    SatisfiesConditionBOpen A ↔
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set X),
        (∀ i, IsOpen (U i)) ∧ (⋃ i, U i) = Set.univ ∧
          ∀ i : Fin N, ∀ x ∈ U i, ∀ y ∈ U i, ∀ f ∈ A, |‖f x‖ - ‖f y‖| ≤ ε :=
  Iff.rfl

/-- Closed-cover variant of Condition (B) on a topological space `X`. -/
def SatisfiesConditionBClosed {F : Type*} [CoeFun F (fun _ ↦ X → E)] (A : Set F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set X),
    (∀ i, IsClosed (U i)) ∧ (⋃ i, U i) = Set.univ ∧
      ∀ i : Fin N, ∀ x ∈ U i, ∀ y ∈ U i, ∀ f ∈ A, |‖f x‖ - ‖f y‖| ≤ ε

/-- Unfolding characterization of `SatisfiesConditionBClosed`. -/
theorem satisfiesConditionBClosed_def {F : Type*} [CoeFun F (fun _ ↦ X → E)] (A : Set F) :
    SatisfiesConditionBClosed A ↔
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set X),
        (∀ i, IsClosed (U i)) ∧ (⋃ i, U i) = Set.univ ∧
          ∀ i : Fin N, ∀ x ∈ U i, ∀ y ∈ U i, ∀ f ∈ A, |‖f x‖ - ‖f y‖| ≤ ε :=
  Iff.rfl

/-- Open-cover variant of Condition (DS) on a topological space `X`. -/
def SatisfiesConditionDSOpen {F : Type*} [CoeFun F (fun _ ↦ X → E)] (A : Set F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set X),
    (∀ i, IsOpen (U i)) ∧ (∀ i, (U i).Nonempty) ∧ (⋃ i, U i) = Set.univ ∧
      ∀ i : Fin N, ∀ x ∈ U i, ∀ y ∈ U i, ∀ f ∈ A, ‖f x - f y‖ ≤ ε

/-- Unfolding characterization of `SatisfiesConditionDSOpen`. -/
theorem satisfiesConditionDSOpen_def {F : Type*} [CoeFun F (fun _ ↦ X → E)] (A : Set F) :
    SatisfiesConditionDSOpen A ↔
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set X),
        (∀ i, IsOpen (U i)) ∧ (∀ i, (U i).Nonempty) ∧ (⋃ i, U i) = Set.univ ∧
          ∀ i : Fin N, ∀ x ∈ U i, ∀ y ∈ U i, ∀ f ∈ A, ‖f x - f y‖ ≤ ε :=
  Iff.rfl

/-- Closed-cover variant of Condition (DS) on a topological space `X`. -/
def SatisfiesConditionDSClosed {F : Type*} [CoeFun F (fun _ ↦ X → E)] (A : Set F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set X),
    (∀ i, IsClosed (U i)) ∧ (∀ i, (U i).Nonempty) ∧ (⋃ i, U i) = Set.univ ∧
      ∀ i : Fin N, ∀ x ∈ U i, ∀ y ∈ U i, ∀ f ∈ A, ‖f x - f y‖ ≤ ε

/-- Unfolding characterization of `SatisfiesConditionDSClosed`. -/
theorem satisfiesConditionDSClosed_def {F : Type*} [CoeFun F (fun _ ↦ X → E)] (A : Set F) :
    SatisfiesConditionDSClosed A ↔
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (U : Fin N → Set X),
        (∀ i, IsClosed (U i)) ∧ (∀ i, (U i).Nonempty) ∧ (⋃ i, U i) = Set.univ ∧
          ∀ i : Fin N, ∀ x ∈ U i, ∀ y ∈ U i, ∀ f ∈ A, ‖f x - f y‖ ≤ ε :=
  Iff.rfl

private theorem coeFun_bcfToLp (f : X →ᵇ E) :
    (CoeFun.coe (bcfToLp f) : X → E) = CoeFun.coe f :=
  rfl

private theorem evalSection_image_bcfToLp (A : Set (X →ᵇ E)) (x : X) :
    evalSection (bcfToLp '' A) x = evalSection A x := by
  ext
  simp [coeFun_bcfToLp]

private theorem totalSection_image_bcfToLp (A : Set (X →ᵇ E)) :
    totalSection (bcfToLp '' A) = totalSection A := by
  ext
  simp [coeFun_bcfToLp]

private theorem sub_image_bcfToLp (A : Set (X →ᵇ E)) :
    bcfToLp '' A - bcfToLp '' A = bcfToLp '' (A - A) :=
  (Set.image_sub (bcfToLp (X := X) (E := E))).symm

private theorem satisfiesConditionB_image_bcfToLp_iff (B : Set (X →ᵇ E)) :
    SatisfiesConditionB (bcfToLp '' B) ↔ SatisfiesConditionB B := by
  simp [SatisfiesConditionB, coeFun_bcfToLp]

private theorem satisfiesConditionDS_image_bcfToLp_iff (B : Set (X →ᵇ E)) :
    SatisfiesConditionDS (bcfToLp '' B) ↔ SatisfiesConditionDS B := by
  simp [SatisfiesConditionDS, coeFun_bcfToLp]

/-- Precompactness criterion in `C(X, E)`: on any topological space `X`, a nonempty subset `A` of
`C(X, E)` is precompact if and only if `A - A` satisfies Condition (B) and every evaluation section
`A(x)` is precompact in `E`. -/
theorem totallyBounded_cxe_iff {A : Set (X →ᵇ E)} (hA : A.Nonempty) :
    TotallyBounded A ↔
      SatisfiesConditionB (A - A) ∧ ∀ x : X, TotallyBounded (evalSection A x) := by
  rw [← totallyBounded_image_iff isometry_bcfToLp.isUniformInducing,
    totallyBounded_bxe_iff (hA.image bcfToLp), sub_image_bcfToLp,
    satisfiesConditionB_image_bcfToLp_iff]
  simp_rw [evalSection_image_bcfToLp]

private theorem open_cover_of_closed_cover {N : ℕ} {F : Fin N → Set X}
    (hFcl : ∀ i, IsClosed (F i)) (hFcov : (⋃ i, F i) = Set.univ) :
    ∃ (M : ℕ) (W : Fin M → Set X),
      (∀ k, IsOpen (W k)) ∧ (∀ k, (W k).Nonempty) ∧ (⋃ k, W k) = Set.univ ∧
        ∀ k : Fin M, ∃ z : X, ∀ x ∈ W k, ∃ i : Fin N, x ∈ F i ∧ z ∈ F i := by
  classical
  let W₀ : Finset (Fin N) → Set X := fun S ↦ (⋃ j ∈ Sᶜ, F j)ᶜ
  have hW₀_open : ∀ S : Finset (Fin N), IsOpen (W₀ S) :=
    fun S ↦ (Sᶜ.finite_toSet.isClosed_biUnion fun j _ ↦ hFcl j).isOpen_compl
  let Sub := {S : Finset (Fin N) // ∃ z : X, ∀ j : Fin N, j ∈ S ↔ z ∈ F j}
  let eqv : Sub ≃ Fin (Fintype.card Sub) := Fintype.equivFin Sub
  have hz_mem : ∀ (S : Finset (Fin N)) (z : X),
      (∀ j : Fin N, j ∈ S ↔ z ∈ F j) → z ∈ W₀ S := fun S z hzS hz_bad ↦ by
    rcases Set.mem_iUnion₂.mp hz_bad with ⟨j, hjSc, hzj⟩
    exact Finset.mem_compl.mp hjSc ((hzS j).mpr hzj)
  refine ⟨Fintype.card Sub, fun k ↦ W₀ (eqv.symm k).1, fun k ↦ hW₀_open _, ?_, ?_, ?_⟩
  · intro k
    obtain ⟨z, hzS⟩ := (eqv.symm k).2
    exact ⟨z, hz_mem _ z hzS⟩
  · refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
    let Sz : Finset (Fin N) := Finset.univ.filter (fun j ↦ z ∈ F j)
    have hzSz : ∀ j : Fin N, j ∈ Sz ↔ z ∈ F j := by simp [Sz]
    exact Set.mem_iUnion.mpr ⟨eqv ⟨Sz, ⟨z, hzSz⟩⟩, by simpa using hz_mem Sz z hzSz⟩
  · intro k
    obtain ⟨z, hzS⟩ := (eqv.symm k).2
    refine ⟨z, fun x hx ↦ ?_⟩
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hFcov.symm ▸ Set.mem_univ x)
    have hiS : i ∈ (eqv.symm k).1 := by
      by_contra hi_not
      exact hx (Set.mem_biUnion (Finset.mem_compl.mpr hi_not) hxi)
    exact ⟨i, hxi, (hzS i).mp hiS⟩

/-- For any subset `A ⊆ C(X, E)`, Condition (B) is equivalent to Condition (B) with closed
covering sets. -/
theorem satisfiesConditionB_cxe_iff_closed (A : Set (X →ᵇ E)) :
    SatisfiesConditionB A ↔ SatisfiesConditionBClosed A := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ let ⟨N, U, _, hcov, hosc⟩ := h ε hε; ⟨N, U, hcov, hosc⟩⟩
  obtain ⟨N, U, hcov, hosc⟩ := h ε hε
  refine ⟨N, fun i ↦ closure (U i), fun _ ↦ isClosed_closure,
    Set.eq_univ_iff_forall.mpr fun x ↦ ?_, fun i x hx y hy f hf ↦ ?_⟩
  · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
    exact Set.mem_iUnion.mpr ⟨i, subset_closure hxi⟩
  · have hcl : IsClosed {p : X × X | |‖f p.1‖ - ‖f p.2‖| ≤ ε} :=
      isClosed_le ((f.continuous.comp continuous_fst).norm.sub
        (f.continuous.comp continuous_snd).norm).abs continuous_const
    have hmem : (x, y) ∈ closure (U i ×ˢ U i) := by
      rw [closure_prod_eq]
      exact ⟨hx, hy⟩
    exact closure_minimal (s := U i ×ˢ U i) (fun p hp ↦ hosc i p.1 hp.1 p.2 hp.2 f hf) hcl hmem

/-- For any subset `A ⊆ C(X, E)`, Condition (B) is equivalent to Condition (B) with open covering
sets. -/
theorem satisfiesConditionB_cxe_iff_open (A : Set (X →ᵇ E)) :
    SatisfiesConditionB A ↔ SatisfiesConditionBOpen A := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ let ⟨N, U, _, hcov, hosc⟩ := h ε hε; ⟨N, U, hcov, hosc⟩⟩
  obtain ⟨N, F, hFcl, hFcov, hFosc⟩ :=
    (satisfiesConditionB_cxe_iff_closed A).mp h (ε / 2) (half_pos hε)
  obtain ⟨M, W, hWopen, _, hWcov, hstar⟩ := open_cover_of_closed_cover hFcl hFcov
  refine ⟨M, W, hWopen, hWcov, fun k x hx y hy f hf ↦ ?_⟩
  obtain ⟨z, hz⟩ := hstar k
  obtain ⟨ix, hxF, hzFx⟩ := hz x hx
  obtain ⟨iy, hyF, hzFy⟩ := hz y hy
  have hxz := hFosc ix x hxF z hzFx f hf
  have hzy := hFosc iy z hzFy y hyF f hf
  change |‖f x‖ - ‖f y‖| ≤ ε
  change |‖f x‖ - ‖f z‖| ≤ ε / 2 at hxz
  change |‖f z‖ - ‖f y‖| ≤ ε / 2 at hzy
  rw [abs_le] at hxz hzy ⊢
  constructor <;> linarith

/-- For any subset `A ⊆ C(X, E)`, Condition (DS) is equivalent to Condition (DS) with closed
covering sets. -/
theorem satisfiesConditionDS_cxe_iff_closed (A : Set (X →ᵇ E)) :
    SatisfiesConditionDS A ↔ SatisfiesConditionDSClosed A := by
  refine ⟨fun h ε hε ↦ ?_,
    fun h ε hε ↦ let ⟨N, U, _, hne, hcov, hosc⟩ := h ε hε; ⟨N, U, hne, hcov, hosc⟩⟩
  obtain ⟨N, U, hne, hcov, hosc⟩ := h ε hε
  refine ⟨N, fun i ↦ closure (U i), fun _ ↦ isClosed_closure,
    fun i ↦ (hne i).mono subset_closure, Set.eq_univ_iff_forall.mpr fun x ↦ ?_,
    fun i x hx y hy f hf ↦ ?_⟩
  · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
    exact Set.mem_iUnion.mpr ⟨i, subset_closure hxi⟩
  · have hcl : IsClosed {p : X × X | ‖f p.1 - f p.2‖ ≤ ε} :=
      isClosed_le ((f.continuous.comp continuous_fst).sub
        (f.continuous.comp continuous_snd)).norm continuous_const
    have hmem : (x, y) ∈ closure (U i ×ˢ U i) := by
      rw [closure_prod_eq]
      exact ⟨hx, hy⟩
    exact closure_minimal (s := U i ×ˢ U i) (fun p hp ↦ hosc i p.1 hp.1 p.2 hp.2 f hf) hcl hmem

/-- For any subset `A ⊆ C(X, E)`, Condition (DS) is equivalent to Condition (DS) with open covering
sets. -/
theorem satisfiesConditionDS_cxe_iff_open (A : Set (X →ᵇ E)) :
    SatisfiesConditionDS A ↔ SatisfiesConditionDSOpen A := by
  refine ⟨fun h ε hε ↦ ?_,
    fun h ε hε ↦ let ⟨N, U, _, hne, hcov, hosc⟩ := h ε hε; ⟨N, U, hne, hcov, hosc⟩⟩
  obtain ⟨N, F, hFcl, _, hFcov, hFosc⟩ :=
    (satisfiesConditionDS_cxe_iff_closed A).mp h (ε / 2) (half_pos hε)
  obtain ⟨M, W, hWopen, hWne, hWcov, hstar⟩ := open_cover_of_closed_cover hFcl hFcov
  refine ⟨M, W, hWopen, hWne, hWcov, fun k x hx y hy f hf ↦ ?_⟩
  obtain ⟨z, hz⟩ := hstar k
  obtain ⟨ix, hxF, hzFx⟩ := hz x hx
  obtain ⟨iy, hyF, hzFy⟩ := hz y hy
  change ‖f x - f y‖ ≤ ε
  calc
    ‖f x - f y‖ = ‖(f x - f z) + (f z - f y)‖ := by abel_nf
    _ ≤ ‖f x - f z‖ + ‖f z - f y‖ := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hFosc ix x hxF z hzFx f hf) (hFosc iy z hzFy y hyF f hf)
    _ = ε := add_halves ε

/-- On a compact topological space `X`, for any nonempty `A ⊆ C(X, E)` with precompact pointwise
sections, Condition (DS) on `A` is equivalent to Condition (B) on `A - A`. -/
theorem satisfiesConditionDS_cxe_iff_conditionB_sub [CompactSpace X]
    {A : Set (X →ᵇ E)} (hA : A.Nonempty)
    (hsec : ∀ x : X, TotallyBounded (evalSection A x)) :
    SatisfiesConditionDS A ↔ SatisfiesConditionB (A - A) := by
  refine ⟨fun hDS ↦ hDS.sub_bcf.satisfiesConditionB, fun hB ↦ ?_⟩
  have hAtb : TotallyBounded A := (totallyBounded_cxe_iff hA).mpr ⟨hB, hsec⟩
  have htot : TotallyBounded (totalSection A) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨t, _, htf, htsub⟩ :=
      Metric.finite_approx_of_totallyBounded hAtb (ε / 2) (half_pos hε)
    have hK_tb : TotallyBounded (⋃ g ∈ t, Set.range (g : X → E)) :=
      (totallyBounded_biUnion htf).mpr fun g _ ↦ (isCompact_range g.continuous).totallyBounded
    obtain ⟨S, hSf, hSsub⟩ := Metric.totallyBounded_iff.mp hK_tb (ε / 2) (half_pos hε)
    refine ⟨S, hSf, fun v hv ↦ ?_⟩
    obtain ⟨x, f, hfA, rfl⟩ := mem_totalSection.mp hv
    obtain ⟨g, hgt, hfg⟩ := Set.mem_iUnion₂.mp (htsub hfA)
    obtain ⟨e, heS, hge⟩ := Set.mem_iUnion₂.mp (hSsub (Set.mem_biUnion hgt ⟨x, rfl⟩))
    refine Set.mem_iUnion₂.mpr ⟨e, heS, ?_⟩
    rw [Metric.mem_ball] at hfg hge ⊢
    have hfg_x : dist (f x) (g x) < ε / 2 :=
      (f.dist_coe_le_dist x).trans_lt hfg
    calc
      dist (f x) e ≤ dist (f x) (g x) + dist (g x) e := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hfg_x hge
      _ = ε := add_halves ε
  have hB_lp : SatisfiesConditionB (bcfToLp '' A - bcfToLp '' A) := by
    rwa [sub_image_bcfToLp, satisfiesConditionB_image_bcfToLp_iff]
  have htot_lp : TotallyBounded (totalSection (bcfToLp '' A)) := by
    rwa [totalSection_image_bcfToLp]
  exact (satisfiesConditionDS_image_bcfToLp_iff A).mp
    ((conditionDS_and_sections_iff_conditionB_sub_and_totalSection (hA.image bcfToLp)).mpr
      ⟨hB_lp, htot_lp⟩).1

/-- Precompactness criterion in `C(X, E)` for finite-dimensional target spaces `E` over `𝕜`
(`ℝ` or `ℂ`) and arbitrary topological spaces `X`. -/
theorem totallyBounded_cxe_finiteDimensional_iff
    {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {A : Set (X →ᵇ E)} (hA : A.Nonempty) :
    TotallyBounded A ↔
      SatisfiesConditionDS A ∧ ∀ x : X, TotallyBounded (evalSection A x) := by
  have _ : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  rw [totallyBounded_cxe_iff hA]
  refine ⟨fun ⟨hB, hsec⟩ ↦ ?_, fun ⟨hDS, hsec⟩ ↦ ⟨hDS.sub_bcf.satisfiesConditionB, hsec⟩⟩
  have hAtb : TotallyBounded A := (totallyBounded_cxe_iff hA).mpr ⟨hB, hsec⟩
  have hlp_bdd : Bornology.IsBounded (bcfToLp '' A) :=
    ((totallyBounded_image_iff isometry_bcfToLp.isUniformInducing).mpr hAtb).isBounded
  have htot_tb : TotallyBounded (totalSection (bcfToLp '' A)) :=
    totallyBounded_closure.mp
      (isBounded_totalSection_of_isBounded_lp hlp_bdd).isCompact_closure.totallyBounded
  have hB_lp : SatisfiesConditionB (bcfToLp '' A - bcfToLp '' A) := by
    rwa [sub_image_bcfToLp, satisfiesConditionB_image_bcfToLp_iff]
  exact ⟨(satisfiesConditionDS_image_bcfToLp_iff A).mp
    ((conditionDS_and_sections_iff_conditionB_sub_and_totalSection (hA.image bcfToLp)).mpr
      ⟨hB_lp, htot_tb⟩).1, hsec⟩

/-- Concrete specialization of the finite-dimensional `C(X, E)` precompactness criterion to
`Fin n → 𝕜`. -/
theorem totallyBounded_cxe_pi_iff
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Set (X →ᵇ (Fin n → 𝕜))} (hA : A.Nonempty) :
    TotallyBounded A ↔
      SatisfiesConditionDS A ∧ ∀ x : X, TotallyBounded (evalSection A x) :=
  totallyBounded_cxe_finiteDimensional_iff (𝕜 := 𝕜) hA

/-- Concrete specialization of the finite-dimensional `C(X, E)` precompactness criterion to
`EuclideanSpace 𝕜 (Fin n)`. -/
theorem totallyBounded_cxe_euclideanSpace_iff
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Set (X →ᵇ EuclideanSpace 𝕜 (Fin n))} (hA : A.Nonempty) :
    TotallyBounded A ↔
      SatisfiesConditionDS A ∧ ∀ x : X, TotallyBounded (evalSection A x) :=
  totallyBounded_cxe_finiteDimensional_iff (𝕜 := 𝕜) hA

/-- In finite-dimensional target spaces `E`, precompactness of the evaluation sections `A(x)` in
`C(X, E)` can be equivalently replaced by their norm boundedness. -/
theorem totallyBounded_cxe_finiteDimensional_iff_bounded_sections
    {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {A : Set (X →ᵇ E)} (hA : A.Nonempty) :
    TotallyBounded A ↔
      SatisfiesConditionDS A ∧ ∀ x : X, Bornology.IsBounded (evalSection A x) := by
  have _ : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  rw [totallyBounded_cxe_finiteDimensional_iff (𝕜 := 𝕜) hA]
  refine and_congr_right' (forall_congr' fun _ ↦ ⟨fun h ↦ h.isBounded, ?_⟩)
  exact fun hbdd ↦ totallyBounded_closure.mp hbdd.isCompact_closure.totallyBounded

/-- In finite-dimensional target spaces `E`, precompactness in `C(X, E)` is equivalent to
Condition (DS) together with norm boundedness of `A`. -/
theorem totallyBounded_cxe_finiteDimensional_iff_isBounded
    {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {A : Set (X →ᵇ E)} (hA : A.Nonempty) :
    TotallyBounded A ↔ SatisfiesConditionDS A ∧ Bornology.IsBounded A := by
  refine ⟨fun hAtb ↦
      ⟨((totallyBounded_cxe_finiteDimensional_iff (𝕜 := 𝕜) hA).mp hAtb).1, hAtb.isBounded⟩,
    fun ⟨hDS, hAbdd⟩ ↦
      (totallyBounded_cxe_finiteDimensional_iff_bounded_sections (𝕜 := 𝕜) hA).mpr ⟨hDS, fun x ↦ ?_⟩⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : X →ᵇ E)).mp hAbdd
  refine (Metric.isBounded_iff_subset_closedBall (0 : E)).mpr ⟨R, fun e he ↦ ?_⟩
  obtain ⟨f, hfA, rfl⟩ := mem_evalSection.mp he
  have hfR : ‖f‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hfA
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (f.norm_coe_le_norm x).trans hfR

/-- Specialization of `totallyBounded_cxe_finiteDimensional_iff_bounded_sections` to `Fin n → 𝕜`. -/
theorem totallyBounded_cxe_pi_iff_bounded_sections
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Set (X →ᵇ (Fin n → 𝕜))} (hA : A.Nonempty) :
    TotallyBounded A ↔
      SatisfiesConditionDS A ∧ ∀ x : X, Bornology.IsBounded (evalSection A x) :=
  totallyBounded_cxe_finiteDimensional_iff_bounded_sections (𝕜 := 𝕜) hA

/-- Specialization of `totallyBounded_cxe_finiteDimensional_iff_isBounded` to `Fin n → 𝕜`. -/
theorem totallyBounded_cxe_pi_iff_isBounded
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Set (X →ᵇ (Fin n → 𝕜))} (hA : A.Nonempty) :
    TotallyBounded A ↔ SatisfiesConditionDS A ∧ Bornology.IsBounded A :=
  totallyBounded_cxe_finiteDimensional_iff_isBounded (𝕜 := 𝕜) hA

/-- Precompactness criterion in `C(X, E)` for compact topological spaces `X` and arbitrary normed
target spaces `E`. -/
theorem totallyBounded_cxe_compactSpace_iff [CompactSpace X]
    {A : Set (X →ᵇ E)} (hA : A.Nonempty) :
    TotallyBounded A ↔
      SatisfiesConditionDS A ∧ ∀ x : X, TotallyBounded (evalSection A x) := by
  rw [totallyBounded_cxe_iff hA]
  exact ⟨fun ⟨hB, hsec⟩ ↦ ⟨(satisfiesConditionDS_cxe_iff_conditionB_sub hA hsec).mpr hB, hsec⟩,
    fun ⟨hDS, hsec⟩ ↦ ⟨(satisfiesConditionDS_cxe_iff_conditionB_sub hA hsec).mp hDS, hsec⟩⟩

end ContinuousFunctions

section ArzelaAscoli

/-- Metric uniform equicontinuity of a family `A` of functions: for every `ε > 0` there exists
`δ > 0` such that `dist x y ≤ δ` implies `‖f x - f y‖ ≤ ε` for all `f ∈ A`. -/
def IsMetricEquicontinuous {X E F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    [CoeFun F (fun _ ↦ X → E)] (A : Set F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x y : X, dist x y ≤ δ → ∀ f ∈ A, ‖f x - f y‖ ≤ ε

/-- Unfolding characterization of `IsMetricEquicontinuous`. -/
theorem isMetricEquicontinuous_def {X E F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    [CoeFun F (fun _ ↦ X → E)] (A : Set F) :
    IsMetricEquicontinuous A ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x y : X, dist x y ≤ δ → ∀ f ∈ A, ‖f x - f y‖ ≤ ε :=
  Iff.rfl

/-- `IsMetricEquicontinuous` is equivalent to `UniformEquicontinuous` on any pseudometric domain. -/
theorem isMetricEquicontinuous_iff_uniformEquicontinuous {X E F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [CoeFun F (fun _ ↦ X → E)] (A : Set F) :
    IsMetricEquicontinuous A ↔ UniformEquicontinuous (fun f : ↥A ↦ (f.1 : X → E)) := by
  rw [Metric.uniformEquicontinuous_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hosc⟩ := h (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun x y hxy f ↦ ?_⟩
    rw [dist_eq_norm]
    exact (hosc x y hxy.le f.1 f.2).trans_lt (half_lt_self hε)
  · intro h ε hε
    obtain ⟨δ₀, hδ₀, hosc⟩ := h ε hε
    refine ⟨δ₀ / 2, half_pos hδ₀, fun x y hxy f hf ↦ ?_⟩
    have hdf : dist (f x) (f y) < ε := hosc x y (hxy.trans_lt (half_lt_self hδ₀)) ⟨f, hf⟩
    rw [dist_eq_norm] at hdf
    exact hdf.le

/-- On a compact pseudometric space `X`, `IsMetricEquicontinuous A` for `A ⊆ C(X, E)` coincides
with pointwise `Equicontinuous ((↑) : A → X → E)`. -/
theorem isMetricEquicontinuous_cxe_iff_equicontinuous {X E : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [NormedAddCommGroup E] (A : Set (X →ᵇ E)) :
    IsMetricEquicontinuous A ↔ Equicontinuous ((↑) : A → X → E) := by
  rw [isMetricEquicontinuous_iff_uniformEquicontinuous,
    uniformEquicontinuous_iff_uniformContinuous, equicontinuous_iff_continuous]
  exact ⟨fun h ↦ h.continuous, CompactSpace.uniformContinuous_of_continuous⟩

/-- On a compact metric space `X`, `IsMetricEquicontinuous A` is equivalent to Condition (DS) for
any subset `A ⊆ C(X, E)`. -/
theorem isMetricEquicontinuous_cxe_iff_conditionDS {X E : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup E] (A : Set (X →ᵇ E)) :
    IsMetricEquicontinuous A ↔ SatisfiesConditionDS A := by
  constructor
  · intro heq
    rw [satisfiesConditionDS_iff_exists_cover]
    intro ε hε
    obtain ⟨δ, hδ, hosc⟩ := heq ε hε
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
      (fun z : X ↦ Metric.ball z (δ / 2)) (fun _ ↦ Metric.isOpen_ball)
      (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (half_pos hδ)⟩)
    classical
    let eqs : s ≃ Fin s.card := s.equivFin
    refine ⟨s.card, fun i ↦ Metric.ball (eqs.symm i).1 (δ / 2),
      Set.eq_univ_iff_forall.mpr fun x ↦ ?_, fun i x hx y hy f hf ↦ ?_⟩
    · obtain ⟨z, hzs, hxz⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
      exact Set.mem_iUnion.mpr ⟨eqs ⟨z, hzs⟩, by simpa using hxz⟩
    · exact hosc x y
        ((dist_triangle_right _ _ (eqs.symm i).1).trans (by linarith [hx.out, hy.out])) f hf
  · intro hDS ε hε
    obtain ⟨N, U, hUopen, _, hUcov, hUosc⟩ :=
      (satisfiesConditionDS_cxe_iff_open A).mp hDS ε hε
    have hball : ∀ z : X, ∃ (i : Fin N) (r : ℝ), 0 < r ∧ Metric.ball z r ⊆ U i := fun z ↦ by
      obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp (hUcov.symm ▸ Set.mem_univ z)
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (hUopen i) z hzi
      exact ⟨i, r, hr, hsub⟩
    choose idx rad hrad_pos hrad_sub using hball
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
      (fun z : X ↦ Metric.ball z (rad z / 2)) (fun _ ↦ Metric.isOpen_ball)
      (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (half_pos (hrad_pos z))⟩)
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · refine ⟨1, zero_lt_one, fun x _ _ _ _ ↦ ?_⟩
      have hx := hs (Set.mem_univ x)
      simp at hx
    · let rmin : ℝ := s.inf' hsne rad
      have hrmin_pos : 0 < rmin := (Finset.lt_inf'_iff hsne).mpr fun z _ ↦ hrad_pos z
      refine ⟨rmin / 2, half_pos hrmin_pos, fun x y hxy f hf ↦ ?_⟩
      obtain ⟨z, hzs, hxz⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
      rw [Metric.mem_ball] at hxz
      have hrmin_le : rmin ≤ rad z := Finset.inf'_le rad hzs
      have hx_in : x ∈ U (idx z) :=
        hrad_sub z (Metric.mem_ball.mpr (hxz.trans (half_lt_self (hrad_pos z))))
      have hy_in : y ∈ U (idx z) := hrad_sub z <| Metric.mem_ball.mpr <|
        calc
          dist y z ≤ dist x y + dist x z := dist_comm y x ▸ dist_triangle y x z
          _ < rmin / 2 + rad z / 2 := add_lt_add_of_le_of_lt hxy hxz
          _ ≤ rad z := by linarith
      exact hUosc (idx z) x hx_in y hy_in f hf

/-- Arzelà–Ascoli precompactness criterion in `C(X, E)`: on a compact metric space `X`, a nonempty
subset `A` of `C(X, E)` is precompact if and only if `A` is equicontinuous and every section `A(x)`
is precompact in `E`. -/
theorem totallyBounded_cxe_compactMetric_iff {X E : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup E] {A : Set (X →ᵇ E)} (hA : A.Nonempty) :
    TotallyBounded A ↔
      IsMetricEquicontinuous A ∧ ∀ x : X, TotallyBounded (evalSection A x) := by
  rw [totallyBounded_cxe_compactSpace_iff hA, isMetricEquicontinuous_cxe_iff_conditionDS]

/-- Arzelà–Ascoli precompactness criterion in `C(X, E)` phrased in terms of Mathlib's
`Equicontinuous ((↑) : A → X → E)`. -/
theorem totallyBounded_cxe_compactMetric_iff_equicontinuous {X E : Type*} [MetricSpace X]
    [CompactSpace X] [NormedAddCommGroup E] {A : Set (X →ᵇ E)} (hA : A.Nonempty) :
    TotallyBounded A ↔
      Equicontinuous ((↑) : A → X → E) ∧ ∀ x : X, TotallyBounded (evalSection A x) := by
  rw [totallyBounded_cxe_compactMetric_iff hA, isMetricEquicontinuous_cxe_iff_equicontinuous]

end ArzelaAscoli

end Papers.arxiv_2205_04543
