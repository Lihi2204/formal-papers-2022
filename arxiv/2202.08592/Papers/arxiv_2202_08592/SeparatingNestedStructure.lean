module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghui Liu, Zhiyi Tang, "The Hausdorff
   dimension of spectrum of a class of gerneralized Thue-Morse Hamiltonians", arXiv:2202.08592,
   https://arxiv.org/abs/2202.08592. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.Dynamics.IntervalMap.AffineCantorSet
import PaperLib.MeasureTheory.Geometric.PointwiseFrostman
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Separating Nested Structures and Hausdorff Dimension Lower Bounds

This module formalizes separating nested structures (SNS) of compact real intervals and proves
under standard Lean axioms the general Hausdorff dimension lower bound (Liu–Qu–Yao's dimension bound
for balanced separating nested structures) together with its uniform-branching specialization used
for generalized Thue–Morse trace-map spectra.

Given a family `(ℐ n)_{n ≥ 1}` of finite nonempty collections of closed intervals `[u, v] ⊆ ℝ`
whose distinct intervals at each level intersect in at most one point and whose `(n + 1)`-st level
intervals each lie inside a unique `n`-th level parent interval, the limit set is
`snsLimitSet ℐ = ⋂_{n ≥ 1} ⋃_{I ∈ ℐ n} I`. Under an exponential diameter lower bound
`C * w ^ n ≤ Metric.diam I` (`0 < w < 1`, `0 < C`) and bounded descendant-count ratios (`≤ C'`),
weak compactness on the compact symbolic path space of the SNS produces a Borel probability measure
on `snsLimitSet ℐ` satisfying the pointwise closed-ball Frostman bound at every exponent below
`liminf_{n → ∞} (log #(ℐ n) / (-n log w))`.

## Main declarations

- `Papers.arxiv_2202_08592.IsSeparatingNestedStructure`,
  `Papers.arxiv_2202_08592.isSeparatingNestedStructure_def`,
  `Papers.arxiv_2202_08592.isSeparatingNestedStructure_iff`: predicate characterizing separating
  nested structures `(ℐ n)_{n ≥ 1}` of closed real intervals, with projection helpers
  `finite_level`, `nonempty_level`, `is_icc`, `separating`, and `nested_unique_parent`.
- `Papers.arxiv_2202_08592.snsLimitSet`, `Papers.arxiv_2202_08592.snsLimitSet_def`,
  `Papers.arxiv_2202_08592.mem_snsLimitSet_iff`: limit set `⋂_{n ≥ 1} ⋃_{I ∈ ℐ n} I`.
- `Papers.arxiv_2202_08592.diam_Icc_of_le`,
  `Papers.arxiv_2202_08592.isCompact_snsLimitSet`,
  `Papers.arxiv_2202_08592.snsLimitSet_nonempty`,
  `Papers.arxiv_2202_08592.nested_ancestor_exists`,
  `Papers.arxiv_2202_08592.nested_unique_ancestor`: interval diameter, compactness and
  nonemptiness of `snsLimitSet ℐ`, and unique multi-step ancestors.
- `Papers.arxiv_2202_08592.sns_ratio_bddBelow`,
  `Papers.arxiv_2202_08592.sns_ratio_isCoboundedUnder`: lower and upper boundedness of the
  logarithmic cardinality ratio `log #(ℐ n) / (-n log w)` along `Filter.atTop`.
- `Papers.arxiv_2202_08592.sns_dimH_lower_bound`,
  `Papers.arxiv_2202_08592.sns_toReal_dimH_lower_bound`: Hausdorff dimension lower bound in
  `ℝ≥0∞` and `ℝ` for balanced separating nested structures.
- `Papers.arxiv_2202_08592.sns_ncard_of_uniform_branching`,
  `Papers.arxiv_2202_08592.sns_descendant_ncard_of_uniform_branching`,
  `Papers.arxiv_2202_08592.sns_dimH_lower_bound_of_uniform_branching`,
  `Papers.arxiv_2202_08592.sns_toReal_dimH_lower_bound_of_uniform_branching`: exact level/subtree
  counts and `log B / log γ` Hausdorff dimension lower bound under uniform `B`-ary branching.
- `Papers.arxiv_2202_08592.exists_uniform_branching_sns_witness`: concrete middle-third Cantor
  separating nested structure witnessing joint satisfiability of all hypotheses.

## Source correspondence

- `gtm2022.tex`, Section 3 (lines 285–290): definition of a
  separating nested structure `(𝒢_n)_{n ≥ 1}` and its limit set `⋂_{n ≥ 1} ⋃_{I ∈ 𝒢_n} I`
  (`IsSeparatingNestedStructure`, `snsLimitSet`, `isCompact_snsLimitSet`,
  `nested_unique_ancestor`).
- `gtm2022.tex`, Section 3, `\eqref{len}` (line 360): metric
  diameter `|J| = v - u` of `[u, v]` (`diam_Icc_of_le`,
  `IsSeparatingNestedStructure.exists_Icc_and_diam`).
- `gtm2022.tex`, Section 3, Proposition 3
  (lines 368–385, citing Liu–Qu–Yao Proposition 5.7): `sns_ratio_bddBelow`,
  `sns_ratio_isCoboundedUnder`, `sns_dimH_lower_bound`, `sns_toReal_dimH_lower_bound`.
- `gtm2022.tex`, Section 3, `\eqref{count}` and lines 387–391:
  uniform-branching specialization (`sns_ncard_of_uniform_branching`,
  `sns_dimH_lower_bound_of_uniform_branching`, `sns_toReal_dimH_lower_bound_of_uniform_branching`).

## Formalization Notes

None. (In Proposition 3 of `arXiv:2202.08592v1`, the level index in items i) and ii) is written
`n ≥ 0` for an SNS `(ℐ_n)_{n ≥ 1}` indexed from `n = 1`; the formal statements index levels by
`1 ≤ n` matching `(ℐ_n)_{n ≥ 1}` and guard positivity of the descendant-count denominator.)
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_08592

/-! ### Part 1: Separating Nested Structures, Limit Sets, and Ancestor Uniqueness -/

/-- A separating nested structure `(ℐ n)_{n ≥ 1}` of compact real intervals: at every level
`n ≥ 1`, `ℐ n` is a finite nonempty collection of closed intervals `[u, v] ⊆ ℝ` (`u ≤ v`), any two
distinct intervals at level `n` intersect in at most one point, and every interval at level `n + 1`
is contained in a unique parent interval at level `n`. -/
def IsSeparatingNestedStructure (ℐ : ℕ → Set (Set ℝ)) : Prop :=
  (∀ n : ℕ, 1 ≤ n → (ℐ n).Finite) ∧
  (∀ n : ℕ, 1 ≤ n → (ℐ n).Nonempty) ∧
  (∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, ∃ u v : ℝ, u ≤ v ∧ I = Set.Icc u v) ∧
  (∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, ∀ J ∈ ℐ n, I ≠ J → (I ∩ J).Subsingleton) ∧
  (∀ n : ℕ, 1 ≤ n → ∀ J ∈ ℐ (n + 1), ∃! I, I ∈ ℐ n ∧ J ⊆ I)

/-- Definitional unfolding of `IsSeparatingNestedStructure`. -/
theorem isSeparatingNestedStructure_def (ℐ : ℕ → Set (Set ℝ)) :
    IsSeparatingNestedStructure ℐ =
      ((∀ n : ℕ, 1 ≤ n → (ℐ n).Finite) ∧
       (∀ n : ℕ, 1 ≤ n → (ℐ n).Nonempty) ∧
       (∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, ∃ u v : ℝ, u ≤ v ∧ I = Set.Icc u v) ∧
       (∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, ∀ J ∈ ℐ n, I ≠ J → (I ∩ J).Subsingleton) ∧
       (∀ n : ℕ, 1 ≤ n → ∀ J ∈ ℐ (n + 1), ∃! I, I ∈ ℐ n ∧ J ⊆ I)) :=
  rfl

/-- Logical characterization of `IsSeparatingNestedStructure`. -/
@[simp, grind =]
theorem isSeparatingNestedStructure_iff {ℐ : ℕ → Set (Set ℝ)} :
    IsSeparatingNestedStructure ℐ ↔
      (∀ n : ℕ, 1 ≤ n → (ℐ n).Finite) ∧
      (∀ n : ℕ, 1 ≤ n → (ℐ n).Nonempty) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, ∃ u v : ℝ, u ≤ v ∧ I = Set.Icc u v) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, ∀ J ∈ ℐ n, I ≠ J → (I ∩ J).Subsingleton) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ J ∈ ℐ (n + 1), ∃! I, I ∈ ℐ n ∧ J ⊆ I) :=
  Iff.rfl

namespace IsSeparatingNestedStructure

/-- Constructor for `IsSeparatingNestedStructure` from its five defining properties. -/
theorem mk {ℐ : ℕ → Set (Set ℝ)}
    (finite_level : ∀ n : ℕ, 1 ≤ n → (ℐ n).Finite)
    (nonempty_level : ∀ n : ℕ, 1 ≤ n → (ℐ n).Nonempty)
    (is_icc : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, ∃ u v : ℝ, u ≤ v ∧ I = Set.Icc u v)
    (separating : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, ∀ J ∈ ℐ n, I ≠ J → (I ∩ J).Subsingleton)
    (nested_unique_parent : ∀ n : ℕ, 1 ≤ n → ∀ J ∈ ℐ (n + 1), ∃! I, I ∈ ℐ n ∧ J ⊆ I) :
    IsSeparatingNestedStructure ℐ :=
  ⟨finite_level, nonempty_level, is_icc, separating, nested_unique_parent⟩

/-- Every level `ℐ n` (`1 ≤ n`) of a separating nested structure is finite. -/
theorem finite_level {ℐ : ℕ → Set (Set ℝ)} (h : IsSeparatingNestedStructure ℐ) :
    ∀ n : ℕ, 1 ≤ n → (ℐ n).Finite := h.1

/-- Every level `ℐ n` (`1 ≤ n`) of a separating nested structure is nonempty. -/
theorem nonempty_level {ℐ : ℕ → Set (Set ℝ)} (h : IsSeparatingNestedStructure ℐ) :
    ∀ n : ℕ, 1 ≤ n → (ℐ n).Nonempty := h.2.1

/-- Every member of `ℐ n` (`1 ≤ n`) in a separating nested structure is a closed interval
`Set.Icc u v` with `u ≤ v`. -/
theorem is_icc {ℐ : ℕ → Set (Set ℝ)} (h : IsSeparatingNestedStructure ℐ) :
    ∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, ∃ u v : ℝ, u ≤ v ∧ I = Set.Icc u v := h.2.2.1

/-- Distinct intervals at the same level `n ≥ 1` of a separating nested structure intersect in at
most one point. -/
theorem separating {ℐ : ℕ → Set (Set ℝ)} (h : IsSeparatingNestedStructure ℐ) :
    ∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, ∀ J ∈ ℐ n, I ≠ J → (I ∩ J).Subsingleton := h.2.2.2.1

/-- Every interval in `ℐ (n + 1)` (`1 ≤ n`) is contained in a unique parent interval in `ℐ n`. -/
theorem nested_unique_parent {ℐ : ℕ → Set (Set ℝ)} (h : IsSeparatingNestedStructure ℐ) :
    ∀ n : ℕ, 1 ≤ n → ∀ J ∈ ℐ (n + 1), ∃! I, I ∈ ℐ n ∧ J ⊆ I := h.2.2.2.2

end IsSeparatingNestedStructure

/-- The limit set `⋂_{n ≥ 1} ⋃_{I ∈ ℐ n} I` of a family `(ℐ n)_{n ≥ 1}` of subsets of `ℝ`. -/
def snsLimitSet (ℐ : ℕ → Set (Set ℝ)) : Set ℝ :=
  ⋂ n : {n : ℕ // 1 ≤ n}, ⋃ I ∈ ℐ n.1, I

/-- Definitional unfolding of `snsLimitSet`. -/
theorem snsLimitSet_def (ℐ : ℕ → Set (Set ℝ)) :
    snsLimitSet ℐ = ⋂ n : {n : ℕ // 1 ≤ n}, ⋃ I ∈ ℐ n.1, I := rfl

/-- Membership in `snsLimitSet ℐ` holds if and only if `x` belongs to some interval of `ℐ n` at
every level `n ≥ 1`. -/
@[simp, grind =]
theorem mem_snsLimitSet_iff {ℐ : ℕ → Set (Set ℝ)} {x : ℝ} :
    x ∈ snsLimitSet ℐ ↔ ∀ n : ℕ, 1 ≤ n → ∃ I ∈ ℐ n, x ∈ I := by
  simp [snsLimitSet_def]

/-- Metric diameter of a closed real interval `[u, v]` with `u ≤ v` equals its length `v - u`. -/
theorem diam_Icc_of_le {u v : ℝ} (huv : u ≤ v) : Metric.diam (Set.Icc u v) = v - u :=
  Real.diam_Icc huv

/-- Every interval `I ∈ ℐ n` (`1 ≤ n`) of a separating nested structure is a closed interval
`[u, v]` (`u ≤ v`) of metric diameter `v - u`. -/
theorem IsSeparatingNestedStructure.exists_Icc_and_diam {ℐ : ℕ → Set (Set ℝ)}
    (hSNS : IsSeparatingNestedStructure ℐ) {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} (hI : I ∈ ℐ n) :
    ∃ u v : ℝ, u ≤ v ∧ I = Set.Icc u v ∧ Metric.diam I = v - u := by
  obtain ⟨u, v, huv, rfl⟩ := hSNS.is_icc n hn I hI
  exact ⟨u, v, huv, rfl, Real.diam_Icc huv⟩

private lemma csInf_Icc_of_le {u v : ℝ} (huv : u ≤ v) : sInf (Set.Icc u v) = u :=
  le_antisymm (csInf_le ⟨u, fun _ hx ↦ hx.1⟩ (Set.left_mem_Icc.mpr huv))
    (le_csInf ⟨u, Set.left_mem_Icc.mpr huv⟩ fun _ hx ↦ hx.1)

private lemma csSup_Icc_of_le {u v : ℝ} (huv : u ≤ v) : sSup (Set.Icc u v) = v :=
  le_antisymm (csSup_le ⟨u, Set.left_mem_Icc.mpr huv⟩ fun _ hx ↦ hx.2)
    (le_csSup ⟨v, fun _ hx ↦ hx.2⟩ (Set.right_mem_Icc.mpr huv))

private lemma sns_mem_endpoints {ℐ : ℕ → Set (Set ℝ)} (hSNS : IsSeparatingNestedStructure ℐ)
    {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} (hI : I ∈ ℐ n) :
    sInf I ≤ sSup I ∧ I = Set.Icc (sInf I) (sSup I) ∧ Metric.diam I = sSup I - sInf I := by
  obtain ⟨u, v, huv, rfl⟩ := hSNS.is_icc n hn I hI
  rw [csInf_Icc_of_le huv, csSup_Icc_of_le huv]
  exact ⟨huv, rfl, Real.diam_Icc huv⟩

private lemma isCompact_levelUnion {ℐ : ℕ → Set (Set ℝ)} (hSNS : IsSeparatingNestedStructure ℐ)
    {n : ℕ} (hn : 1 ≤ n) : IsCompact (⋃ I ∈ ℐ n, I) := by
  refine (hSNS.finite_level n hn).isCompact_biUnion fun I hI ↦ ?_
  obtain ⟨u, v, _, rfl⟩ := hSNS.is_icc n hn I hI
  exact isCompact_Icc

/-- The limit set `snsLimitSet ℐ` of a separating nested structure is compact in `ℝ`. -/
theorem isCompact_snsLimitSet {ℐ : ℕ → Set (Set ℝ)} (hSNS : IsSeparatingNestedStructure ℐ) :
    IsCompact (snsLimitSet ℐ) :=
  (isCompact_levelUnion hSNS le_rfl).of_isClosed_subset
    (isClosed_iInter fun n ↦ (isCompact_levelUnion hSNS n.2).isClosed)
    fun _ hx ↦ let ⟨_, hI, hxI⟩ := mem_snsLimitSet_iff.mp hx 1 le_rfl; Set.mem_biUnion hI hxI

/-- The limit set `snsLimitSet ℐ` of a separating nested structure is nonempty. -/
theorem snsLimitSet_nonempty {ℐ : ℕ → Set (Set ℝ)} (hSNS : IsSeparatingNestedStructure ℐ) :
    (snsLimitSet ℐ).Nonempty := by
  let K : ℕ → Set ℝ := fun m ↦ ⋃ I ∈ ℐ (m + 1), I
  have hK_comp : ∀ m, IsCompact (K m) := fun m ↦ isCompact_levelUnion hSNS (by omega)
  have hK_ne : ∀ m, (K m).Nonempty := fun m ↦ by
    obtain ⟨I, hI⟩ := hSNS.nonempty_level (m + 1) (by omega)
    obtain ⟨u, v, huv, rfl⟩ := hSNS.is_icc (m + 1) (by omega) I hI
    exact ⟨u, Set.mem_biUnion hI (Set.left_mem_Icc.mpr huv)⟩
  have hK_step : ∀ m, K (m + 1) ⊆ K m := fun m x hx ↦ by
    obtain ⟨J, hJ, hxJ⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨I, ⟨hI, hJI⟩, -⟩ := hSNS.nested_unique_parent (m + 1) (by omega) J hJ
    exact Set.mem_biUnion hI (hJI hxJ)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hK_step hK_ne (hK_comp 0) fun m ↦ (hK_comp m).isClosed
  refine ⟨x, mem_snsLimitSet_iff.mpr fun n hn ↦ ?_⟩
  have hn_eq : n - 1 + 1 = n := by omega
  simpa [K, hn_eq] using Set.mem_iInter.mp hx (n - 1)

/-- Every interval `J ∈ ℐ (n + k)` (`1 ≤ n`, `k : ℕ`) of a separating nested structure is contained
in at least one ancestor interval `I ∈ ℐ n`. -/
theorem nested_ancestor_exists {ℐ : ℕ → Set (Set ℝ)} (hSNS : IsSeparatingNestedStructure ℐ)
    {n : ℕ} (hn : 1 ≤ n) : ∀ (k : ℕ) {J : Set ℝ}, J ∈ ℐ (n + k) → ∃ I ∈ ℐ n, J ⊆ I
  | 0, J, hJ => ⟨J, hJ, Subset.rfl⟩
  | k + 1, J, hJ => by
    obtain ⟨P, ⟨hP, hJP⟩, -⟩ := hSNS.nested_unique_parent (n + k) (by omega) J hJ
    obtain ⟨I, hI, hPI⟩ := nested_ancestor_exists hSNS hn k hP
    exact ⟨I, hI, hJP.trans hPI⟩

/-- Every non-degenerate interval `J ∈ ℐ (n + k)` (`1 ≤ n`, `k : ℕ`, `0 < Metric.diam J`) of a
separating nested structure is contained in a unique ancestor interval `I ∈ ℐ n`. -/
theorem nested_unique_ancestor {ℐ : ℕ → Set (Set ℝ)} (hSNS : IsSeparatingNestedStructure ℐ)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {J : Set ℝ} (hJ : J ∈ ℐ (n + k)) (hdiam : 0 < Metric.diam J) :
    ∃! I, I ∈ ℐ n ∧ J ⊆ I := by
  obtain ⟨I₀, hI₀, hJI₀⟩ := nested_ancestor_exists hSNS hn k hJ
  refine ⟨I₀, ⟨hI₀, hJI₀⟩, fun I₁ ⟨hI₁, hJI₁⟩ ↦ by_contra fun hne ↦ ?_⟩
  obtain ⟨u, v, huv, hJ_eq, hJ_diam⟩ := hSNS.exists_Icc_and_diam (by omega) hJ
  have huv_lt : u < v := by linarith
  exact huv_lt.ne (hSNS.separating n hn I₁ hI₁ I₀ hI₀ hne
    ⟨hJI₁ (hJ_eq ▸ Set.left_mem_Icc.mpr huv), hJI₀ (hJ_eq ▸ Set.left_mem_Icc.mpr huv)⟩
    ⟨hJI₁ (hJ_eq ▸ Set.right_mem_Icc.mpr huv), hJI₀ (hJ_eq ▸ Set.right_mem_Icc.mpr huv)⟩)

/-! ### Part 2: Volume Packing and Boundedness of the Logarithmic Ratio -/

private lemma ncard_sep_eq_card_filter {α : Type*} {S : Set α} (hfin : S.Finite)
    (P : α → Prop) [DecidablePred P] :
    {x ∈ S | P x}.ncard = (hfin.toFinset.filter P).card := by
  rw [Set.ncard_eq_toFinset_card _ (hfin.subset (Set.sep_subset S P))]
  congr 1; ext x; simp

private lemma disjoint_Ioo_of_subsingleton_inter_Icc {a₁ b₁ a₂ b₂ : ℝ}
    (hsub : (Set.Icc a₁ b₁ ∩ Set.Icc a₂ b₂).Subsingleton) :
    Disjoint (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  let y := (x + min b₁ b₂) / 2
  have hlt : x < min b₁ b₂ := lt_min hx₁.2 hx₂.2
  have hxy : x < y := by dsimp only [y]; linarith
  have hy_mem : y ∈ Set.Icc a₁ b₁ ∩ Set.Icc a₂ b₂ := by
    have hb₁ : min b₁ b₂ ≤ b₁ := min_le_left b₁ b₂
    have hb₂ : min b₁ b₂ ≤ b₂ := min_le_right b₁ b₂
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only [y] <;> linarith [hx₁.1, hx₂.1]
  exact hxy.ne (hsub ⟨⟨hx₁.1.le, hx₁.2.le⟩, ⟨hx₂.1.le, hx₂.2.le⟩⟩ hy_mem)

private lemma card_mul_le_of_pairwiseDisjoint_Ioo {ι : Type*} (S : Finset ι) (c d : ι → ℝ)
    {A B δ : ℝ} (hAB : A ≤ B)
    (hdisj : (S : Set ι).PairwiseDisjoint fun i ↦ Set.Ioo (c i) (d i))
    (hlen : ∀ i ∈ S, δ ≤ d i - c i)
    (hsub : ∀ i ∈ S, Set.Ioo (c i) (d i) ⊆ Set.Icc A B) :
    (S.card : ℝ) * δ ≤ B - A := by
  have hsum : (S.card : ℝ≥0∞) * ENNReal.ofReal δ ≤ ENNReal.ofReal (B - A) := by
    calc (S.card : ℝ≥0∞) * ENNReal.ofReal δ
        = ∑ _i ∈ S, ENNReal.ofReal δ := by simp
      _ ≤ ∑ i ∈ S, volume (Set.Ioo (c i) (d i)) := Finset.sum_le_sum fun i hi ↦ by
          rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (hlen i hi)
      _ = volume (⋃ i ∈ S, Set.Ioo (c i) (d i)) :=
          (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioo).symm
      _ ≤ volume (Set.Icc A B) := measure_mono (Set.iUnion₂_subset hsub)
      _ = ENNReal.ofReal (B - A) := Real.volume_Icc
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg S.card)] at hsum
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hAB)).mp hsum

private lemma card_biUnion_eq_mul {α : Type*} [DecidableEq α] (A B : Finset α)
    (ch : α → Finset α) {d : ℕ} (hbi : A.biUnion ch = B)
    (huniq : ∀ y ∈ B, ∀ x₁ ∈ A, y ∈ ch x₁ → ∀ x₂ ∈ A, y ∈ ch x₂ → x₁ = x₂)
    (hcard : ∀ x ∈ A, (ch x).card = d) :
    B.card = A.card * d := by
  have hdisj : (A : Set α).PairwiseDisjoint ch := fun x₁ hx₁ x₂ hx₂ hne ↦
    Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦
      hne (huniq y (hbi ▸ Finset.mem_biUnion.mpr ⟨x₁, hx₁, hy₁⟩) x₁ hx₁ hy₁ x₂ hx₂ hy₂)
  rw [← hbi, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul]

/-- In any separating nested structure with `0 < w < 1`, the sequence
`n ↦ log #(ℐ n) / (-n log w)` is eventually nonnegative, hence bounded below along
`Filter.atTop`. -/
theorem sns_ratio_bddBelow {ℐ : ℕ → Set (Set ℝ)} {w : ℝ}
    (hSNS : IsSeparatingNestedStructure ℐ) (hw0 : 0 < w) (hw1 : w < 1) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ Real.log ((ℐ n).ncard : ℝ) / (-(n : ℝ) * Real.log w)) := by
  refine ⟨0, Filter.eventually_map.mpr ?_⟩
  filter_upwards [Filter.Ici_mem_atTop 1] with n (hn : 1 ≤ n)
  have hcard : 1 ≤ (ℐ n).ncard :=
    Nat.succ_le_of_lt ((Set.ncard_pos (hSNS.finite_level n hn)).mpr (hSNS.nonempty_level n hn))
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast hcard))
    (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg n)) (Real.log_neg hw0 hw1).le)

private lemma sns_ncard_mul_diam_le_span {ℐ : ℕ → Set (Set ℝ)} {w C : ℝ}
    (hSNS : IsSeparatingNestedStructure ℐ)
    (hlen : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, C * w ^ n ≤ Metric.diam I) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → ((ℐ n).ncard : ℝ) * (C * w ^ n) ≤ M := by
  let K₁ : Set ℝ := ⋃ I ∈ ℐ 1, I
  have hK₁_comp : IsCompact K₁ := isCompact_levelUnion hSNS le_rfl
  have hK₁_ne : K₁.Nonempty := by
    obtain ⟨I, hI⟩ := hSNS.nonempty_level 1 le_rfl
    obtain ⟨u, v, huv, rfl⟩ := hSNS.is_icc 1 le_rfl I hI
    exact ⟨u, Set.mem_biUnion hI (Set.left_mem_Icc.mpr huv)⟩
  have hAB : sInf K₁ ≤ sSup K₁ := csInf_le_csSup hK₁_ne hK₁_comp.bddBelow hK₁_comp.bddAbove
  refine ⟨sSup K₁ - sInf K₁, sub_nonneg.mpr hAB, fun n hn ↦ ?_⟩
  have hfin := hSNS.finite_level n hn
  rw [Set.ncard_eq_toFinset_card _ hfin]
  refine card_mul_le_of_pairwiseDisjoint_Ioo hfin.toFinset sInf sSup hAB ?_ ?_ ?_
  · intro I₁ hI₁ I₂ hI₂ hne
    refine disjoint_Ioo_of_subsingleton_inter_Icc ?_
    rw [← (sns_mem_endpoints hSNS hn (hfin.mem_toFinset.mp hI₁)).2.1,
      ← (sns_mem_endpoints hSNS hn (hfin.mem_toFinset.mp hI₂)).2.1]
    exact hSNS.separating n hn I₁ (hfin.mem_toFinset.mp hI₁) I₂ (hfin.mem_toFinset.mp hI₂) hne
  · intro I hI
    have hImem := hfin.mem_toFinset.mp hI
    rw [← (sns_mem_endpoints hSNS hn hImem).2.2]
    exact hlen n hn I hImem
  · intro I hI x hx
    have hImem := hfin.mem_toFinset.mp hI
    have hxI : x ∈ I := (sns_mem_endpoints hSNS hn hImem).2.1 ▸ Set.Ioo_subset_Icc_self hx
    have hn_eq : 1 + (n - 1) = n := by omega
    obtain ⟨I₀, hI₀, hII₀⟩ := nested_ancestor_exists hSNS le_rfl (n - 1) (hn_eq.symm ▸ hImem)
    have hxK₁ : x ∈ K₁ := Set.mem_biUnion hI₀ (hII₀ hxI)
    exact ⟨csInf_le hK₁_comp.bddBelow hxK₁, le_csSup hK₁_comp.bddAbove hxK₁⟩

/-- Under the exponential diameter lower bound `C * w ^ n ≤ Metric.diam I` (`0 < w < 1`, `0 < C`),
volume packing inside level `1` bounds `n ↦ log #(ℐ n) / (-n log w)` above along `Filter.atTop`,
yielding `Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop`. -/
theorem sns_ratio_isCoboundedUnder {ℐ : ℕ → Set (Set ℝ)} {w C : ℝ}
    (hSNS : IsSeparatingNestedStructure ℐ) (hw0 : 0 < w) (hw1 : w < 1) (hC : 0 < C)
    (hlen : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, C * w ^ n ≤ Metric.diam I) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ Real.log ((ℐ n).ncard : ℝ) / (-(n : ℝ) * Real.log w)) := by
  obtain ⟨M, _, hM⟩ := sns_ncard_mul_diam_le_span hSNS hlen
  let A : ℝ := max 1 (M / C)
  have hA1 : 1 ≤ A := le_max_left 1 (M / C)
  have hA_pos : 0 < A := zero_lt_one.trans_le hA1
  have hlogw_pos : 0 < -Real.log w := neg_pos.mpr (Real.log_neg hw0 hw1)
  have hbdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ Real.log ((ℐ n).ncard : ℝ) / (-(n : ℝ) * Real.log w)) := by
    refine ⟨Real.log A / (-Real.log w) + 1, Filter.eventually_map.mpr ?_⟩
    filter_upwards [Filter.Ici_mem_atTop 1] with n (hn : 1 ≤ n)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hcard_pos : (0 : ℝ) < ((ℐ n).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos (hSNS.finite_level n hn)).mpr (hSNS.nonempty_level n hn)
    have hwn_pos : 0 < w ^ n := pow_pos hw0 n
    have hcard_le : ((ℐ n).ncard : ℝ) ≤ A * (w⁻¹) ^ n := by
      have h1 : ((ℐ n).ncard : ℝ) * w ^ n ≤ M / C :=
        (le_div_iff₀ hC).mpr (by linarith [hM n hn,
          show ((ℐ n).ncard : ℝ) * w ^ n * C = ((ℐ n).ncard : ℝ) * (C * w ^ n) by ring])
      calc ((ℐ n).ncard : ℝ)
          = (((ℐ n).ncard : ℝ) * w ^ n) * (w ^ n)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hwn_pos.ne', mul_one]
        _ ≤ (M / C) * (w ^ n)⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hwn_pos.le)
        _ ≤ A * (w⁻¹) ^ n := by
              rw [inv_pow]
              exact mul_le_mul_of_nonneg_right (le_max_right 1 (M / C)) (inv_nonneg.mpr hwn_pos.le)
    have hlog_le : Real.log ((ℐ n).ncard : ℝ) ≤ Real.log A + (n : ℝ) * (-Real.log w) := by
      have h := Real.log_le_log hcard_pos hcard_le
      rwa [Real.log_mul hA_pos.ne' (pow_pos (inv_pos.mpr hw0) n).ne',
        Real.log_pow, Real.log_inv] at h
    have hdenom_pos : 0 < (n : ℝ) * (-Real.log w) := mul_pos hn_pos hlogw_pos
    calc Real.log ((ℐ n).ncard : ℝ) / (-(n : ℝ) * Real.log w)
        = Real.log ((ℐ n).ncard : ℝ) / ((n : ℝ) * (-Real.log w)) := by rw [neg_mul_comm]
      _ ≤ (Real.log A + (n : ℝ) * (-Real.log w)) / ((n : ℝ) * (-Real.log w)) :=
          div_le_div_of_nonneg_right hlog_le hdenom_pos.le
      _ = Real.log A / ((n : ℝ) * (-Real.log w)) + 1 := by
          rw [add_div, div_self hdenom_pos.ne']
      _ ≤ Real.log A / (1 * (-Real.log w)) + 1 := by
          gcongr
          · exact Real.log_nonneg hA1
          · exact_mod_cast hn
      _ = Real.log A / (-Real.log w) + 1 := by rw [one_mul]
  exact hbdd_above.isCobounded_ge

private lemma ncard_inter_closedBall_le {ℐ : ℕ → Set (Set ℝ)} {w C : ℝ}
    (hSNS : IsSeparatingNestedStructure ℐ) (hw0 : 0 < w) (hC : 0 < C)
    (hlen : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, C * w ^ n ≤ Metric.diam I)
    {m : ℕ} {x r : ℝ} (hr0 : 0 < r) (hr_upper : 2 * r ≤ C * w ^ m) :
    ({I ∈ ℐ (m + 1) | (I ∩ Metric.closedBall x r).Nonempty}.ncard : ℝ) ≤ w⁻¹ + 2 := by
  classical
  have hn : 1 ≤ m + 1 := by omega
  have hfin := hSNS.finite_level (m + 1) hn
  rw [ncard_sep_eq_card_filter hfin (fun I ↦ (I ∩ Metric.closedBall x r).Nonempty)]
  let S := hfin.toFinset.filter fun I ↦ (I ∩ Metric.closedBall x r).Nonempty
  let δ : ℝ := C * w ^ (m + 1)
  have hδ_pos : 0 < δ := mul_pos hC (pow_pos hw0 (m + 1))
  let c : Set ℝ → ℝ := fun I ↦ min (max (sInf I) (x - r)) (sSup I - δ)
  let d : Set ℝ → ℝ := fun I ↦ c I + δ
  have hpack : (S.card : ℝ) * δ ≤ (x + r + δ) - (x - r - δ) := by
    refine card_mul_le_of_pairwiseDisjoint_Ioo S c d (by linarith) ?_ (fun _ _ ↦ by simp [d]) ?_
    · intro I₁ hI₁ I₂ hI₂ hne
      have hI₁_mem : I₁ ∈ ℐ (m + 1) := hfin.mem_toFinset.mp (Finset.mem_filter.mp hI₁).1
      have hI₂_mem : I₂ ∈ ℐ (m + 1) := hfin.mem_toFinset.mp (Finset.mem_filter.mp hI₂).1
      have hsub_oo : ∀ I ∈ ℐ (m + 1), Set.Ioo (c I) (d I) ⊆ Set.Ioo (sInf I) (sSup I) := by
        intro I hIm y hy
        have hlenI : δ ≤ sSup I - sInf I :=
          (sns_mem_endpoints hSNS hn hIm).2.2 ▸ hlen (m + 1) hn I hIm
        have hc_ge : sInf I ≤ c I := le_min (le_max_left _ _) (by linarith)
        have hd_le : d I ≤ sSup I := by
          have := min_le_right (max (sInf I) (x - r)) (sSup I - δ)
          dsimp only [d, c]; linarith
        exact ⟨hc_ge.trans_lt hy.1, hy.2.trans_le hd_le⟩
      have hdisj_full : Disjoint (Set.Ioo (sInf I₁) (sSup I₁)) (Set.Ioo (sInf I₂) (sSup I₂)) := by
        refine disjoint_Ioo_of_subsingleton_inter_Icc ?_
        rw [← (sns_mem_endpoints hSNS hn hI₁_mem).2.1, ← (sns_mem_endpoints hSNS hn hI₂_mem).2.1]
        exact hSNS.separating (m + 1) hn I₁ hI₁_mem I₂ hI₂_mem hne
      exact hdisj_full.mono (hsub_oo I₁ hI₁_mem) (hsub_oo I₂ hI₂_mem)
    · intro I hI y hy
      have hI_mem : I ∈ ℐ (m + 1) := hfin.mem_toFinset.mp (Finset.mem_filter.mp hI).1
      obtain ⟨z, hzI, hzB⟩ := (Finset.mem_filter.mp hI).2
      rw [(sns_mem_endpoints hSNS hn hI_mem).2.1] at hzI
      rw [Real.closedBall_eq_Icc] at hzB
      have ha_xr : sInf I ≤ x + r := hzI.1.trans hzB.2
      have hxr_b : x - r ≤ sSup I := hzB.1.trans hzI.2
      have hc_lo : x - r - δ ≤ c I :=
        le_min (by have := le_max_right (sInf I) (x - r); linarith) (by linarith)
      have hd_hi : d I ≤ x + r + δ := by
        have hmax : max (sInf I) (x - r) ≤ x + r := max_le ha_xr (by linarith)
        have hmin := min_le_left (max (sInf I) (x - r)) (sSup I - δ)
        dsimp only [d, c]; linarith
      exact ⟨hc_lo.trans hy.1.le, hy.2.le.trans hd_hi⟩
  have hrhs : (x + r + δ) - (x - r - δ) ≤ (w⁻¹ + 2) * δ := by
    have hδ_eq : C * w ^ m = w⁻¹ * δ := by dsimp only [δ]; rw [pow_succ]; field_simp [hw0.ne']
    linarith
  exact le_of_mul_le_mul_right (hpack.trans hrhs) hδ_pos

/-! ### Part 3: Symbolic Path Measure and Hausdorff Dimension Lower Bound -/

private lemma exists_balanced_sns_measure {ℐ : ℕ → Set (Set ℝ)} {w C C' : ℝ}
    (hSNS : IsSeparatingNestedStructure ℐ)
    (hw0 : 0 < w) (hC : 0 < C)
    (hlen : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, C * w ^ n ≤ Metric.diam I)
    (hbal_pos : ∀ n k : ℕ, 1 ≤ n → ∀ I' ∈ ℐ n, 0 < {J ∈ ℐ (n + k) | J ⊆ I'}.ncard)
    (hbal : ∀ n k : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, ∀ I' ∈ ℐ n,
      ({J ∈ ℐ (n + k) | J ⊆ I}.ncard : ℝ) / ({J ∈ ℐ (n + k) | J ⊆ I'}.ncard : ℝ) ≤ C') :
    ∃ μ : Measure ℝ, μ (snsLimitSet ℐ) ≠ 0 ∧
      ∀ (x : ℝ) {r : ℝ}, 0 < r → ∀ m : ℕ, 2 * r ≤ C * w ^ m →
        μ (Metric.closedBall x r) ≤
          ENNReal.ofReal ((w⁻¹ + 2) * (C' / ((ℐ (m + 1)).ncard : ℝ))) := by
  classical
  have hdiam_pos : ∀ n : ℕ, 1 ≤ n → ∀ J ∈ ℐ n, 0 < Metric.diam J := fun n hn J hJ ↦
    (mul_pos hC (pow_pos hw0 n)).trans_le (hlen n hn J hJ)
  let F : ∀ m : ℕ, Finset (Set ℝ) := fun m ↦ (hSNS.finite_level (m + 1) (by omega)).toFinset
  let N : ℕ → ℕ := fun m ↦ (F m).card
  have hN_eq : ∀ m : ℕ, N m = (ℐ (m + 1)).ncard := fun m ↦
    (Set.ncard_eq_toFinset_card _ (hSNS.finite_level (m + 1) (by omega))).symm
  have hN_pos : ∀ m : ℕ, 0 < N m := fun m ↦ by
    rw [hN_eq m]
    exact (Set.ncard_pos (hSNS.finite_level (m + 1) (by omega))).mpr
      (hSNS.nonempty_level (m + 1) (by omega))
  let e : ∀ m : ℕ, ↥(F m) ≃ Fin (N m) := fun m ↦ (F m).equivFin
  let ival : ∀ m : ℕ, Fin (N m) → Set ℝ := fun m i ↦ ((e m).symm i).1
  have hival_mem : ∀ m i, ival m i ∈ ℐ (m + 1) := fun m i ↦
    (hSNS.finite_level (m + 1) (by omega)).mem_toFinset.mp ((e m).symm i).2
  have hival_inj : ∀ m, Function.Injective (ival m) := fun m _ _ h ↦
    (e m).symm.injective (Subtype.ext h)
  have hival_surj : ∀ m {I : Set ℝ}, I ∈ ℐ (m + 1) → ∃ i : Fin (N m), ival m i = I :=
    fun m {I} hI ↦ ⟨e m ⟨I, (hSNS.finite_level (m + 1) (by omega)).mem_toFinset.mpr hI⟩, by
      simp [ival]⟩
  have hcard_filter : ∀ (m : ℕ) (P : Set ℝ → Prop) [DecidablePred P],
      (Finset.univ.filter fun i : Fin (N m) ↦ P (ival m i)).card =
        ((F m).filter P).card := fun m P _ ↦
    Finset.card_bij (fun i _ ↦ ival m i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨((e m).symm i).2, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ hival_inj m h) fun I hI ↦
        let ⟨hIF, hPI⟩ := Finset.mem_filter.mp hI
        ⟨e m ⟨I, hIF⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ival, hPI]⟩, by
          simp [ival]⟩
  have hex_anc : ∀ {m k : ℕ} (hmk : m ≤ k) (j : Fin (N k)),
      ∃! i : Fin (N m), ival k j ⊆ ival m i := by
    intro m k hmk j
    have hk_eq : (m + 1) + (k - m) = k + 1 := by omega
    obtain ⟨I, ⟨hI, hsub⟩, huniq⟩ := nested_unique_ancestor hSNS (by omega) (k - m)
      (hk_eq.symm ▸ hival_mem k j) (hdiam_pos (k + 1) (by omega) _ (hival_mem k j))
    obtain ⟨i₀, rfl⟩ := hival_surj m hI
    exact ⟨i₀, hsub, fun i₁ hi₁ ↦ hival_inj m (huniq (ival m i₁) ⟨hival_mem m i₁, hi₁⟩)⟩
  have hex_child : ∀ (m : ℕ) (i : Fin (N m)), ∃ c : Fin (N (m + 1)), ival (m + 1) c ⊆ ival m i := by
    intro m i
    obtain ⟨J, hJ_mem, hJ_sub⟩ := Set.nonempty_of_ncard_ne_zero
      (hbal_pos (m + 1) 1 (by omega) (ival m i) (hival_mem m i)).ne'
    obtain ⟨c, rfl⟩ := hival_surj (m + 1) hJ_mem
    exact ⟨c, hJ_sub⟩
  let child : ∀ m : ℕ, Fin (N m) → Fin (N (m + 1)) := fun m i ↦ Classical.choose (hex_child m i)
  have hchild_sub : ∀ m i, ival (m + 1) (child m i) ⊆ ival m i := fun m i ↦
    Classical.choose_spec (hex_child m i)
  let SymSpace := ∀ m : ℕ, Fin (N m)
  let Ω : Set SymSpace := {ω : SymSpace | ∀ m : ℕ, ival (m + 1) (ω (m + 1)) ⊆ ival m (ω m)}
  have hΩ_closed : IsClosed Ω := by
    have hΩ_eq : Ω = ⋂ m : ℕ, (fun ω : SymSpace ↦ (ω m, ω (m + 1))) ⁻¹'
        {p : Fin (N m) × Fin (N (m + 1)) | ival (m + 1) p.2 ⊆ ival m p.1} := by ext ω; simp [Ω]
    rw [hΩ_eq]
    exact isClosed_iInter fun m ↦
      (isClosed_discrete _).preimage ((continuous_apply m).prodMk (continuous_apply (m + 1)))
  have _ : CompactSpace ↥Ω := isCompact_iff_compactSpace.mp hΩ_closed.isCompact
  let rawPath (k : ℕ) (j : Fin (N k)) : SymSpace :=
    Nat.rec (motive := fun m ↦ Fin (N m))
      (Classical.choose (hex_anc (Nat.zero_le k) j).exists)
      (fun m prev ↦
        if hm : m + 1 ≤ k then Classical.choose (hex_anc hm j).exists else child m prev)
  have hraw_anc : ∀ (k : ℕ) (j : Fin (N k)) {m : ℕ} (hm : m ≤ k),
      ival k j ⊆ ival m (rawPath k j m) := by
    intro k j m hm
    cases m with
    | zero => exact Classical.choose_spec (hex_anc (Nat.zero_le k) j).exists
    | succ m =>
      change ival k j ⊆ ival (m + 1)
        (if hm' : m + 1 ≤ k then Classical.choose (hex_anc hm' j).exists
         else child m (rawPath k j m))
      split_ifs
      exact Classical.choose_spec (hex_anc hm j).exists
  have hraw_mem : ∀ (k : ℕ) (j : Fin (N k)), rawPath k j ∈ Ω := by
    intro k j m
    by_cases hm : m + 1 ≤ k
    · obtain ⟨P, ⟨hP_mem, hP_sub⟩, -⟩ :=
        hSNS.nested_unique_parent (m + 1) (by omega) _ (hival_mem (m + 1) (rawPath k j (m + 1)))
      obtain ⟨p, hp_eq⟩ := hival_surj m hP_mem
      rw [← hp_eq] at hP_sub
      have hp_uniq : p = rawPath k j m := (hex_anc (Nat.le_of_succ_le hm) j).unique
        ((hraw_anc k j hm).trans hP_sub) (hraw_anc k j (Nat.le_of_succ_le hm))
      rwa [← hp_uniq]
    · change ival (m + 1)
        (if hm' : m + 1 ≤ k then Classical.choose (hex_anc hm' j).exists
         else child m (rawPath k j m)) ⊆ ival m (rawPath k j m)
      split_ifs
      exact hchild_sub m (rawPath k j m)
  let liftPath (k : ℕ) (j : Fin (N k)) : ↥Ω := ⟨rawPath k j, hraw_mem k j⟩
  have hpath_sub : ∀ (ω : ↥Ω) {m k : ℕ}, m ≤ k → ival k (ω.1 k) ⊆ ival m (ω.1 m) := by
    intro ω m k hmk
    induction hmk with
    | refl => exact Subset.rfl
    | step _ ih => exact (ω.2 _).trans ih
  have hlift_self : ∀ (k : ℕ) (j : Fin (N k)), (liftPath k j).1 k = j := fun k j ↦
    (hex_anc le_rfl j).unique (hraw_anc k j le_rfl) Subset.rfl
  let Z (m : ℕ) (i : Fin (N m)) : Set ↥Ω := {ω : ↥Ω | ω.1 m = i}
  have hZ_clopen : ∀ m i, IsClopen (Z m i) := fun m i ↦
    (isClopen_discrete ({i} : Set (Fin (N m)))).preimage
      ((continuous_apply m).comp continuous_subtype_val)
  have hlift_mem_Z : ∀ {m k : ℕ} (hmk : m ≤ k) (i : Fin (N m)) (j : Fin (N k)),
      liftPath k j ∈ Z m i ↔ ival k j ⊆ ival m i := by
    intro m k hmk i j
    refine ⟨fun h ↦ ?_, fun h ↦ (hex_anc hmk j).unique (hraw_anc k j hmk) h⟩
    have hsub := hpath_sub (liftPath k j) hmk
    rwa [hlift_self k j, h] at hsub
  have hfinset_sum_apply : ∀ {ι : Type} (s : Finset ι) (f : ι → Measure ↥Ω) (t : Set ↥Ω),
      (∑ j ∈ s, f j) t = ∑ j ∈ s, f j t := by
    intro ι s f t
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih => rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]
  let μs (k : ℕ) : Measure ↥Ω :=
    ((N k : ℝ≥0∞)⁻¹) • ∑ j : Fin (N k), Measure.dirac (liftPath k j)
  have hμs_prob : ∀ k : ℕ, IsProbabilityMeasure (μs k) := fun k ↦ by
    refine ⟨?_⟩
    rw [smul_apply, hfinset_sum_apply, smul_eq_mul]
    have hdir_univ : ∀ j : Fin (N k), Measure.dirac (liftPath k j) Set.univ = 1 := fun _ ↦
      Measure.dirac_apply_of_mem (Set.mem_univ _)
    simp only [hdir_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (hN_pos k).ne') (ENNReal.natCast_ne_top _)
  let νs : ℕ → ProbabilityMeasure ↥Ω := fun k ↦ ⟨μs k, hμs_prob k⟩
  have hνs_cyl : ∀ (m : ℕ) (i : Fin (N m)) {k : ℕ}, m ≤ k →
      (νs k : Measure ↥Ω).real (Z m i) ≤ C' / ((ℐ (m + 1)).ncard : ℝ) := by
    intro m i k hmk
    let D : Fin (N m) → ℕ := fun i' ↦
      (Finset.univ.filter fun j : Fin (N k) ↦ ival k j ⊆ ival m i').card
    have hD_eq : ∀ i' : Fin (N m),
        D i' = {J ∈ ℐ ((m + 1) + (k - m)) | J ⊆ ival m i'}.ncard := fun i' ↦ by
      have hk_eq : (m + 1) + (k - m) = k + 1 := by omega
      rw [hk_eq, ncard_sep_eq_card_filter (hSNS.finite_level (k + 1) (by omega)),
        ← hcard_filter k (fun J ↦ J ⊆ ival m i')]
    have hD_le : ∀ i' : Fin (N m), (D i : ℝ) ≤ C' * (D i' : ℝ) := fun i' ↦ by
      have hpos : (0 : ℝ) < (D i' : ℝ) := by
        rw [hD_eq i']
        exact_mod_cast hbal_pos (m + 1) (k - m) (by omega) (ival m i') (hival_mem m i')
      rw [← div_le_iff₀ hpos, hD_eq i, hD_eq i']
      exact hbal (m + 1) (k - m) (by omega) (ival m i) (hival_mem m i)
        (ival m i') (hival_mem m i')
    have hD_sum : ∑ i' : Fin (N m), D i' = N k := by
      have hbi : (Finset.univ : Finset (Fin (N m))).biUnion
          (fun i' ↦ Finset.univ.filter fun j : Fin (N k) ↦ ival k j ⊆ ival m i') =
          Finset.univ := by
        ext j
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
        exact (hex_anc hmk j).exists
      have hdisj : ((Finset.univ : Finset (Fin (N m))) : Set (Fin (N m))).PairwiseDisjoint
          (fun i' ↦ Finset.univ.filter fun j : Fin (N k) ↦ ival k j ⊆ ival m i') :=
        fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
          hne ((hex_anc hmk j).unique (Finset.mem_filter.mp hj₁).2
            (Finset.mem_filter.mp hj₂).2)
      have hcard_u := congrArg Finset.card hbi
      rwa [Finset.card_biUnion hdisj, Finset.card_univ, Fintype.card_fin] at hcard_u
    have hsum_ineq : (N m : ℝ) * (D i : ℝ) ≤ C' * (N k : ℝ) := by
      calc (N m : ℝ) * (D i : ℝ)
          = ∑ _i' : Fin (N m), (D i : ℝ) := by simp
        _ ≤ ∑ i' : Fin (N m), C' * (D i' : ℝ) := Finset.sum_le_sum fun i' _ ↦ hD_le i'
        _ = C' * ∑ i' : Fin (N m), (D i' : ℝ) := (Finset.mul_sum _ _ _).symm
        _ = C' * (N k : ℝ) := by exact_mod_cast congrArg (C' * ·) (by exact_mod_cast hD_sum)
    have hμs_eval : (νs k : Measure ↥Ω) (Z m i) = ((N k : ℝ≥0∞)⁻¹) * (D i : ℝ≥0∞) := by
      change μs k (Z m i) = _
      rw [smul_apply, hfinset_sum_apply, smul_eq_mul]
      congr 1
      have hdir : ∀ j : Fin (N k), Measure.dirac (liftPath k j) (Z m i) =
          if ival k j ⊆ ival m i then 1 else 0 := fun j ↦ by
        rw [Measure.dirac_apply' _ (hZ_clopen m i).isOpen.measurableSet]
        split_ifs with hj
        · rw [Set.indicator_of_mem ((hlift_mem_Z hmk i j).mpr hj), Pi.one_apply]
        · rw [Set.indicator_of_notMem (mt (hlift_mem_Z hmk i j).mp hj)]
      simp_rw [hdir]
      rw [← Finset.sum_filter]
      simp [D]
    have hNm_pos : (0 : ℝ) < N m := by exact_mod_cast hN_pos m
    have hNk_pos : (0 : ℝ) < N k := by exact_mod_cast hN_pos k
    rw [Measure.real, hμs_eval, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, inv_mul_eq_div, ← hN_eq m, div_le_div_iff₀ hNk_pos hNm_pos]
    linarith
  obtain ⟨ν, -, hcl⟩ :=
    (isCompact_univ (X := ProbabilityMeasure ↥Ω)).exists_clusterPt (f := Filter.map νs Filter.atTop)
      (Filter.le_principal_iff.mpr Filter.univ_mem)
  have _ : (𝓝 ν ⊓ Filter.map νs Filter.atTop).NeBot := hcl
  have hν_cyl : ∀ (m : ℕ) (i : Fin (N m)),
      (ν : Measure ↥Ω) (Z m i) ≤ ENNReal.ofReal (C' / ((ℐ (m + 1)).ncard : ℝ)) := by
    intro m i
    let g : C(↥Ω, ℝ) := ⟨Set.indicator (Z m i) 1,
      (hZ_clopen m i).continuous_indicator continuous_const⟩
    have hcont : Continuous (fun ρ : ProbabilityMeasure ↥Ω ↦ (ρ : Measure ↥Ω).real (Z m i)) := by
      simpa [g, integral_indicator_one (hZ_clopen m i).isOpen.measurableSet] using
        ProbabilityMeasure.continuous_integral_continuousMap g
    have htend : Tendsto (fun ρ : ProbabilityMeasure ↥Ω ↦ (ρ : Measure ↥Ω).real (Z m i))
        (𝓝 ν ⊓ Filter.map νs Filter.atTop) (𝓝 ((ν : Measure ↥Ω).real (Z m i))) :=
      hcont.continuousAt.tendsto.mono_left inf_le_left
    have hev : ∀ᶠ ρ : ProbabilityMeasure ↥Ω in 𝓝 ν ⊓ Filter.map νs Filter.atTop,
        (ρ : Measure ↥Ω).real (Z m i) ≤ C' / ((ℐ (m + 1)).ncard : ℝ) := by
      refine (Filter.eventually_map.mpr ?_).filter_mono inf_le_right
      filter_upwards [Filter.Ici_mem_atTop m] with k (hk : m ≤ k) using hνs_cyl m i hk
    rw [← MeasureTheory.ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (le_of_tendsto htend hev)
  let a : ℕ → ↥Ω → ℝ := fun m ω ↦ sInf (ival m (ω.1 m))
  let b : ℕ → ↥Ω → ℝ := fun m ω ↦ sSup (ival m (ω.1 m))
  have hab : ∀ m ω, a m ω ≤ b m ω := fun m ω ↦
    (sns_mem_endpoints hSNS (by omega) (hival_mem m (ω.1 m))).1
  have ha_mono : ∀ m ω, a m ω ≤ a (m + 1) ω := fun m ω ↦ by
    have hsub := ω.2 m
    rw [(sns_mem_endpoints hSNS (by omega) (hival_mem (m + 1) (ω.1 (m + 1)))).2.1,
      (sns_mem_endpoints hSNS (by omega) (hival_mem m (ω.1 m))).2.1] at hsub
    exact (hsub (Set.left_mem_Icc.mpr (hab (m + 1) ω))).1
  have hb_anti : ∀ m ω, b (m + 1) ω ≤ b m ω := fun m ω ↦ by
    have hsub := ω.2 m
    rw [(sns_mem_endpoints hSNS (by omega) (hival_mem (m + 1) (ω.1 (m + 1)))).2.1,
      (sns_mem_endpoints hSNS (by omega) (hival_mem m (ω.1 m))).2.1] at hsub
    exact (hsub (Set.right_mem_Icc.mpr (hab (m + 1) ω))).2
  let π : ↥Ω → ℝ := fun ω ↦ ⨆ m : ℕ, a m ω
  have hπ_mem_ival : ∀ (ω : ↥Ω) (m : ℕ), π ω ∈ ival m (ω.1 m) := fun ω m ↦ by
    rw [(sns_mem_endpoints hSNS (by omega) (hival_mem m (ω.1 m))).2.1]
    exact Dynamics.iSup_mem_Icc_of_nested (hab · ω) (ha_mono · ω) (hb_anti · ω) m
  have hπ_mem_limit : ∀ ω : ↥Ω, π ω ∈ snsLimitSet ℐ := fun ω ↦
    mem_snsLimitSet_iff.mpr fun n hn ↦ by
      have hn_eq : n - 1 + 1 = n := by omega
      exact ⟨ival (n - 1) (ω.1 (n - 1)), hn_eq ▸ hival_mem (n - 1) (ω.1 (n - 1)),
        hπ_mem_ival ω (n - 1)⟩
  have hπ_meas : Measurable π := by
    refine measurable_of_tendsto_metrizable (f := a) (fun m ↦ ?_) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    · exact (continuous_of_discreteTopology (f := fun i : Fin (N m) ↦ sInf (ival m i))).comp
        ((continuous_apply m).comp continuous_subtype_val) |>.measurable
    · refine tendsto_atTop_ciSup (monotone_nat_of_le_succ (f := fun k ↦ a k ω) (ha_mono · ω))
        ⟨b 0 ω, ?_⟩
      rintro _ ⟨m, rfl⟩
      exact (hab m ω).trans
        (antitone_nat_of_succ_le (f := fun k ↦ b k ω) (hb_anti · ω) (Nat.zero_le m))
  let μ : Measure ℝ := (ν : Measure ↥Ω).map π
  have hμ_limit : μ (snsLimitSet ℐ) ≠ 0 := by
    rw [Measure.map_apply hπ_meas (isCompact_snsLimitSet hSNS).isClosed.measurableSet]
    have hpre : π ⁻¹' snsLimitSet ℐ = Set.univ := Set.eq_univ_of_forall hπ_mem_limit
    rw [hpre, measure_univ]
    exact one_ne_zero
  refine ⟨μ, hμ_limit, fun x {r} hr0 m hr_upper ↦ ?_⟩
  rw [Measure.map_apply hπ_meas Metric.isClosed_closedBall.measurableSet]
  let S_idx : Finset (Fin (N m)) :=
    Finset.univ.filter fun i : Fin (N m) ↦ (ival m i ∩ Metric.closedBall x r).Nonempty
  have hpre_sub : π ⁻¹' Metric.closedBall x r ⊆ ⋃ i ∈ S_idx, Z m i := fun ω hω ↦
    Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨π ω, hπ_mem_ival ω m, hω⟩⟩) rfl
  have hcard_S : (S_idx.card : ℝ) ≤ w⁻¹ + 2 := by
    rw [hcard_filter m (fun I ↦ (I ∩ Metric.closedBall x r).Nonempty),
      ← ncard_sep_eq_card_filter (hSNS.finite_level (m + 1) (by omega))
        (fun I ↦ (I ∩ Metric.closedBall x r).Nonempty)]
    exact ncard_inter_closedBall_le hSNS hw0 hC hlen hr0 hr_upper
  have hcard_pos : (0 : ℝ) < ((ℐ (m + 1)).ncard : ℝ) := by
    rw [← hN_eq m]; exact_mod_cast hN_pos m
  have hC'_nonneg : 0 ≤ C' := by
    obtain ⟨I₀, hI₀⟩ := hSNS.nonempty_level 1 le_rfl
    have hpos₀ : (0 : ℝ) < ({J ∈ ℐ (1 + 0) | J ⊆ I₀}.ncard : ℝ) := by
      exact_mod_cast hbal_pos 1 0 le_rfl I₀ hI₀
    have hself := hbal 1 0 le_rfl I₀ hI₀ I₀ hI₀
    rw [div_self hpos₀.ne'] at hself; linarith
  calc (ν : Measure ↥Ω) (π ⁻¹' Metric.closedBall x r)
      ≤ (ν : Measure ↥Ω) (⋃ i ∈ S_idx, Z m i) := measure_mono hpre_sub
    _ ≤ ∑ i ∈ S_idx, (ν : Measure ↥Ω) (Z m i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ S_idx, ENNReal.ofReal (C' / ((ℐ (m + 1)).ncard : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ hν_cyl m i
    _ = (S_idx.card : ℝ≥0∞) * ENNReal.ofReal (C' / ((ℐ (m + 1)).ncard : ℝ)) := by simp
    _ = ENNReal.ofReal ((S_idx.card : ℝ) * (C' / ((ℐ (m + 1)).ncard : ℝ))) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((w⁻¹ + 2) * (C' / ((ℐ (m + 1)).ncard : ℝ))) :=
        ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hcard_S (div_nonneg hC'_nonneg hcard_pos.le))

/-- **Hausdorff dimension lower bound for balanced separating nested structures** (`ℝ≥0∞` form):
if `(ℐ n)_{n ≥ 1}` is a separating nested structure whose level-`n` intervals have diameter at
least `C * w ^ n` (`0 < w < 1`, `0 < C`) and whose level-`(n + k)` descendant counts across
intervals at level `n` have positive counts and pairwise ratios at most `C'` (`1 ≤ C'`), then
`ENNReal.ofReal (liminf_{n → ∞} (log #(ℐ n) / (-n log w))) ≤ dimH (snsLimitSet ℐ)`. -/
theorem sns_dimH_lower_bound {ℐ : ℕ → Set (Set ℝ)} {w C C' : ℝ}
    (hSNS : IsSeparatingNestedStructure ℐ)
    (hw0 : 0 < w) (hw1 : w < 1) (hC : 0 < C)
    (hlen : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, C * w ^ n ≤ Metric.diam I)
    (hC' : 1 ≤ C')
    (hbal_pos : ∀ n k : ℕ, 1 ≤ n → ∀ I' ∈ ℐ n, 0 < {J ∈ ℐ (n + k) | J ⊆ I'}.ncard)
    (hbal : ∀ n k : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, ∀ I' ∈ ℐ n,
      ({J ∈ ℐ (n + k) | J ⊆ I}.ncard : ℝ) / ({J ∈ ℐ (n + k) | J ⊆ I'}.ncard : ℝ) ≤ C') :
    ENNReal.ofReal
        (Filter.liminf (fun n : ℕ ↦ Real.log ((ℐ n).ncard : ℝ) / (-(n : ℝ) * Real.log w))
          Filter.atTop) ≤
      dimH (snsLimitSet ℐ) := by
  let ratio : ℕ → ℝ := fun n ↦ Real.log ((ℐ n).ncard : ℝ) / (-(n : ℝ) * Real.log w)
  let L : ℝ := Filter.liminf ratio Filter.atTop
  by_cases hL : 0 < L
  · obtain ⟨μ, hμ_ne, hμ_ball⟩ := exists_balanced_sns_measure hSNS hw0 hC hlen hbal_pos hbal
    have hC'_pos : 0 < C' := zero_lt_one.trans_le hC'
    have hbdd := sns_ratio_bddBelow hSNS hw0 hw1
    have hs_bound : ∀ s : ℝ, 0 < s → s < L → ENNReal.ofReal s ≤ dimH (snsLimitSet ℐ) := by
      intro s hs0 hsL
      obtain ⟨n₀, hn₀_spec⟩ := Filter.eventually_atTop.mp
        ((Filter.eventually_lt_of_lt_liminf hsL hbdd).and (Filter.Ici_mem_atTop 1))
      let N₀ : ℕ := max 1 n₀
      have hinv_card : ∀ n : ℕ, N₀ ≤ n → (((ℐ n).ncard : ℝ))⁻¹ ≤ (w ^ n) ^ s := by
        intro n hn
        obtain ⟨hs_lt, hn1⟩ := hn₀_spec n ((le_max_right 1 n₀).trans hn)
        have hdenom_pos : 0 < -(n : ℝ) * Real.log w :=
          mul_pos_of_neg_of_neg (neg_neg_of_pos (by exact_mod_cast hn1)) (Real.log_neg hw0 hw1)
        have hmul_lt : s * (-(n : ℝ) * Real.log w) < Real.log ((ℐ n).ncard : ℝ) :=
          (lt_div_iff₀ hdenom_pos).mp hs_lt
        have hwns_pos : 0 < (w ^ n) ^ s := Real.rpow_pos_of_pos (pow_pos hw0 n) s
        have hcard_pos : (0 : ℝ) < ((ℐ n).ncard : ℝ) := by
          exact_mod_cast (Set.ncard_pos (hSNS.finite_level n hn1)).mpr (hSNS.nonempty_level n hn1)
        have hlog_inv : Real.log (((w ^ n) ^ s)⁻¹) = s * (-(n : ℝ) * Real.log w) := by
          rw [Real.log_inv, Real.log_rpow (pow_pos hw0 n), Real.log_pow]; ring
        rw [← hlog_inv] at hmul_lt
        exact (inv_le_comm₀ hwns_pos hcard_pos).mp
          ((Real.log_lt_log_iff (inv_pos.mpr hwns_pos) hcard_pos).mp hmul_lt).le
      let r₁ : ℝ := C * w ^ N₀ / 2
      have hr₁_pos : 0 < r₁ := div_pos (mul_pos hC (pow_pos hw0 N₀)) two_pos
      let K : ℝ := (w⁻¹ + 2) * C' * (2 / C) ^ s
      have hK_pos : 0 < K :=
        mul_pos (mul_pos (by positivity) hC'_pos) (Real.rpow_pos_of_pos (div_pos two_pos hC) s)
      refine MeasureTheory.ofReal_le_dimH_of_eventually_measure_closedBall_le_mul hμ_ne
        fun x _ ↦ ⟨K, hK_pos, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hr₁_pos] with r ⟨hr0, hrr₁⟩
      have h2rC_lt_wN₀ : 2 * r / C < w ^ N₀ := by
        rw [div_lt_iff₀ hC]; dsimp only [r₁] at hrr₁; linarith
      obtain ⟨m, hm_lo, hm_hi⟩ := Dynamics.exists_pow_le_and_lt_pow hw0.le hw1
        (div_pos (mul_pos two_pos hr0) hC) (h2rC_lt_wN₀.trans_le (pow_le_one₀ hw0.le hw1.le))
      have hN₀_le_m1 : N₀ ≤ m + 1 := by
        by_contra hlt
        linarith [pow_le_pow_of_le_one hw0.le hw1.le (show m + 1 ≤ N₀ by omega)]
      have hr_upper : 2 * r ≤ C * w ^ m := by linarith [(div_lt_iff₀ hC).mp hm_hi]
      have hwn_le : w ^ (m + 1) ≤ (2 / C) * r := by
        linarith [hm_lo, show 2 * r / C = (2 / C) * r by ring]
      have hrpow_le : (w ^ (m + 1)) ^ s ≤ (2 / C) ^ s * r ^ s :=
        (Real.rpow_le_rpow (pow_pos hw0 (m + 1)).le hwn_le hs0.le).trans_eq
          (Real.mul_rpow (div_pos two_pos hC).le hr0.le)
      refine (hμ_ball x hr0 m hr_upper).trans (ENNReal.ofReal_le_ofReal ?_)
      calc (w⁻¹ + 2) * (C' / ((ℐ (m + 1)).ncard : ℝ))
          = (w⁻¹ + 2) * C' * (((ℐ (m + 1)).ncard : ℝ))⁻¹ := by ring
        _ ≤ (w⁻¹ + 2) * C' * (w ^ (m + 1)) ^ s :=
            mul_le_mul_of_nonneg_left (hinv_card (m + 1) hN₀_le_m1)
              (mul_nonneg (by positivity) hC'_pos.le)
        _ ≤ (w⁻¹ + 2) * C' * ((2 / C) ^ s * r ^ s) :=
            mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg (by positivity) hC'_pos.le)
        _ = K * r ^ s := by dsimp only [K]; ring
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    by_cases hεL : (ε : ℝ) < L
    · have hs_dim :=
        hs_bound (L - (ε : ℝ)) (sub_pos.mpr hεL) (sub_lt_self L (NNReal.coe_pos.mpr hε))
      calc ENNReal.ofReal L
          = ENNReal.ofReal ((L - (ε : ℝ)) + (ε : ℝ)) := by congr 1; ring
        _ = ENNReal.ofReal (L - (ε : ℝ)) + (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_add (sub_nonneg.mpr hεL.le) ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        _ ≤ dimH (snsLimitSet ℐ) + (ε : ℝ≥0∞) := by gcongr
    · have hle : ENNReal.ofReal L ≤ (ε : ℝ≥0∞) := by
        simpa [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal (not_lt.mp hεL)
      exact hle.trans le_add_self
  · change ENNReal.ofReal L ≤ dimH (snsLimitSet ℐ)
    rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hL)]
    exact zero_le

/-- **Hausdorff dimension lower bound for balanced separating nested structures** (`ℝ` form):
under the same hypotheses as `sns_dimH_lower_bound`, the real-valued Hausdorff dimension
`(dimH (snsLimitSet ℐ)).toReal` is bounded below by
`liminf_{n → ∞} (log #(ℐ n) / (-n log w))`. -/
theorem sns_toReal_dimH_lower_bound {ℐ : ℕ → Set (Set ℝ)} {w C C' : ℝ}
    (hSNS : IsSeparatingNestedStructure ℐ)
    (hw0 : 0 < w) (hw1 : w < 1) (hC : 0 < C)
    (hlen : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, C * w ^ n ≤ Metric.diam I)
    (hC' : 1 ≤ C')
    (hbal_pos : ∀ n k : ℕ, 1 ≤ n → ∀ I' ∈ ℐ n, 0 < {J ∈ ℐ (n + k) | J ⊆ I'}.ncard)
    (hbal : ∀ n k : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, ∀ I' ∈ ℐ n,
      ({J ∈ ℐ (n + k) | J ⊆ I}.ncard : ℝ) / ({J ∈ ℐ (n + k) | J ⊆ I'}.ncard : ℝ) ≤ C') :
    Filter.liminf (fun n : ℕ ↦ Real.log ((ℐ n).ncard : ℝ) / (-(n : ℝ) * Real.log w))
        Filter.atTop ≤
      (dimH (snsLimitSet ℐ)).toReal := by
  let L := Filter.liminf (fun n : ℕ ↦ Real.log ((ℐ n).ncard : ℝ) / (-(n : ℝ) * Real.log w))
    Filter.atTop
  by_cases hL : 0 ≤ L
  · have h_ne_top : dimH (snsLimitSet ℐ) ≠ ⊤ :=
      ((Dynamics.dimH_le_one (snsLimitSet ℐ)).trans_lt ENNReal.one_lt_top).ne
    have htoReal :=
      ENNReal.toReal_mono h_ne_top (sns_dimH_lower_bound hSNS hw0 hw1 hC hlen hC' hbal_pos hbal)
    rwa [ENNReal.toReal_ofReal hL] at htoReal
  · exact (not_le.mp hL).le.trans ENNReal.toReal_nonneg

/-! ### Part 4: Uniform-Branching Specialization and Concrete Witness -/

/-- In a separating nested structure started from a single interval `(ℐ 1).ncard = 1` in which
every interval at level `n ≥ 1` contains exactly `B` child intervals at level `n + 1`, level `n`
has exact cardinality `(ℐ n).ncard = B ^ (n - 1)` for all `1 ≤ n`. -/
theorem sns_ncard_of_uniform_branching {ℐ : ℕ → Set (Set ℝ)} {B : ℕ}
    (hSNS : IsSeparatingNestedStructure ℐ)
    (hcard1 : (ℐ 1).ncard = 1)
    (hbranch : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, {J ∈ ℐ (n + 1) | J ⊆ I}.ncard = B) :
    ∀ {n : ℕ}, 1 ≤ n → (ℐ n).ncard = B ^ (n - 1) := by
  classical
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simpa using hcard1
  | succ k ih =>
    have hmk : 1 ≤ 1 + k := by omega
    have hfin_curr := hSNS.finite_level (1 + k) hmk
    have hfin_next := hSNS.finite_level (1 + k + 1) (by omega)
    let Fn := hfin_curr.toFinset
    let Fn1 := hfin_next.toFinset
    let ch : Set ℝ → Finset (Set ℝ) := fun I ↦ Fn1.filter fun J ↦ J ⊆ I
    have hbi : Fn.biUnion ch = Fn1 := by
      ext J
      simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Fn, Fn1, ch, Finset.mem_filter]
      refine ⟨fun ⟨_, _, hJ, _⟩ ↦ hJ, fun hJ ↦ ?_⟩
      obtain ⟨I, ⟨hI, hJI⟩, -⟩ := hSNS.nested_unique_parent (1 + k) hmk J hJ
      exact ⟨I, hI, hJ, hJI⟩
    have hcard_mul : Fn1.card = Fn.card * B :=
      card_biUnion_eq_mul Fn Fn1 ch hbi
        (fun J hJ I₁ hI₁ hJI₁ I₂ hI₂ hJI₂ ↦ by
          obtain ⟨_, -, huniq⟩ :=
            hSNS.nested_unique_parent (1 + k) hmk J (hfin_next.mem_toFinset.mp hJ)
          exact (huniq I₁ ⟨hfin_curr.mem_toFinset.mp hI₁, (Finset.mem_filter.mp hJI₁).2⟩).trans
            (huniq I₂ ⟨hfin_curr.mem_toFinset.mp hI₂, (Finset.mem_filter.mp hJI₂).2⟩).symm)
        fun I hI ↦ by
          rw [← ncard_sep_eq_card_filter hfin_next (fun J ↦ J ⊆ I)]
          exact hbranch (1 + k) hmk I (hfin_curr.mem_toFinset.mp hI)
    have hcard_curr : Fn.card = B ^ k := by
      rw [← Set.ncard_eq_toFinset_card _ hfin_curr]; simpa using ih hmk
    have h_eq : 1 + (k + 1) = 1 + k + 1 := by omega
    have h_sub : 1 + (k + 1) - 1 = k + 1 := by omega
    rw [h_sub, h_eq, Set.ncard_eq_toFinset_card _ hfin_next, hcard_mul, hcard_curr, pow_succ]

/-- In a separating nested structure with positive interval diameters and uniform branching factor
`B`, every interval `I ∈ ℐ n` (`1 ≤ n`) has exactly `B ^ k` descendants at level `n + k`. -/
theorem sns_descendant_ncard_of_uniform_branching {ℐ : ℕ → Set (Set ℝ)} {B : ℕ}
    (hSNS : IsSeparatingNestedStructure ℐ)
    (hdiam_pos : ∀ m : ℕ, 1 ≤ m → ∀ J ∈ ℐ m, 0 < Metric.diam J)
    (hbranch : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, {J ∈ ℐ (n + 1) | J ⊆ I}.ncard = B)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {I : Set ℝ} (hI : I ∈ ℐ n) :
    {J ∈ ℐ (n + k) | J ⊆ I}.ncard = B ^ k := by
  classical
  induction k with
  | zero =>
    have heq : {J ∈ ℐ (n + 0) | J ⊆ I} = {I} := by
      ext J
      simp only [Nat.add_zero, Set.mem_sep_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hJ, hJI⟩ ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨_, -, huniq⟩ := nested_unique_ancestor hSNS hn 0 hJ (hdiam_pos n hn J hJ)
        exact (huniq J ⟨hJ, Subset.rfl⟩).trans (huniq I ⟨hI, hJI⟩).symm
      · subst h; exact ⟨hI, Subset.rfl⟩
    rw [heq, Set.ncard_singleton, pow_zero]
  | succ k ih =>
    have hfin_curr := hSNS.finite_level (n + k) (by omega)
    have hfin_next := hSNS.finite_level (n + k + 1) (by omega)
    let Dk := hfin_curr.toFinset.filter fun P ↦ P ⊆ I
    let Dk1 := hfin_next.toFinset.filter fun J ↦ J ⊆ I
    let ch : Set ℝ → Finset (Set ℝ) := fun P ↦ hfin_next.toFinset.filter fun J ↦ J ⊆ P
    have hbi : Dk.biUnion ch = Dk1 := by
      ext J
      simp only [Finset.mem_biUnion, Finset.mem_filter, Set.Finite.mem_toFinset, Dk, Dk1, ch]
      refine ⟨fun ⟨P, ⟨_, hPI⟩, hJ, hJP⟩ ↦ ⟨hJ, hJP.trans hPI⟩, fun ⟨hJ, hJI⟩ ↦ ?_⟩
      obtain ⟨P, ⟨hP, hJP⟩, -⟩ := hSNS.nested_unique_parent (n + k) (by omega) J hJ
      obtain ⟨I', hI', hPI'⟩ := nested_ancestor_exists hSNS hn k hP
      have hJ_mem : J ∈ ℐ (n + (k + 1)) := by simpa [Nat.add_assoc] using hJ
      obtain ⟨_, -, huniq⟩ :=
        nested_unique_ancestor hSNS hn (k + 1) hJ_mem (hdiam_pos (n + k + 1) (by omega) J hJ)
      have hI'_eq : I' = I := (huniq I' ⟨hI', hJP.trans hPI'⟩).trans (huniq I ⟨hI, hJI⟩).symm
      exact ⟨P, ⟨hP, hI'_eq ▸ hPI'⟩, hJ, hJP⟩
    have hcard_mul : Dk1.card = Dk.card * B :=
      card_biUnion_eq_mul Dk Dk1 ch hbi
        (fun J hJ P₁ hP₁ hJP₁ P₂ hP₂ hJP₂ ↦ by
          obtain ⟨_, -, huniq⟩ := hSNS.nested_unique_parent (n + k) (by omega) J
            (hfin_next.mem_toFinset.mp (Finset.mem_filter.mp hJ).1)
          exact (huniq P₁ ⟨hfin_curr.mem_toFinset.mp (Finset.mem_filter.mp hP₁).1,
              (Finset.mem_filter.mp hJP₁).2⟩).trans
            (huniq P₂ ⟨hfin_curr.mem_toFinset.mp (Finset.mem_filter.mp hP₂).1,
              (Finset.mem_filter.mp hJP₂).2⟩).symm)
        fun P hP ↦ by
          rw [← ncard_sep_eq_card_filter hfin_next (fun J ↦ J ⊆ P)]
          exact hbranch (n + k) (by omega) P (hfin_curr.mem_toFinset.mp (Finset.mem_filter.mp hP).1)
    have hDk_card : Dk.card = B ^ k := by
      rw [← ncard_sep_eq_card_filter hfin_curr (fun P ↦ P ⊆ I)]; exact ih
    have h_eq : n + (k + 1) = n + k + 1 := by omega
    rw [h_eq, ncard_sep_eq_card_filter hfin_next (fun J ↦ J ⊆ I), hcard_mul, hDk_card, pow_succ]

/-- **Uniform-branching SNS Hausdorff dimension lower bound** (`ℝ≥0∞` form): if `(ℐ n)_{n ≥ 1}` is
a separating nested structure with `(ℐ 1).ncard = 1`, uniform branching `B ≥ 1` at every level,
and metric diameter lower bound `C * γ⁻¹ ^ n ≤ Metric.diam I` (`1 < γ`, `0 < C`), then
`ENNReal.ofReal (log B / log γ) ≤ dimH (snsLimitSet ℐ)`. -/
theorem sns_dimH_lower_bound_of_uniform_branching {ℐ : ℕ → Set (Set ℝ)} {B : ℕ} {γ C : ℝ}
    (hSNS : IsSeparatingNestedStructure ℐ)
    (hcard1 : (ℐ 1).ncard = 1)
    (hB : 1 ≤ B)
    (hbranch : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, {J ∈ ℐ (n + 1) | J ⊆ I}.ncard = B)
    (hγ : 1 < γ) (hC : 0 < C)
    (hlen : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, C * γ⁻¹ ^ n ≤ Metric.diam I) :
    ENNReal.ofReal (Real.log (B : ℝ) / Real.log γ) ≤ dimH (snsLimitSet ℐ) := by
  have hw0 : 0 < γ⁻¹ := inv_pos.mpr (zero_lt_one.trans hγ)
  have hw1 : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ
  have hdiam_pos : ∀ m : ℕ, 1 ≤ m → ∀ J ∈ ℐ m, 0 < Metric.diam J := fun m hm J hJ ↦
    (mul_pos hC (pow_pos hw0 m)).trans_le (hlen m hm J hJ)
  have hdesc : ∀ n k : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, {J ∈ ℐ (n + k) | J ⊆ I}.ncard = B ^ k :=
    fun n k hn I hI ↦ sns_descendant_ncard_of_uniform_branching hSNS hdiam_pos hbranch hn k hI
  have hbal_pos : ∀ n k : ℕ, 1 ≤ n → ∀ I' ∈ ℐ n, 0 < {J ∈ ℐ (n + k) | J ⊆ I'}.ncard :=
    fun n k hn I' hI' ↦ (hdesc n k hn I' hI').symm ▸ Nat.pow_pos (by omega)
  have hbal : ∀ n k : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, ∀ I' ∈ ℐ n,
      ({J ∈ ℐ (n + k) | J ⊆ I}.ncard : ℝ) / ({J ∈ ℐ (n + k) | J ⊆ I'}.ncard : ℝ) ≤ 1 := by
    intro n k hn I hI I' hI'
    rw [hdesc n k hn I hI, hdesc n k hn I' hI',
      div_self (Nat.cast_ne_zero.mpr (Nat.pow_pos (by omega)).ne')]
  have htend : Tendsto
      (fun n : ℕ ↦ Real.log ((ℐ n).ncard : ℝ) / (-(n : ℝ) * Real.log γ⁻¹))
      Filter.atTop (𝓝 (Real.log (B : ℝ) / Real.log γ)) := by
    have hlogγ_ne : Real.log γ ≠ 0 := (Real.log_pos hγ).ne'
    have hev : (fun n : ℕ ↦ Real.log ((ℐ n).ncard : ℝ) / (-(n : ℝ) * Real.log γ⁻¹)) =ᶠ[atTop]
        fun n : ℕ ↦ (1 - (n : ℝ)⁻¹) * (Real.log (B : ℝ) / Real.log γ) := by
      filter_upwards [Filter.Ici_mem_atTop 1] with n (hn : 1 ≤ n)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [sns_ncard_of_uniform_branching hSNS hcard1 hbranch hn, Nat.cast_pow, Real.log_pow,
        Nat.cast_sub hn, Nat.cast_one, Real.log_inv]
      field_simp [hn_ne, hlogγ_ne]
    refine Tendsto.congr' hev.symm ?_
    have hsub1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) Filter.atTop (𝓝 ((1 : ℝ) - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa using hsub1.mul_const (Real.log (B : ℝ) / Real.log γ)
  rw [← htend.liminf_eq]
  exact sns_dimH_lower_bound hSNS hw0 hw1 hC hlen le_rfl hbal_pos hbal

/-- **Uniform-branching SNS Hausdorff dimension lower bound** (`ℝ` form): under the hypotheses of
`sns_dimH_lower_bound_of_uniform_branching`, `log B / log γ ≤ (dimH (snsLimitSet ℐ)).toReal`. -/
theorem sns_toReal_dimH_lower_bound_of_uniform_branching
    {ℐ : ℕ → Set (Set ℝ)} {B : ℕ} {γ C : ℝ}
    (hSNS : IsSeparatingNestedStructure ℐ)
    (hcard1 : (ℐ 1).ncard = 1)
    (hB : 1 ≤ B)
    (hbranch : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, {J ∈ ℐ (n + 1) | J ⊆ I}.ncard = B)
    (hγ : 1 < γ) (hC : 0 < C)
    (hlen : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, C * γ⁻¹ ^ n ≤ Metric.diam I) :
    Real.log (B : ℝ) / Real.log γ ≤ (dimH (snsLimitSet ℐ)).toReal := by
  have hnonneg : 0 ≤ Real.log (B : ℝ) / Real.log γ :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hB)) (Real.log_pos hγ).le
  have h_ne_top : dimH (snsLimitSet ℐ) ≠ ⊤ :=
    ((Dynamics.dimH_le_one (snsLimitSet ℐ)).trans_lt ENNReal.one_lt_top).ne
  have htoReal := ENNReal.toReal_mono h_ne_top
    (sns_dimH_lower_bound_of_uniform_branching hSNS hcard1 hB hbranch hγ hC hlen)
  rwa [ENNReal.toReal_ofReal hnonneg] at htoReal

section Witness

private noncomputable def middleThirdLeft (I : Set ℝ) : Set ℝ :=
  Set.Icc (sInf I) ((2 * sInf I + sSup I) / 3)

private noncomputable def middleThirdRight (I : Set ℝ) : Set ℝ :=
  Set.Icc ((sInf I + 2 * sSup I) / 3) (sSup I)

private noncomputable def middleThirdSNS : ℕ → Set (Set ℝ)
  | 0 => ∅
  | 1 => {Set.Icc 0 1}
  | k + 2 => ⋃ I ∈ middleThirdSNS (k + 1), {middleThirdLeft I, middleThirdRight I}

private lemma middleThirdSNS_geom (m : ℕ) :
    (middleThirdSNS (m + 1)).Finite ∧ (middleThirdSNS (m + 1)).Nonempty ∧
      (∀ I ∈ middleThirdSNS (m + 1), ∃ u : ℝ, I = Set.Icc u (u + (3 : ℝ)⁻¹ ^ m)) ∧
      (∀ I ∈ middleThirdSNS (m + 1), ∀ J ∈ middleThirdSNS (m + 1), I ≠ J → Disjoint I J) := by
  induction m with
  | zero =>
    refine ⟨Set.finite_singleton _, Set.singleton_nonempty _, fun I hI ↦ ?_, fun I hI J hJ hne ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp hI]; exact ⟨0, by simp⟩
    · exact absurd ((Set.mem_singleton_iff.mp hI).trans (Set.mem_singleton_iff.mp hJ).symm) hne
  | succ m ih =>
    obtain ⟨hfin, ⟨I₀, hI₀⟩, hlen, hdisj⟩ := ih
    have hlr : ∀ I ∈ middleThirdSNS (m + 1),
        ∃ u : ℝ, I = Set.Icc u (u + (3 : ℝ)⁻¹ ^ m) ∧
          middleThirdLeft I = Set.Icc u (u + (3 : ℝ)⁻¹ ^ (m + 1)) ∧
          middleThirdRight I = Set.Icc (u + 2 * (3 : ℝ)⁻¹ ^ (m + 1)) (u + (3 : ℝ)⁻¹ ^ m) := by
      intro I hI; obtain ⟨u, hIu⟩ := hlen I hI
      have hpos : (0 : ℝ) < (3 : ℝ)⁻¹ ^ m := by positivity
      have hinf : sInf I = u := by rw [hIu]; exact csInf_Icc_of_le (by linarith)
      have hsup : sSup I = u + (3 : ℝ)⁻¹ ^ m := by rw [hIu]; exact csSup_Icc_of_le (by linarith)
      refine ⟨u, hIu, ?_, ?_⟩ <;> [dsimp only [middleThirdLeft]; dsimp only [middleThirdRight]] <;>
        rw [hinf, hsup] <;> congr 1 <;> rw [pow_succ] <;> ring
    refine ⟨hfin.biUnion fun _ _ ↦ (Set.finite_singleton _).insert _,
      ⟨middleThirdLeft I₀, Set.mem_biUnion hI₀ (Set.mem_insert _ _)⟩, fun J hJ ↦ ?_,
      fun J₁ hJ₁ J₂ hJ₂ hne ↦ ?_⟩
    · obtain ⟨I, hI, hJ_pair⟩ := Set.mem_iUnion₂.mp hJ
      obtain ⟨u, -, hL, hR⟩ := hlr I hI
      rcases hJ_pair with rfl | hJ_r
      · exact ⟨u, hL⟩
      · rw [Set.mem_singleton_iff.mp hJ_r, hR]
        exact ⟨u + 2 * (3 : ℝ)⁻¹ ^ (m + 1), by congr 1; rw [pow_succ]; ring⟩
    · obtain ⟨I₁, hI₁, hJ₁_pair⟩ := Set.mem_iUnion₂.mp hJ₁
      obtain ⟨I₂, hI₂, hJ₂_pair⟩ := Set.mem_iUnion₂.mp hJ₂
      have hsub_p : ∀ I ∈ middleThirdSNS (m + 1),
          ∀ J ∈ ({middleThirdLeft I, middleThirdRight I} : Set (Set ℝ)), J ⊆ I := by
        intro I hI J hJp; obtain ⟨u, hIu, hL, hR⟩ := hlr I hI
        have hp : (0 : ℝ) < (3 : ℝ)⁻¹ ^ (m + 1) := by positivity
        have hp_eq : (3 : ℝ)⁻¹ ^ m = 3 * (3 : ℝ)⁻¹ ^ (m + 1) := by rw [pow_succ]; ring
        rcases hJp with rfl | hJr
        · rw [hL, hIu]; exact Set.Icc_subset_Icc le_rfl (by linarith)
        · rw [Set.mem_singleton_iff.mp hJr, hR, hIu]; exact Set.Icc_subset_Icc (by linarith) le_rfl
      rcases eq_or_ne I₁ I₂ with rfl | hneI
      · obtain ⟨u, -, hL, hR⟩ := hlr I₁ hI₁
        have hp : (0 : ℝ) < (3 : ℝ)⁻¹ ^ (m + 1) := by positivity
        have hdisj_lr : Disjoint (middleThirdLeft I₁) (middleThirdRight I₁) := by
          rw [hL, hR, Set.disjoint_left]; exact fun _ hx₁ hx₂ ↦ by linarith [hx₁.2, hx₂.1]
        rcases hJ₁_pair with rfl | h₁ <;> rcases hJ₂_pair with rfl | h₂
        · exact absurd rfl hne
        · rw [Set.mem_singleton_iff.mp h₂]; exact hdisj_lr
        · rw [Set.mem_singleton_iff.mp h₁]; exact hdisj_lr.symm
        · exact absurd ((Set.mem_singleton_iff.mp h₁).trans (Set.mem_singleton_iff.mp h₂).symm) hne
      · exact (hdisj I₁ hI₁ I₂ hI₂ hneI).mono
          (hsub_p I₁ hI₁ J₁ hJ₁_pair) (hsub_p I₂ hI₂ J₂ hJ₂_pair)

/-- Non-degenerate fractal witness: the classical middle-third Cantor family forms a separating
nested structure satisfying all uniform-branching hypotheses (`B = 2`, `γ = 3`, `C = 3`) with
fractional Hausdorff dimension lower bound `log 2 / log 3 ≤ dimH (snsLimitSet ℐ)`. -/
theorem exists_uniform_branching_sns_witness :
    ∃ ℐ : ℕ → Set (Set ℝ),
      IsSeparatingNestedStructure ℐ ∧
      (ℐ 1).ncard = 1 ∧
      (∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, {J ∈ ℐ (n + 1) | J ⊆ I}.ncard = 2) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ I ∈ ℐ n, 3 * (3 : ℝ)⁻¹ ^ n ≤ Metric.diam I) ∧
      ENNReal.ofReal (Real.log 2 / Real.log 3) ≤ dimH (snsLimitSet ℐ) := by
  have hchild_sub : ∀ (m : ℕ) {I : Set ℝ}, I ∈ middleThirdSNS (m + 1) →
      middleThirdLeft I ⊆ I ∧ middleThirdRight I ⊆ I ∧
      middleThirdLeft I ≠ middleThirdRight I := by
    intro m I hI
    obtain ⟨u, hIu⟩ := (middleThirdSNS_geom m).2.2.1 I hI
    have hp : (0 : ℝ) < (3 : ℝ)⁻¹ ^ m := by positivity
    have hinf : sInf I = u := by rw [hIu]; exact csInf_Icc_of_le (by linarith)
    have hsup : sSup I = u + (3 : ℝ)⁻¹ ^ m := by rw [hIu]; exact csSup_Icc_of_le (by linarith)
    refine ⟨?_, ?_, fun heq ↦ ?_⟩
    · dsimp only [middleThirdLeft]; rw [hinf, hsup, hIu]
      exact Set.Icc_subset_Icc le_rfl (by linarith)
    · dsimp only [middleThirdRight]; rw [hinf, hsup, hIu]
      exact Set.Icc_subset_Icc (by linarith) le_rfl
    · have hmem : u ∈ middleThirdRight I := by
        rw [← heq]; dsimp only [middleThirdLeft]; rw [hinf, hsup]
        exact Set.left_mem_Icc.mpr (by linarith)
      dsimp only [middleThirdRight] at hmem; rw [hinf, hsup] at hmem; linarith [hmem.1]
  have hSNS : IsSeparatingNestedStructure middleThirdSNS := by
    refine IsSeparatingNestedStructure.mk ?_ ?_ ?_ ?_ ?_
    · intro n hn; exact (show n - 1 + 1 = n by omega) ▸ (middleThirdSNS_geom (n - 1)).1
    · intro n hn; exact (show n - 1 + 1 = n by omega) ▸ (middleThirdSNS_geom (n - 1)).2.1
    · intro n hn I hI; have hn_eq : n - 1 + 1 = n := by omega
      obtain ⟨u, hIu⟩ := (middleThirdSNS_geom (n - 1)).2.2.1 I (hn_eq.symm ▸ hI)
      have hp : (0 : ℝ) ≤ (3 : ℝ)⁻¹ ^ (n - 1) := by positivity
      exact ⟨u, u + (3 : ℝ)⁻¹ ^ (n - 1), by linarith, hIu⟩
    · intro n hn I hI J hJ hne; have hn_eq : n - 1 + 1 = n := by omega
      have hdisj :=
        (middleThirdSNS_geom (n - 1)).2.2.2 I (hn_eq.symm ▸ hI) J (hn_eq.symm ▸ hJ) hne
      rw [hdisj.inter_eq]; exact Set.subsingleton_empty
    · intro n hn J hJ
      have hn_eq : n - 1 + 1 = n := by omega
      have hn1_eq : n - 1 + 2 = n + 1 := by omega
      have hJ' : J ∈ middleThirdSNS (n - 1 + 2) := hn1_eq.symm ▸ hJ
      obtain ⟨I, hI, hJp⟩ := Set.mem_iUnion₂.mp hJ'
      have hJI : J ⊆ I := by
        obtain ⟨hL, hR, -⟩ := hchild_sub (n - 1) hI
        rcases hJp with rfl | hJr; · exact hL
        · exact (Set.mem_singleton_iff.mp hJr) ▸ hR
      refine ⟨I, ⟨hn_eq ▸ hI, hJI⟩, fun I' ⟨hI', hJI'⟩ ↦ by_contra fun hneI ↦ ?_⟩
      obtain ⟨u, hJu⟩ := (middleThirdSNS_geom (n - 1 + 1)).2.2.1 J hJ'
      have hp : (0 : ℝ) ≤ (3 : ℝ)⁻¹ ^ (n - 1 + 1) := by positivity
      have huJ : u ∈ J := hJu ▸ Set.left_mem_Icc.mpr (by linarith)
      exact Set.disjoint_left.mp
        ((middleThirdSNS_geom (n - 1)).2.2.2 I' (hn_eq.symm ▸ hI') I (hn_eq.symm ▸ hI) hneI)
        (hJI' huJ) (hJI huJ)
  have hcard1 : (middleThirdSNS 1).ncard = 1 := Set.ncard_singleton _
  have hbranch : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ middleThirdSNS n,
      {J ∈ middleThirdSNS (n + 1) | J ⊆ I}.ncard = 2 := by
    intro n hn I hI
    have hn_eq : n - 1 + 1 = n := by omega
    have hn1_eq : n - 1 + 2 = n + 1 := by omega
    have hI' : I ∈ middleThirdSNS (n - 1 + 1) := hn_eq.symm ▸ hI
    obtain ⟨hL, hR, hne_lr⟩ := hchild_sub (n - 1) hI'
    have hset : {J ∈ middleThirdSNS (n + 1) | J ⊆ I} =
        {middleThirdLeft I, middleThirdRight I} := by
      ext J; simp only [Set.mem_sep_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hJ, hJI⟩ ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨I', hI', hJp⟩ := Set.mem_iUnion₂.mp (hn1_eq.symm ▸ hJ)
        obtain ⟨_, -, huniq⟩ := hSNS.nested_unique_parent n hn J hJ
        have hJI' : J ⊆ I' := by
          obtain ⟨hL', hR', -⟩ := hchild_sub (n - 1) hI'
          rcases hJp with rfl | hJr; · exact hL'
          · exact (Set.mem_singleton_iff.mp hJr) ▸ hR'
        have hII' : I' = I := (huniq I' ⟨hn_eq ▸ hI', hJI'⟩).trans (huniq I ⟨hI, hJI⟩).symm
        rwa [← hII']
      · rcases h with rfl | rfl
        · exact ⟨hn1_eq ▸ Set.mem_biUnion hI' (Set.mem_insert _ _), hL⟩
        · exact ⟨hn1_eq ▸ Set.mem_biUnion hI' (Set.mem_insert_of_mem _ rfl), hR⟩
    rw [hset, Set.ncard_pair hne_lr]
  have hlen : ∀ n : ℕ, 1 ≤ n → ∀ I ∈ middleThirdSNS n, 3 * (3 : ℝ)⁻¹ ^ n ≤ Metric.diam I := by
    intro n hn I hI; have hn_eq : n - 1 + 1 = n := by omega
    obtain ⟨u, rfl⟩ := (middleThirdSNS_geom (n - 1)).2.2.1 I (hn_eq.symm ▸ hI)
    have hp : (0 : ℝ) ≤ (3 : ℝ)⁻¹ ^ (n - 1) := by positivity
    rw [Real.diam_Icc (by linarith), add_sub_cancel_left]
    have hpow : 3 * (3 : ℝ)⁻¹ ^ n = (3 : ℝ)⁻¹ ^ (n - 1) := by
      conv_lhs => rw [← hn_eq, pow_succ]
      ring
    linarith
  refine ⟨middleThirdSNS, hSNS, hcard1, hbranch, hlen, ?_⟩
  simpa using sns_dimH_lower_bound_of_uniform_branching hSNS hcard1 (by omega) hbranch
    (by norm_num : (1 : ℝ) < 3) (by norm_num : (0 : ℝ) < 3) hlen

end Witness

end Papers.arxiv_2202_08592
