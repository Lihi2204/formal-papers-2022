module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ingebretson, "The Hausdorff and
   packing measure of some digital expansions", arXiv:2204.04725,
   https://arxiv.org/abs/2204.04725, DOI: https://doi.org/10.4064/aa220124-25-11. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04725.ClustersAndGaps
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Consecutive Cluster Unions, Erratum Witness, and Proposition 3.1

Consecutive unions of clusters of type $(i, k)$, a concrete counterexample to Proposition 3.6
for $i \ge 1$ together with its valid $i = 0$ case, the sharp cluster-boundary
rounding theorem replacing Proposition 3.6, Proposition 3.1, and the limit of
`maxBasicDensity n l k` as $k \to \infty$ for Daniel Ingebretson, *The Hausdorff and packing
measure of some digital expansions* (`arXiv:2204.04725`), Section 3.2, verified under standard Lean
axioms.

## Main declarations

* **Consecutive cluster unions ($\mathfrak{C}_i^{(k)}$)**:
  `Papers.arxiv_2204_04725.consecutiveClusterUnion`,
  `Papers.arxiv_2204_04725.digitMeasure_consecutiveClusterUnion`,
  `Papers.arxiv_2204_04725.sInf_consecutiveClusterUnion`,
  `Papers.arxiv_2204_04725.sSup_consecutiveClusterUnion`,
  `Papers.arxiv_2204_04725.diam_consecutiveClusterUnion`,
  `Papers.arxiv_2204_04725.IsConsecutiveClusterUnion`,
  `Papers.arxiv_2204_04725.isConsecutiveClusterUnion_self_iff`.
* **Counterexample to Proposition 3.6 for $i \ge 1$ and true $i = 0$ case**:
  `Papers.arxiv_2204_04725.not_digitDensity_le_union_adjacent_cluster`,
  `Papers.arxiv_2204_04725.digitDensity_le_union_adjacent_zero_cluster`.
* **Cluster-boundary rounding and Proposition 3.1**:
  `Papers.arxiv_2204_04725.exists_consecutiveClusterUnion_succ_le_digitDensity`,
  `Papers.arxiv_2204_04725.digitDensity_le_levelUnion`,
  `Papers.arxiv_2204_04725.maxBasicDensity_eq_digitDensity_levelUnion`,
  `Papers.arxiv_2204_04725.tendsto_maxBasicDensity_digitSup_rpow_neg`.

## Source correspondence

* `main.tex` (`arXiv:2204.04725`):
  * Section 3.2 (lines 366–369): `consecutiveClusterUnion`, `IsConsecutiveClusterUnion`.
  *  (Proposition 3.6, lines 372–466): refuted for $i \ge 1$ by
    `not_digitDensity_le_union_adjacent_cluster`; proved for $i = 0$ by
    `digitDensity_le_union_adjacent_zero_cluster`; replaced by
    `exists_consecutiveClusterUnion_succ_le_digitDensity`.
  *  (Proposition 3.1, lines 244–252, 471–501):
    `digitDensity_le_levelUnion`, `maxBasicDensity_eq_digitDensity_levelUnion`,
    `tendsto_maxBasicDensity_digitSup_rpow_neg`.

## Formalization Notes

Proposition 3.6 in `arXiv:2204.04725` is false for $i \ge 1$: its proof
(line 406) asserts $|U \cup U'|^s \le |U|^s + |U'|^s$ while omitting the positive type-$(i, k)$
gap length in $|U \cup U'| = |U| + |U'| + g(i, k)$. At $(n, l, k, i) = (12, 13, 2, 1)$,
`not_digitDensity_le_union_adjacent_cluster` constructs an explicit counterexample where
$d(U \cup U') < d(U)$. Proposition 3.1 remains true and is proved via
`exists_consecutiveClusterUnion_succ_le_digitDensity`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2204_04725

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Consecutive Unions of Clusters of Type $(i, k)$ -/

section ConsecutiveClusters

/-- Union of the consecutive type-$(i, k)$ clusters indexed by $m \in [a, b]$. -/
noncomputable def consecutiveClusterUnion (n l i k a b : ℕ) (hn : 0 < n) : Set ℝ :=
  ⋃ m ∈ Finset.Icc a b, cluster n l i (wordOfNat n hn (k - i) m)

lemma consecutiveClusterUnion_def (n l i k a b : ℕ) (hn : 0 < n) :
    consecutiveClusterUnion n l i k a b hn =
      ⋃ m ∈ Finset.Icc a b, cluster n l i (wordOfNat n hn (k - i) m) := by rfl

@[simp, grind =]
lemma mem_consecutiveClusterUnion_iff {n l i k a b : ℕ} {hn : 0 < n} {x : ℝ} :
    x ∈ consecutiveClusterUnion n l i k a b hn ↔
      ∃ m ∈ Finset.Icc a b, x ∈ cluster n l i (wordOfNat n hn (k - i) m) := by
  simp [consecutiveClusterUnion_def]

/-- Compactness of `consecutiveClusterUnion`. -/
lemma isCompact_consecutiveClusterUnion (n l i k a b : ℕ) (hn : 0 < n) :
    IsCompact (consecutiveClusterUnion n l i k a b hn) := by
  rw [consecutiveClusterUnion_def]
  exact (Finset.Icc a b).isCompact_biUnion fun m _ ↦ isCompact_cluster n l i _

/-- Two distinct type-$(i, k)$ clusters intersect in at most one point (so have zero $\mu$-overlap
for $n \ge 2$, $n \le l$). -/
private lemma digitMeasure_cluster_inter_eq_zero {n l : ℕ} (hn : 2 ≤ n) (hl : n ≤ l) (i : ℕ)
    {w₁ w₂ : Dynamics.Word (Fin n)} (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂) :
    digitMeasure n l (cluster n l i w₁ ∩ cluster n l i w₂) = 0 := by
  have hl1 : 1 < l := lt_of_lt_of_le hn hl
  have _ := nullSingletonClass_digitMeasure hn hl
  have hval_ne : wordNatVal w₁ ≠ wordNatVal w₂ := fun h ↦
    hne (wordNatVal_inj_of_length_eq hlen h)
  have horder : ∀ {u₁ u₂ : Dynamics.Word (Fin n)}, u₁.length = u₂.length →
      wordNatVal u₁ < wordNatVal u₂ →
      cluster n l i u₁ ∩ cluster n l i u₂ ⊆ {digitWordVal l u₂} := by
    intro u₁ u₂ hu hlt x ⟨hx₁, hx₂⟩
    have hsub1 : cluster n l i u₁ ⊆ basicInterval n l u₁ := by
      rw [cluster_eq_wordMap_image_levelUnion, basicInterval_def]
      refine Set.image_mono ?_
      rw [← levelUnion_zero n l]; exact antitone_levelUnion hl (Nat.zero_le i)
    have hx₁' := hsub1 hx₁
    rw [basicInterval_eq_Icc] at hx₁'
    have hsep := digitWordVal_add_le_of_wordNatVal_lt (zero_lt_one.trans hl1) hl hu hlt
    have hx₂' : digitWordVal l u₂ ≤ x := (cluster_subset_Icc (by omega) hl1 i u₂ hx₂).1
    exact Set.mem_singleton_iff.mpr (le_antisymm (hx₁'.2.trans hsep) hx₂')
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · exact measure_mono_null (horder hlen hlt) (measure_singleton _)
  · rw [Set.inter_comm]
    exact measure_mono_null (horder hlen.symm hgt) (measure_singleton _)

/-- Measure of a finite union of `cluster n l i (wordOfNat ... m)` over a `Finset ℕ` bounded by
$n^{k - i}$. -/
private lemma digitMeasure_biUnion_cluster {n l i k : ℕ} (hn : 2 ≤ n) (hl : n ≤ l)
    (hn0 : 0 < n) (S : Finset ℕ) (hS : ∀ m ∈ S, m < n ^ (k - i)) :
    digitMeasure n l (⋃ m ∈ S, cluster n l i (wordOfNat n hn0 (k - i) m)) =
      (S.card : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ^ (k - i) := by
  classical
  have hl1 : 1 < l := lt_of_lt_of_le hn hl
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hS' : ∀ m ∈ s, m < n ^ (k - i) := fun m hm ↦ hS m (Finset.mem_insert_of_mem hm)
    have ha_lt : a < n ^ (k - i) := hS a (Finset.mem_insert_self a s)
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    have hmeas_a : MeasurableSet (cluster n l i (wordOfNat n hn0 (k - i) a)) :=
      (isClosed_cluster n l i _).measurableSet
    have hmeas_s : MeasurableSet (⋃ m ∈ s, cluster n l i (wordOfNat n hn0 (k - i) m)) :=
      MeasurableSet.biUnion s.countable_toSet fun m _ ↦ (isClosed_cluster n l i _).measurableSet
    have hnull_inter :
        digitMeasure n l
          (cluster n l i (wordOfNat n hn0 (k - i) a) ∩
            ⋃ m ∈ s, cluster n l i (wordOfNat n hn0 (k - i) m)) = 0 := by
      rw [Set.inter_iUnion₂]
      refine (measure_biUnion_null_iff s.countable_toSet).mpr fun m hm ↦ ?_
      have hne : wordOfNat n hn0 (k - i) a ≠ wordOfNat n hn0 (k - i) m := by
        intro heq
        have hv := congrArg wordNatVal heq
        rw [wordNatVal_wordOfNat hn0 ha_lt, wordNatVal_wordOfNat hn0 (hS' m hm)] at hv
        exact ha (hv ▸ hm)
      exact digitMeasure_cluster_inter_eq_zero hn hl i (by simp) hne
    have hadd := measure_union_add_inter
      (s := cluster n l i (wordOfNat n hn0 (k - i) a)) hmeas_s (μ := digitMeasure n l)
    rw [hnull_inter, add_zero] at hadd
    rw [hadd, ih hS', digitMeasure_cluster hn0 hl1 hl i, length_wordOfNat, add_comm]

/-- Exact $\mu$-measure of `consecutiveClusterUnion`:
$\mu(\bigcup_{m=a}^b C_m) = (b - a + 1) \cdot n^{-(k - i)}$ for $a \le b < n^{k - i}$. -/
theorem digitMeasure_consecutiveClusterUnion {n l i k a b : ℕ} (hn : 2 ≤ n) (hl : n ≤ l)
    (hn0 : 0 < n) (hab : a ≤ b) (hb : b < n ^ (k - i)) :
    digitMeasure n l (consecutiveClusterUnion n l i k a b hn0) =
      ((b - a + 1 : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ^ (k - i) := by
  rw [consecutiveClusterUnion_def,
    digitMeasure_biUnion_cluster hn hl hn0 (Finset.Icc a b)
      (fun m hm ↦ lt_of_le_of_lt (Finset.mem_Icc.mp hm).2 hb),
    Nat.card_Icc]
  congr 2; omega

/-- Monotonicity of cluster left endpoints with respect to the base-$n$ index. -/
private lemma sInf_cluster_wordOfNat_mono {n l i k : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l)
    {m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂) (h2 : m₂ < n ^ (k - i)) :
    sInf (cluster n l i (wordOfNat n hn (k - i) m₁)) ≤
      sInf (cluster n l i (wordOfNat n hn (k - i) m₂)) := by
  rw [sInf_cluster hn hl1, sInf_cluster hn hl1]
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · refine (digitWordVal_strictMono_wordNatVal hl1 hl (by simp) ?_).le
    rw [wordNatVal_wordOfNat hn (lt_of_lt_of_le hlt h2.le), wordNatVal_wordOfNat hn h2]
    exact hlt

/-- Monotonicity of cluster right endpoints with respect to the base-$n$ index. -/
private lemma sSup_cluster_wordOfNat_mono {n l i k : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l)
    {m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂) (h2 : m₂ < n ^ (k - i)) :
    sSup (cluster n l i (wordOfNat n hn (k - i) m₁)) ≤
      sSup (cluster n l i (wordOfNat n hn (k - i) m₂)) := by
  have hinf := sInf_cluster_wordOfNat_mono (i := i) (k := k) hn hl1 hl h12 h2
  rw [sInf_cluster hn hl1, sInf_cluster hn hl1] at hinf
  rw [sSup_cluster hn hl1, sSup_cluster hn hl1, length_wordOfNat, length_wordOfNat]
  linarith

/-- Exact infimum of `consecutiveClusterUnion`: the left endpoint of cluster $a$. -/
theorem sInf_consecutiveClusterUnion {n l i k a b : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l)
    (hab : a ≤ b) (hb : b < n ^ (k - i)) :
    sInf (consecutiveClusterUnion n l i k a b hn) =
      sInf (cluster n l i (wordOfNat n hn (k - i) a)) := by
  have ha_mem : sInf (cluster n l i (wordOfNat n hn (k - i) a)) ∈
      consecutiveClusterUnion n l i k a b hn := by
    rw [mem_consecutiveClusterUnion_iff, sInf_cluster hn hl1]
    exact ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩, left_mem_cluster hn i _⟩
  refine le_antisymm
    (csInf_le (isCompact_consecutiveClusterUnion n l i k a b hn).bddBelow ha_mem)
    (le_csInf ⟨_, ha_mem⟩ fun x hx ↦ ?_)
  rcases mem_consecutiveClusterUnion_iff.mp hx with ⟨m, hm, hxm⟩
  have hma : a ≤ m := (Finset.mem_Icc.mp hm).1
  have hmb : m < n ^ (k - i) := lt_of_le_of_lt (Finset.mem_Icc.mp hm).2 hb
  have hle1 := sInf_cluster_wordOfNat_mono (i := i) (k := k) hn hl1 hl hma hmb
  have hle2 : sInf (cluster n l i (wordOfNat n hn (k - i) m)) ≤ x := by
    rw [sInf_cluster hn hl1]; exact (cluster_subset_Icc hn hl1 i _ hxm).1
  exact hle1.trans hle2

/-- Exact supremum of `consecutiveClusterUnion`: the right endpoint of cluster $b$. -/
theorem sSup_consecutiveClusterUnion {n l i k a b : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l)
    (hab : a ≤ b) (hb : b < n ^ (k - i)) :
    sSup (consecutiveClusterUnion n l i k a b hn) =
      sSup (cluster n l i (wordOfNat n hn (k - i) b)) := by
  have hb_mem : sSup (cluster n l i (wordOfNat n hn (k - i) b)) ∈
      consecutiveClusterUnion n l i k a b hn := by
    rw [mem_consecutiveClusterUnion_iff, sSup_cluster hn hl1]
    exact ⟨b, Finset.mem_Icc.mpr ⟨hab, le_rfl⟩, right_mem_cluster hn hl1 i _⟩
  refine le_antisymm
    (csSup_le ⟨_, hb_mem⟩ fun x hx ↦ ?_)
    (le_csSup (isCompact_consecutiveClusterUnion n l i k a b hn).bddAbove hb_mem)
  rcases mem_consecutiveClusterUnion_iff.mp hx with ⟨m, hm, hxm⟩
  have hmb : m ≤ b := (Finset.mem_Icc.mp hm).2
  have hle1 : x ≤ sSup (cluster n l i (wordOfNat n hn (k - i) m)) := by
    rw [sSup_cluster hn hl1]; exact (cluster_subset_Icc hn hl1 i _ hxm).2
  exact hle1.trans (sSup_cluster_wordOfNat_mono (i := i) (k := k) hn hl1 hl hmb hb)

/-- Exact diameter of `consecutiveClusterUnion`: $\sup C_b - \inf C_a$. -/
theorem diam_consecutiveClusterUnion {n l i k a b : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l)
    (hab : a ≤ b) (hb : b < n ^ (k - i)) :
    Metric.diam (consecutiveClusterUnion n l i k a b hn) =
      sSup (cluster n l i (wordOfNat n hn (k - i) b)) -
        sInf (cluster n l i (wordOfNat n hn (k - i) a)) := by
  let U := consecutiveClusterUnion n l i k a b hn
  let L := sInf (cluster n l i (wordOfNat n hn (k - i) a))
  let R := sSup (cluster n l i (wordOfNat n hn (k - i) b))
  have hL_mem : L ∈ U := by
    rw [mem_consecutiveClusterUnion_iff]; dsimp [L]; rw [sInf_cluster hn hl1]
    exact ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩, left_mem_cluster hn i _⟩
  have hR_mem : R ∈ U := by
    rw [mem_consecutiveClusterUnion_iff]; dsimp [R]; rw [sSup_cluster hn hl1]
    exact ⟨b, Finset.mem_Icc.mpr ⟨hab, le_rfl⟩, right_mem_cluster hn hl1 i _⟩
  have hU_sub : U ⊆ Set.Icc L R := fun x hx ↦
    ⟨by dsimp [L]; rw [← sInf_consecutiveClusterUnion hn hl1 hl hab hb]
        exact csInf_le (isCompact_consecutiveClusterUnion n l i k a b hn).bddBelow hx,
     by dsimp [R]; rw [← sSup_consecutiveClusterUnion hn hl1 hl hab hb]
        exact le_csSup (isCompact_consecutiveClusterUnion n l i k a b hn).bddAbove hx⟩
  have hLR : L ≤ R := (hU_sub hL_mem).2
  refine le_antisymm ?_ ?_
  · exact (Metric.diam_mono hU_sub (Metric.isBounded_Icc L R)).trans_eq (Real.diam_Icc hLR)
  · calc R - L = dist L R := by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hLR)]
      _ ≤ Metric.diam U :=
          Metric.dist_le_diam_of_mem (isCompact_consecutiveClusterUnion n l i k a b hn).isBounded
            hL_mem hR_mem

/-- Diameter of `consecutiveClusterUnion` is strictly positive for $0 < n$, $1 < l$, $n \le l$. -/
private lemma diam_consecutiveClusterUnion_pos {n l i k a b : ℕ} (hn : 0 < n) (hl1 : 1 < l)
    (hl : n ≤ l) (hab : a ≤ b) (hb : b < n ^ (k - i)) :
    0 < Metric.diam (consecutiveClusterUnion n l i k a b hn) := by
  rw [diam_consecutiveClusterUnion hn hl1 hl hab hb]
  have hinf := sInf_cluster_wordOfNat_mono (i := i) (k := k) hn hl1 hl hab hb
  have hdiam_Oi_pos : 0 < Metric.diam (levelUnion n l i) := by
    rw [diam_levelUnion hn hl1 i]
    have hpow : 0 < (l : ℝ) ^ i * ((l : ℝ) - 1) :=
      mul_pos (pow_pos (by exact_mod_cast zero_lt_one.trans hl1) i)
        (sub_pos.mpr (by exact_mod_cast hl1))
    have h1 : 0 ≤ ((l : ℝ) - n) / ((l : ℝ) ^ i * ((l : ℝ) - 1)) :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast hl)) hpow.le
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
    · rw [digitSup_def]; simp only [Nat.cast_one, sub_self, zero_div, zero_add]
      rcases eq_or_lt_of_le hl with rfl | hlt
      · omega
      · exact div_pos (sub_pos.mpr (by exact_mod_cast hlt)) hpow
    · linarith [digitSup_pos hn2 hl1]
  have hpow_pos : 0 < (l : ℝ)⁻¹ ^ (k - i) := by positivity
  rw [sSup_cluster hn hl1, length_wordOfNat, sInf_cluster hn hl1]
  rw [sInf_cluster hn hl1, sInf_cluster hn hl1] at hinf
  nlinarith [mul_pos hpow_pos hdiam_Oi_pos]

/-- Predicate defining $\mathfrak{C}_i^{(k)}$, the family of consecutive unions of clusters of type
$(i, k)$. -/
def IsConsecutiveClusterUnion (n l i k : ℕ) (U : Set ℝ) : Prop :=
  i ≤ k ∧ ∃ (hn : 0 < n) (a b : ℕ), a ≤ b ∧ b < n ^ (k - i) ∧
    U = consecutiveClusterUnion n l i k a b hn

lemma isConsecutiveClusterUnion_def (n l i k : ℕ) (U : Set ℝ) :
    IsConsecutiveClusterUnion n l i k U =
      (i ≤ k ∧ ∃ (hn : 0 < n) (a b : ℕ), a ≤ b ∧ b < n ^ (k - i) ∧
        U = consecutiveClusterUnion n l i k a b hn) := by rfl

@[simp, grind =]
lemma isConsecutiveClusterUnion_iff {n l i k : ℕ} {U : Set ℝ} :
    IsConsecutiveClusterUnion n l i k U ↔
      i ≤ k ∧ ∃ (hn : 0 < n) (a b : ℕ), a ≤ b ∧ b < n ^ (k - i) ∧
        U = consecutiveClusterUnion n l i k a b hn := by rfl

/-- The unique element of $\mathfrak{C}_k^{(k)}$ (for $n > 0$) is $O_k$. -/
theorem isConsecutiveClusterUnion_self_iff {n l k : ℕ} (hn : 0 < n) {U : Set ℝ} :
    IsConsecutiveClusterUnion n l k k U ↔ U = levelUnion n l k := by
  rw [isConsecutiveClusterUnion_iff]
  constructor
  · rintro ⟨_, hn', a, b, hab, hb, rfl⟩
    rw [Nat.sub_self, pow_zero] at hb
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    rw [consecutiveClusterUnion_def, Nat.sub_self, Finset.Icc_self]
    simp
  · rintro rfl
    refine ⟨le_rfl, hn, 0, 0, le_rfl, by simp, ?_⟩
    rw [consecutiveClusterUnion_def, Nat.sub_self, Finset.Icc_self]
    simp

/-- A consecutive union of parent type-$(i + 1, k)$ clusters over $[q_1, q_2]$ equals the
consecutive union of child type-$(i, k)$ clusters over $[q_1 n, (q_2 + 1) n - 1]$. -/
private lemma consecutiveClusterUnion_succ_eq {n l i k q₁ q₂ : ℕ} (hn : 0 < n) (hik : i < k)
    (hq2 : q₂ < n ^ (k - (i + 1))) :
    consecutiveClusterUnion n l (i + 1) k q₁ q₂ hn =
      consecutiveClusterUnion n l i k (q₁ * n) ((q₂ + 1) * n - 1) hn := by
  have hd : k - i = k - (i + 1) + 1 := by omega
  ext x
  simp only [mem_consecutiveClusterUnion_iff, Finset.mem_Icc]
  constructor
  · rintro ⟨q, ⟨hq1, hq2'⟩, hxq⟩
    rw [cluster_succ_eq_iUnion] at hxq
    rcases Set.mem_iUnion.mp hxq with ⟨j, hxj⟩
    let m := q * n + (j : ℕ)
    have hm_lt : m < n ^ (k - i) := by
      have hq_lt : q < n ^ (k - (i + 1)) := lt_of_le_of_lt hq2' hq2
      rw [hd, pow_succ]
      have : (q + 1) * n ≤ n ^ (k - (i + 1)) * n := Nat.mul_le_mul_right n hq_lt
      have : m < (q + 1) * n := by dsimp [m]; rw [Nat.add_mul, one_mul]; omega
      omega
    have hm_div : m / n = q := by
      dsimp [m]; rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, add_zero]
    have hm_mod : m % n = (j : ℕ) := by
      dsimp [m]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hw : wordOfNat n hn (k - i) m = wordOfNat n hn (k - (i + 1)) q ++ [j] := by
      rw [hd, wordOfNat_succ_right hn (hd ▸ hm_lt), hm_div]
      congr 2; ext; exact hm_mod
    refine ⟨m, ⟨?_, ?_⟩, hw ▸ hxj⟩
    · have : q₁ * n ≤ q * n := Nat.mul_le_mul_right n hq1
      omega
    · have h1 : (q + 1) * n ≤ (q₂ + 1) * n := Nat.mul_le_mul_right n (Nat.succ_le_succ hq2')
      have h2 : m + 1 ≤ (q + 1) * n := by dsimp [m]; rw [Nat.add_mul, one_mul]; omega
      omega
  · rintro ⟨m, ⟨hm1, hm2⟩, hxm⟩
    have hm_lt : m < n ^ (k - i) := by
      rw [hd, pow_succ]
      have : (q₂ + 1) * n ≤ n ^ (k - (i + 1)) * n := Nat.mul_le_mul_right n hq2
      have : 0 < (q₂ + 1) * n := Nat.mul_pos (Nat.succ_pos q₂) hn
      omega
    have hq1 : q₁ ≤ m / n := by
      rw [Nat.le_div_iff_mul_le hn]; exact hm1
    have hq2' : m / n ≤ q₂ := by
      have : m / n < q₂ + 1 := by
        rw [Nat.div_lt_iff_lt_mul hn]
        have : 0 < (q₂ + 1) * n := Nat.mul_pos (Nat.succ_pos q₂) hn
        omega
      omega
    refine ⟨m / n, ⟨hq1, hq2'⟩, ?_⟩
    rw [cluster_succ_eq_iUnion]
    refine Set.mem_iUnion.mpr ⟨⟨m % n, Nat.mod_lt m hn⟩, ?_⟩
    have hw : wordOfNat n hn (k - i) m =
        wordOfNat n hn (k - (i + 1)) (m / n) ++ [⟨m % n, Nat.mod_lt m hn⟩] := by
      rw [hd, wordOfNat_succ_right hn (hd ▸ hm_lt)]
    exact hw ▸ hxm

/-- Density of a single type-$(i, k)$ cluster equals `digitDensity n l (levelUnion n l i)`. -/
private lemma digitDensity_cluster {n l : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l) (i : ℕ)
    (τ : Dynamics.Word (Fin n)) :
    digitDensity n l (cluster n l i τ) = digitDensity n l (levelUnion n l i) := by
  have hsub : levelUnion n l i ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [← levelUnion_zero n l]; exact antitone_levelUnion hl (Nat.zero_le i)
  rw [cluster_eq_wordMap_image_levelUnion, digitDensity_image_wordMap hn hl1 hl τ hsub]

/-- Density of $O_i$ is strictly increasing in $i$: $d(O_i) < d(O_{i+1})$ for $n \ge 2$, $n < l$. -/
private lemma digitDensity_levelUnion_lt_succ {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) (i : ℕ) :
    digitDensity n l (levelUnion n l i) < digitDensity n l (levelUnion n l (i + 1)) := by
  have hn0 : 0 < n := by omega
  have hl1 : 1 < l := by omega
  have hs : 0 < digitDim n l := digitDim_pos hn hl1
  rw [digitDensity_levelUnion hn0 hl1 hl.le i, digitDensity_levelUnion hn0 hl1 hl.le (i + 1)]
  rw [Real.rpow_neg Metric.diam_nonneg, Real.rpow_neg Metric.diam_nonneg]
  have hd_pos : 0 < Metric.diam (levelUnion n l (i + 1)) := by
    rw [diam_levelUnion hn0 hl1 (i + 1)]
    have hpow : 0 < (l : ℝ) ^ (i + 1) * ((l : ℝ) - 1) :=
      mul_pos (pow_pos (by exact_mod_cast zero_lt_one.trans hl1) _)
        (sub_pos.mpr (by exact_mod_cast hl1))
    have hnl : (0 : ℝ) < (l : ℝ) - n := sub_pos.mpr (by exact_mod_cast hl)
    linarith [digitSup_pos hn hl1, div_pos hnl hpow]
  have hd_lt : Metric.diam (levelUnion n l (i + 1)) < Metric.diam (levelUnion n l i) :=
    diam_levelUnion_strictAnti hn0 hl (Nat.lt_succ_self i)
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hd_pos _)
    (Real.rpow_lt_rpow hd_pos.le hd_lt hs)

end ConsecutiveClusters

/-! ### Section 2: Counterexample to Proposition 3.6 (`i ≥ 1`) and True `i = 0` Case -/

section Proposition36Erratum

/-- Concrete counterexample to single-cluster adjunction density monotonicity for $i \ge 1$:
at $n = 12, l = 13, k = 2, i = 1$, $U = C([0]) \cup C([1]) \in \mathfrak{C}_1^{(2)}$ is a
consecutive union of two clusters of type $(1, 2)$, $U' = C([2])$ is a cluster of type $(1, 2)$
separated from $U$ by the type-$(1, 2)$ gap $(25 / 169, 26 / 169)$, yet
$d(U \cup U') < d(U)$. -/
theorem not_digitDensity_le_union_adjacent_cluster :
    ∃ (n l k i : ℕ) (U U' : Set ℝ),
      2 ≤ n ∧ n < l ∧ 1 ≤ k ∧ i < k ∧
      IsConsecutiveClusterUnion n l i k U ∧
      IsClusterOfType n l i k U' ∧
      (∃ (hn : 0 < n) (a b : ℕ), a < b ∧ b < n ^ (k - i) ∧
        U = consecutiveClusterUnion n l i k a b hn) ∧
      IsGapOfType n l i k (Set.Ioo (sSup U) (sInf U')) ∧
      digitDensity n l (U ∪ U') < digitDensity n l U := by
  have hn12 : 0 < 12 := by omega
  have h12_2 : 2 ≤ 12 := by omega
  have h12_13 : 12 < 13 := by omega
  have hl13 : 1 < 13 := by omega
  let U := consecutiveClusterUnion 12 13 1 2 0 1 hn12
  let U' := cluster 12 13 1 [⟨2, by omega⟩]
  have hU_consec : IsConsecutiveClusterUnion 12 13 1 2 U :=
    isConsecutiveClusterUnion_iff.mpr ⟨by omega, hn12, 0, 1, by omega, by norm_num, rfl⟩
  have hU'_type : IsClusterOfType 12 13 1 2 U' :=
    isClusterOfType_iff.mpr ⟨by omega, [⟨2, by omega⟩], by simp, rfl⟩
  have hw0 : wordOfNat 12 hn12 (2 - 1) 0 = [⟨0, by omega⟩] := by
    rw [show 2 - 1 = 1 from rfl, wordOfNat_def]; simp
  have hw1 : wordOfNat 12 hn12 (2 - 1) 1 = [⟨1, by omega⟩] := by
    rw [show 2 - 1 = 1 from rfl, wordOfNat_def]; simp
  have hw2 : wordOfNat 12 hn12 (2 - 1) 2 = [⟨2, by omega⟩] := by
    rw [show 2 - 1 = 1 from rfl, wordOfNat_def]; simp
  have hU_union_eq : U ∪ U' = consecutiveClusterUnion 12 13 1 2 0 2 hn12 := by
    ext x
    simp only [U, U', Set.mem_union, mem_consecutiveClusterUnion_iff, Finset.mem_Icc]
    constructor
    · rintro (⟨m, hm, hxm⟩ | hxm)
      · exact ⟨m, ⟨hm.1, by omega⟩, hxm⟩
      · exact ⟨2, ⟨by omega, le_rfl⟩, hw2.symm ▸ hxm⟩
    · rintro ⟨m, ⟨hm0, hm2⟩, hxm⟩
      rcases lt_or_eq_of_le hm2 with hlt | rfl
      · exact Or.inl ⟨m, ⟨hm0, by omega⟩, hxm⟩
      · exact Or.inr (hw2 ▸ hxm)
  have hgap : IsGapOfType 12 13 1 2 (Set.Ioo (sSup U) (sInf U')) := by
    rw [sSup_consecutiveClusterUnion hn12 hl13 h12_13.le (by omega) (by norm_num), hw1]
    exact isGapOfType_iff.mpr ⟨le_rfl, by omega,
      Or.inr ⟨by omega, [], ⟨1, by omega⟩, by decide, rfl, rfl⟩⟩
  have hdiam_O1 : Metric.diam (levelUnion 12 13 1) = (12 : ℝ) / 13 := by
    rw [levelUnion_one hn12, Real.diam_Icc (by positivity), sub_zero]; norm_num
  have hdiam_U : Metric.diam U = (25 : ℝ) / 169 := by
    rw [diam_consecutiveClusterUnion hn12 hl13 h12_13.le (by omega) (by norm_num),
      hw1, hw0, sSup_cluster hn12 hl13, sInf_cluster hn12 hl13, hdiam_O1]
    simp [digitWordVal_cons, digitWordVal_nil]; norm_num
  have hdiam_UU' : Metric.diam (U ∪ U') = (38 : ℝ) / 169 := by
    rw [hU_union_eq, diam_consecutiveClusterUnion hn12 hl13 h12_13.le (by omega) (by norm_num),
      hw2, hw0, sSup_cluster hn12 hl13, sInf_cluster hn12 hl13, hdiam_O1]
    simp [digitWordVal_cons, digitWordVal_nil]; norm_num
  have hμ_U : (digitMeasure 12 13 U).toReal = (2 : ℝ) / 12 := by
    rw [digitMeasure_consecutiveClusterUnion h12_2 h12_13.le hn12 (by omega) (by norm_num)]
    simp [ENNReal.toReal_mul, div_eq_mul_inv]
  have hμ_UU' : (digitMeasure 12 13 (U ∪ U')).toReal = (3 : ℝ) / 12 := by
    rw [hU_union_eq,
      digitMeasure_consecutiveClusterUnion h12_2 h12_13.le hn12 (by omega) (by norm_num)]
    simp [ENNReal.toReal_mul, div_eq_mul_inv]
  have hs_gt : (31 : ℝ) / 32 < digitDim 12 13 := by
    have hlog13 : 0 < Real.log ((13 : ℕ) : ℝ) := Real.log_pos (by norm_num)
    rw [digitDim_def, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 32) hlog13]
    have hpow : ((13 : ℕ) : ℝ) ^ (31 : ℕ) < ((12 : ℕ) : ℝ) ^ (32 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    norm_num at hlog ⊢
    linarith
  have hratio_gt : (3 : ℝ) / 2 < ((38 : ℝ) / 25) ^ digitDim 12 13 := by
    have h1 : ((3 : ℝ) / 2) ^ (32 : ℕ) < ((38 : ℝ) / 25) ^ (31 : ℕ) := by norm_num
    have h2 : (3 : ℝ) / 2 < ((38 : ℝ) / 25) ^ ((31 : ℝ) / 32) := by
      have h32_pos : (0 : ℝ) < 32 := by norm_num
      have hpow_lt : ((3 : ℝ) / 2) ^ (32 : ℝ) < (((38 : ℝ) / 25) ^ ((31 : ℝ) / 32)) ^ (32 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 38 / 25),
          div_mul_cancel₀ _ h32_pos.ne']
        exact_mod_cast h1
      by_contra hge
      push Not at hge
      have hmono := Real.rpow_le_rpow (by positivity) hge h32_pos.le
      linarith
    exact h2.trans (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hs_gt)
  have hdens_lt : digitDensity 12 13 (U ∪ U') < digitDensity 12 13 U := by
    rw [digitDensity_def, digitDensity_def, hμ_UU', hμ_U, hdiam_UU', hdiam_U]
    have h25_pos : 0 < ((25 : ℝ) / 169) ^ digitDim 12 13 := by positivity
    have h38_pos : 0 < ((38 : ℝ) / 169) ^ digitDim 12 13 := by positivity
    rw [div_lt_div_iff₀ h38_pos h25_pos]
    have hdiv_rpow : ((38 : ℝ) / 169) ^ digitDim 12 13 / ((25 : ℝ) / 169) ^ digitDim 12 13 =
        ((38 : ℝ) / 25) ^ digitDim 12 13 := by
      rw [← Real.div_rpow (by positivity) (by positivity)]
      congr 1; ring
    have hmul : (3 : ℝ) / 2 * ((25 : ℝ) / 169) ^ digitDim 12 13 <
        ((38 : ℝ) / 169) ^ digitDim 12 13 := by
      rw [← lt_div_iff₀ h25_pos, hdiv_rpow]; exact hratio_gt
    linarith
  exact ⟨12, 13, 2, 1, U, U', h12_2, h12_13, by omega, by omega, hU_consec, hU'_type,
    ⟨hn12, 0, 1, by omega, by norm_num, rfl⟩, hgap, hdens_lt⟩

/-- Concave-power quasiconvexity lemma: for $0 < s < 1$, $a, b \ge 0$, and $c + d t > 0$ on
$[t_1, t_2]$, the ratio $(a + b t) / (c + d t)^s$ achieves its maximum on $[t_1, t_2]$ at one of
the endpoints $t_1$ or $t_2$. -/
private lemma div_rpow_le_max_of_mem_Icc (s a b c d t₁ t₂ t : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht1_nonneg : 0 ≤ t₁) (hcd1 : 0 < c + d * t₁)
    (hcd2 : 0 < c + d * t₂) (ht : t ∈ Set.Icc t₁ t₂) :
    (a + b * t) / (c + d * t) ^ s ≤
      max ((a + b * t₁) / (c + d * t₁) ^ s) ((a + b * t₂) / (c + d * t₂) ^ s) := by
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with rfl | hlt
  · have hteq : t = t₁ := le_antisymm ht.2 ht.1
    rw [hteq]; exact le_max_left _ _
  · let θ := (t₂ - t) / (t₂ - t₁)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr hlt).le
    have hθ1 : 0 ≤ 1 - θ := by
      dsimp [θ]; rw [sub_nonneg, div_le_one (sub_pos.mpr hlt)]; linarith [ht.1]
    have hθ_sum : θ + (1 - θ) = 1 := by ring
    have ht_eq : t = θ * t₁ + (1 - θ) * t₂ := by
      dsimp [θ]; field_simp [(sub_pos.mpr hlt).ne']; ring
    have hcd_eq : c + d * t = θ * (c + d * t₁) + (1 - θ) * (c + d * t₂) := by
      rw [ht_eq]; ring
    have hcd_pos : 0 < c + d * t := by
      rw [hcd_eq]
      rcases eq_or_lt_of_le hθ0 with h0 | hp
      · rw [← h0, zero_mul, zero_add, sub_zero, one_mul]; exact hcd2
      · linarith [mul_pos hp hcd1, mul_nonneg hθ1 hcd2.le]
    have hconc := (Real.concaveOn_rpow hs0.le hs1.le).2
      (Set.mem_Ici.mpr hcd1.le) (Set.mem_Ici.mpr hcd2.le) hθ0 hθ1 hθ_sum
    simp only [smul_eq_mul] at hconc
    rw [← hcd_eq] at hconc
    let M := max ((a + b * t₁) / (c + d * t₁) ^ s) ((a + b * t₂) / (c + d * t₂) ^ s)
    have hM0 : 0 ≤ M :=
      le_trans (div_nonneg (by nlinarith) (Real.rpow_pos_of_pos hcd1 s).le) (le_max_left _ _)
    have h1 : a + b * t₁ ≤ M * (c + d * t₁) ^ s :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hcd1 s)).mp (le_max_left _ _)
    have h2 : a + b * t₂ ≤ M * (c + d * t₂) ^ s :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hcd2 s)).mp (le_max_right _ _)
    have hnum_eq : a + b * t = θ * (a + b * t₁) + (1 - θ) * (a + b * t₂) := by
      rw [ht_eq]; ring
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hcd_pos s)]
    calc a + b * t = θ * (a + b * t₁) + (1 - θ) * (a + b * t₂) := hnum_eq
      _ ≤ θ * (M * (c + d * t₁) ^ s) + (1 - θ) * (M * (c + d * t₂) ^ s) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hθ0) (mul_le_mul_of_nonneg_left h2 hθ1)
      _ = M * (θ * (c + d * t₁) ^ s + (1 - θ) * (c + d * t₂) ^ s) := by ring
      _ ≤ M * (c + d * t) ^ s := mul_le_mul_of_nonneg_left hconc hM0

/-- Single-cluster adjunction density monotonicity for $i = 0$: when $U \in \mathfrak{C}_0^{(k)}$
is a consecutive union of at least two level-$k$ basic intervals and $U'$ is an adjacent level-$k$
basic interval sharing an endpoint with $U$ (zero-length gap), $d(U) \le d(U \cup U')$. -/
theorem digitDensity_le_union_adjacent_zero_cluster {n l k a b : ℕ} (hn : 2 ≤ n) (hl : n < l)
    (hk : 1 ≤ k) (hn0 : 0 < n) (hab : a < b) (hb : b + 1 < n ^ k)
    (hndiv : ¬ n ∣ (b + 1)) :
    digitDensity n l (consecutiveClusterUnion n l 0 k a b hn0) ≤
      digitDensity n l (consecutiveClusterUnion n l 0 k a b hn0 ∪
        basicInterval n l (wordOfNat n hn0 k (b + 1))) := by
  have hl1 : 1 < l := by omega
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast zero_lt_one.trans hl1
  have hs0 : 0 < digitDim n l := digitDim_pos hn hl1
  have hs1 : digitDim n l < 1 := digitDim_lt_one hl1 hl
  have hsub0 : k - 0 = k := Nat.sub_zero k
  let U := consecutiveClusterUnion n l 0 k a b hn0
  let U' := basicInterval n l (wordOfNat n hn0 k (b + 1))
  have hUU'_eq : U ∪ U' = consecutiveClusterUnion n l 0 k a (b + 1) hn0 := by
    ext x
    simp only [U, U', Set.mem_union, mem_consecutiveClusterUnion_iff, Finset.mem_Icc, hsub0,
      cluster_zero]
    constructor
    · rintro (⟨m, hm, hxm⟩ | hxm)
      · exact ⟨m, ⟨hm.1, Nat.le_succ_of_le hm.2⟩, hxm⟩
      · exact ⟨b + 1, ⟨by omega, le_rfl⟩, hxm⟩
    · rintro ⟨m, ⟨hma, hmb⟩, hxm⟩
      rcases lt_or_eq_of_le hmb with hlt | rfl
      · exact Or.inl ⟨m, ⟨hma, by omega⟩, hxm⟩
      · exact Or.inr hxm
  have hdiam_U_pos : 0 < Metric.diam U :=
    diam_consecutiveClusterUnion_pos hn0 hl1 hl.le hab.le
      (by simpa [hsub0] using Nat.lt_of_succ_lt hb)
  have hdiam_step : Metric.diam (U ∪ U') = Metric.diam U + 1 / (l : ℝ) ^ k := by
    rw [hUU'_eq,
      diam_consecutiveClusterUnion hn0 hl1 hl.le (by omega) (by simpa [hsub0] using hb),
      diam_consecutiveClusterUnion hn0 hl1 hl.le hab.le
        (by simpa [hsub0] using Nat.lt_of_succ_lt hb)]
    have hsep := (adjacent_cluster_gap_exists_type (l := l) hn0 hl1 hk
      (by simpa [hsub0] using hb)).1 hndiv
    have hsup_eq : sSup (cluster n l 0 (wordOfNat n hn0 (k - 0) (b + 1))) -
        sInf (cluster n l 0 (wordOfNat n hn0 (k - 0) (b + 1))) = 1 / (l : ℝ) ^ k := by
      rw [sSup_cluster hn0 hl1, sInf_cluster hn0 hl1, length_wordOfNat, hsub0,
        levelUnion_zero, Real.diam_Icc zero_le_one, sub_zero, mul_one, add_sub_cancel_left,
        inv_pow, one_div]
    rw [gapLength_zero] at hsep
    linarith [hsep.1, hsup_eq]
  have hdiam_U_ge : ((b - a + 1 : ℕ) : ℝ) / (l : ℝ) ^ k ≤ Metric.diam U := by
    have hstep_all : ∀ m : ℕ, m + 1 < n ^ k →
        sInf (cluster n l 0 (wordOfNat n hn0 k m)) + 1 / (l : ℝ) ^ k ≤
          sInf (cluster n l 0 (wordOfNat n hn0 k (m + 1))) := by
      intro m hm
      rw [sInf_cluster hn0 hl1, sInf_cluster hn0 hl1]
      have hsep := digitWordVal_add_le_of_wordNatVal_lt (zero_lt_one.trans hl1) hl.le
        (by simp : (wordOfNat n hn0 k m).length = (wordOfNat n hn0 k (m + 1)).length)
        (by rw [wordNatVal_wordOfNat hn0 (Nat.lt_of_succ_lt hm), wordNatVal_wordOfNat hn0 hm]
            exact Nat.lt_succ_self m)
      rw [length_wordOfNat, inv_pow, ← one_div] at hsep; exact hsep
    have htele : ∀ t : ℕ, a + t < n ^ k →
        sInf (cluster n l 0 (wordOfNat n hn0 k a)) + (t : ℝ) / (l : ℝ) ^ k ≤
          sInf (cluster n l 0 (wordOfNat n hn0 k (a + t))) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have h1 := ih (Nat.lt_of_succ_lt ht)
        have h2 := hstep_all (a + t) (by simpa [Nat.add_assoc] using ht)
        have hsum : ((t + 1 : ℕ) : ℝ) / (l : ℝ) ^ k = (t : ℝ) / (l : ℝ) ^ k + 1 / (l : ℝ) ^ k := by
          rw [Nat.cast_add, Nat.cast_one, add_div]
        rw [← Nat.add_assoc, hsum]
        linarith
    have h1 := htele (b - a) (by rw [Nat.add_sub_cancel' hab.le]; exact Nat.lt_of_succ_lt hb)
    rw [Nat.add_sub_cancel' hab.le] at h1
    rw [diam_consecutiveClusterUnion hn0 hl1 hl.le hab.le
      (by simpa [hsub0] using Nat.lt_of_succ_lt hb), hsub0]
    have hlast : sSup (cluster n l 0 (wordOfNat n hn0 k b)) -
        sInf (cluster n l 0 (wordOfNat n hn0 k b)) = 1 / (l : ℝ) ^ k := by
      rw [sSup_cluster hn0 hl1, sInf_cluster hn0 hl1, length_wordOfNat,
        levelUnion_zero, Real.diam_Icc zero_le_one, sub_zero, mul_one, add_sub_cancel_left,
        inv_pow, one_div]
    rw [Nat.cast_add, Nat.cast_one, add_div]
    linarith
  have hμ_U : (digitMeasure n l U).toReal = ((b - a + 1 : ℕ) : ℝ) * (n : ℝ)⁻¹ ^ k := by
    rw [digitMeasure_consecutiveClusterUnion hn hl.le hn0 hab.le
      (by simpa [hsub0] using Nat.lt_of_succ_lt hb), hsub0,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  have hμ_UU' : (digitMeasure n l (U ∪ U')).toReal =
      (((b - a + 1 : ℕ) : ℝ) + 1) * (n : ℝ)⁻¹ ^ k := by
    rw [hUU'_eq, digitMeasure_consecutiveClusterUnion hn hl.le hn0 (by omega)
      (by simpa [hsub0] using hb), hsub0,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    have : b + 1 - a + 1 = (b - a + 1) + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_one]
  let p : ℝ := ((b - a + 1 : ℕ) : ℝ)
  let δ : ℝ := 1 / (l : ℝ) ^ k
  have hp_pos : 0 < p := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hratio_le : δ / Metric.diam U ≤ 1 / p := by
    rw [div_le_div_iff₀ hdiam_U_pos hp_pos, one_mul]
    have hmul : p * δ = ((b - a + 1 : ℕ) : ℝ) / (l : ℝ) ^ k := by dsimp [p, δ]; ring
    linarith [hdiam_U_ge]
  have hbern : (1 + δ / Metric.diam U) ^ digitDim n l ≤ 1 + δ / Metric.diam U := by
    have hge1 : 1 ≤ 1 + δ / Metric.diam U := by linarith [div_pos hδ_pos hdiam_U_pos]
    exact (Real.rpow_le_rpow_of_exponent_le hge1 hs1.le).trans_eq (Real.rpow_one _)
  have hscale : (Metric.diam (U ∪ U')) ^ digitDim n l ≤
      ((p + 1) / p) * (Metric.diam U) ^ digitDim n l := by
    have hfac : Metric.diam (U ∪ U') = (1 + δ / Metric.diam U) * Metric.diam U := by
      rw [hdiam_step, add_mul, one_mul, div_mul_cancel₀ _ hdiam_U_pos.ne']
    rw [hfac, Real.mul_rpow (by linarith [div_pos hδ_pos hdiam_U_pos]) hdiam_U_pos.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hdiam_U_pos.le _)
    calc (1 + δ / Metric.diam U) ^ digitDim n l
        ≤ 1 + δ / Metric.diam U := hbern
      _ ≤ 1 + 1 / p := by linarith
      _ = (p + 1) / p := by field_simp [hp_pos.ne']
  rw [digitDensity_def, digitDensity_def, hμ_U, hμ_UU']
  have hD_rpow : 0 < (Metric.diam U) ^ digitDim n l := Real.rpow_pos_of_pos hdiam_U_pos _
  have hDU'_rpow : 0 < (Metric.diam (U ∪ U')) ^ digitDim n l := by
    rw [hdiam_step]; exact Real.rpow_pos_of_pos (by linarith) _
  rw [div_le_div_iff₀ hD_rpow hDU'_rpow]
  have hnk_nn : 0 ≤ (n : ℝ)⁻¹ ^ k := by positivity
  calc p * (n : ℝ)⁻¹ ^ k * (Metric.diam (U ∪ U')) ^ digitDim n l
      ≤ p * (n : ℝ)⁻¹ ^ k * (((p + 1) / p) * (Metric.diam U) ^ digitDim n l) :=
        mul_le_mul_of_nonneg_left hscale (mul_nonneg hp_pos.le hnk_nn)
    _ = (p + 1) * (n : ℝ)⁻¹ ^ k * (Metric.diam U) ^ digitDim n l := by
        field_simp [hp_pos.ne']

end Proposition36Erratum

/-! ### Section 3: Cluster-Boundary Rounding and Proposition 3.1 -/

section Proposition31

/-- Step formula for `sSup` inside a single parent cluster: when $n \nmid (m + 1)$,
$\sup C_{m + 1} = \sup C_m + l^i / l^k$. -/
private lemma sSup_cluster_wordOfNat_succ_same_parent {n l i k m : ℕ} (hn : 0 < n) (hl : 1 < l)
    (hik : i < k) (hm : m + 1 < n ^ (k - i)) (hndiv : ¬ n ∣ (m + 1)) :
    sSup (cluster n l i (wordOfNat n hn (k - i) (m + 1))) =
      sSup (cluster n l i (wordOfNat n hn (k - i) m)) + (l : ℝ) ^ i / (l : ℝ) ^ k := by
  have hinf := (adjacent_cluster_gap_exists_type (l := l) hn hl hik hm).1 hndiv
  have hinf' := hinf.2
  rw [sSup_cluster hn hl, sSup_cluster hn hl, length_wordOfNat, length_wordOfNat]
  rw [sInf_cluster hn hl, sInf_cluster hn hl] at hinf'
  linarith

/-- Affine formula for the right endpoint of `wordOfNat n hn (k - i) (q * n + r)` for $r < n$. -/
private lemma sSup_cluster_in_parent {n l i k q r : ℕ} (hn : 0 < n) (hl : 1 < l) (hik : i < k)
    (hq : q < n ^ (k - (i + 1))) (hr : r < n) :
    sSup (cluster n l i (wordOfNat n hn (k - i) (q * n + r))) =
      sSup (cluster n l i (wordOfNat n hn (k - i) (q * n))) +
        (r : ℝ) * ((l : ℝ) ^ i / (l : ℝ) ^ k) := by
  have hd : k - i = k - (i + 1) + 1 := by omega
  induction r with
  | zero => simp
  | succ r ih =>
    have hr_lt : r < n := Nat.lt_of_succ_lt hr
    have hm_lt : (q * n + r) + 1 < n ^ (k - i) := by
      rw [hd, pow_succ]
      have : (q + 1) * n ≤ n ^ (k - (i + 1)) * n := Nat.mul_le_mul_right n hq
      have : q * n + r + 1 < (q + 1) * n := by rw [Nat.add_mul, one_mul]; omega
      omega
    have hndiv : ¬ n ∣ (q * n + r + 1) := by
      intro ⟨t, ht⟩
      have hmod : (q * n + (r + 1)) % n = 0 := by rw [← Nat.add_assoc, ht, Nat.mul_mod_right]
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr] at hmod
      omega
    rw [show q * n + (r + 1) = (q * n + r) + 1 by omega,
      sSup_cluster_wordOfNat_succ_same_parent hn hl hik hm_lt hndiv,
      ih hr_lt, Nat.cast_add, Nat.cast_one]
    ring

/-- Affine formula for the left endpoint of `wordOfNat n hn (k - i) (q * n + r)` for $r < n$. -/
private lemma sInf_cluster_in_parent {n l i k q r : ℕ} (hn : 0 < n) (hl : 1 < l) (hik : i < k)
    (hq : q < n ^ (k - (i + 1))) (hr : r < n) :
    sInf (cluster n l i (wordOfNat n hn (k - i) (q * n + r))) =
      sInf (cluster n l i (wordOfNat n hn (k - i) (q * n))) +
        (r : ℝ) * ((l : ℝ) ^ i / (l : ℝ) ^ k) := by
  have hsup := sSup_cluster_in_parent (l := l) hn hl hik hq hr
  rw [sSup_cluster hn hl, sSup_cluster hn hl, length_wordOfNat, length_wordOfNat] at hsup
  rw [sInf_cluster hn hl, sInf_cluster hn hl]
  linarith

/-- Difference between the right endpoint and left endpoint of a single type-$(i, k)$ cluster
equals $l^i / l^k - \mathrm{gapLength}(n, l, i, k)$. -/
private lemma cluster_sSup_sub_sInf_add_gap {n l i k m : ℕ} (hn : 0 < n) (hl : 1 < l)
    (hik : i < k) :
    sSup (cluster n l i (wordOfNat n hn (k - i) m)) -
      sInf (cluster n l i (wordOfNat n hn (k - i) m)) + gapLength n l i k =
      (l : ℝ) ^ i / (l : ℝ) ^ k := by
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast zero_lt_one.trans hl
  have hpow : (l : ℝ)⁻¹ ^ (k - i) = (l : ℝ) ^ i / (l : ℝ) ^ k := by
    have hk : (l : ℝ) ^ k = (l : ℝ) ^ (k - i) * (l : ℝ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hik.le]
    rw [inv_pow, eq_div_iff (pow_pos hl_pos k).ne', hk, ← mul_assoc,
      inv_mul_cancel₀ (pow_pos hl_pos _).ne', one_mul]
  rw [sSup_cluster hn hl, sInf_cluster hn hl, length_wordOfNat, add_sub_cancel_left]
  have h1 : 1 - Metric.diam (levelUnion n l i) = gapLength n l i i := by
    have hl1 : (l : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hl.ne')
    have hgeom : (∑ r ∈ Finset.range i, (l : ℝ) ^ r) * ((l : ℝ) - 1) = (l : ℝ) ^ i - 1 :=
      geom_sum_mul (l : ℝ) i
    rw [diam_levelUnion hn hl i, digitSup_def, gapLength_def]
    field_simp [hl1, (pow_pos hl_pos i).ne']
    nlinarith [hgeom]
  have hgap_scale : (l : ℝ)⁻¹ ^ (k - i) * gapLength n l i i = gapLength n l i k := by
    rw [hpow, gapLength_def, gapLength_def]
    field_simp [(pow_pos hl_pos i).ne', (pow_pos hl_pos k).ne']
  rw [← hgap_scale, ← h1, ← mul_add, add_sub_cancel, mul_one, hpow]

/-- Inside a single parent cluster (`q * n ≤ a ≤ b < (q + 1) * n`), any consecutive union of
type-$(i, k)$ clusters has density bounded by the density of the parent type-$(i + 1, k)$
cluster. -/
private lemma digitDensity_le_parent_of_same_parent {n l i k q a b : ℕ} (hn : 2 ≤ n) (hl : n < l)
    (hik : i < k) (hn0 : 0 < n) (hq : q < n ^ (k - (i + 1)))
    (ha : q * n ≤ a) (hab : a ≤ b) (hb : b < (q + 1) * n) :
    digitDensity n l (consecutiveClusterUnion n l i k a b hn0) ≤
      digitDensity n l (consecutiveClusterUnion n l (i + 1) k q q hn0) := by
  have hl1 : 1 < l := by omega
  have hs0 : 0 < digitDim n l := digitDim_pos hn hl1
  have hs1 : digitDim n l < 1 := digitDim_lt_one hl1 hl
  have hd : k - i = k - (i + 1) + 1 := by omega
  have hq_bound : (q + 1) * n ≤ n ^ (k - i) := by
    rw [hd, pow_succ]; exact Nat.mul_le_mul_right n hq
  have hb_lt : b < n ^ (k - i) := lt_of_lt_of_le hb hq_bound
  have h_parent_eq :
      consecutiveClusterUnion n l (i + 1) k q q hn0 =
        consecutiveClusterUnion n l i k (q * n) ((q + 1) * n - 1) hn0 :=
    consecutiveClusterUnion_succ_eq hn0 hik hq
  have h_single_le :
      digitDensity n l (consecutiveClusterUnion n l i k (q * n) (q * n) hn0) ≤
        digitDensity n l (consecutiveClusterUnion n l (i + 1) k q q hn0) := by
    have hU1 : consecutiveClusterUnion n l i k (q * n) (q * n) hn0 =
        cluster n l i (wordOfNat n hn0 (k - i) (q * n)) := by
      rw [consecutiveClusterUnion_def, Finset.Icc_self]; simp
    have hUp : consecutiveClusterUnion n l (i + 1) k q q hn0 =
        cluster n l (i + 1) (wordOfNat n hn0 (k - (i + 1)) q) := by
      rw [consecutiveClusterUnion_def, Finset.Icc_self]; simp
    rw [hU1, hUp, digitDensity_cluster hn0 hl1 hl.le i, digitDensity_cluster hn0 hl1 hl.le (i + 1)]
    exact (digitDensity_levelUnion_lt_succ hn hl i).le
  let m : ℝ := (n : ℝ)⁻¹ ^ (k - i)
  let step : ℝ := (l : ℝ) ^ i / (l : ℝ) ^ k
  let D₀ : ℝ := -gapLength n l i k
  have hstep_pos : 0 < step :=
    div_pos (pow_pos (by exact_mod_cast zero_lt_one.trans hl1) i)
      (pow_pos (by exact_mod_cast zero_lt_one.trans hl1) k)
  have hdiam_form : ∀ a' b' : ℕ, q * n ≤ a' → a' ≤ b' → b' < (q + 1) * n →
      Metric.diam (consecutiveClusterUnion n l i k a' b' hn0) =
        D₀ + ((b' - a' + 1 : ℕ) : ℝ) * step := by
    intro a' b' ha' hab' hb'
    have hb'_lt : b' < n ^ (k - i) := lt_of_lt_of_le hb' hq_bound
    rw [diam_consecutiveClusterUnion hn0 hl1 hl.le hab' hb'_lt]
    have ha'_eq : a' = q * n + (a' - q * n) := by omega
    have hb'_eq : b' = q * n + (b' - q * n) := by omega
    have hrb : b' - q * n < n := by rw [Nat.add_mul, one_mul] at hb'; omega
    have hra : a' - q * n < n := by omega
    conv_lhs =>
      rw [hb'_eq, sSup_cluster_in_parent hn0 hl1 hik hq hrb,
        ha'_eq, sInf_cluster_in_parent hn0 hl1 hik hq hra]
    have hbase := cluster_sSup_sub_sInf_add_gap (l := l) (m := q * n) hn0 hl1 hik
    have hcast : ((b' - a' + 1 : ℕ) : ℝ) = ((b' - q * n : ℕ) : ℝ) - ((a' - q * n : ℕ) : ℝ) + 1 := by
      have hsub : b' - a' + (a' - q * n) = b' - q * n := by omega
      have hcast' : ((b' - a' : ℕ) : ℝ) + ((a' - q * n : ℕ) : ℝ) = ((b' - q * n : ℕ) : ℝ) := by
        exact_mod_cast hsub
      rw [Nat.cast_add, Nat.cast_one]; linarith
    dsimp [D₀, step]; rw [hcast]; linarith
  have hdens_form : ∀ a' b' : ℕ, q * n ≤ a' → a' ≤ b' → b' < (q + 1) * n →
      digitDensity n l (consecutiveClusterUnion n l i k a' b' hn0) =
        (0 + m * ((b' - a' + 1 : ℕ) : ℝ)) /
          (D₀ + step * ((b' - a' + 1 : ℕ) : ℝ)) ^ digitDim n l := by
    intro a' b' ha' hab' hb'
    have hb'_lt : b' < n ^ (k - i) := lt_of_lt_of_le hb' hq_bound
    rw [digitDensity_def, digitMeasure_consecutiveClusterUnion hn hl.le hn0 hab' hb'_lt,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, hdiam_form a' b' ha' hab' hb']
    dsimp [m]; ring_nf
  have hD1_pos : 0 < D₀ + step * 1 := by
    have h1 := hdiam_form (q * n) (q * n) le_rfl le_rfl (by rw [Nat.add_mul, one_mul]; omega)
    have hpos := diam_consecutiveClusterUnion_pos (l := l) (i := i) (k := k)
      (a := q * n) (b := q * n) hn0 hl1 hl.le le_rfl
      (lt_of_lt_of_le (by rw [Nat.add_mul, one_mul]; omega : q * n < (q + 1) * n) hq_bound)
    simp only [Nat.sub_self, zero_add, Nat.cast_one] at h1
    linarith
  have hDn_pos : 0 < D₀ + step * (n : ℝ) := by
    have h1 := hdiam_form (q * n) ((q + 1) * n - 1) le_rfl
      (by rw [Nat.add_mul, one_mul]; omega) (by rw [Nat.add_mul, one_mul]; omega)
    have hpos := diam_consecutiveClusterUnion_pos (l := l) (i := i) (k := k)
      (a := q * n) (b := (q + 1) * n - 1) hn0 hl1 hl.le
      (by rw [Nat.add_mul, one_mul]; omega)
      (lt_of_lt_of_le
        (by rw [Nat.add_mul, one_mul]; omega : (q + 1) * n - 1 < (q + 1) * n) hq_bound)
    have hcnt : (q + 1) * n - 1 - q * n + 1 = n := by rw [Nat.add_mul, one_mul]; omega
    rw [hcnt] at h1; linarith
  have ht_mem : ((b - a + 1 : ℕ) : ℝ) ∈ Set.Icc (1 : ℝ) (n : ℝ) := by
    constructor
    · exact_mod_cast Nat.succ_pos (b - a)
    · have : b - a + 1 ≤ n := by rw [Nat.add_mul, one_mul] at hb; omega
      exact_mod_cast this
  have hqc := div_rpow_le_max_of_mem_Icc (digitDim n l) 0 m D₀ step 1 (n : ℝ)
    ((b - a + 1 : ℕ) : ℝ) hs0 hs1 le_rfl (by dsimp [m]; positivity) zero_le_one
    hD1_pos hDn_pos ht_mem
  have h1_eq : (0 + m * 1) / (D₀ + step * 1) ^ digitDim n l =
      digitDensity n l (consecutiveClusterUnion n l i k (q * n) (q * n) hn0) := by
    rw [hdens_form (q * n) (q * n) le_rfl le_rfl (by rw [Nat.add_mul, one_mul]; omega)]
    simp
  have hn_eq : (0 + m * (n : ℝ)) / (D₀ + step * (n : ℝ)) ^ digitDim n l =
      digitDensity n l (consecutiveClusterUnion n l (i + 1) k q q hn0) := by
    rw [h_parent_eq, hdens_form (q * n) ((q + 1) * n - 1) le_rfl
      (by rw [Nat.add_mul, one_mul]; omega) (by rw [Nat.add_mul, one_mul]; omega)]
    have hcnt : (q + 1) * n - 1 - q * n + 1 = n := by rw [Nat.add_mul, one_mul]; omega
    rw [hcnt]
  rw [hdens_form a b ha hab hb]
  rw [h1_eq, hn_eq] at hqc
  exact hqc.trans (max_le h_single_le le_rfl)

/-- Right-boundary rounding: for any consecutive union $U = [a, b] \in \mathfrak{C}_i^{(k)}$,
either $d(U)$ is bounded by a single parent $(i + 1, k)$ cluster, or by a consecutive union
$[a, b'] \in \mathfrak{C}_i^{(k)}$ whose right boundary satisfies $b' \equiv n - 1 \pmod n$. -/
private lemma round_right_boundary {n l i k a b : ℕ} (hn : 2 ≤ n) (hl : n < l) (hik : i < k)
    (hn0 : 0 < n) (hab : a ≤ b) (hb : b < n ^ (k - i)) :
    (∃ q, q < n ^ (k - (i + 1)) ∧
      digitDensity n l (consecutiveClusterUnion n l i k a b hn0) ≤
        digitDensity n l (consecutiveClusterUnion n l (i + 1) k q q hn0)) ∨
    (∃ b', a ≤ b' ∧ b' < n ^ (k - i) ∧ b' % n = n - 1 ∧
      digitDensity n l (consecutiveClusterUnion n l i k a b hn0) ≤
        digitDensity n l (consecutiveClusterUnion n l i k a b' hn0)) := by
  have hl1 : 1 < l := by omega
  have hs0 : 0 < digitDim n l := digitDim_pos hn hl1
  have hs1 : digitDim n l < 1 := digitDim_lt_one hl1 hl
  have hd : k - i = k - (i + 1) + 1 := by omega
  by_cases hbmod : b % n = n - 1
  · exact Or.inr ⟨b, hab, hb, hbmod, le_rfl⟩
  · let q := b / n
    have hq_lt : q < n ^ (k - (i + 1)) := by
      dsimp [q]; rw [Nat.div_lt_iff_lt_mul hn0]
      rw [hd, pow_succ] at hb; exact hb
    have hq_le_b : q * n ≤ b := by
      dsimp [q]; rw [mul_comm]; exact Nat.mul_div_le b n
    have hb_lt_q : b < (q + 1) * n := by
      dsimp [q]; rw [Nat.add_mul, one_mul]
      have hdm := Nat.div_add_mod b n
      have hml := Nat.mod_lt b hn0
      rw [mul_comm] at hdm; omega
    by_cases ha_ge : q * n ≤ a
    · exact Or.inl ⟨q, hq_lt,
        digitDensity_le_parent_of_same_parent hn hl hik hn0 hq_lt ha_ge hab hb_lt_q⟩
    · have ha_lt_qn : a < q * n := Nat.lt_of_not_ge ha_ge
      have hq_pos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with hq0 | hp
        · simp [hq0] at ha_lt_qn
        · exact hp
      let b₀ := q * n - 1
      let b₁ := (q + 1) * n - 1
      have ha_le_b0 : a ≤ b₀ := by dsimp [b₀]; omega
      have hb0_lt : b₀ < n ^ (k - i) := by
        have : b₀ < b := by dsimp [b₀]; omega
        exact this.trans hb
      have hb1_lt : b₁ < n ^ (k - i) := by
        dsimp [b₁]
        have h1 : (q + 1) * n ≤ n ^ (k - (i + 1)) * n := Nat.mul_le_mul_right n hq_lt
        have h2 : 0 < (q + 1) * n := Nat.mul_pos (Nat.succ_pos q) hn0
        rw [hd, pow_succ]; omega
      have hb0_mod : b₀ % n = n - 1 := by
        have h1 : b₀ = n * (q - 1) + (n - 1) := by
          dsimp [b₀]
          have : q * n = n * (q - 1) + n := by
            rw [mul_comm, ← Nat.mul_succ]; congr 1; omega
          omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hn0 zero_lt_one)]
      have hb1_mod : b₁ % n = n - 1 := by
        have h1 : b₁ = n * q + (n - 1) := by
          dsimp [b₁]; rw [Nat.add_mul, one_mul, mul_comm]; omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hn0 zero_lt_one)]
      have hb0_succ : b₀ + 1 = q * n := by
        dsimp [b₀]; have : 0 < q * n := Nat.mul_pos hq_pos hn0; omega
      have hgap_gt : gapLength n l i k <
          sInf (cluster n l i (wordOfNat n hn0 (k - i) (q * n))) -
            sSup (cluster n l i (wordOfNat n hn0 (k - i) b₀)) := by
        have hdvd : n ∣ (b₀ + 1) := ⟨q, by rw [hb0_succ, mul_comm]⟩
        have hlt_pow : b₀ + 1 < n ^ (k - i) := by rw [hb0_succ]; exact lt_of_le_of_lt hq_le_b hb
        obtain ⟨j, hj1, _, hgap_eq⟩ :=
          (adjacent_cluster_gap_exists_type (l := l) hn0 hl1 hik hlt_pow).2 hdvd
        rw [hb0_succ] at hgap_eq
        rw [hgap_eq]
        exact gapLength_strictMono hl k (by omega)
      let μ₀ : ℝ := ((b₀ - a + 1 : ℕ) : ℝ) * (n : ℝ)⁻¹ ^ (k - i)
      let m : ℝ := (n : ℝ)⁻¹ ^ (k - i)
      let step : ℝ := (l : ℝ) ^ i / (l : ℝ) ^ k
      let D_V : ℝ := Metric.diam (consecutiveClusterUnion n l i k a b₀ hn0)
      let D₀ : ℝ := D_V + (sInf (cluster n l i (wordOfNat n hn0 (k - i) (q * n))) -
        sSup (cluster n l i (wordOfNat n hn0 (k - i) b₀)) - gapLength n l i k)
      have hD_V_pos : 0 < D_V := diam_consecutiveClusterUnion_pos hn0 hl1 hl.le ha_le_b0 hb0_lt
      have hD0_gt : D_V < D₀ := by dsimp [D₀]; linarith
      have hD0_pos : 0 < D₀ := hD_V_pos.trans hD0_gt
      have hdiam_t : ∀ r : ℕ, r < n →
          Metric.diam (consecutiveClusterUnion n l i k a (q * n + r) hn0) =
            D₀ + ((r + 1 : ℕ) : ℝ) * step := by
        intro r hr
        have hqr_lt : q * n + r < n ^ (k - i) := by
          have : q * n + r < (q + 1) * n := by rw [Nat.add_mul, one_mul]; omega
          have : (q + 1) * n ≤ n ^ (k - i) := by
            rw [hd, pow_succ]; exact Nat.mul_le_mul_right n hq_lt
          omega
        rw [diam_consecutiveClusterUnion hn0 hl1 hl.le (by omega) hqr_lt,
          sSup_cluster_in_parent hn0 hl1 hik hq_lt hr]
        have hDV_eq : D_V = sSup (cluster n l i (wordOfNat n hn0 (k - i) b₀)) -
            sInf (cluster n l i (wordOfNat n hn0 (k - i) a)) :=
          diam_consecutiveClusterUnion hn0 hl1 hl.le ha_le_b0 hb0_lt
        have hbase := cluster_sSup_sub_sInf_add_gap (l := l) (m := q * n) hn0 hl1 hik
        dsimp [D₀, step]
        rw [hDV_eq, Nat.cast_add, Nat.cast_one]
        linarith
      have hdens_t : ∀ r : ℕ, r < n →
          digitDensity n l (consecutiveClusterUnion n l i k a (q * n + r) hn0) =
            (μ₀ + m * ((r + 1 : ℕ) : ℝ)) / (D₀ + step * ((r + 1 : ℕ) : ℝ)) ^ digitDim n l := by
        intro r hr
        have hqr_lt : q * n + r < n ^ (k - i) := by
          have : q * n + r < (q + 1) * n := by rw [Nat.add_mul, one_mul]; omega
          have : (q + 1) * n ≤ n ^ (k - i) := by
            rw [hd, pow_succ]; exact Nat.mul_le_mul_right n hq_lt
          omega
        rw [digitDensity_def, digitMeasure_consecutiveClusterUnion hn hl.le hn0 (by omega) hqr_lt,
          ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, hdiam_t r hr]
        have hcnt : q * n + r - a + 1 = (b₀ - a + 1) + (r + 1) := by dsimp [b₀]; omega
        rw [hcnt, Nat.cast_add]; dsimp [μ₀, m]; ring_nf
      have hDn_pos : 0 < D₀ + step * (n : ℝ) := by
        have h1 := hdiam_t (n - 1) (Nat.sub_lt hn0 zero_lt_one)
        have hpos := diam_consecutiveClusterUnion_pos (l := l) (i := i) (k := k)
          (a := a) (b := q * n + (n - 1)) hn0 hl1 hl.le
          (by omega)
          (by have : q * n + (n - 1) = b₁ := by dsimp [b₁]; rw [Nat.add_mul, one_mul]; omega
              rw [this]; exact hb1_lt)
        have hcast_n : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hn0
        rw [hcast_n] at h1; linarith
      let r := b - q * n
      have hr_lt : r < n := by dsimp [r]; rw [Nat.add_mul, one_mul] at hb_lt_q; omega
      have hb_eq : b = q * n + r := by dsimp [r]; omega
      have ht_mem : ((r + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) (n : ℝ) :=
        ⟨by positivity, by exact_mod_cast hr_lt⟩
      have hqc := div_rpow_le_max_of_mem_Icc (digitDim n l) μ₀ m D₀ step 0 (n : ℝ)
        ((r + 1 : ℕ) : ℝ) hs0 hs1 (by dsimp [μ₀]; positivity) (by dsimp [m]; positivity) le_rfl
        (by simpa using hD0_pos) hDn_pos ht_mem
      have h0_le_V : (μ₀ + m * 0) / (D₀ + step * 0) ^ digitDim n l ≤
          digitDensity n l (consecutiveClusterUnion n l i k a b₀ hn0) := by
        simp only [mul_zero, add_zero]
        rw [digitDensity_def, digitMeasure_consecutiveClusterUnion hn hl.le hn0 ha_le_b0 hb0_lt,
          ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
        change μ₀ / D₀ ^ digitDim n l ≤ μ₀ / D_V ^ digitDim n l
        exact div_le_div_of_nonneg_left (by dsimp [μ₀]; positivity)
          (Real.rpow_pos_of_pos hD_V_pos _)
          (Real.rpow_le_rpow hD_V_pos.le hD0_gt.le hs0.le)
      have hn_eq_U1 : (μ₀ + m * (n : ℝ)) / (D₀ + step * (n : ℝ)) ^ digitDim n l =
          digitDensity n l (consecutiveClusterUnion n l i k a b₁ hn0) := by
        have hb1_eq : b₁ = q * n + (n - 1) := by dsimp [b₁]; rw [Nat.add_mul, one_mul]; omega
        have hcast_n : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn0
        rw [hb1_eq, hdens_t (n - 1) (Nat.sub_lt hn0 zero_lt_one), hcast_n]
      rw [hn_eq_U1] at hqc
      rw [hb_eq, hdens_t r hr_lt]
      rcases le_max_iff.mp hqc with hleft | hright
      · exact Or.inr ⟨b₀, ha_le_b0, hb0_lt, hb0_mod, hleft.trans h0_le_V⟩
      · exact Or.inr ⟨b₁, by omega, hb1_lt, hb1_mod, hright⟩

/-- Left-boundary rounding (symmetric to `round_right_boundary`): given a consecutive union
$[a, b] \in \mathfrak{C}_i^{(k)}$ already aligned on the right ($b \equiv n - 1 \pmod n$), there
exists $W \in \mathfrak{C}_{i + 1}^{(k)}$ with $d([a, b]) \le d(W)$. -/
private lemma round_left_boundary {n l i k a b : ℕ} (hn : 2 ≤ n) (hl : n < l) (hik : i < k)
    (hn0 : 0 < n) (hab : a ≤ b) (hb : b < n ^ (k - i)) (hbmod : b % n = n - 1) :
    ∃ W, IsConsecutiveClusterUnion n l (i + 1) k W ∧
      digitDensity n l (consecutiveClusterUnion n l i k a b hn0) ≤ digitDensity n l W := by
  have hl1 : 1 < l := by omega
  have hs0 : 0 < digitDim n l := digitDim_pos hn hl1
  have hs1 : digitDim n l < 1 := digitDim_lt_one hl1 hl
  have hd : k - i = k - (i + 1) + 1 := by omega
  let q_R := b / n
  have hqR_lt : q_R < n ^ (k - (i + 1)) := by
    dsimp [q_R]; rw [Nat.div_lt_iff_lt_mul hn0]
    rw [hd, pow_succ] at hb; exact hb
  have hb_eq_qR : b = (q_R + 1) * n - 1 := by
    have hdm : n * q_R + b % n = b := Nat.div_add_mod b n
    rw [hbmod] at hdm
    have h1 : (q_R + 1) * n = n * q_R + n := by ring
    omega
  let q_L := a / n
  have hqL_le_qR : q_L ≤ q_R := Nat.div_le_div_right hab
  by_cases hamod : a % n = 0
  · have ha_eq : a = q_L * n := by
      have hdm := Nat.div_add_mod a n
      dsimp [q_L]; rw [hamod, add_zero, mul_comm] at hdm; exact hdm.symm
    refine ⟨consecutiveClusterUnion n l (i + 1) k q_L q_R hn0,
      isConsecutiveClusterUnion_iff.mpr ⟨hik, hn0, q_L, q_R, hqL_le_qR, hqR_lt, rfl⟩, ?_⟩
    rw [consecutiveClusterUnion_succ_eq hn0 hik hqR_lt, ← ha_eq, ← hb_eq_qR]
  · by_cases hsame : q_L = q_R
    · refine ⟨consecutiveClusterUnion n l (i + 1) k q_L q_L hn0,
        isConsecutiveClusterUnion_iff.mpr ⟨hik, hn0, q_L, q_L, le_rfl, hsame ▸ hqR_lt, rfl⟩, ?_⟩
      have ha_ge : q_L * n ≤ a := by dsimp [q_L]; rw [mul_comm]; exact Nat.mul_div_le a n
      have hb_lt : b < (q_L + 1) * n := by
        rw [hb_eq_qR, hsame]; have : 0 < (q_R + 1) * n := Nat.mul_pos (Nat.succ_pos q_R) hn0; omega
      exact digitDensity_le_parent_of_same_parent hn hl hik hn0 (hsame ▸ hqR_lt) ha_ge hab hb_lt
    · have hqL_lt_qR : q_L < q_R := lt_of_le_of_ne hqL_le_qR hsame
      have hqL_lt : q_L < n ^ (k - (i + 1)) := hqL_lt_qR.trans hqR_lt
      let a₀ := (q_L + 1) * n
      let a₁ := q_L * n
      have ha0_le_b : a₀ ≤ b := by
        dsimp [a₀]; rw [hb_eq_qR]
        have h1 : (q_L + 1) * n ≤ q_R * n := Nat.mul_le_mul_right n hqL_lt_qR
        have h2 : (q_R + 1) * n = q_R * n + n := by rw [Nat.add_mul, one_mul]
        omega
      have hV_eq : consecutiveClusterUnion n l (i + 1) k (q_L + 1) q_R hn0 =
          consecutiveClusterUnion n l i k a₀ b hn0 := by
        rw [consecutiveClusterUnion_succ_eq hn0 hik hqR_lt, ← hb_eq_qR]
      have hU1_eq : consecutiveClusterUnion n l (i + 1) k q_L q_R hn0 =
          consecutiveClusterUnion n l i k a₁ b hn0 := by
        rw [consecutiveClusterUnion_succ_eq hn0 hik hqR_lt, ← hb_eq_qR]
      have ha0_pos : 0 < a₀ := Nat.mul_pos (Nat.succ_pos q_L) hn0
      have ha0_lt_pow : a₀ < n ^ (k - i) := lt_of_le_of_lt ha0_le_b hb
      have hgap_gt : gapLength n l i k <
          sInf (cluster n l i (wordOfNat n hn0 (k - i) a₀)) -
            sSup (cluster n l i (wordOfNat n hn0 (k - i) (a₀ - 1))) := by
        have hsucc : (a₀ - 1) + 1 = a₀ := Nat.sub_add_cancel ha0_pos
        have hdvd : n ∣ ((a₀ - 1) + 1) := ⟨q_L + 1, by rw [hsucc]; dsimp [a₀]; rw [mul_comm]⟩
        obtain ⟨j, hj1, _, hgap_eq⟩ :=
          (adjacent_cluster_gap_exists_type (l := l) hn0 hl1 hik (hsucc.symm ▸ ha0_lt_pow)).2 hdvd
        rw [hsucc] at hgap_eq
        rw [hgap_eq]
        exact gapLength_strictMono hl k (by omega)
      let μ₀ : ℝ := ((b - a₀ + 1 : ℕ) : ℝ) * (n : ℝ)⁻¹ ^ (k - i)
      let m : ℝ := (n : ℝ)⁻¹ ^ (k - i)
      let step : ℝ := (l : ℝ) ^ i / (l : ℝ) ^ k
      let D_V : ℝ := Metric.diam (consecutiveClusterUnion n l i k a₀ b hn0)
      let D₀ : ℝ := D_V + (sInf (cluster n l i (wordOfNat n hn0 (k - i) a₀)) -
        sSup (cluster n l i (wordOfNat n hn0 (k - i) (a₀ - 1))) - gapLength n l i k)
      have hD_V_pos : 0 < D_V := diam_consecutiveClusterUnion_pos hn0 hl1 hl.le ha0_le_b hb
      have hD0_gt : D_V < D₀ := by dsimp [D₀]; linarith
      have hD0_pos : 0 < D₀ := hD_V_pos.trans hD0_gt
      have hdiam_t : ∀ t : ℕ, 1 ≤ t → t ≤ n →
          Metric.diam (consecutiveClusterUnion n l i k (a₀ - t) b hn0) =
            D₀ + (t : ℝ) * step := by
        intro t ht1 htn
        have ha_sub_eq : a₀ - t = q_L * n + (n - t) := by
          dsimp [a₀]; rw [Nat.add_mul, one_mul]; omega
        have hlast_eq : a₀ - 1 = q_L * n + (n - 1) := by
          dsimp [a₀]; rw [Nat.add_mul, one_mul]; omega
        rw [diam_consecutiveClusterUnion hn0 hl1 hl.le (by omega) hb,
          ha_sub_eq, sInf_cluster_in_parent hn0 hl1 hik hqL_lt (by omega)]
        have hDV_eq : D_V = sSup (cluster n l i (wordOfNat n hn0 (k - i) b)) -
            sInf (cluster n l i (wordOfNat n hn0 (k - i) a₀)) :=
          diam_consecutiveClusterUnion hn0 hl1 hl.le ha0_le_b hb
        have hlast_sup := sSup_cluster_in_parent (l := l) hn0 hl1 hik hqL_lt
          (Nat.sub_lt hn0 zero_lt_one)
        rw [← hlast_eq] at hlast_sup
        have hbase := cluster_sSup_sub_sInf_add_gap (l := l) (m := q_L * n) hn0 hl1 hik
        have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn0, Nat.cast_one]
        have h2 : ((n - t : ℕ) : ℝ) = (n : ℝ) - t := Nat.cast_sub htn
        dsimp [D₀, step]
        rw [hDV_eq, hlast_sup, h1, h2]
        linear_combination hbase
      have hdens_t : ∀ t : ℕ, 1 ≤ t → t ≤ n →
          digitDensity n l (consecutiveClusterUnion n l i k (a₀ - t) b hn0) =
            (μ₀ + m * (t : ℝ)) / (D₀ + step * (t : ℝ)) ^ digitDim n l := by
        intro t ht1 htn
        have ht_le_a0 : t ≤ a₀ := by
          dsimp [a₀]; rw [Nat.add_mul, one_mul]; omega
        rw [digitDensity_def, digitMeasure_consecutiveClusterUnion hn hl.le hn0 (by omega) hb,
          ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, hdiam_t t ht1 htn]
        have hcnt : b - (a₀ - t) + 1 = (b - a₀ + 1) + t := by omega
        rw [hcnt, Nat.cast_add]; dsimp [μ₀, m]; ring_nf
      have hDn_pos : 0 < D₀ + step * (n : ℝ) := by
        have h1 := hdiam_t n hn0 le_rfl
        have hpos := diam_consecutiveClusterUnion_pos (l := l) (i := i) (k := k)
          (a := a₀ - n) (b := b) hn0 hl1 hl.le (by omega) hb
        linarith
      let t := a₀ - a
      have ha_lt_a0 : a < a₀ := by
        dsimp [a₀, q_L]
        have hdm := Nat.div_add_mod a n
        have hml := Nat.mod_lt a hn0
        rw [Nat.add_mul, one_mul, mul_comm]; omega
      have ha_ge_a1 : a₁ < a := by
        dsimp [a₁, q_L]
        have hdm := Nat.div_add_mod a n
        have hpos : 0 < a % n := Nat.pos_of_ne_zero hamod
        rw [mul_comm]; omega
      have ht1 : 1 ≤ t := by dsimp [t]; omega
      have htn : t ≤ n := by
        dsimp [t, a₀, a₁] at ha_ge_a1 ⊢
        have h1 : a₀ = a₁ + n := by dsimp [a₀, a₁]; rw [Nat.add_mul, one_mul]
        omega
      have ha_eq : a = a₀ - t := by dsimp [t]; omega
      have ht_mem : (t : ℝ) ∈ Set.Icc (0 : ℝ) (n : ℝ) := ⟨by positivity, by exact_mod_cast htn⟩
      have hqc := div_rpow_le_max_of_mem_Icc (digitDim n l) μ₀ m D₀ step 0 (n : ℝ) (t : ℝ)
        hs0 hs1 (by dsimp [μ₀]; positivity) (by dsimp [m]; positivity) le_rfl
        (by simpa using hD0_pos) hDn_pos ht_mem
      have h0_le_V : (μ₀ + m * 0) / (D₀ + step * 0) ^ digitDim n l ≤
          digitDensity n l (consecutiveClusterUnion n l i k a₀ b hn0) := by
        simp only [mul_zero, add_zero]
        rw [digitDensity_def, digitMeasure_consecutiveClusterUnion hn hl.le hn0 ha0_le_b hb,
          ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
        change μ₀ / D₀ ^ digitDim n l ≤ μ₀ / D_V ^ digitDim n l
        exact div_le_div_of_nonneg_left (by dsimp [μ₀]; positivity)
          (Real.rpow_pos_of_pos hD_V_pos _)
          (Real.rpow_le_rpow hD_V_pos.le hD0_gt.le hs0.le)
      have hn_eq_U1 : (μ₀ + m * (n : ℝ)) / (D₀ + step * (n : ℝ)) ^ digitDim n l =
          digitDensity n l (consecutiveClusterUnion n l i k a₁ b hn0) := by
        have ha1_eq : a₁ = a₀ - n := by dsimp [a₀, a₁]; rw [Nat.add_mul, one_mul]; omega
        rw [ha1_eq, hdens_t n hn0 le_rfl]
      rw [hn_eq_U1] at hqc
      rw [ha_eq, hdens_t t ht1 htn]
      rcases le_max_iff.mp hqc with hleft | hright
      · exact ⟨consecutiveClusterUnion n l (i + 1) k (q_L + 1) q_R hn0,
          isConsecutiveClusterUnion_iff.mpr ⟨hik, hn0, q_L + 1, q_R, hqL_lt_qR, hqR_lt, rfl⟩,
          hV_eq ▸ hleft.trans h0_le_V⟩
      · exact ⟨consecutiveClusterUnion n l (i + 1) k q_L q_R hn0,
          isConsecutiveClusterUnion_iff.mpr ⟨hik, hn0, q_L, q_R, hqL_le_qR, hqR_lt, rfl⟩,
          hU1_eq ▸ hright⟩

/-- Cluster-boundary rounding: for $2 \le n < l$ and $i < k$, every consecutive union
$U \in \mathfrak{C}_i^{(k)}$ of type-$(i, k)$ clusters has density bounded above by some
consecutive union $W \in \mathfrak{C}_{i + 1}^{(k)}$ of type-$(i + 1, k)$ clusters. -/
theorem exists_consecutiveClusterUnion_succ_le_digitDensity {n l i k : ℕ} {U : Set ℝ}
    (hn : 2 ≤ n) (hl : n < l) (hik : i < k) (hU : IsConsecutiveClusterUnion n l i k U) :
    ∃ W, IsConsecutiveClusterUnion n l (i + 1) k W ∧
      digitDensity n l U ≤ digitDensity n l W := by
  rcases isConsecutiveClusterUnion_iff.mp hU with ⟨_, hn0, a, b, hab, hb, rfl⟩
  rcases round_right_boundary hn hl hik hn0 hab hb with
    ⟨q, hq, hle⟩ | ⟨b', hab', hb', hbmod, hle⟩
  · exact ⟨consecutiveClusterUnion n l (i + 1) k q q hn0,
      isConsecutiveClusterUnion_iff.mpr ⟨hik, hn0, q, q, le_rfl, hq, rfl⟩, hle⟩
  · obtain ⟨W, hW, hle'⟩ := round_left_boundary hn hl hik hn0 hab' hb' hbmod
    exact ⟨W, hW, hle.trans hle'⟩

/-- Filling gaps in any $U \in \mathfrak{B}_k$ to obtain its consecutive closure in
$\mathfrak{C}_0^{(k)}$ preserves diameter and cannot decrease density. -/
private lemma exists_consecutive_zero_le_digitDensity {n l k : ℕ} {U : Set ℝ} (hn : 2 ≤ n)
    (hl : n < l) (hU : U ∈ basicUnionSet n l k) :
    ∃ V, IsConsecutiveClusterUnion n l 0 k V ∧ digitDensity n l U ≤ digitDensity n l V := by
  have hn0 : 0 < n := by omega
  have hl1 : 1 < l := by omega
  rcases mem_basicUnionSet_iff.mp hU with ⟨S, hS_ne, hS_sub, rfl⟩
  let idx : Finset ℕ := S.image wordNatVal
  have hidx_ne : idx.Nonempty := hS_ne.image wordNatVal
  let a := idx.min' hidx_ne
  let b := idx.max' hidx_ne
  have hab : a ≤ b := Finset.min'_le idx b (Finset.max'_mem idx hidx_ne)
  have hb : b < n ^ k := by
    have hb_mem : b ∈ idx := Finset.max'_mem idx hidx_ne
    rcases Finset.mem_image.mp hb_mem with ⟨w, hwS, hwb⟩
    have hlen : w.length = k := Dynamics.mem_wordsOfLengthFinset_iff.mp (hS_sub hwS)
    rw [← hwb, ← hlen]; exact wordNatVal_lt w
  let V := consecutiveClusterUnion n l 0 k a b hn0
  have hV_consec : IsConsecutiveClusterUnion n l 0 k V :=
    isConsecutiveClusterUnion_iff.mpr ⟨Nat.zero_le k, hn0, a, b, hab, by simpa using hb, rfl⟩
  have hU_sub_V : basicUnion n l S ⊆ V := by
    intro x hx
    rcases mem_basicUnion_iff.mp hx with ⟨w, hwS, hxw⟩
    have hlen : w.length = k := Dynamics.mem_wordsOfLengthFinset_iff.mp (hS_sub hwS)
    have hval_mem : wordNatVal w ∈ idx := Finset.mem_image_of_mem wordNatVal hwS
    rw [mem_consecutiveClusterUnion_iff]
    refine ⟨wordNatVal w, Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hval_mem,
      Finset.le_max' _ _ hval_mem⟩, ?_⟩
    rw [Nat.sub_zero, cluster_zero, ← hlen, wordOfNat_wordNatVal hn0 w]
    exact hxw
  have hU_bdd : Bornology.IsBounded (basicUnion n l S) :=
    (isCompact_consecutiveClusterUnion n l 0 k a b hn0).isBounded.subset hU_sub_V
  have hdiam_eq : Metric.diam (basicUnion n l S) = Metric.diam V := by
    refine le_antisymm
      (Metric.diam_mono hU_sub_V (isCompact_consecutiveClusterUnion n l 0 k a b hn0).isBounded) ?_
    rcases Finset.mem_image.mp (Finset.min'_mem idx hidx_ne) with ⟨w_a, hwaS, hwa_val⟩
    rcases Finset.mem_image.mp (Finset.max'_mem idx hidx_ne) with ⟨w_b, hwbS, hwb_val⟩
    have hwa_len : w_a.length = k := Dynamics.mem_wordsOfLengthFinset_iff.mp (hS_sub hwaS)
    have hwb_len : w_b.length = k := Dynamics.mem_wordsOfLengthFinset_iff.mp (hS_sub hwbS)
    have hwa_eq : wordOfNat n hn0 (k - 0) a = w_a := by
      change wordOfNat n hn0 (k - 0) (idx.min' hidx_ne) = w_a
      rw [Nat.sub_zero, ← hwa_val, ← hwa_len, wordOfNat_wordNatVal hn0 w_a]
    have hwb_eq : wordOfNat n hn0 (k - 0) b = w_b := by
      change wordOfNat n hn0 (k - 0) (idx.max' hidx_ne) = w_b
      rw [Nat.sub_zero, ← hwb_val, ← hwb_len, wordOfNat_wordNatVal hn0 w_b]
    have hL_mem : sInf (cluster n l 0 (wordOfNat n hn0 (k - 0) a)) ∈ basicUnion n l S := by
      rw [mem_basicUnion_iff]
      refine ⟨w_a, hwaS, ?_⟩
      rw [hwa_eq, sInf_cluster hn0 hl1, basicInterval_eq_Icc]
      exact Set.left_mem_Icc.mpr (by linarith [show (0 : ℝ) ≤ (l : ℝ)⁻¹ ^ w_a.length by positivity])
    have hR_mem : sSup (cluster n l 0 (wordOfNat n hn0 (k - 0) b)) ∈ basicUnion n l S := by
      rw [mem_basicUnion_iff]
      refine ⟨w_b, hwbS, ?_⟩
      rw [hwb_eq, sSup_cluster hn0 hl1, levelUnion_zero, Real.diam_Icc zero_le_one, sub_zero,
        mul_one, basicInterval_eq_Icc]
      exact Set.right_mem_Icc.mpr
        (by linarith [show (0 : ℝ) ≤ (l : ℝ)⁻¹ ^ w_b.length by positivity])
    have hLR : sInf (cluster n l 0 (wordOfNat n hn0 (k - 0) a)) ≤
        sSup (cluster n l 0 (wordOfNat n hn0 (k - 0) b)) := by
      have hpos := diam_consecutiveClusterUnion_pos (l := l) (i := 0) (k := k) hn0 hl1 hl.le hab
        (by simpa using hb)
      rw [diam_consecutiveClusterUnion hn0 hl1 hl.le hab (by simpa using hb)] at hpos
      linarith
    rw [diam_consecutiveClusterUnion hn0 hl1 hl.le hab (by simpa using hb)]
    calc sSup (cluster n l 0 (wordOfNat n hn0 (k - 0) b)) -
          sInf (cluster n l 0 (wordOfNat n hn0 (k - 0) a))
        = dist (sInf (cluster n l 0 (wordOfNat n hn0 (k - 0) a)))
            (sSup (cluster n l 0 (wordOfNat n hn0 (k - 0) b))) := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hLR)]
      _ ≤ Metric.diam (basicUnion n l S) := Metric.dist_le_diam_of_mem hU_bdd hL_mem hR_mem
  refine ⟨V, hV_consec, ?_⟩
  have _ := isProbabilityMeasure_digitMeasure hn0 hl1
  rw [digitDensity_def, digitDensity_def, hdiam_eq]
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hU_sub_V))
    (Real.rpow_nonneg Metric.diam_nonneg _)

/-- Pointwise maximal level-$k$ basic-union density bound: for $2 \le n < l$ and any
$U \in \mathfrak{B}_k$, $d(U) \le d(O_k)$. -/
theorem digitDensity_le_levelUnion {n l k : ℕ} {U : Set ℝ} (hn : 2 ≤ n) (hl : n < l)
    (hU : U ∈ basicUnionSet n l k) :
    digitDensity n l U ≤ digitDensity n l (levelUnion n l k) := by
  have hn0 : 0 < n := by omega
  obtain ⟨V, hV0, hUV⟩ := exists_consecutive_zero_le_digitDensity hn hl hU
  have hind : ∀ i : ℕ, i ≤ k →
      ∃ W, IsConsecutiveClusterUnion n l i k W ∧ digitDensity n l V ≤ digitDensity n l W := by
    intro i
    induction i with
    | zero => intro _; exact ⟨V, hV0, le_rfl⟩
    | succ i ih =>
      intro hik
      obtain ⟨W, hW, hVW⟩ := ih (Nat.le_of_succ_le hik)
      obtain ⟨W', hW', hWW'⟩ := exists_consecutiveClusterUnion_succ_le_digitDensity hn hl hik hW
      exact ⟨W', hW', hVW.trans hWW'⟩
  obtain ⟨W, hWk, hVW⟩ := hind k le_rfl
  rw [isConsecutiveClusterUnion_self_iff hn0] at hWk
  exact hUV.trans (hWk ▸ hVW)

/-- Maximal density among level-$k$ basic-interval unions: for $2 \le n < l$ and all
$k \in \mathbb{N}$, $\max \{ d(U) : U \in \mathfrak{B}_k \} = d(O_k)$. -/
theorem maxBasicDensity_eq_digitDensity_levelUnion {n l k : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    maxBasicDensity n l k = digitDensity n l (levelUnion n l k) := by
  have hn0 : 0 < n := by omega
  have hgr := isGreatest_maxBasicDensity (l := l) hn0 k
  refine le_antisymm ?_ (hgr.2 ⟨levelUnion n l k, levelUnion_mem_basicUnionSet hn0 k, rfl⟩)
  rcases hgr.1 with ⟨U, hU, hUeq⟩
  rw [← hUeq]
  exact digitDensity_le_levelUnion hn hl hU

/-- Convergence $\lim_{k \to \infty} \max \{ d(U) : U \in \mathfrak{B}_k \} = r(n, l)^{-s(n, l)}$
for $2 \le n < l$. -/
theorem tendsto_maxBasicDensity_digitSup_rpow_neg {n l : ℕ} (hn : 2 ≤ n) (hl : n < l) :
    Tendsto (fun k ↦ maxBasicDensity n l k) atTop (𝓝 ((digitSup n l) ^ (-digitDim n l))) := by
  have hn0 : 0 < n := by omega
  have hl1 : 1 < l := by omega
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (-digitDim n l)) (digitSup n l) :=
    ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (digitSup_pos hn hl1).ne')
  have hlim := hcont.tendsto.comp (tendsto_diam_levelUnion hn0 hl1)
  refine hlim.congr fun k ↦ ?_
  rw [Function.comp_apply, ← digitDensity_levelUnion hn0 hl1 hl.le k,
    maxBasicDensity_eq_digitDensity_levelUnion hn hl]

end Proposition31

end Papers.arxiv_2204_04725

end
