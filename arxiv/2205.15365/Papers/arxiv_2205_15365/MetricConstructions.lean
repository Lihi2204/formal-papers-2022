module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Paštéka, "Metrics on N and the
   distribution of sequences", arXiv:2205.15365, https://arxiv.org/abs/2205.15365. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.Basic
public import Papers.arxiv_2205_15365.AsymptoticDensity
public import Papers.arxiv_2205_15365.Distribution
public import Papers.arxiv_2205_15365.NaturalMetric

import PaperLib.NumberTheory.Equidistribution.Polynomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Construction of Natural Metrics, Polyadic Metric, and Existence Criteria

Formalization of Section 6 (lines 873–920) of Milan Paštéka,
*Metrics on $\mathbb{N}$ and the distribution of sequences* (`arXiv:2205.15365v1`), under standard
Lean axioms.

## Main declarations and source correspondence

All items correspond to `main.tex` (Section 6, lines 873–920):
- Decomposition systems and partition metrics (decomposition metric equation labeled
  `naturalmetric`,
  Point 29, Theorem 10 labeled `construction`, lines 874–895): `IsDecompSystem`, `decompIndicator`,
  `partitionDist`, `partitionMetric`, `partitionMetric_dist`, `partitionMetric_ball_eq`,
  `partitionMetric_mem_of_dist_lt`, `partitionMetric_dist_le_of_mem`,
  `isNaturalMetric_partitionMetric`.
- Residue classes and the polyadic metric (Example 4, lines 896–903): `residueClass`,
  `residueClass_mem_asymptoticDensitySystem`, `asymptoticDensity_residueClass`,
  `polyadicDecomp`, `isDecompSystem_polyadicDecomp`, `polyadicMetric`,
  `isNaturalMetric_polyadicMetric`.
- Existence criterion for natural continuity on compact intervals (Theorem 11, lines 905–917):
  `isNaturallyContinuous_of_hasWeakAsymptoticDistFun_strictMonoOn_of_inj`,
  `isNaturallyContinuous_iff_exists_weakAsymptoticDistFun_strictMonoOn`.
- Counterexamples to natural continuity and joint natural continuity (Example 5, lines 918–920,
  together with equidistribution bridge and irrational rotation witnesses): `hasMeanVal_one_div`,
  `meanVal_one_div`, `dispersion_one_div`, `not_isNaturallyContinuous_one_div`,
  `not_isJointlyNaturallyContinuous_add_one_div`, `hasAsymptoticDistFun_add_one_div`,
  `isUniformlyDistributedModOne_fract_add_one_div`,
  `not_isJointlyNaturallyContinuous_fract_add_one_div`,
  `isUniformlyDistributedModOne_of_isEquidistributedModOne`,
  `isUniformlyDistributedModOne_fract_nat_mul_sqrt_two`,
  `isNaturallyContinuous_fract_nat_mul_sqrt_two`,
  `not_isNaturallyContinuous_fract_nat_mul_sqrt_two_add_one_div`,
  `isNaturallyContinuous_fract_add_one_div_of_inj`,
  `isNaturallyContinuous_fract_fract_nat_mul_sqrt_two_add_one_div`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2205_15365

/-! ### Decomposition Systems and Partition Metrics -/

/-- A nested sequence of finite partitions of `ℕ+` into positive-density sets in
`asymptoticDensitySystem` whose branches intersect in at most one point. -/
structure IsDecompSystem (k : ℕ → ℕ) (E : (n : ℕ) → Fin (k n) → Set ℕ+) : Prop where
  pairwiseDisjoint : ∀ n, Set.univ.PairwiseDisjoint (E n)
  iUnion_eq_univ : ∀ n, (⋃ j, E n j) = Set.univ
  mem_asymptoticDensitySystem : ∀ n j, E n j ∈ asymptoticDensitySystem
  asymptoticDensity_pos : ∀ n j, 0 < asymptoticDensity (E n j)
  refines : ∀ n j, ∃ s : Finset (Fin (k (n + 1))), E n j = ⋃ i ∈ s, E (n + 1) i
  inter_subsingleton : ∀ j : (n : ℕ) → Fin (k n), (⋂ n, E n (j n)).Subsingleton

/-- Separation indicator at level `n` of a decomposition system: `0` if `a` and `b` lie in a
common part of `E n`, and `1` otherwise. -/
def decompIndicator (k : ℕ → ℕ) (E : (n : ℕ) → Fin (k n) → Set ℕ+)
    (n : ℕ) (a b : ℕ+) : ℝ :=
  let _ := Classical.propDecidable
  if ∃ j : Fin (k n), a ∈ E n j ∧ b ∈ E n j then 0 else 1

/-- Definitional unfolding of `decompIndicator`. -/
lemma decompIndicator_def (k : ℕ → ℕ) (E : (n : ℕ) → Fin (k n) → Set ℕ+)
    (n : ℕ) (a b : ℕ+) :
    decompIndicator k E n a b =
      let _ := Classical.propDecidable
      if ∃ j : Fin (k n), a ∈ E n j ∧ b ∈ E n j then 0 else 1 := rfl

lemma decompIndicator_eq_zero_iff (k : ℕ → ℕ) (E : (n : ℕ) → Fin (k n) → Set ℕ+)
    (n : ℕ) (a b : ℕ+) :
    decompIndicator k E n a b = 0 ↔ ∃ j : Fin (k n), a ∈ E n j ∧ b ∈ E n j := by
  rw [decompIndicator_def]; dsimp only; split_ifs with h <;> simp [h]

lemma decompIndicator_eq_one_iff (k : ℕ → ℕ) (E : (n : ℕ) → Fin (k n) → Set ℕ+)
    (n : ℕ) (a b : ℕ+) :
    decompIndicator k E n a b = 1 ↔ ¬ ∃ j : Fin (k n), a ∈ E n j ∧ b ∈ E n j := by
  rw [decompIndicator_def]; dsimp only; split_ifs with h <;> simp [h]

lemma decompIndicator_nonneg (k : ℕ → ℕ) (E : (n : ℕ) → Fin (k n) → Set ℕ+)
    (n : ℕ) (a b : ℕ+) : 0 ≤ decompIndicator k E n a b := by
  rw [decompIndicator_def]; dsimp only; split_ifs <;> norm_num

lemma decompIndicator_le_one (k : ℕ → ℕ) (E : (n : ℕ) → Fin (k n) → Set ℕ+)
    (n : ℕ) (a b : ℕ+) : decompIndicator k E n a b ≤ 1 := by
  rw [decompIndicator_def]; dsimp only; split_ifs <;> norm_num

lemma decompIndicator_comm (k : ℕ → ℕ) (E : (n : ℕ) → Fin (k n) → Set ℕ+)
    (n : ℕ) (a b : ℕ+) : decompIndicator k E n a b = decompIndicator k E n b a := by
  by_cases h : ∃ j : Fin (k n), a ∈ E n j ∧ b ∈ E n j
  · have h' : ∃ j : Fin (k n), b ∈ E n j ∧ a ∈ E n j := by simpa only [and_comm] using h
    rw [(decompIndicator_eq_zero_iff k E n a b).mpr h,
      (decompIndicator_eq_zero_iff k E n b a).mpr h']
  · have h' : ¬ ∃ j : Fin (k n), b ∈ E n j ∧ a ∈ E n j := by simpa only [and_comm] using h
    rw [(decompIndicator_eq_one_iff k E n a b).mpr h,
      (decompIndicator_eq_one_iff k E n b a).mpr h']

lemma IsDecompSystem.exists_mem {k : ℕ → ℕ} {E : (n : ℕ) → Fin (k n) → Set ℕ+}
    (hE : IsDecompSystem k E) (n : ℕ) (a : ℕ+) : ∃ j : Fin (k n), a ∈ E n j :=
  Set.mem_iUnion.mp (hE.iUnion_eq_univ n ▸ Set.mem_univ a)

lemma IsDecompSystem.decompIndicator_self {k : ℕ → ℕ} {E : (n : ℕ) → Fin (k n) → Set ℕ+}
    (hE : IsDecompSystem k E) (n : ℕ) (a : ℕ+) : decompIndicator k E n a a = 0 := by
  rw [decompIndicator_eq_zero_iff]
  obtain ⟨j, hj⟩ := hE.exists_mem n a
  exact ⟨j, hj, hj⟩

lemma IsDecompSystem.decompIndicator_triangle {k : ℕ → ℕ} {E : (n : ℕ) → Fin (k n) → Set ℕ+}
    (hE : IsDecompSystem k E) (n : ℕ) (a b c : ℕ+) :
    decompIndicator k E n a c ≤ decompIndicator k E n a b + decompIndicator k E n b c := by
  by_cases hac : ∃ j : Fin (k n), a ∈ E n j ∧ c ∈ E n j
  · rw [(decompIndicator_eq_zero_iff k E n a c).mpr hac]
    exact add_nonneg (decompIndicator_nonneg k E n a b) (decompIndicator_nonneg k E n b c)
  · rw [(decompIndicator_eq_one_iff k E n a c).mpr hac]
    by_cases hab : ∃ j : Fin (k n), a ∈ E n j ∧ b ∈ E n j
    · by_cases hbc : ∃ j : Fin (k n), b ∈ E n j ∧ c ∈ E n j
      · obtain ⟨j₁, ha1, hb1⟩ := hab
        obtain ⟨j₂, hb2, hc2⟩ := hbc
        have hj : j₁ = j₂ := by
          by_contra hne
          exact Set.disjoint_left.mp (hE.pairwiseDisjoint n (Set.mem_univ j₁)
            (Set.mem_univ j₂) hne) hb1 hb2
        exact absurd ⟨j₁, ha1, hj ▸ hc2⟩ hac
      · rw [(decompIndicator_eq_one_iff k E n b c).mpr hbc]
        linarith [decompIndicator_nonneg k E n a b]
    · rw [(decompIndicator_eq_one_iff k E n a b).mpr hab]
      linarith [decompIndicator_nonneg k E n b c]

private lemma IsDecompSystem.subset_of_mem_succ {k : ℕ → ℕ} {E : (n : ℕ) → Fin (k n) → Set ℕ+}
    (hE : IsDecompSystem k E) {n : ℕ} {j : Fin (k n)} {i : Fin (k (n + 1))} {a : ℕ+}
    (haj : a ∈ E n j) (hai : a ∈ E (n + 1) i) : E (n + 1) i ⊆ E n j := by
  obtain ⟨s, hs⟩ := hE.refines n j
  rw [hs] at haj ⊢
  obtain ⟨i', hi's, hai'⟩ := Set.mem_iUnion₂.mp haj
  have hi_eq : i' = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hE.pairwiseDisjoint (n + 1) (Set.mem_univ i')
      (Set.mem_univ i) hne) hai' hai
  subst hi_eq
  exact Set.subset_biUnion_of_mem hi's

private lemma IsDecompSystem.same_of_le {k : ℕ → ℕ} {E : (n : ℕ) → Fin (k n) → Set ℕ+}
    (hE : IsDecompSystem k E) {m n : ℕ} (hmn : m ≤ n) {j : Fin (k n)} {a b : ℕ+}
    (ha : a ∈ E n j) (hb : b ∈ E n j) : ∃ i : Fin (k m), a ∈ E m i ∧ b ∈ E m i := by
  induction n, hmn using Nat.le_induction generalizing a b with
  | base => exact ⟨j, ha, hb⟩
  | @succ n _ ih =>
    obtain ⟨j₀, haj₀⟩ := hE.exists_mem n a
    exact ih haj₀ (hE.subset_of_mem_succ haj₀ ha hb)

private lemma IsDecompSystem.decompIndicator_eq_zero_of_le {k : ℕ → ℕ}
    {E : (n : ℕ) → Fin (k n) → Set ℕ+} (hE : IsDecompSystem k E) {m n : ℕ} (hmn : m ≤ n)
    {j : Fin (k n)} {a b : ℕ+} (ha : a ∈ E n j) (hb : b ∈ E n j) :
    decompIndicator k E m a b = 0 :=
  (decompIndicator_eq_zero_iff k E m a b).mpr (hE.same_of_le hmn ha hb)

private lemma IsDecompSystem.decompIndicator_eq_one_of_le {k : ℕ → ℕ}
    {E : (n : ℕ) → Fin (k n) → Set ℕ+} (hE : IsDecompSystem k E) {N n : ℕ} (hNn : N ≤ n)
    {j : Fin (k N)} {a b : ℕ+} (ha : a ∈ E N j) (hb : b ∉ E N j) :
    decompIndicator k E n a b = 1 := by
  rw [decompIndicator_eq_one_iff]
  rintro ⟨i, hai, hbi⟩
  obtain ⟨j', haj', hbj'⟩ := hE.same_of_le hNn hai hbi
  have hj_eq : j' = j := by
    by_contra hne
    exact Set.disjoint_left.mp (hE.pairwiseDisjoint N (Set.mem_univ j')
      (Set.mem_univ j) hne) haj' ha
  exact hb (hj_eq ▸ hbj')

/-- The dyadic ultrametric distance induced by a decomposition system:
`∑' n, decompIndicator k E n a b / 2 ^ (n + 1)`. -/
def partitionDist (k : ℕ → ℕ) (E : (n : ℕ) → Fin (k n) → Set ℕ+) (a b : ℕ+) : ℝ :=
  ∑' n : ℕ, decompIndicator k E n a b / (2 : ℝ) ^ (n + 1)

/-- Definitional unfolding of `partitionDist`. -/
lemma partitionDist_def (k : ℕ → ℕ) (E : (n : ℕ) → Fin (k n) → Set ℕ+) (a b : ℕ+) :
    partitionDist k E a b = ∑' n : ℕ, decompIndicator k E n a b / (2 : ℝ) ^ (n + 1) := rfl

private lemma summable_one_div_two_pow_add (N : ℕ) :
    Summable (fun n : ℕ ↦ 1 / (2 : ℝ) ^ (n + N)) := by
  have hs : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).summable
  have heq : (fun n : ℕ ↦ 1 / (2 : ℝ) ^ (n + N)) =
      fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ n := by
    ext n; rw [one_div, add_comm n N, pow_add, mul_inv, ← inv_pow, ← inv_pow]
  rw [heq]
  exact hs.mul_left _

private lemma tsum_one_div_two_pow_add (N : ℕ) :
    ∑' n : ℕ, 1 / (2 : ℝ) ^ (n + (N + 1)) = 1 / (2 : ℝ) ^ N := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left
    ((2 : ℝ)⁻¹ ^ (N + 1))
  have heq : (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (N + 1) * (2 : ℝ)⁻¹ ^ n) =
      fun n : ℕ ↦ 1 / (2 : ℝ) ^ (n + (N + 1)) := by
    ext n
    rw [one_div, add_comm n (N + 1), pow_add (2 : ℝ) (N + 1) n, mul_inv, ← inv_pow, ← inv_pow]
  rw [heq] at hg
  have h2 : (1 - (2 : ℝ)⁻¹)⁻¹ = 2 := by norm_num
  rw [hg.tsum_eq, h2, pow_succ', inv_pow, one_div]; ring

private lemma summable_partitionDist (k : ℕ → ℕ) (E : (n : ℕ) → Fin (k n) → Set ℕ+)
    (a b : ℕ+) : Summable (fun n : ℕ ↦ decompIndicator k E n a b / (2 : ℝ) ^ (n + 1)) :=
  Summable.of_nonneg_of_le
    (fun n ↦ div_nonneg (decompIndicator_nonneg k E n a b) (by positivity))
    (fun n ↦ div_le_div_of_nonneg_right (decompIndicator_le_one k E n a b) (by positivity))
    (summable_one_div_two_pow_add 1)

lemma partitionDist_self {k : ℕ → ℕ} {E : (n : ℕ) → Fin (k n) → Set ℕ+}
    (hE : IsDecompSystem k E) (a : ℕ+) : partitionDist k E a a = 0 := by
  simp [partitionDist_def, hE.decompIndicator_self]

lemma partitionDist_comm (k : ℕ → ℕ) (E : (n : ℕ) → Fin (k n) → Set ℕ+)
    (a b : ℕ+) : partitionDist k E a b = partitionDist k E b a := by
  simp_rw [partitionDist_def, decompIndicator_comm]

lemma partitionDist_triangle {k : ℕ → ℕ} {E : (n : ℕ) → Fin (k n) → Set ℕ+}
    (hE : IsDecompSystem k E) (a b c : ℕ+) :
    partitionDist k E a c ≤ partitionDist k E a b + partitionDist k E b c := by
  simp_rw [partitionDist_def]
  rw [← (summable_partitionDist k E a b).tsum_add (summable_partitionDist k E b c)]
  refine (summable_partitionDist k E a c).tsum_le_tsum (fun n ↦ ?_)
    ((summable_partitionDist k E a b).add (summable_partitionDist k E b c))
  rw [← add_div]
  exact div_le_div_of_nonneg_right (hE.decompIndicator_triangle n a b c) (by positivity)

lemma eq_of_partitionDist_eq_zero {k : ℕ → ℕ} {E : (n : ℕ) → Fin (k n) → Set ℕ+}
    (hE : IsDecompSystem k E) {a b : ℕ+} (h0 : partitionDist k E a b = 0) : a = b := by
  have hterm : ∀ n : ℕ, decompIndicator k E n a b = 0 := fun n ↦ by
    have hle : decompIndicator k E n a b / (2 : ℝ) ^ (n + 1) ≤ partitionDist k E a b :=
      (summable_partitionDist k E a b).le_tsum n fun m _ ↦
        div_nonneg (decompIndicator_nonneg k E m a b) (by positivity)
    rw [h0] at hle
    have hnonneg : 0 ≤ decompIndicator k E n a b / (2 : ℝ) ^ (n + 1) :=
      div_nonneg (decompIndicator_nonneg k E n a b) (by positivity)
    exact (div_eq_zero_iff.mp (le_antisymm hle hnonneg)).resolve_right (by positivity)
  have hex : ∀ n : ℕ, ∃ j : Fin (k n), a ∈ E n j ∧ b ∈ E n j :=
    fun n ↦ (decompIndicator_eq_zero_iff k E n a b).mp (hterm n)
  let j : (n : ℕ) → Fin (k n) := fun n ↦ (hex n).choose
  exact hE.inter_subsingleton j
    (Set.mem_iInter.mpr fun n ↦ (hex n).choose_spec.1)
    (Set.mem_iInter.mpr fun n ↦ (hex n).choose_spec.2)

/-- The explicit metric space structure on `ℕ+` associated with a decomposition system. -/
@[instance_reducible]
def partitionMetric (k : ℕ → ℕ) (E : (n : ℕ) → Fin (k n) → Set ℕ+)
    (hE : IsDecompSystem k E) : MetricSpace ℕ+ where
  dist := partitionDist k E
  dist_self := partitionDist_self hE
  dist_comm := partitionDist_comm k E
  dist_triangle := partitionDist_triangle hE
  eq_of_dist_eq_zero := eq_of_partitionDist_eq_zero hE

/-- The distance function of `partitionMetric k E hE` equals `partitionDist k E`. -/
lemma partitionMetric_dist (k : ℕ → ℕ) (E : (n : ℕ) → Fin (k n) → Set ℕ+)
    (hE : IsDecompSystem k E) (a b : ℕ+) :
    let _ := partitionMetric k E hE
    dist a b = partitionDist k E a b := rfl

/-- Any two elements in the same level-`N` partition piece are within `1 / 2 ^ (N + 1)` under
`partitionMetric`. -/
theorem partitionMetric_dist_le_of_mem (k : ℕ → ℕ) (E : (n : ℕ) → Fin (k n) → Set ℕ+)
    (hE : IsDecompSystem k E) {N : ℕ} {j : Fin (k N)} {a b : ℕ+} :
    let _ := partitionMetric k E hE
    a ∈ E N j → b ∈ E N j → dist a b ≤ 1 / (2 : ℝ) ^ (N + 1) := by
  intro _ ha hb
  change partitionDist k E a b ≤ 1 / (2 : ℝ) ^ (N + 1)
  rw [partitionDist_def]
  have hs := (summable_partitionDist k E a b).sum_add_tsum_nat_add (N + 1)
  have hzero : ∑ n ∈ Finset.range (N + 1), decompIndicator k E n a b / (2 : ℝ) ^ (n + 1) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [hE.decompIndicator_eq_zero_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) ha hb,
        zero_div]
  rw [← hs, hzero, zero_add]
  have htail : Summable (fun n : ℕ ↦ decompIndicator k E (n + (N + 1)) a b /
      (2 : ℝ) ^ (n + (N + 1) + 1)) :=
    (summable_nat_add_iff (N + 1)).mpr (summable_partitionDist k E a b)
  calc ∑' n : ℕ, decompIndicator k E (n + (N + 1)) a b / (2 : ℝ) ^ (n + (N + 1) + 1)
      ≤ ∑' n : ℕ, 1 / (2 : ℝ) ^ (n + (N + 2)) := by
        refine htail.tsum_le_tsum (fun n ↦ ?_) (summable_one_div_two_pow_add (N + 2))
        rw [show n + (N + 1) + 1 = n + (N + 2) by omega]
        exact div_le_div_of_nonneg_right (decompIndicator_le_one k E _ a b) (by positivity)
    _ = 1 / (2 : ℝ) ^ (N + 1) := tsum_one_div_two_pow_add (N + 1)

/-- The open ball of radius `1 / 2 ^ N` around `a ∈ E N j` under `partitionMetric` equals
`E N j`. -/
theorem partitionMetric_ball_eq (k : ℕ → ℕ) (E : (n : ℕ) → Fin (k n) → Set ℕ+)
    (hE : IsDecompSystem k E) {N : ℕ} {j : Fin (k N)} {a : ℕ+} (ha : a ∈ E N j) :
    @Metric.ball ℕ+ (partitionMetric k E hE).toPseudoMetricSpace a (1 / (2 : ℝ) ^ N) = E N j := by
  let _ := partitionMetric k E hE
  ext b
  rw [Metric.mem_ball, dist_comm]
  constructor
  · intro hlt
    by_contra hb
    change partitionDist k E a b < 1 / (2 : ℝ) ^ N at hlt
    rw [partitionDist_def] at hlt
    have hs := (summable_partitionDist k E a b).sum_add_tsum_nat_add N
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.range N, decompIndicator k E n a b / (2 : ℝ) ^ (n + 1) :=
      Finset.sum_nonneg fun n _ ↦ div_nonneg (decompIndicator_nonneg k E n a b) (by positivity)
    have htail_eq : ∑' m : ℕ, decompIndicator k E (m + N) a b / (2 : ℝ) ^ (m + N + 1) =
        1 / (2 : ℝ) ^ N := by
      have h1 : (fun m : ℕ ↦ decompIndicator k E (m + N) a b / (2 : ℝ) ^ (m + N + 1)) =
          fun m : ℕ ↦ 1 / (2 : ℝ) ^ (m + (N + 1)) := by
        ext m
        rw [hE.decompIndicator_eq_one_of_le (Nat.le_add_left N m) ha hb,
          show m + N + 1 = m + (N + 1) by omega]
      rw [h1, tsum_one_div_two_pow_add N]
    linarith
  · intro hb
    have hle := partitionMetric_dist_le_of_mem k E hE ha hb
    have hlt : 1 / (2 : ℝ) ^ (N + 1) < 1 / (2 : ℝ) ^ N :=
      one_div_lt_one_div_of_lt (by positivity)
        (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self N))
    exact lt_of_le_of_lt hle hlt

/-- If `dist a b < 1 / 2 ^ (N + 1)` under `partitionMetric` and `a ∈ E N j`, then `b ∈ E N j`. -/
theorem partitionMetric_mem_of_dist_lt (k : ℕ → ℕ) (E : (n : ℕ) → Fin (k n) → Set ℕ+)
    (hE : IsDecompSystem k E) {N : ℕ} {j : Fin (k N)} {a b : ℕ+} :
    let _ := partitionMetric k E hE
    dist a b < 1 / (2 : ℝ) ^ (N + 1) → a ∈ E N j → b ∈ E N j := by
  intro _ hab ha
  let _ := partitionMetric k E hE
  have hlt : dist b a < 1 / (2 : ℝ) ^ N := by
    rw [dist_comm]
    exact hab.trans (one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self N)))
  rw [← partitionMetric_ball_eq k E hE ha]
  exact hlt

/-- Every metric induced by a decomposition system is a natural metric. -/
theorem isNaturalMetric_partitionMetric (k : ℕ → ℕ) (E : (n : ℕ) → Fin (k n) → Set ℕ+)
    (hE : IsDecompSystem k E) : IsNaturalMetric (partitionMetric k E hE) := by
  let d := partitionMetric k E hE
  let _ := d
  rw [isNaturalMetric_iff_ball_density_and_partition d]
  constructor
  · intro n ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hpow : 1 / (2 : ℝ) ^ N = (1 / 2 : ℝ) ^ N := by simp only [one_div, inv_pow]
    obtain ⟨j, hj⟩ := hE.exists_mem N n
    refine ⟨1 / (2 : ℝ) ^ N, by positivity, by linarith, ?_, ?_⟩
    · rw [partitionMetric_ball_eq k E hE hj]
      exact hE.mem_asymptoticDensitySystem N j
    · rw [partitionMetric_ball_eq k E hE hj]
      exact hE.asymptoticDensity_pos N j
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hpow : 1 / (2 : ℝ) ^ (N + 1) < ε := by
      have h1 : (1 / 2 : ℝ) ^ N = 1 / (2 : ℝ) ^ N := by simp only [one_div, inv_pow]
      have hlt : 1 / (2 : ℝ) ^ (N + 1) < 1 / (2 : ℝ) ^ N :=
        one_div_lt_one_div_of_lt (by positivity)
          (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self N))
      linarith
    refine ⟨k N, E N, hE.pairwiseDisjoint N, hE.iUnion_eq_univ N,
      hE.mem_asymptoticDensitySystem N, fun j ↦ ?_⟩
    have hdist : ∀ a ∈ E N j, ∀ b ∈ E N j, dist a b ≤ 1 / (2 : ℝ) ^ (N + 1) :=
      fun a ha b hb ↦ partitionMetric_dist_le_of_mem k E hE ha hb
    exact ⟨Metric.isBounded_iff.mpr ⟨1 / (2 : ℝ) ^ (N + 1), hdist⟩,
      (Metric.diam_le_of_forall_dist_le (by positivity) hdist).trans_lt hpow⟩

/-! ### Residue Classes and the Polyadic Metric -/

private lemma cesaroAvg_indicator_eq_card_div (S : Set ℕ+) (N : ℕ)
    [DecidablePred (fun k : ℕ ↦ Nat.succPNat k ∈ S)] :
    cesaroAvg (S.indicator (fun _ ↦ (1 : ℝ))) N =
      (((Finset.range N).filter fun k ↦ Nat.succPNat k ∈ S).card : ℝ) / (N : ℝ) := by
  rw [cesaroAvg_def, div_eq_inv_mul]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change S.indicator (fun _ ↦ (1 : ℝ)) (Nat.succPNat k) = _
  by_cases hk : Nat.succPNat k ∈ S
  · simp [hk]
  · simp [hk]

/-- The residue class `{a : ℕ+ | (a : ℤ) ≡ r [ZMOD (m : ℤ)]}` in `ℕ+`. -/
def residueClass (r : ℤ) (m : ℕ+) : Set ℕ+ :=
  {a : ℕ+ | (a : ℤ) ≡ r [ZMOD (m : ℤ)]}

/-- Definitional unfolding of `residueClass`. -/
lemma residueClass_def (r : ℤ) (m : ℕ+) :
    residueClass r m = {a : ℕ+ | (a : ℤ) ≡ r [ZMOD (m : ℤ)]} := rfl

lemma mem_residueClass_iff (r : ℤ) (m a : ℕ+) :
    a ∈ residueClass r m ↔ (a : ℤ) ≡ r [ZMOD (m : ℤ)] := Iff.rfl

private lemma tendsto_cesaroAvg_residueClass (r : ℤ) (m : ℕ+) :
    Tendsto (fun N ↦ cesaroAvg ((residueClass r m).indicator (fun _ ↦ (1 : ℝ))) N)
      atTop (𝓝 (1 / (m : ℝ))) := by
  classical
  let r₀ : ℕ := ((r - 1) % (m : ℤ)).toNat
  have hm_pos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr m.pos
  have hr₀_cast : (r₀ : ℤ) = (r - 1) % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg (r - 1) hm_pos.ne')
  have hr₀_lt : r₀ < (m : ℕ) := by
    have hlt := Int.emod_lt_of_pos (r - 1) hm_pos
    exact_mod_cast (hr₀_cast ▸ hlt)
  have hmem_iff : ∀ k : ℕ, Nat.succPNat k ∈ residueClass r m ↔ k % (m : ℕ) = r₀ := fun k ↦ by
    rw [mem_residueClass_iff]
    change (((k + 1 : ℕ) : ℤ) ≡ r [ZMOD (m : ℤ)]) ↔ _
    have hmod_iff : (((k + 1 : ℕ) : ℤ) ≡ r [ZMOD (m : ℤ)]) ↔
        ((k : ℤ) ≡ r - 1 [ZMOD (m : ℤ)]) := by
      simp only [Int.modEq_iff_dvd]
      constructor <;> intro ⟨t, ht⟩ <;> refine ⟨t, ?_⟩ <;> push_cast at ht ⊢ <;> linarith
    rw [hmod_iff, Int.ModEq, ← hr₀_cast, show (k : ℤ) % (m : ℤ) = ((k % (m : ℕ) : ℕ) : ℤ) by
      simp]
    exact ⟨fun h ↦ Int.ofNat.inj h, fun h ↦ congrArg Nat.cast h⟩
  have hcard_bounds : ∀ N : ℕ, N / (m : ℕ) ≤
      ((Finset.range N).filter fun k ↦ Nat.succPNat k ∈ residueClass r m).card ∧
      ((Finset.range N).filter fun k ↦ Nat.succPNat k ∈ residueClass r m).card ≤
        N / (m : ℕ) + 1 := fun N ↦ by
    have hfilter_eq : (Finset.range N).filter (fun k ↦ Nat.succPNat k ∈ residueClass r m) =
        (Finset.range N).filter (fun k ↦ k % (m : ℕ) = r₀) := by
      ext k; simp only [Finset.mem_filter, hmem_iff]
    rw [hfilter_eq]
    constructor
    · rw [← Finset.card_range (N / (m : ℕ))]
      refine Finset.card_le_card_of_injOn (fun q ↦ q * (m : ℕ) + r₀) (fun q hq ↦ ?_)
        (fun q₁ _ q₂ _ hq ↦ ?_)
      · rw [Finset.mem_coe, Finset.mem_range] at hq
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, by
          dsimp only; rw [mul_comm q (m : ℕ), Nat.mul_add_mod, Nat.mod_eq_of_lt hr₀_lt]⟩
        have hqm : (q + 1) * (m : ℕ) ≤ (N / (m : ℕ)) * (m : ℕ) := Nat.mul_le_mul_right (m : ℕ) hq
        have hdiv : (N / (m : ℕ)) * (m : ℕ) ≤ N := Nat.div_mul_le_self N (m : ℕ)
        nlinarith
      · dsimp only at hq
        exact Nat.eq_of_mul_eq_mul_right m.pos (by omega : q₁ * (m : ℕ) = q₂ * (m : ℕ))
    · rw [← Finset.card_range (N / (m : ℕ) + 1)]
      refine Finset.card_le_card_of_injOn (fun k ↦ k / (m : ℕ)) (fun k hk ↦ ?_)
        (fun k₁ hk₁ k₂ hk₂ hdiv ↦ ?_)
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
        rw [Finset.mem_coe, Finset.mem_range]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right hk.1.le)
      · rw [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
        dsimp only at hdiv
        rw [← Nat.div_add_mod k₁ (m : ℕ), ← Nat.div_add_mod k₂ (m : ℕ), hdiv, hk₁.2, hk₂.2]
  have hlow_lim : Tendsto (fun N : ℕ ↦ 1 / (m : ℝ) - 1 / (N : ℝ)) atTop (𝓝 (1 / (m : ℝ))) := by
    simpa using (tendsto_const_nhds (x := 1 / (m : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  have hhi_lim : Tendsto (fun N : ℕ ↦ 1 / (m : ℝ) + 1 / (N : ℝ)) atTop (𝓝 (1 / (m : ℝ))) := by
    simpa using (tendsto_const_nhds (x := 1 / (m : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhi_lim ?_ ?_
  · refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    rw [cesaroAvg_indicator_eq_card_div]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hmR : (0 : ℝ) < (m : ℕ) := Nat.cast_pos.mpr m.pos
    have hdiv_lt : (N : ℝ) < ((N / (m : ℕ) : ℕ) : ℝ) * (m : ℝ) + (m : ℝ) := by
      have hnat : N < (N / (m : ℕ)) * (m : ℕ) + (m : ℕ) :=
        (Nat.div_add_mod N (m : ℕ) ▸ Nat.add_lt_add_left (Nat.mod_lt N m.pos) _).trans_eq
          (by ring)
      exact_mod_cast hnat
    have hcard_ge : (N : ℝ) / (m : ℝ) - 1 ≤
        (((Finset.range N).filter fun k ↦ Nat.succPNat k ∈ residueClass r m).card : ℝ) := by
      have h1 : (N : ℝ) / (m : ℝ) - 1 < ((N / (m : ℕ) : ℕ) : ℝ) := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hmR]; linarith
      exact h1.le.trans (Nat.cast_le.mpr (hcard_bounds N).1)
    calc 1 / (m : ℝ) - 1 / (N : ℝ) = ((N : ℝ) / (m : ℝ) - 1) / (N : ℝ) := by
          field_simp [hN_pos.ne', hmR.ne']
      _ ≤ _ := div_le_div_of_nonneg_right hcard_ge hN_pos.le
  · refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    rw [cesaroAvg_indicator_eq_card_div]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hmR : (0 : ℝ) < (m : ℕ) := Nat.cast_pos.mpr m.pos
    have hdiv_le : ((N / (m : ℕ) : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hmR]; exact_mod_cast Nat.div_mul_le_self N (m : ℕ)
    have hcard_le : (((Finset.range N).filter fun k ↦
        Nat.succPNat k ∈ residueClass r m).card : ℝ) ≤ (N : ℝ) / (m : ℝ) + 1 := by
      have h2 := Nat.cast_le (α := ℝ).mpr (hcard_bounds N).2
      push_cast at h2; linarith
    calc (((Finset.range N).filter fun k ↦
          Nat.succPNat k ∈ residueClass r m).card : ℝ) / (N : ℝ)
        ≤ ((N : ℝ) / (m : ℝ) + 1) / (N : ℝ) := div_le_div_of_nonneg_right hcard_le hN_pos.le
      _ = 1 / (m : ℝ) + 1 / (N : ℝ) := by field_simp [hN_pos.ne', hmR.ne']

/-- Every residue class modulo `m : ℕ+` belongs to `asymptoticDensitySystem`. -/
theorem residueClass_mem_asymptoticDensitySystem (r : ℤ) (m : ℕ+) :
    residueClass r m ∈ asymptoticDensitySystem :=
  (mem_asymptoticDensitySystem_and_eq_of_tendsto (tendsto_cesaroAvg_residueClass r m)).1

/-- The asymptotic density of `residueClass r m` is `1 / (m : ℝ)`. -/
theorem asymptoticDensity_residueClass (r : ℤ) (m : ℕ+) :
    asymptoticDensity (residueClass r m) = 1 / (m : ℝ) :=
  (mem_asymptoticDensitySystem_and_eq_of_tendsto (tendsto_cesaroAvg_residueClass r m)).2

lemma asymptoticDensity_residueClass_pos (r : ℤ) (m : ℕ+) :
    0 < asymptoticDensity (residueClass r m) := by
  rw [asymptoticDensity_residueClass]; positivity

/-- The polyadic decomposition at level `n`: residue classes modulo `(n + 1)!`. -/
def polyadicDecomp (n : ℕ) (j : Fin ((n + 1)!)) : Set ℕ+ :=
  residueClass (j.1 : ℤ) (Nat.toPNat ((n + 1)!) (Nat.factorial_pos _))

/-- Definitional unfolding of `polyadicDecomp`. -/
lemma polyadicDecomp_def (n : ℕ) (j : Fin ((n + 1)!)) :
    polyadicDecomp n j = residueClass (j.1 : ℤ) (Nat.toPNat ((n + 1)!) (Nat.factorial_pos _)) := rfl

/-- The polyadic residue classes modulo `(n + 1)!` form a decomposition system. -/
theorem isDecompSystem_polyadicDecomp :
    IsDecompSystem (fun n ↦ (n + 1)!) polyadicDecomp where
  pairwiseDisjoint n j₁ _ j₂ _ hne := by
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro a ha₁ ha₂
    rw [polyadicDecomp_def, mem_residueClass_iff] at ha₁ ha₂
    have hmod : ((j₁.1 : ℤ) ≡ (j₂.1 : ℤ) [ZMOD (((n + 1)! : ℕ) : ℤ)]) := ha₁.symm.trans ha₂
    rw [Int.ModEq, Int.emod_eq_of_lt (Int.natCast_nonneg j₁.1) (by exact_mod_cast j₁.2),
      Int.emod_eq_of_lt (Int.natCast_nonneg j₂.1) (by exact_mod_cast j₂.2)] at hmod
    exact hne (Fin.ext (Int.ofNat.inj hmod))
  iUnion_eq_univ n := by
    ext a
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨⟨(a : ℕ) % ((n + 1)!), Nat.mod_lt _ (Nat.factorial_pos _)⟩, ?_⟩
    rw [polyadicDecomp_def, mem_residueClass_iff]
    change (((a : ℕ) : ℤ) % (((n + 1)! : ℕ) : ℤ)) =
      ((((a : ℕ) % ((n + 1)!) : ℕ) : ℤ) % (((n + 1)! : ℕ) : ℤ))
    rw [Int.natCast_emod, Int.emod_emod]
  mem_asymptoticDensitySystem n j := residueClass_mem_asymptoticDensitySystem _ _
  asymptoticDensity_pos n j := asymptoticDensity_residueClass_pos _ _
  refines n j := by
    classical
    let s : Finset (Fin ((n + 2)!)) := Finset.univ.filter fun i ↦ i.1 % ((n + 1)!) = j.1
    refine ⟨s, ?_⟩
    have hdvd : (n + 1)! ∣ (n + 2)! := Nat.factorial_dvd_factorial (Nat.le_succ (n + 1))
    ext a
    simp only [Set.mem_iUnion, exists_prop, polyadicDecomp_def]
    constructor
    · intro ha
      rw [mem_residueClass_iff] at ha
      refine ⟨⟨(a : ℕ) % ((n + 2)!), Nat.mod_lt _ (Nat.factorial_pos _)⟩, ?_, ?_⟩
      · simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Nat.mod_mod_of_dvd _ hdvd]
        have hmod : ((a : ℤ) % (((n + 1)! : ℕ) : ℤ)) = ((j.1 : ℤ) % (((n + 1)! : ℕ) : ℤ)) := ha
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg j.1) (by exact_mod_cast j.2)] at hmod
        exact_mod_cast hmod
      · rw [mem_residueClass_iff]
        change (((a : ℕ) : ℤ) % (((n + 2)! : ℕ) : ℤ)) =
          ((((a : ℕ) % ((n + 2)!) : ℕ) : ℤ) % (((n + 2)! : ℕ) : ℤ))
        rw [Int.natCast_emod, Int.emod_emod]
    · rintro ⟨i, hi, hai⟩
      rw [mem_residueClass_iff] at hai ⊢
      have hi_mod_eq : i.1 % ((n + 1)!) = j.1 :=
        (Finset.mem_filter.mp hi).2
      have ha_mod : ((a : ℤ) ≡ (i.1 : ℤ) [ZMOD (((n + 1)! : ℕ) : ℤ)]) :=
        Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hdvd) hai
      have hi_mod : ((i.1 : ℤ) ≡ (j.1 : ℤ) [ZMOD (((n + 1)! : ℕ) : ℤ)]) := by
        rw [Int.ModEq, show (i.1 : ℤ) % (((n + 1)! : ℕ) : ℤ) = ((i.1 % ((n + 1)!) : ℕ) : ℤ) by
          simp, hi_mod_eq, Int.emod_eq_of_lt (Int.natCast_nonneg j.1) (by exact_mod_cast j.2)]
      exact ha_mod.trans hi_mod
  inter_subsingleton j a ha b hb := by
    let n : ℕ := max (a : ℕ) (b : ℕ)
    have ha_n : (a : ℤ) ≡ (j n).1 [ZMOD (((n + 1)! : ℕ) : ℤ)] := Set.mem_iInter.mp ha n
    have hb_n : (b : ℤ) ≡ (j n).1 [ZMOD (((n + 1)! : ℕ) : ℤ)] := Set.mem_iInter.mp hb n
    have hdvd : (((n + 1)! : ℕ) : ℤ) ∣ (b : ℤ) - (a : ℤ) :=
      Int.modEq_iff_dvd.mp (ha_n.trans hb_n.symm)
    have hlt : |(b : ℤ) - (a : ℤ)| < (((n + 1)! : ℕ) : ℤ) := by
      have ha1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast a.pos
      have hb1 : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast b.pos
      have han : (a : ℤ) ≤ n := by exact_mod_cast le_max_left (a : ℕ) (b : ℕ)
      have hbn : (b : ℤ) ≤ n := by exact_mod_cast le_max_right (a : ℕ) (b : ℕ)
      have hfac_z : (n : ℤ) + 1 ≤ (((n + 1)! : ℕ) : ℤ) := by
        exact_mod_cast Nat.self_le_factorial (n + 1)
      rw [abs_lt]; constructor <;> linarith
    exact PNat.coe_injective
      (by exact_mod_cast (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd hlt)).symm)

/-- The polyadic metric on `ℕ+` induced by the decomposition into residue classes modulo
`(n + 1)!`. -/
@[instance_reducible]
def polyadicMetric : MetricSpace ℕ+ :=
  partitionMetric (fun n ↦ (n + 1)!) polyadicDecomp isDecompSystem_polyadicDecomp

/-- The polyadic metric is a natural metric. -/
theorem isNaturalMetric_polyadicMetric : IsNaturalMetric polyadicMetric :=
  isNaturalMetric_partitionMetric (fun n ↦ (n + 1)!) polyadicDecomp isDecompSystem_polyadicDecomp

/-! ### Characterization of Natural Continuity on Compact Intervals -/

private lemma exists_mem_Ioo_notMem_countable' {C : Set ℝ} (hC : C.Countable)
    {a b : ℝ} (hab : a < b) : ∃ t ∈ Set.Ioo a b, t ∉ C := by
  have hdiff := measure_sdiff_null (s := Set.Ioo a b) (Set.Countable.measure_zero hC volume)
  have hlen : 0 < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  rw [← hdiff] at hlen
  obtain ⟨t, ht1, ht2⟩ := nonempty_of_measure_ne_zero hlen.ne'
  exact ⟨t, ht1, ht2⟩

private noncomputable def midContPoint (F : ℝ → ℝ) (c d : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if h : c < d ∧ ({x : ℝ | ¬ ContinuousAt F x}).Countable then
    (exists_mem_Ioo_notMem_countable' h.2
      (by linarith : c + (d - c) / 3 < c + 2 * (d - c) / 3)).choose
  else (c + d) / 2

private lemma midContPoint_spec {F : ℝ → ℝ} (hF_count : ({x : ℝ | ¬ ContinuousAt F x}).Countable)
    {c d : ℝ} (hcd : c < d) :
    c < midContPoint F c d ∧ midContPoint F c d < d ∧
      midContPoint F c d - c ≤ (2 / 3 : ℝ) * (d - c) ∧
      d - midContPoint F c d ≤ (2 / 3 : ℝ) * (d - c) ∧
      ContinuousAt F (midContPoint F c d) := by
  have h : c < d ∧ ({x : ℝ | ¬ ContinuousAt F x}).Countable := ⟨hcd, hF_count⟩
  have hspec := (exists_mem_Ioo_notMem_countable' h.2
    (by linarith : c + (d - c) / 3 < c + 2 * (d - c) / 3)).choose_spec
  dsimp only [midContPoint]
  split_ifs
  exact ⟨by linarith [hspec.1.1], by linarith [hspec.1.2], by linarith [hspec.1.2],
    by linarith [hspec.1.1], not_not.mp hspec.2⟩

private def bisectParent {n : ℕ} (i : Fin (2 ^ (n + 1))) : Fin (2 ^ n) :=
  ⟨i.1 / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact i.2)⟩

private def bisectLeft {n : ℕ} (j : Fin (2 ^ n)) : Fin (2 ^ (n + 1)) :=
  ⟨2 * j.1, by have h := j.2; rw [pow_succ']; omega⟩

private def bisectRight {n : ℕ} (j : Fin (2 ^ n)) : Fin (2 ^ (n + 1)) :=
  ⟨2 * j.1 + 1, by have h := j.2; rw [pow_succ']; omega⟩

private noncomputable def bisectBounds (a b : ℝ) (F : ℝ → ℝ) :
    (n : ℕ) → Fin (2 ^ n) → ℝ × ℝ
  | 0, _ => (a, b)
  | n + 1, i =>
    let p := bisectBounds a b F n (bisectParent i)
    let m := midContPoint F p.1 p.2
    if i.1 % 2 = 0 then (p.1, m) else (m, p.2)

private lemma bisectBounds_left {a b : ℝ} {F : ℝ → ℝ} {n : ℕ} (j : Fin (2 ^ n)) :
    let p := bisectBounds a b F n j
    bisectBounds a b F (n + 1) (bisectLeft j) = (p.1, midContPoint F p.1 p.2) := by
  have hpar : bisectParent (bisectLeft j) = j := Fin.ext (by
    simp only [bisectParent, bisectLeft]; omega)
  have hmod : (bisectLeft j).1 % 2 = 0 := by simp [bisectLeft]
  change (let p := bisectBounds a b F n (bisectParent (bisectLeft j));
    if (bisectLeft j).1 % 2 = 0 then (p.1, midContPoint F p.1 p.2)
    else (midContPoint F p.1 p.2, p.2)) = _
  rw [hpar, hmod]; simp

private lemma bisectBounds_right {a b : ℝ} {F : ℝ → ℝ} {n : ℕ} (j : Fin (2 ^ n)) :
    let p := bisectBounds a b F n j
    bisectBounds a b F (n + 1) (bisectRight j) = (midContPoint F p.1 p.2, p.2) := by
  have hpar : bisectParent (bisectRight j) = j := Fin.ext (by
    simp only [bisectParent, bisectRight]; omega)
  have hmod : (bisectRight j).1 % 2 = 1 := by simp [bisectRight]
  change (let p := bisectBounds a b F n (bisectParent (bisectRight j));
    if (bisectRight j).1 % 2 = 0 then (p.1, midContPoint F p.1 p.2)
    else (midContPoint F p.1 p.2, p.2)) = _
  rw [hpar, hmod]; simp

private noncomputable def bisectInterval (a b : ℝ) (F : ℝ → ℝ) (n : ℕ) (j : Fin (2 ^ n)) :
    Set ℝ :=
  let p := bisectBounds a b F n j
  if j.1 + 1 = 2 ^ n then Set.Icc p.1 p.2 else Set.Ico p.1 p.2

private lemma bisectBounds_invariants {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hF_count : ({x : ℝ | ¬ ContinuousAt F x}).Countable) (n : ℕ) :
    ∀ j : Fin (2 ^ n),
      let p := bisectBounds a b F n j
      p.1 < p.2 ∧ a ≤ p.1 ∧ p.2 ≤ b ∧
        (j.1 = 0 → p.1 = a) ∧ (0 < j.1 → ContinuousAt F p.1) ∧
        (j.1 + 1 = 2 ^ n → p.2 = b) ∧ (j.1 + 1 < 2 ^ n → ContinuousAt F p.2) ∧
        p.2 - p.1 ≤ (2 / 3 : ℝ) ^ n * (b - a) := by
  induction n with
  | zero =>
    intro j
    have hj0 : j.1 = 0 := Nat.lt_one_iff.mp j.2
    change a < b ∧ a ≤ a ∧ b ≤ b ∧ (j.1 = 0 → a = a) ∧ (0 < j.1 → ContinuousAt F a) ∧
      (j.1 + 1 = 2 ^ 0 → b = b) ∧ (j.1 + 1 < 2 ^ 0 → ContinuousAt F b) ∧
      b - a ≤ (2 / 3 : ℝ) ^ 0 * (b - a)
    exact ⟨hab, le_rfl, le_rfl, fun _ ↦ rfl, fun h ↦ absurd h (by omega),
      fun _ ↦ rfl, fun h ↦ absurd h (by omega), by norm_num⟩
  | succ n ih =>
    intro i
    let j := bisectParent i
    have ihj := ih j
    set p := bisectBounds a b F n j
    have hm := midContPoint_spec hF_count ihj.1
    by_cases heven : i.1 % 2 = 0
    · have hi_eq : i.1 = 2 * j.1 := by simp only [j, bisectParent]; omega
      have hsucc_lt : i.1 + 1 < 2 ^ (n + 1) := by
        have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
        omega
      simp only [bisectBounds, heven, ↓reduceIte]
      refine ⟨hm.1, ihj.2.1, hm.2.1.le.trans ihj.2.2.1,
        fun hi0 ↦ ihj.2.2.2.1 (by omega), fun hipos ↦ ihj.2.2.2.2.1 (by omega),
        fun heq ↦ absurd heq hsucc_lt.ne, fun _ ↦ hm.2.2.2.2, ?_⟩
      calc midContPoint F p.1 p.2 - p.1 ≤ (2 / 3 : ℝ) * (p.2 - p.1) := hm.2.2.1
        _ ≤ (2 / 3 : ℝ) * ((2 / 3 : ℝ) ^ n * (b - a)) :=
          mul_le_mul_of_nonneg_left ihj.2.2.2.2.2.2.2 (by norm_num)
        _ = (2 / 3 : ℝ) ^ (n + 1) * (b - a) := by rw [pow_succ']; ring
    · have hi_eq : i.1 = 2 * j.1 + 1 := by simp only [j, bisectParent]; omega
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
      simp only [bisectBounds, heven, ↓reduceIte]
      refine ⟨hm.2.1, ihj.2.1.trans hm.1.le, ihj.2.2.1,
        fun hi0 ↦ by omega, fun _ ↦ hm.2.2.2.2,
        fun heq ↦ ihj.2.2.2.2.2.1 (by omega), fun hlt ↦ ihj.2.2.2.2.2.2.1 (by omega), ?_⟩
      calc p.2 - midContPoint F p.1 p.2 ≤ (2 / 3 : ℝ) * (p.2 - p.1) := hm.2.2.2.1
        _ ≤ (2 / 3 : ℝ) * ((2 / 3 : ℝ) ^ n * (b - a)) :=
          mul_le_mul_of_nonneg_left ihj.2.2.2.2.2.2.2 (by norm_num)
        _ = (2 / 3 : ℝ) ^ (n + 1) * (b - a) := by rw [pow_succ']; ring

private lemma bisectInterval_refine {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hF_count : ({x : ℝ | ¬ ContinuousAt F x}).Countable) (n : ℕ) (j : Fin (2 ^ n)) :
    bisectInterval a b F n j =
      bisectInterval a b F (n + 1) (bisectLeft j) ∪
        bisectInterval a b F (n + 1) (bisectRight j) ∧
      Disjoint (bisectInterval a b F (n + 1) (bisectLeft j))
        (bisectInterval a b F (n + 1) (bisectRight j)) := by
  have ihj := bisectBounds_invariants hab hF_count n j
  have hm := midContPoint_spec hF_count ihj.1
  let p := bisectBounds a b F n j
  let m := midContPoint F p.1 p.2
  have hL_lt : (bisectLeft j).1 + 1 < 2 ^ (n + 1) := by
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
    simp only [bisectLeft]; omega
  have hL_eq : bisectInterval a b F (n + 1) (bisectLeft j) = Set.Ico p.1 m := by
    dsimp only [bisectInterval]; split_ifs with h
    · exact absurd h hL_lt.ne
    · rw [bisectBounds_left]
  have hR_iff : (bisectRight j).1 + 1 = 2 ^ (n + 1) ↔ j.1 + 1 = 2 ^ n := by
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
    simp only [bisectRight]; omega
  have hdisj : Disjoint (Set.Ico p.1 m) (Set.Ici m) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ (hx1.2.trans_le hx2).false
  by_cases hj : j.1 + 1 = 2 ^ n
  · have hR_eq : bisectInterval a b F (n + 1) (bisectRight j) = Set.Icc m p.2 := by
      dsimp only [bisectInterval]; split_ifs with h
      · rw [bisectBounds_right]
      · exact absurd (hR_iff.mpr hj) h
    have hI : bisectInterval a b F n j = Set.Icc p.1 p.2 := by
      simp [bisectInterval, hj, p]
    rw [hI, hL_eq, hR_eq]
    exact ⟨(Set.Ico_union_Icc_eq_Icc hm.1.le hm.2.1.le).symm,
      hdisj.mono_right (fun _ hx ↦ hx.1)⟩
  · have hR_eq : bisectInterval a b F (n + 1) (bisectRight j) = Set.Ico m p.2 := by
      dsimp only [bisectInterval]; split_ifs with h
      · exact absurd (hR_iff.mp h) hj
      · rw [bisectBounds_right]
    have hI : bisectInterval a b F n j = Set.Ico p.1 p.2 := by
      simp [bisectInterval, hj, p]
    rw [hI, hL_eq, hR_eq]
    exact ⟨(Set.Ico_union_Ico_eq_Ico hm.1.le hm.2.1.le).symm,
      hdisj.mono_right (fun _ hx ↦ hx.1)⟩

private lemma bisectInterval_pairwiseDisjoint_and_iUnion {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hF_count : ({x : ℝ | ¬ ContinuousAt F x}).Countable) (n : ℕ) :
    Set.univ.PairwiseDisjoint (bisectInterval a b F n) ∧
      (⋃ j, bisectInterval a b F n j) = Set.Icc a b := by
  induction n with
  | zero =>
    constructor
    · intro j₁ _ j₂ _ hne
      exact absurd (Fin.ext (by
        have h1 := j₁.2; have h2 := j₂.2; simp only [pow_zero] at h1 h2; omega)) hne
    · ext x; simp only [Set.mem_iUnion]
      exact ⟨fun ⟨j, hj⟩ ↦ by simpa [bisectInterval, bisectBounds, Nat.lt_one_iff.mp j.2] using hj,
        fun hx ↦ ⟨⟨0, by simp⟩, by simpa [bisectInterval, bisectBounds] using hx⟩⟩
  | succ n ih =>
    have hsub : ∀ i : Fin (2 ^ (n + 1)),
        bisectInterval a b F (n + 1) i ⊆ bisectInterval a b F n (bisectParent i) := fun i ↦ by
      have href := (bisectInterval_refine hab hF_count n (bisectParent i)).1
      by_cases heven : i.1 % 2 = 0
      · have hi_eq : i = bisectLeft (bisectParent i) :=
          Fin.ext (by simp [bisectLeft, bisectParent]; omega)
        (conv_lhs => rw [hi_eq]); rw [href]; exact Set.subset_union_left
      · have hi_eq : i = bisectRight (bisectParent i) :=
          Fin.ext (by simp [bisectRight, bisectParent]; omega)
        (conv_lhs => rw [hi_eq]); rw [href]; exact Set.subset_union_right
    constructor
    · intro i₁ _ i₂ _ hne
      by_cases hpar : bisectParent i₁ = bisectParent i₂
      · have href := bisectInterval_refine hab hF_count n (bisectParent i₁)
        have hp := congrArg Fin.val hpar
        simp only [bisectParent] at hp
        by_cases h1 : i₁.1 % 2 = 0 <;> by_cases h2 : i₂.1 % 2 = 0
        · exact absurd (Fin.ext (by omega)) hne
        · have e1 : i₁ = bisectLeft (bisectParent i₁) :=
            Fin.ext (by simp [bisectLeft, bisectParent]; omega)
          have e2 : i₂ = bisectRight (bisectParent i₁) :=
            Fin.ext (by simp [bisectRight, bisectParent]; omega)
          rw [e1, e2]; exact href.2
        · have e1 : i₁ = bisectRight (bisectParent i₁) :=
            Fin.ext (by simp [bisectRight, bisectParent]; omega)
          have e2 : i₂ = bisectLeft (bisectParent i₁) :=
            Fin.ext (by simp [bisectLeft, bisectParent]; omega)
          rw [e1, e2]; exact href.2.symm
        · exact absurd (Fin.ext (by omega)) hne
      · exact (ih.1 (Set.mem_univ _) (Set.mem_univ _) hpar).mono (hsub i₁) (hsub i₂)
    · rw [← ih.2]
      refine Subset.antisymm (Set.iUnion_subset fun i ↦
        (hsub i).trans (Set.subset_iUnion _ (bisectParent i))) (Set.iUnion_subset fun j ↦ ?_)
      rw [(bisectInterval_refine hab hF_count n j).1]
      exact Set.union_subset (Set.subset_iUnion _ (bisectLeft j))
        (Set.subset_iUnion _ (bisectRight j))

private lemma bisectInterval_subset_Icc {a b : ℝ} (F : ℝ → ℝ) (n : ℕ) (j : Fin (2 ^ n)) :
    bisectInterval a b F n j ⊆
      Set.Icc (bisectBounds a b F n j).1 (bisectBounds a b F n j).2 := by
  dsimp only [bisectInterval]
  split_ifs
  · exact Subset.rfl
  · exact Set.Ico_subset_Icc_self

private lemma bisectInterval_preimage_density {a b : ℝ} (hab : a < b) {v : ℕ+ → ℝ}
    (hv_mem : ∀ m, v m ∈ Set.Icc a b) {F : ℝ → ℝ} (hF : HasWeakAsymptoticDistFun v F)
    (hF_mono : StrictMonoOn F (Set.Icc a b)) (n : ℕ) (j : Fin (2 ^ n)) :
    v ⁻¹' bisectInterval a b F n j ∈ asymptoticDensitySystem ∧
      0 < asymptoticDensity (v ⁻¹' bisectInterval a b F n j) := by
  have hF_count := hF.2.2.1.countable_not_continuousAt
  have hinv := bisectBounds_invariants hab hF_count n j
  let p := bisectBounds a b F n j
  by_cases hj_end : j.1 + 1 = 2 ^ n
  · have hI : bisectInterval a b F n j = Set.Icc p.1 b := by
      simp [bisectInterval, hj_end, hinv.2.2.2.2.2.1 hj_end, p]
    rw [hI]
    by_cases hj0 : j.1 = 0
    · have hpre : v ⁻¹' Set.Icc p.1 b = Set.univ := by
        rw [show p.1 = a from hinv.2.2.2.1 hj0]; exact Set.eq_univ_iff_forall.mpr hv_mem
      rw [hpre]
      exact ⟨isQAlgebra_asymptoticDensitySystem.univ_mem,
        by rw [asymptoticDensity_def, upperAsymptoticDensity_univ]; norm_num⟩
    · have hpre : v ⁻¹' Set.Icc p.1 b = (v ⁻¹' Set.Iio p.1)ᶜ := by
        ext m; simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_compl_iff, Set.mem_Iio, not_lt]
        exact ⟨fun hm ↦ hm.1, fun hm ↦ ⟨hm, (hv_mem m).2⟩⟩
      have hFc := hF.2.2.2.2.2.2 p.1 (hinv.2.2.2.2.1 (Nat.pos_of_ne_zero hj0))
      rw [hpre]
      refine ⟨isQAlgebra_asymptoticDensitySystem.compl_mem hFc.1, ?_⟩
      have hsum : upperAsymptoticDensity (v ⁻¹' Set.Iio p.1) +
          upperAsymptoticDensity (v ⁻¹' Set.Iio p.1)ᶜ = 1 := hFc.1
      have hdens_eq : asymptoticDensity (v ⁻¹' Set.Iio p.1)ᶜ = 1 - F p.1 := by
        rw [asymptoticDensity_def, ← hFc.2, asymptoticDensity_def]; linarith
      rw [hdens_eq]
      have hp1_lt_b : p.1 < b := (hinv.2.2.2.2.2.1 hj_end) ▸ hinv.1
      have hF_lt := hF_mono ⟨hinv.2.1, hp1_lt_b.le⟩ ⟨hab.le, le_rfl⟩ hp1_lt_b
      linarith [(hF.2.2.2.1 b).2]
  · have hI : bisectInterval a b F n j = Set.Ico p.1 p.2 := by
      simp [bisectInterval, hj_end, p]
    rw [hI]
    have hFd := hF.2.2.2.2.2.2 p.2 (hinv.2.2.2.2.2.2.1 (lt_of_le_of_ne j.2 hj_end))
    by_cases hj0 : j.1 = 0
    · have hp1 : p.1 = a := hinv.2.2.2.1 hj0
      have hpre : v ⁻¹' Set.Ico p.1 p.2 = v ⁻¹' Set.Iio p.2 := by
        rw [hp1]; ext m; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Iio]
        exact ⟨fun hm ↦ hm.2, fun hm ↦ ⟨(hv_mem m).1, hm⟩⟩
      rw [hpre]
      refine ⟨hFd.1, ?_⟩
      rw [hFd.2]
      have hp2_gt_a : a < p.2 := hp1 ▸ hinv.1
      have hF_lt := hF_mono ⟨le_rfl, hab.le⟩ ⟨hp2_gt_a.le, hinv.2.2.1⟩ hp2_gt_a
      linarith [(hF.2.2.2.1 a).1]
    · have hFc := hF.2.2.2.2.2.2 p.1 (hinv.2.2.2.2.1 (Nat.pos_of_ne_zero hj0))
      have hsdiff := mem_asymptoticDensitySystem_sdiff hFc.1 hFd.1
        (fun _ (hm : v _ < p.1) ↦ lt_trans hm hinv.1)
      have hpre : v ⁻¹' Set.Ico p.1 p.2 = v ⁻¹' Set.Iio p.2 \ v ⁻¹' Set.Iio p.1 := by
        ext m; simp [and_comm]
      rw [hpre]
      refine ⟨hsdiff.1, ?_⟩
      rw [hsdiff.2, hFc.2, hFd.2]
      linarith [hF_mono ⟨hinv.2.1, hinv.1.le.trans hinv.2.2.1⟩
        ⟨hinv.2.1.trans hinv.1.le, hinv.2.2.1⟩ hinv.1]

/-- A bounded injective sequence `v` in `[a, b]` admitting a weak asymptotic distribution
function `F` that is strictly increasing on `[a, b]` is naturally continuous. -/
theorem isNaturallyContinuous_of_hasWeakAsymptoticDistFun_strictMonoOn_of_inj
    {a b : ℝ} {v : ℕ+ → ℝ} (hv_inj : Function.Injective v) (hv_mem : ∀ n, v n ∈ Set.Icc a b)
    {F : ℝ → ℝ} (hF : HasWeakAsymptoticDistFun v F) (hF_mono : StrictMonoOn F (Set.Icc a b)) :
    IsNaturallyContinuous v := by
  have hab : a < b := by
    refine lt_of_le_of_ne ((hv_mem 1).1.trans (hv_mem 1).2) fun heq ↦ ?_
    have h1 : v 1 = a := le_antisymm (heq ▸ (hv_mem 1).2) (hv_mem 1).1
    have h2 : v 2 = a := le_antisymm (heq ▸ (hv_mem 2).2) (hv_mem 2).1
    exact absurd (hv_inj (h1.trans h2.symm)) (by decide)
  have hF_count := hF.2.2.1.countable_not_continuousAt
  let k : ℕ → ℕ := fun n ↦ 2 ^ n
  let E : (n : ℕ) → Fin (k n) → Set ℕ+ := fun n j ↦ v ⁻¹' bisectInterval a b F n j
  have hlim : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n * (b - a)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (2 / 3 : ℝ) < 1)).mul_const (b - a)
  have hE : IsDecompSystem k E :=
    { pairwiseDisjoint := fun n i _ j _ hij ↦
        ((bisectInterval_pairwiseDisjoint_and_iUnion hab hF_count n).1
          (Set.mem_univ i) (Set.mem_univ j) hij).preimage v
      iUnion_eq_univ := fun n ↦ by
        dsimp only [E, k]
        rw [← Set.preimage_iUnion, (bisectInterval_pairwiseDisjoint_and_iUnion hab hF_count n).2]
        exact Set.eq_univ_iff_forall.mpr hv_mem
      mem_asymptoticDensitySystem := fun n j ↦
        (bisectInterval_preimage_density hab hv_mem hF hF_mono n j).1
      asymptoticDensity_pos := fun n j ↦
        (bisectInterval_preimage_density hab hv_mem hF hF_mono n j).2
      refines := fun n j ↦ by
        classical
        refine ⟨{bisectLeft j, bisectRight j}, ?_⟩
        simp only [E, Finset.mem_insert, Finset.mem_singleton, Set.iUnion_iUnion_eq_or_left,
          Set.iUnion_iUnion_eq_left, ← Set.preimage_union,
          ← (bisectInterval_refine hab hF_count n j).1]
      inter_subsingleton := fun j x hx y hy ↦ by
        have hdist_le : ∀ n : ℕ, |v x - v y| ≤ (2 / 3 : ℝ) ^ n * (b - a) := fun n ↦ by
          have hxm := bisectInterval_subset_Icc F n (j n) (Set.mem_iInter.mp hx n)
          have hym := bisectInterval_subset_Icc F n (j n) (Set.mem_iInter.mp hy n)
          have hlen := (bisectBounds_invariants hab hF_count n (j n)).2.2.2.2.2.2.2
          rw [abs_le]; constructor <;> linarith [hxm.1, hxm.2, hym.1, hym.2]
        have h0 : |v x - v y| ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hdist_le)
        exact hv_inj (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)))) }
  let d := partitionMetric k E hE
  let _ := d
  refine ⟨d, isNaturalMetric_partitionMetric k E hE, ?_⟩
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 ε hε)
  refine ⟨1 / (2 : ℝ) ^ (N + 1), by positivity, fun {x y} hxy ↦ ?_⟩
  obtain ⟨j, hxj⟩ := hE.exists_mem N x
  have hyj : y ∈ E N j := partitionMetric_mem_of_dist_lt k E hE hxy hxj
  have hxm := bisectInterval_subset_Icc F N j hxj
  have hym := bisectInterval_subset_Icc F N j hyj
  have hlen := (bisectBounds_invariants hab hF_count N j).2.2.2.2.2.2.2
  have hN_lt := hN N le_rfl
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hxm.1, hxm.2, hym.1, hym.2]

/-- A bounded injective sequence `v` in `[a, b]` that is dense in `[a, b]` is naturally
continuous if and only if it admits a weak asymptotic distribution function strictly increasing on
`[a, b]`. -/
theorem isNaturallyContinuous_iff_exists_weakAsymptoticDistFun_strictMonoOn
    {a b : ℝ} {v : ℕ+ → ℝ} (hv_inj : Function.Injective v) (hv_mem : ∀ n, v n ∈ Set.Icc a b)
    (hv_dense : Set.Icc a b ⊆ closure (Set.range v)) :
    IsNaturallyContinuous v ↔
      ∃ F : ℝ → ℝ, HasWeakAsymptoticDistFun v F ∧ StrictMonoOn F (Set.Icc a b) := by
  constructor
  · intro hv_nc
    obtain ⟨F, hF⟩ := hasWeakAsymptoticDistFun_of_isNaturallyContinuous hv_nc
    exact ⟨F, hF,
      strictMonoOn_of_hasWeakAsymptoticDistFun_of_isNaturallyContinuous hv_nc hv_dense hF⟩
  · rintro ⟨F, hF, hF_mono⟩
    exact isNaturallyContinuous_of_hasWeakAsymptoticDistFun_strictMonoOn_of_inj
      hv_inj hv_mem hF hF_mono

/-! ### Counterexamples, Equidistribution Bridge, and Irrational Rotation Witnesses -/

/-- The harmonic sequence `n ↦ 1 / n` has mean value `0`. -/
theorem hasMeanVal_one_div : hasMeanVal (fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ)) 0 := by
  rw [hasMeanVal_def, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((K : ℝ) / (ε / 2))
  refine ⟨max N₀ (K + 1), fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cesaroAvg_nonneg (fun _ ↦ by positivity) N),
    cesaroAvg_def]
  change (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (1 : ℝ) / ((Nat.succPNat k : ℕ+) : ℝ) < ε
  have hcast : ∀ k : ℕ, (1 : ℝ) / ((Nat.succPNat k : ℕ+) : ℝ) = 1 / ((k : ℝ) + 1) :=
    fun k ↦ by rw [Nat.succPNat_coe]; push_cast; rfl
  simp_rw [hcast]
  have hsplit : Finset.range N = Finset.range K ∪ Finset.Ico K N := by
    simp only [Finset.range_eq_Ico]
    exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le K) (by omega)).symm
  have hdisj : Disjoint (Finset.range K) (Finset.Ico K N) := Finset.disjoint_left.mpr
    fun k hk1 hk2 ↦ (Finset.mem_range.mp hk1).not_ge (Finset.mem_Ico.mp hk2).1
  rw [hsplit, Finset.sum_union hdisj, mul_add]
  have h1 : (N : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) < ε / 2 := by
    have hsum_le : ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) ≤ K :=
      (Finset.sum_le_sum fun k _ ↦ (div_le_one (by positivity)).mpr (by linarith)).trans_eq
        (by simp)
    have hKN : (K : ℝ) < (ε / 2) * (N : ℝ) := by
      have h1' := (div_lt_iff₀ (half_pos hε)).mp
        (hN₀.trans_le (Nat.cast_le.mpr ((le_max_left N₀ (K + 1)).trans hN)))
      linarith
    calc (N : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1)
        ≤ (N : ℝ)⁻¹ * K := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (K : ℝ) / (N : ℝ) := by ring
      _ < ε / 2 := (div_lt_iff₀ hN_pos).mpr hKN
  have h2 : (N : ℝ)⁻¹ * ∑ k ∈ Finset.Ico K N, (1 : ℝ) / ((k : ℝ) + 1) < ε / 2 := by
    have hterm : ∀ k ∈ Finset.Ico K N, (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      fun k hk ↦ by gcongr; exact_mod_cast (Finset.mem_Ico.mp hk).1
    have hcard : ((Finset.Ico K N).card : ℝ) ≤ N := by
      rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le N K
    calc (N : ℝ)⁻¹ * ∑ k ∈ Finset.Ico K N, (1 : ℝ) / ((k : ℝ) + 1)
        ≤ (N : ℝ)⁻¹ * (((Finset.Ico K N).card : ℝ) * (1 / ((K : ℝ) + 1))) := by
          gcongr; exact (Finset.sum_le_sum hterm).trans_eq (by simp)
      _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (1 / ((K : ℝ) + 1))) := by gcongr
      _ = 1 / ((K : ℝ) + 1) := by field_simp [hN_pos.ne']
      _ < ε / 2 := hK
  linarith

/-- The mean value of `n ↦ 1 / n` is `0`. -/
theorem meanVal_one_div : meanVal (fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ)) = 0 :=
  hasMeanVal_one_div.meanVal_eq

/-- The dispersion of `n ↦ 1 / n` is `0`. -/
theorem dispersion_one_div : dispersion (fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ)) = 0 := by
  change meanVal (fun n : ℕ+ ↦ (1 / (n : ℝ) - meanVal (fun m : ℕ+ ↦ (1 : ℝ) / (m : ℝ))) ^ 2) = 0
  rw [meanVal_one_div]
  have hle : ∀ n : ℕ+, (1 / (n : ℝ) - 0) ^ 2 ≤ 1 / (n : ℝ) := fun n ↦ by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
    rw [sub_zero, sq, div_mul_div_comm, one_mul]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (le_mul_of_one_le_left (by positivity) hn1)
  have ht : hasMeanVal (fun n : ℕ+ ↦ (1 / (n : ℝ) - 0) ^ 2) 0 :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hasMeanVal_one_div
      (fun N ↦ cesaroAvg_nonneg (fun _ ↦ sq_nonneg _) N) (fun N ↦ cesaroAvg_mono hle N)
  exact ht.meanVal_eq

/-- The sequence `n ↦ 1 / n` is not naturally continuous. -/
theorem not_isNaturallyContinuous_one_div :
    ¬ IsNaturallyContinuous (fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ)) := by
  intro hnc
  obtain ⟨c, hc⟩ := (dispersion_eq_zero_iff_const hnc).mp dispersion_one_div
  have h1 : (1 : ℝ) / ((1 : ℕ+) : ℝ) = c := hc 1
  have h2 : (1 : ℝ) / ((2 : ℕ+) : ℝ) = c := hc 2
  norm_num at h1 h2; linarith

/-- No sequence `v : ℕ+ → ℝ` is jointly naturally continuous with `n ↦ v n + 1 / n`. -/
theorem not_isJointlyNaturallyContinuous_add_one_div (v : ℕ+ → ℝ) :
    ¬ IsJointlyNaturallyContinuous v (fun n : ℕ+ ↦ v n + 1 / (n : ℝ)) := by
  rintro ⟨d, hd, hv, hadd⟩
  let _ := d
  have hsub : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ (fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ)) := by
    have heq : (fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ)) = fun n ↦ (v n + 1 / (n : ℝ)) - v n := by
      ext n; ring
    rw [heq]; exact uniformContinuous_sub.comp (hadd.prodMk hv)
  exact not_isNaturallyContinuous_one_div ⟨d, hd, hsub⟩

private lemma upperAsymptoticDensity_le_Iic_eq_zero (K : ℕ) :
    upperAsymptoticDensity {n : ℕ+ | (n : ℕ) ≤ K} = 0 :=
  upperAsymptoticDensity_eq_zero_of_finite
    ((Set.finite_Iic K).preimage PNat.coe_injective.injOn)

/-- Adding `1 / n` preserves any continuous asymptotic distribution function. -/
theorem hasAsymptoticDistFun_add_one_div {v : ℕ+ → ℝ} {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF : HasAsymptoticDistFun v F) :
    HasAsymptoticDistFun (fun n : ℕ+ ↦ v n + 1 / (n : ℝ)) F := by
  rcases hF with ⟨⟨a, ha⟩, ⟨b, hb⟩, hdist⟩
  refine ⟨⟨a, fun _ ⟨n, hn⟩ ↦ ?_⟩, ⟨b + 1, fun _ ⟨n, hn⟩ ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [← hn]; linarith [ha ⟨n, rfl⟩, show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
  · rw [← hn]
    have hn1 : (1 : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast n.pos)]; exact_mod_cast n.pos
    linarith [hb ⟨n, rfl⟩]
  · let u : ℕ+ → ℝ := fun n ↦ v n + 1 / (n : ℝ)
    let A : Set ℕ+ := u ⁻¹' Set.Iio x
    have hupper_A : upperAsymptoticDensity A ≤ F x := by
      rw [← (hdist x).2, asymptoticDensity_def]
      exact upperAsymptoticDensity_mono fun n (hn : u n < x) ↦ by
        change v n < x; linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
    have hupper_Ac : ∀ δ > 0, upperAsymptoticDensity Aᶜ ≤ 1 - F (x - δ) := fun δ hδ ↦ by
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
      let FK : Set ℕ+ := {n : ℕ+ | (n : ℕ) ≤ K}
      have hsub_compl : Aᶜ ⊆ (v ⁻¹' Set.Iio (x - δ))ᶜ ∪ FK := fun n hn ↦ by
        by_cases hnK : (n : ℕ) ≤ K
        · exact Or.inr hnK
        · refine Or.inl fun (hvn : v n < x - δ) ↦ hn ?_
          have h1n : 1 / (n : ℝ) ≤ 1 / ((K : ℝ) + 1) := by
            gcongr; exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge hnK)
          change v n + 1 / (n : ℝ) < x; linarith
      have hAc_compl : upperAsymptoticDensity (v ⁻¹' Set.Iio (x - δ))ᶜ = 1 - F (x - δ) := by
        have hsum : upperAsymptoticDensity (v ⁻¹' Set.Iio (x - δ)) +
            upperAsymptoticDensity (v ⁻¹' Set.Iio (x - δ))ᶜ = 1 := (hdist (x - δ)).1
        have hFx : upperAsymptoticDensity (v ⁻¹' Set.Iio (x - δ)) = F (x - δ) := (hdist (x - δ)).2
        linarith
      exact (upperAsymptoticDensity_mono hsub_compl).trans
        ((upperAsymptoticDensity_union_le _ _).trans
          (by rw [hAc_compl, upperAsymptoticDensity_le_Iic_eq_zero K, add_zero]))
    have hdiff_lt : ∀ ε > 0, ∃ δ > 0, F x - F (x - δ) < ε := fun ε hε ↦ by
      obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := x)) ε hε
      refine ⟨δ / 2, half_pos hδ, ?_⟩
      have hd := @hcont (x - δ / 2) (by
        rw [Real.dist_eq, show x - δ / 2 - x = -(δ / 2) by ring, abs_neg,
          abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ)
      rw [Real.dist_eq, abs_sub_comm] at hd
      exact (le_abs_self _).trans_lt hd
    have hsum_le : upperAsymptoticDensity A + upperAsymptoticDensity Aᶜ ≤ 1 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hFx_diff⟩ := hdiff_lt ε hε
      linarith [hupper_Ac δ hδ]
    have hA_mem : A ∈ asymptoticDensitySystem :=
      (mem_asymptoticDensitySystem_iff_add_le_one A).mpr hsum_le
    refine ⟨hA_mem, le_antisymm (by rwa [asymptoticDensity_def]) ?_⟩
    have hsum : upperAsymptoticDensity A + upperAsymptoticDensity Aᶜ = 1 := hA_mem
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hFx_diff⟩ := hdiff_lt ε hε
    rw [asymptoticDensity_def]
    linarith [hupper_Ac δ hδ]

private lemma add_one_div_compl_one_dens_zero {v : ℕ+ → ℝ}
    (hv : HasAsymptoticDistFun v (fun x ↦ max 0 (min x 1))) :
    ((fun n : ℕ+ ↦ v n + 1 / (n : ℝ)) ⁻¹' Set.Iio 1)ᶜ ∈ asymptoticDensitySystem ∧
      asymptoticDensity ((fun n : ℕ+ ↦ v n + 1 / (n : ℝ)) ⁻¹' Set.Iio 1)ᶜ = 0 := by
  have hu := (hasAsymptoticDistFun_add_one_div
    (continuous_const.max (continuous_id.min continuous_const)) hv).2.2 1
  have hsum : upperAsymptoticDensity ((fun n : ℕ+ ↦ v n + 1 / (n : ℝ)) ⁻¹' Set.Iio 1) +
      upperAsymptoticDensity ((fun n : ℕ+ ↦ v n + 1 / (n : ℝ)) ⁻¹' Set.Iio 1)ᶜ = 1 := hu.1
  have hval : upperAsymptoticDensity ((fun n : ℕ+ ↦ v n + 1 / (n : ℝ)) ⁻¹' Set.Iio 1) = 1 := by
    rw [← asymptoticDensity_def]; exact hu.2.trans (by simp)
  exact ⟨isQAlgebra_asymptoticDensitySystem.compl_mem hu.1,
    by rw [asymptoticDensity_def]; linarith⟩

private lemma strictMonoOn_max_zero_min_one :
    StrictMonoOn (fun x : ℝ ↦ max 0 (min x 1)) (Set.Icc 0 1) := fun _ hx _ hy hxy ↦ by
  simp only [min_eq_left hx.2, max_eq_right hx.1, min_eq_left hy.2, max_eq_right hy.1, hxy]

/-- If `v` is uniformly distributed modulo `1`, then `n ↦ Int.fract (v n + 1 / n)` is also
uniformly distributed modulo `1`. -/
theorem isUniformlyDistributedModOne_fract_add_one_div {v : ℕ+ → ℝ}
    (hv : IsUniformlyDistributedModOne v) :
    IsUniformlyDistributedModOne (fun n : ℕ+ ↦ Int.fract (v n + 1 / (n : ℝ))) := by
  let F : ℝ → ℝ := fun x ↦ max 0 (min x 1)
  have hu_dist := hasAsymptoticDistFun_add_one_div
    (continuous_const.max (continuous_id.min continuous_const)) hv.2
  let u : ℕ+ → ℝ := fun n ↦ v n + 1 / (n : ℝ)
  let w : ℕ+ → ℝ := fun n ↦ Int.fract (u n)
  let Z : Set ℕ+ := (u ⁻¹' Set.Iio 1)ᶜ
  have hZ_zero : upperAsymptoticDensity Z = 0 := by
    simpa [asymptoticDensity_def, Z, u] using (add_one_div_compl_one_dens_zero hv.2).2
  have hw_eq : ∀ n ∉ Z, w n = u n := fun n hn ↦
    Int.fract_eq_self.mpr ⟨add_nonneg (hv.1 n).1 (by positivity), not_not.mp hn⟩
  refine ⟨fun n ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    ⟨0, fun _ ⟨n, hn⟩ ↦ hn ▸ Int.fract_nonneg _⟩,
    ⟨1, fun _ ⟨n, hn⟩ ↦ hn ▸ (Int.fract_lt_one _).le⟩, fun x ↦ ?_⟩
  have hx_dist := hu_dist.2.2 x
  have hsub1 : w ⁻¹' Set.Iio x ⊆ u ⁻¹' Set.Iio x ∪ Z := fun n hn ↦ by
    by_cases hnZ : n ∈ Z
    · exact Or.inr hnZ
    · left; change w n < x at hn; rwa [hw_eq n hnZ] at hn
  have hsub2 : (w ⁻¹' Set.Iio x)ᶜ ⊆ (u ⁻¹' Set.Iio x)ᶜ ∪ Z := fun n hn ↦ by
    by_cases hnZ : n ∈ Z
    · exact Or.inr hnZ
    · left; intro hu; exact hn (by change w n < x; rwa [hw_eq n hnZ])
  have hupp1 : upperAsymptoticDensity (w ⁻¹' Set.Iio x) ≤ F x :=
    (upperAsymptoticDensity_mono hsub1).trans
      ((upperAsymptoticDensity_union_le _ _).trans (by
        rw [hZ_zero, add_zero, ← asymptoticDensity_def]; exact hx_dist.2.le))
  have hupp2 : upperAsymptoticDensity (w ⁻¹' Set.Iio x)ᶜ ≤ 1 - F x := by
    have huc : upperAsymptoticDensity (u ⁻¹' Set.Iio x)ᶜ = 1 - F x := by
      have hsum : upperAsymptoticDensity (u ⁻¹' Set.Iio x) +
          upperAsymptoticDensity (u ⁻¹' Set.Iio x)ᶜ = 1 := hx_dist.1
      have hval : upperAsymptoticDensity (u ⁻¹' Set.Iio x) = F x := hx_dist.2
      linarith
    exact (upperAsymptoticDensity_mono hsub2).trans
      ((upperAsymptoticDensity_union_le _ _).trans (by rw [hZ_zero, add_zero, huc]))
  have hmem : w ⁻¹' Set.Iio x ∈ asymptoticDensitySystem :=
    (mem_asymptoticDensitySystem_iff_add_le_one _).mpr (by linarith)
  have hsum : upperAsymptoticDensity (w ⁻¹' Set.Iio x) +
      upperAsymptoticDensity (w ⁻¹' Set.Iio x)ᶜ = 1 := hmem
  exact ⟨hmem, by rw [asymptoticDensity_def]; linarith⟩

/-- If `v` is uniformly distributed modulo `1`, then `v` and `n ↦ Int.fract (v n + 1 / n)` are
not jointly naturally continuous. -/
theorem not_isJointlyNaturallyContinuous_fract_add_one_div {v : ℕ+ → ℝ}
    (hv : IsUniformlyDistributedModOne v) :
    ¬ IsJointlyNaturallyContinuous v (fun n : ℕ+ ↦ Int.fract (v n + 1 / (n : ℝ))) := by
  intro hjnc
  let w : ℕ+ → ℝ := fun n ↦ Int.fract (v n + 1 / (n : ℝ))
  have hw_ud := isUniformlyDistributedModOne_fract_add_one_div hv
  rcases hjnc with ⟨d, ⟨hd, P, hP⟩, hv_uc, hw_uc⟩
  let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
  let _ := completionMeasurableSpace d
  have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
  let X := naturalMeasureDensitySpace d hd P hP.1
  have hv_seq : IsSeqUniformlyContinuous X.emb v :=
    (isSeqUniformlyContinuous_coe_iff_uniformContinuous d v).mpr hv_uc
  have hw_seq : IsSeqUniformlyContinuous X.emb w :=
    (isSeqUniformlyContinuous_coe_iff_uniformContinuous d w).mpr hw_uc
  have hmul_uc : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ (fun n ↦ w n * v n) :=
    (isSeqUniformlyContinuous_coe_iff_uniformContinuous d _).mp
      (isSeqUniformlyContinuous_mul X hw_seq hv_seq)
  have hsq_uc : @UniformContinuous ℕ+ ℝ d.toUniformSpace _ (fun n ↦ v n ^ 2) := by
    rw [show (fun n : ℕ+ ↦ v n ^ 2) = fun n ↦ v n * v n from funext fun n ↦ sq (v n)]
    exact (isSeqUniformlyContinuous_coe_iff_uniformContinuous d _).mp
      (isSeqUniformlyContinuous_mul X hv_seq hv_seq)
  have hm_mul := hasMeanVal_eq_integral_seqExt d hd P hP hmul_uc
  have hm_sq := hasMeanVal_eq_integral_seqExt d hd P hP hsq_uc
  let u : ℕ+ → ℝ := fun n ↦ v n + 1 / (n : ℝ)
  let Z : Set ℕ+ := (u ⁻¹' Set.Iio 1)ᶜ
  have hZ_dens := add_one_div_compl_one_dens_zero hv.2
  have hZ_lim := tendsto_cesaroAvg_of_mem_asymptoticDensitySystem hZ_dens.1
  rw [hZ_dens.2] at hZ_lim
  have hdiff_lim : hasMeanVal (fun n ↦ w n * v n - v n ^ 2) 0 := by
    rw [hasMeanVal_def, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < ε / 3)
    let FK : Set ℕ+ := {n : ℕ+ | (n : ℕ) ≤ K}
    have hFK_dens : upperAsymptoticDensity FK = 0 := upperAsymptoticDensity_le_Iic_eq_zero K
    have hFK_mem : FK ∈ asymptoticDensitySystem :=
      (mem_asymptoticDensitySystem_iff_add_le_one FK).mpr
        (by rw [hFK_dens, zero_add]; exact upperAsymptoticDensity_le_one _)
    have hFK_lim := tendsto_cesaroAvg_of_mem_asymptoticDensitySystem hFK_mem
    rw [asymptoticDensity_def, hFK_dens] at hFK_lim
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hFK_lim (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hZ_lim (ε / 3) (by positivity)
    refine ⟨max (max N₁ N₂) 1, fun N hN ↦ ?_⟩
    have hpt : ∀ n : ℕ+, |w n * v n - v n ^ 2| ≤
        ε / 3 + FK.indicator (fun _ ↦ (1 : ℝ)) n + Z.indicator (fun _ ↦ (1 : ℝ)) n := fun n ↦ by
      have hv_bd := hv.1 n
      have hw_bd := hw_ud.1 n
      have habs_le1 : |w n * v n - v n ^ 2| ≤ 1 := by
        rw [show w n * v n - v n ^ 2 = (w n - v n) * v n by ring, abs_mul, abs_of_nonneg hv_bd.1]
        have hdiff_le : |w n - v n| ≤ 1 := abs_le.mpr ⟨by linarith [hv_bd.2, hw_bd.1],
          by linarith [hv_bd.1, hw_bd.2]⟩
        calc |w n - v n| * v n ≤ 1 * v n := mul_le_mul_of_nonneg_right hdiff_le hv_bd.1
          _ ≤ 1 := by linarith [hv_bd.2]
      by_cases hnK : n ∈ FK
      · rw [Set.indicator_of_mem hnK]
        linarith [Set.indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) n (s := Z)]
      · by_cases hnZ : n ∈ Z
        · rw [Set.indicator_of_mem hnZ]
          linarith [Set.indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) n (s := FK)]
        · have hw_eq : w n = u n := Int.fract_eq_self.mpr
            ⟨add_nonneg hv_bd.1 (by positivity), not_not.mp hnZ⟩
          have h1n : 1 / (n : ℝ) ≤ 1 / ((K : ℝ) + 1) := by
            gcongr; exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge hnK)
          have hlt_eps : |w n * v n - v n ^ 2| ≤ ε / 3 := by
            rw [hw_eq, show u n * v n - v n ^ 2 = (1 / (n : ℝ)) * v n by simp [u]; ring,
              abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hv_bd.1]
            calc (1 / (n : ℝ)) * v n ≤ (1 / (n : ℝ)) * 1 :=
                  mul_le_mul_of_nonneg_left hv_bd.2 (by positivity)
              _ ≤ 1 / ((K : ℝ) + 1) := by simpa using h1n
              _ ≤ ε / 3 := hK.le
          rw [Set.indicator_of_notMem hnK, Set.indicator_of_notMem hnZ]; linarith
    have hces_le : |cesaroAvg (fun n ↦ w n * v n - v n ^ 2) N| ≤
        ε / 3 + cesaroAvg (FK.indicator (fun _ ↦ (1 : ℝ))) N +
          cesaroAvg (Z.indicator (fun _ ↦ (1 : ℝ))) N := by
      have h1 : |cesaroAvg (fun n ↦ w n * v n - v n ^ 2) N| ≤
          cesaroAvg (fun n ↦ |w n * v n - v n ^ 2|) N := by
        rw [cesaroAvg_def, cesaroAvg_def, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
      have h2 := cesaroAvg_mono hpt N
      rw [cesaroAvg_add, cesaroAvg_add, cesaroAvg_const (by omega : 0 < N)] at h2
      exact h1.trans h2
    have hN1' := hN₁ N ((le_max_left N₁ N₂).trans (le_max_left _ _ |>.trans hN))
    have hN2' := hN₂ N ((le_max_right N₁ N₂).trans (le_max_left _ _ |>.trans hN))
    rw [Real.dist_eq, sub_zero] at hN1' hN2'
    rw [Real.dist_eq, sub_zero]
    linarith [le_abs_self (cesaroAvg (FK.indicator (fun _ ↦ (1 : ℝ))) N),
      le_abs_self (cesaroAvg (Z.indicator (fun _ ↦ (1 : ℝ))) N)]
  have hsub : hasMeanVal (fun n ↦ w n * v n - v n ^ 2)
      ((∫ α, seqExt X (fun n ↦ w n * v n) α ∂P) - ∫ α, seqExt X (fun n ↦ v n ^ 2) α ∂P) :=
    (Tendsto.sub hm_mul hm_sq).congr' (Eventually.of_forall fun N ↦ (cesaroAvg_sub _ _ N).symm)
  have hmean_eq : meanVal (fun n ↦ w n * v n) = meanVal (fun n ↦ v n ^ 2) := by
    rw [hm_mul.meanVal_eq, hm_sq.meanVal_eq]
    exact sub_eq_zero.mp (tendsto_nhds_unique hsub hdiff_lim)
  have hwv_eq := eq_of_same_weakAsymptoticDistFun_of_meanVal_mul ⟨d, ⟨hd, P, hP⟩, hw_uc, hv_uc⟩
    ⟨fun x ↦ max 0 (min x 1), hw_ud.2.hasWeakAsymptoticDistFun,
      hv.2.hasWeakAsymptoticDistFun⟩ hmean_eq
  have h2 := hwv_eq 2
  change Int.fract (v 2 + 1 / ((2 : ℕ+) : ℝ)) = v 2 at h2
  have hhalf : (1 / 2 : ℝ) = (⌊v 2 + 1 / 2⌋ : ℤ) := by
    have hf : Int.fract (v 2 + 1 / 2) = v 2 + 1 / 2 - (⌊v 2 + 1 / 2⌋ : ℤ) := rfl
    norm_num at h2; linarith
  set k : ℤ := ⌊v 2 + 1 / 2⌋
  rcases le_or_gt k 0 with hk | hk
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    linarith
  · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hk
    linarith

/-- Bridge from `Real.IsEquidistributedModOne` on `ℕ → ℝ` to `IsUniformlyDistributedModOne` on
`ℕ+ → ℝ` via fractional parts. -/
theorem isUniformlyDistributedModOne_of_isEquidistributedModOne {s : ℕ → ℝ}
    (hs : Real.IsEquidistributedModOne s) :
    IsUniformlyDistributedModOne (fun n : ℕ+ ↦ Int.fract (s (n : ℕ))) := by
  let v : ℕ+ → ℝ := fun n ↦ Int.fract (s (n : ℕ))
  refine ⟨fun n ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    ⟨0, fun _ ⟨n, hn⟩ ↦ hn ▸ Int.fract_nonneg _⟩,
    ⟨1, fun _ ⟨n, hn⟩ ↦ hn ▸ (Int.fract_lt_one _).le⟩, fun x ↦ ?_⟩
  change _ ∈ asymptoticDensitySystem ∧ asymptoticDensity _ = max 0 (min x 1)
  rcases le_or_gt x 0 with hx0 | hx_pos
  · have hpre : v ⁻¹' Set.Iio x = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun n (hn : v n < x) ↦
      (hx0.trans (Int.fract_nonneg _)).not_gt hn
    rw [show v ⁻¹' Set.Iio x = ∅ from hpre, max_eq_left ((min_le_left x 1).trans hx0)]
    exact ⟨isQAlgebra_asymptoticDensitySystem.empty_mem,
      by rw [asymptoticDensity_def, upperAsymptoticDensity_empty]⟩
  · rcases le_or_gt 1 x with h1x | hx_lt1
    · have hpre : v ⁻¹' Set.Iio x = Set.univ := Set.eq_univ_iff_forall.mpr fun n ↦
        (Int.fract_lt_one _).trans_le h1x
      rw [show v ⁻¹' Set.Iio x = Set.univ from hpre, min_eq_right h1x, max_eq_right zero_le_one]
      exact ⟨isQAlgebra_asymptoticDensitySystem.univ_mem,
        by rw [asymptoticDensity_def, upperAsymptoticDensity_univ]⟩
    · have hx1 : x ≤ 1 := hx_lt1.le
      rw [min_eq_left hx1, max_eq_right hx_pos.le]
      apply mem_asymptoticDensitySystem_and_eq_of_tendsto
      have hcard_eq : ∀ N : ℕ, cesaroAvg (((fun n : ℕ+ ↦ Int.fract (s (n : ℕ))) ⁻¹'
          Set.Iio x).indicator (fun _ ↦ (1 : ℝ))) N =
          (((Finset.Icc 1 N).filter fun n ↦ Int.fract (s n) < x).card : ℝ) / (N : ℝ) := by
        classical
        intro N
        rw [cesaroAvg_indicator_eq_card_div]
        congr 2
        refine Finset.card_bij (fun k _ ↦ k + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_
        · intro k hk
          rw [Finset.mem_filter, Finset.mem_range] at hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            by simpa using hk.2⟩
        · intro n hn
          rw [Finset.mem_filter, Finset.mem_Icc] at hn
          refine ⟨n - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
          change Int.fract (s (Nat.succPNat (n - 1) : ℕ)) < x
          rw [Nat.succPNat_coe, Nat.succ_eq_add_one, Nat.sub_add_cancel hn.1.1]; exact hn.2
      simp_rw [hcard_eq]
      rw [Metric.tendsto_atTop]
      intro ε hε
      set δ : ℝ := min (ε / 2) (x / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hx_pos)
      have hδ_lt_x : 0 < x - δ := by linarith [min_le_right (ε / 2) (x / 2)]
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hs 0 x le_rfl hx_pos hx1) (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
        (hs 0 (x - δ) le_rfl hδ_lt_x (by linarith)) (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
      have h1 := hN₁ N ((le_max_left N₁ N₂).trans hN)
      have h2 := hN₂ N ((le_max_right N₁ N₂).trans hN)
      rw [Real.dist_eq, sub_zero, abs_lt] at h1 h2
      have hle_hi : (((Finset.Icc 1 N).filter fun n ↦ Int.fract (s n) < x).card : ℝ) / (N : ℝ) ≤
          (((Finset.Icc 1 N).filter fun n ↦
            0 ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ x).card : ℝ) / (N : ℝ) := by
        gcongr with n _
        exact fun hlt ↦ ⟨Int.fract_nonneg _, hlt.le⟩
      have hlo_le : (((Finset.Icc 1 N).filter fun n ↦
          0 ≤ Int.fract (s n) ∧ Int.fract (s n) ≤ x - δ).card : ℝ) / (N : ℝ) ≤
          (((Finset.Icc 1 N).filter fun n ↦ Int.fract (s n) < x).card : ℝ) / (N : ℝ) := by
        gcongr with n _
        exact fun h ↦ lt_of_le_of_lt h.2 (by linarith)
      rw [Real.dist_eq, abs_lt]
      have hδ_eps : δ ≤ ε / 2 := min_le_left _ _
      exact ⟨by linarith, by linarith⟩

/-- The sequence `n ↦ Int.fract (n * √2)` is uniformly distributed modulo `1`. -/
theorem isUniformlyDistributedModOne_fract_nat_mul_sqrt_two :
    IsUniformlyDistributedModOne (fun n : ℕ+ ↦ Int.fract ((n : ℝ) * Real.sqrt 2)) :=
  isUniformlyDistributedModOne_of_isEquidistributedModOne
    ((Real.isEquidistributedModOne_nat_mul_iff (Real.sqrt 2)).mpr irrational_sqrt_two)

/-- The sequence `n ↦ Int.fract (n * √2)` is naturally continuous. -/
theorem isNaturallyContinuous_fract_nat_mul_sqrt_two :
    IsNaturallyContinuous (fun n : ℕ+ ↦ Int.fract ((n : ℝ) * Real.sqrt 2)) := by
  have hv_inj : Function.Injective (fun n : ℕ+ ↦ Int.fract ((n : ℝ) * Real.sqrt 2)) := by
    intro m n hmn; by_contra hne
    have hm_ne : (m : ℕ) ≠ (n : ℕ) := fun h ↦ hne (PNat.coe_injective h)
    have hf : (m : ℝ) * Real.sqrt 2 - (⌊(m : ℝ) * Real.sqrt 2⌋ : ℤ) =
        (n : ℝ) * Real.sqrt 2 - (⌊(n : ℝ) * Real.sqrt 2⌋ : ℤ) := hmn
    let q : ℚ := ((⌊(m : ℝ) * Real.sqrt 2⌋ - ⌊(n : ℝ) * Real.sqrt 2⌋ : ℤ) : ℚ) / ((m : ℚ) - (n : ℚ))
    have hq : Real.sqrt 2 = (q : ℝ) := by
      have hden : (m : ℝ) - (n : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm_ne)
      simp only [q, Rat.cast_div, Rat.cast_sub, Rat.cast_intCast, Rat.cast_natCast, Int.cast_sub]
      rw [eq_div_iff hden]
      have hlin : Real.sqrt 2 * ((m : ℝ) - (n : ℝ)) =
          (m : ℝ) * Real.sqrt 2 - (n : ℝ) * Real.sqrt 2 := by ring
      linarith
    exact irrational_sqrt_two ⟨q, hq.symm⟩
  exact isNaturallyContinuous_of_hasWeakAsymptoticDistFun_strictMonoOn_of_inj
    hv_inj (fun n ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
    isUniformlyDistributedModOne_fract_nat_mul_sqrt_two.2.hasWeakAsymptoticDistFun
    strictMonoOn_max_zero_min_one

/-- Source erratum witness: unreduced `n ↦ Int.fract (n * √2) + 1 / n` is not naturally
continuous because its value at `n = 1` exceeds `1`, while its asymptotic distribution function
reaches `1` at `1`. -/
theorem not_isNaturallyContinuous_fract_nat_mul_sqrt_two_add_one_div :
    ¬ IsNaturallyContinuous (fun n : ℕ+ ↦ Int.fract ((n : ℝ) * Real.sqrt 2) + 1 / (n : ℝ)) := by
  intro hnc
  let v : ℕ+ → ℝ := fun n ↦ Int.fract ((n : ℝ) * Real.sqrt 2)
  let v₁ : ℕ+ → ℝ := fun n ↦ v n + 1 / (n : ℝ)
  rcases hnc with ⟨d, ⟨hd, P, hP⟩, hv₁_uc⟩
  let _ := d; let _ := compactSpace_completion_of_totallyBounded d hd
  let _ := completionMeasurableSpace d
  have _ : BorelSpace (UniformSpace.Completion ℕ+) := ⟨rfl⟩
  have _ : IsProbabilityMeasure P := hP.1
  let X := naturalMeasureDensitySpace d hd P hP.1
  have hv₁_seq : IsSeqUniformlyContinuous X.emb v₁ :=
    (isSeqUniformlyContinuous_coe_iff_uniformContinuous d v₁).mpr hv₁_uc
  have h1_gt : 1 < v₁ 1 := by
    have hsqrt_gt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hfl : ⌊(((1 : ℕ+) : ℝ)) * Real.sqrt 2⌋ = 1 := by
      rw [PNat.val_ofNat, Nat.cast_one, one_mul]
      exact Int.floor_eq_iff.mpr ⟨by exact_mod_cast hsqrt_gt.le, by norm_num⟩
    have hv1 : v 1 = Real.sqrt 2 - 1 := by
      change (((1 : ℕ+) : ℝ)) * Real.sqrt 2 - (⌊(((1 : ℕ+) : ℝ)) * Real.sqrt 2⌋ : ℤ) = _
      rw [hfl]; norm_num
    change v 1 + 1 / ((1 : ℕ+) : ℝ) > 1; rw [hv1]; norm_num; exact hsqrt_gt
  let U : Set (UniformSpace.Completion ℕ+) := seqExt X v₁ ⁻¹' Set.Ioi 1
  have hU_open : IsOpen U := isOpen_Ioi.preimage (continuous_seqExt X hv₁_seq)
  have h1_mem : X.emb 1 ∈ U := by
    change 1 < seqExt X v₁ (X.emb 1); rwa [seqExt_apply_emb X hv₁_seq 1]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open (X.emb 1) h1_mem
  obtain ⟨u, _, hu_bnd, _, hu_pc⟩ := exists_strictMono_tendsto_isPContinuitySet_ball P (X.emb 1) hr
  let B := Metric.ball (X.emb 1) (u 0)
  have hB_pos : 0 < P.real B := ENNReal.toReal_pos
    (hP.2.2 B Metric.isOpen_ball ⟨X.emb 1, Metric.mem_ball_self (hu_bnd 0).1⟩).ne'
    (measure_ne_top P B)
  have hB_dens := (isUniformlyDistributedIn_iff_forall_isPContinuitySet P X.emb).mp
    hP.2.1 B (hu_pc 0)
  have hB_sub : X.emb ⁻¹' B ⊆ (v₁ ⁻¹' Set.Iio 1)ᶜ := fun n hn ↦ by
    have hnU : X.emb n ∈ U := hball (Metric.ball_subset_ball (hu_bnd 0).2.le hn)
    change 1 < seqExt X v₁ (X.emb n) at hnU
    rw [seqExt_apply_emb X hv₁_seq n] at hnU
    exact not_lt.mpr hnU.le
  have hc_zero : upperAsymptoticDensity (v₁ ⁻¹' Set.Iio 1)ᶜ = 0 := by
    simpa [asymptoticDensity_def, v₁, v] using
      (add_one_div_compl_one_dens_zero isUniformlyDistributedModOne_fract_nat_mul_sqrt_two.2).2
  have hle : P.real B ≤ 0 := by
    rw [← hB_dens.2, asymptoticDensity_def]
    exact (upperAsymptoticDensity_mono hB_sub).trans hc_zero.le
  exact hB_pos.not_ge hle

/-- Repaired natural continuity for Example 5: if `v` is uniformly distributed modulo `1` and
`n ↦ Int.fract (v n + 1 / n)` is injective, then `n ↦ Int.fract (v n + 1 / n)` is naturally
continuous. -/
theorem isNaturallyContinuous_fract_add_one_div_of_inj {v : ℕ+ → ℝ}
    (hv : IsUniformlyDistributedModOne v)
    (hinj : Function.Injective (fun n : ℕ+ ↦ Int.fract (v n + 1 / (n : ℝ)))) :
    IsNaturallyContinuous (fun n : ℕ+ ↦ Int.fract (v n + 1 / (n : ℝ))) :=
  let hw := isUniformlyDistributedModOne_fract_add_one_div hv
  isNaturallyContinuous_of_hasWeakAsymptoticDistFun_strictMonoOn_of_inj
    hinj hw.1 hw.2.hasWeakAsymptoticDistFun strictMonoOn_max_zero_min_one

/-- For `v n = Int.fract (n * √2)`, the reduced sequence `n ↦ Int.fract (v n + 1 / n)` is
naturally continuous. -/
theorem isNaturallyContinuous_fract_fract_nat_mul_sqrt_two_add_one_div :
    IsNaturallyContinuous
      (fun n : ℕ+ ↦ Int.fract (Int.fract ((n : ℝ) * Real.sqrt 2) + 1 / (n : ℝ))) := by
  refine isNaturallyContinuous_fract_add_one_div_of_inj
    isUniformlyDistributedModOne_fract_nat_mul_sqrt_two fun m n hmn ↦ ?_
  by_contra hne
  have hm_ne : (m : ℕ) ≠ (n : ℕ) := fun h ↦ hne (PNat.coe_injective h)
  have hsimp : ∀ p : ℕ+,
      Int.fract (Int.fract ((p : ℝ) * Real.sqrt 2) + 1 / (p : ℝ)) =
        Int.fract ((p : ℝ) * Real.sqrt 2 + 1 / (p : ℝ)) := fun p ↦ by
    have heq : Int.fract ((p : ℝ) * Real.sqrt 2) + 1 / (p : ℝ) =
        ((p : ℝ) * Real.sqrt 2 + 1 / (p : ℝ)) - (⌊(p : ℝ) * Real.sqrt 2⌋ : ℤ) := by
      change ((p : ℝ) * Real.sqrt 2 - (⌊(p : ℝ) * Real.sqrt 2⌋ : ℤ)) + 1 / (p : ℝ) = _; ring
    rw [heq, Int.fract_sub_intCast]
  dsimp only at hmn
  rw [hsimp m, hsimp n] at hmn
  set km : ℤ := ⌊(m : ℝ) * Real.sqrt 2 + 1 / (m : ℝ)⌋
  set kn : ℤ := ⌊(n : ℝ) * Real.sqrt 2 + 1 / (n : ℝ)⌋
  have hf : (m : ℝ) * Real.sqrt 2 + 1 / (m : ℝ) - (km : ℝ) =
      (n : ℝ) * Real.sqrt 2 + 1 / (n : ℝ) - (kn : ℝ) := hmn
  let q : ℚ := (((km - kn : ℤ) : ℚ) + (1 / (n : ℚ) - 1 / (m : ℚ))) / ((m : ℚ) - (n : ℚ))
  have hq : Real.sqrt 2 = (q : ℝ) := by
    have hmnR : (m : ℝ) - (n : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm_ne)
    simp only [q, Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_intCast, Rat.cast_natCast,
      Rat.cast_one, Int.cast_sub]
    rw [eq_div_iff hmnR]
    have hlin : Real.sqrt 2 * ((m : ℝ) - (n : ℝ)) =
        (m : ℝ) * Real.sqrt 2 - (n : ℝ) * Real.sqrt 2 := by ring
    linarith
  exact irrational_sqrt_two ⟨q, hq.symm⟩

end Papers.arxiv_2205_15365
