module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolfgang Woess, "Some old and basic facts
   about random walks on groups", arXiv:2209.00319v2, https://arxiv.org/abs/2209.00319v2. Original
   paper copyright (c) 2022–2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Papers.arxiv_2209_00319.Basic
public import TauCeti.MeasureTheory.Group.TypeTags

/-!
# The Normal Subgroup and Cyclic Classes of an Irreducible Random Walk

This module formalizes Section 2 (`RWold-2026-02-02.tex:267-354`, the Section 2 Proposition and the
cyclic periodicity classes) of Woess's note on random walks on countable discrete groups:
* the kernel set `walkKernelSet μ = ⋃ k ≥ 1, (atomSupport μ)⁻¹ ^ k * (atomSupport μ) ^ k`, which
  forms a normal subgroup `walkKernelSubgroup μ hirr` when `μ` is irreducible;
* period divisibility (`pow_atomSupport_walkPeriod_mul_subset_walkKernelSubgroup`,
  `walkPeriod_dvd_sub_of_mem_pow_inter`) and the cyclic quotient `Γ ⧸ walkKernelSubgroup μ hirr`
  of order `walkPeriod μ`;
* the cyclic periodicity classes `walkCyclicClass μ hirr j`, their identification with cosets of
  `walkKernelSubgroup μ hirr`, the cyclic partition of `Γ`, and transition support along the cycle;
* the restricted `walkPeriod μ`-step law `walkKernelMeasure μ hirr` on `walkKernelSubgroup μ hirr`,
  which is irreducible and aperiodic (`IsAperiodicWalk`);
* a concrete non-aperiodic witness (`exists_nontrivial_walkKernelSubgroup_period_two`) given by the
  simple symmetric random walk on `Multiplicative ℤ` with period `2` and nontrivial kernel subgroup
  of index `2`.

## Main declarations

* `Papers.arxiv_2209_00319.walkKernelSet`, `Papers.arxiv_2209_00319.walkKernelSet_def`,
  `Papers.arxiv_2209_00319.mem_walkKernelSet_iff`,
  `Papers.arxiv_2209_00319.walkKernelSet_eq_iUnion_pow_inv_mul_pow`.
* `Papers.arxiv_2209_00319.walkKernelSubgroup`,
  `Papers.arxiv_2209_00319.coe_walkKernelSubgroup`,
  `Papers.arxiv_2209_00319.mem_walkKernelSubgroup_iff`,
  `Papers.arxiv_2209_00319.instNormalWalkKernelSubgroup`.
* `Papers.arxiv_2209_00319.pow_atomSupport_walkPeriod_subset_walkKernelSubgroup`,
  `Papers.arxiv_2209_00319.pow_atomSupport_walkPeriod_mul_subset_walkKernelSubgroup`,
  `Papers.arxiv_2209_00319.walkPeriod_dvd_sub_of_mem_pow_inter`.
* `Papers.arxiv_2209_00319.orderOf_mk_walkKernelSubgroup`,
  `Papers.arxiv_2209_00319.zpowers_mk_walkKernelSubgroup_eq_top`,
  `Papers.arxiv_2209_00319.isCyclic_quotient_walkKernelSubgroup`,
  `Papers.arxiv_2209_00319.natCard_quotient_walkKernelSubgroup`,
  `Papers.arxiv_2209_00319.index_walkKernelSubgroup`.
* `Papers.arxiv_2209_00319.walkCyclicClass`, `Papers.arxiv_2209_00319.walkCyclicClass_def`,
  `Papers.arxiv_2209_00319.mem_walkCyclicClass_iff`,
  `Papers.arxiv_2209_00319.walkCyclicClass_zero_eq`,
  `Papers.arxiv_2209_00319.walkCyclicClass_eq_leftCoset`,
  `Papers.arxiv_2209_00319.pairwise_disjoint_walkCyclicClass`,
  `Papers.arxiv_2209_00319.iUnion_walkCyclicClass_eq_univ`,
  `Papers.arxiv_2209_00319.mem_walkCyclicClass_succ_of_pos`,
  `Papers.arxiv_2209_00319.modEq_of_mem_walkCyclicClass_of_pos_mconvolutionPower`,
  `Papers.arxiv_2209_00319.eventually_pos_mconvolutionPower_of_mem_walkCyclicClass`.
* `Papers.arxiv_2209_00319.atomSupport_mconvolutionPower_walkPeriod_subset`,
  `Papers.arxiv_2209_00319.mconvolutionPower_walkPeriod_compl_eq_zero`,
  `Papers.arxiv_2209_00319.walkKernelMeasure`, `Papers.arxiv_2209_00319.walkKernelMeasure_def`,
  `Papers.arxiv_2209_00319.walkKernelMeasure_apply`,
  `Papers.arxiv_2209_00319.walkKernelMeasure_apply_singleton`,
  `Papers.arxiv_2209_00319.instSFiniteWalkKernelMeasure`,
  `Papers.arxiv_2209_00319.instIsProbabilityMeasureWalkKernelMeasure`,
  `Papers.arxiv_2209_00319.map_walkKernelMeasure_subtype`,
  `Papers.arxiv_2209_00319.map_mconvolutionPower_walkKernelMeasure_subtype`,
  `Papers.arxiv_2209_00319.mconvolutionPower_walkKernelMeasure_apply_singleton`,
  `Papers.arxiv_2209_00319.isIrreducibleWalk_walkKernelMeasure`,
  `Papers.arxiv_2209_00319.isAperiodicWalk_walkKernelMeasure`.
* `Papers.arxiv_2209_00319.exists_nontrivial_walkKernelSubgroup_period_two`.

## Source correspondence

* `RWold-2026-02-02.tex` (`arXiv:2209.00319v2`):
  * Section 2 (`RWold-2026-02-02.tex:267-286`): cyclic classes `C_0, \dots, C_{d-1}`
    (`walkCyclicClass`) and their cyclic transition behavior (`mem_walkCyclicClass_succ_of_pos`,
    `modEq_of_mem_walkCyclicClass_of_pos_mconvolutionPower`,
    `eventually_pos_mconvolutionPower_of_mem_walkCyclicClass`).
  * Section 2 Proposition (`RWold-2026-02-02.tex:288-296`): the normal subgroup `\Gamma_0`
    (`walkKernelSubgroup`) of index `d` (`index_walkKernelSubgroup`), cyclic quotient
    `\Gamma/\Gamma_0` of order `d` (`isCyclic_quotient_walkKernelSubgroup`,
    `natCard_quotient_walkKernelSubgroup`), coset description of `C_j` (`walkCyclicClass_zero_eq`,
    `walkCyclicClass_eq_leftCoset`), and the irreducible aperiodic restriction of `\mu^{(d)}` to
    `\Gamma_0` (`walkKernelMeasure`, `isIrreducibleWalk_walkKernelMeasure`,
    `isAperiodicWalk_walkKernelMeasure`).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise

namespace Papers.arxiv_2209_00319

/-! ### Kernel set and normal subgroup -/

section KernelSet

variable {Γ : Type*} [Group Γ] [MeasurableSpace Γ]

/-- The kernel set `⋃ k ≥ 1, (atomSupport μ)⁻¹ ^ k * (atomSupport μ) ^ k`, which equals the
period-class kernel subgroup when the walk is irreducible. -/
@[expose] def walkKernelSet (μ : Measure Γ) : Set Γ :=
  ⋃ k ∈ Set.Ici 1, (atomSupport μ)⁻¹ ^ k * (atomSupport μ) ^ k

/-- Defining identity of `walkKernelSet`. -/
theorem walkKernelSet_def (μ : Measure Γ) :
    walkKernelSet μ = ⋃ k ∈ Set.Ici 1, (atomSupport μ)⁻¹ ^ k * (atomSupport μ) ^ k := rfl

/-- Equivalent presentation of `walkKernelSet` using `((atomSupport μ) ^ k)⁻¹`. -/
theorem walkKernelSet_eq_iUnion_pow_inv_mul_pow (μ : Measure Γ) :
    walkKernelSet μ = ⋃ k ∈ Set.Ici 1, ((atomSupport μ) ^ k)⁻¹ * (atomSupport μ) ^ k := by
  simp_rw [walkKernelSet_def, inv_pow]

/-- Membership in `walkKernelSet μ` means lying in `((atomSupport μ) ^ k)⁻¹ * (atomSupport μ) ^ k`
for some `k ≥ 1`. -/
@[simp, grind =]
theorem mem_walkKernelSet_iff {μ : Measure Γ} {x : Γ} :
    x ∈ walkKernelSet μ ↔
      ∃ k : ℕ, 1 ≤ k ∧ x ∈ ((atomSupport μ) ^ k)⁻¹ * (atomSupport μ) ^ k := by
  rw [walkKernelSet_eq_iUnion_pow_inv_mul_pow]
  simp

private lemma mem_walkKernelSet_iff_exists {μ : Measure Γ} {x : Γ} :
    x ∈ walkKernelSet μ ↔
      ∃ k : ℕ, 1 ≤ k ∧ ∃ a ∈ (atomSupport μ) ^ k, ∃ b ∈ (atomSupport μ) ^ k, a⁻¹ * b = x := by
  simp only [mem_walkKernelSet_iff, Set.mem_mul, Set.mem_inv]
  constructor
  · rintro ⟨k, hk, u, hu, b, hb, rfl⟩
    refine ⟨k, hk, u⁻¹, hu, b, hb, ?_⟩
    simp
  · rintro ⟨k, hk, a, ha, b, hb, rfl⟩
    exact ⟨k, hk, a⁻¹, by simpa using ha, b, hb, rfl⟩

private lemma conj_mem_walkKernelSet {μ : Measure Γ} (hirr : IsIrreducibleWalk μ)
    {y : Γ} (hy : y ∈ walkKernelSet μ) (g : Γ) : g * y * g⁻¹ ∈ walkKernelSet μ := by
  obtain ⟨k, hk, a, ha, b, hb, rfl⟩ := mem_walkKernelSet_iff_exists.mp hy
  obtain ⟨n, hn, hginv⟩ := isIrreducibleWalk_iff.mp hirr g⁻¹
  refine mem_walkKernelSet_iff_exists.mpr ⟨k + n, by omega, a * g⁻¹, ?_, b * g⁻¹, ?_, ?_⟩
  · rw [pow_add]
    exact Set.mul_mem_mul ha hginv
  · rw [pow_add]
    exact Set.mul_mem_mul hb hginv
  · group

/-- For an irreducible walk, `walkKernelSet μ` is a subgroup of `Γ`. -/
@[expose] def walkKernelSubgroup (μ : Measure Γ) (hirr : IsIrreducibleWalk μ) : Subgroup Γ where
  carrier := walkKernelSet μ
  one_mem' := by
    obtain ⟨k, hk, hx⟩ := isIrreducibleWalk_iff.mp hirr 1
    exact mem_walkKernelSet_iff_exists.mpr ⟨k, hk, 1, hx, 1, hx, by simp⟩
  inv_mem' {x} hx := by
    obtain ⟨k, hk, a, ha, b, hb, rfl⟩ := mem_walkKernelSet_iff_exists.mp hx
    exact mem_walkKernelSet_iff_exists.mpr ⟨k, hk, b, hb, a, ha, by simp⟩
  mul_mem' {y z} hy hz := by
    obtain ⟨n, hn, a, ha, b, hb, rfl⟩ := mem_walkKernelSet_iff_exists.mp hz
    have hconj := conj_mem_walkKernelSet hirr hy a
    obtain ⟨m, hm, c, hc, d, hd, hcd⟩ := mem_walkKernelSet_iff_exists.mp hconj
    refine mem_walkKernelSet_iff_exists.mpr ⟨m + n, by omega, c * a, ?_, d * b, ?_, ?_⟩
    · rw [pow_add]
      exact Set.mul_mem_mul hc ha
    · rw [pow_add]
      exact Set.mul_mem_mul hd hb
    · calc
        (c * a)⁻¹ * (d * b) = a⁻¹ * (c⁻¹ * d) * b := by group
        _ = a⁻¹ * (a * y * a⁻¹) * b := by rw [hcd]
        _ = y * (a⁻¹ * b) := by group

/-- The underlying set of `walkKernelSubgroup μ hirr` is `walkKernelSet μ`. -/
@[simp, grind =]
theorem coe_walkKernelSubgroup (μ : Measure Γ) (hirr : IsIrreducibleWalk μ) :
    (walkKernelSubgroup μ hirr : Set Γ) = walkKernelSet μ := rfl

/-- Membership in `walkKernelSubgroup μ hirr` is membership in `walkKernelSet μ`. -/
@[simp, grind =]
theorem mem_walkKernelSubgroup_iff {μ : Measure Γ} {hirr : IsIrreducibleWalk μ} {x : Γ} :
    x ∈ walkKernelSubgroup μ hirr ↔ x ∈ walkKernelSet μ := Iff.rfl

/-- `walkKernelSubgroup μ hirr` is a normal subgroup of `Γ`. -/
instance instNormalWalkKernelSubgroup (μ : Measure Γ) (hirr : IsIrreducibleWalk μ) :
    (walkKernelSubgroup μ hirr).Normal where
  conj_mem _ hy g := conj_mem_walkKernelSet hirr hy g

private lemma atomSupport_nonempty_of_isIrreducibleWalk {μ : Measure Γ}
    (hirr : IsIrreducibleWalk μ) : (atomSupport μ).Nonempty := by
  obtain ⟨n, hn, h1⟩ := isIrreducibleWalk_iff.mp hirr 1
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  rw [hemp, Set.empty_pow hn.ne'] at h1
  exact h1

/-- Every coset in `Γ ⧸ walkKernelSubgroup μ hirr` is a power of the image of any `x₀` in
`atomSupport μ`. -/
theorem zpowers_mk_walkKernelSubgroup_eq_top {μ : Measure Γ} (hirr : IsIrreducibleWalk μ)
    {x₀ : Γ} (hx₀ : x₀ ∈ atomSupport μ) :
    Subgroup.zpowers (QuotientGroup.mk x₀ : Γ ⧸ walkKernelSubgroup μ hirr) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro q
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨n, hn, hy⟩ := isIrreducibleWalk_iff.mp hirr y
  have hx₀n : x₀ ^ n ∈ (atomSupport μ) ^ n := Set.pow_mem_pow hx₀
  have hmem : (x₀ ^ n)⁻¹ * y ∈ walkKernelSubgroup μ hirr :=
    mem_walkKernelSubgroup_iff.mpr <| mem_walkKernelSet_iff_exists.mpr
      ⟨n, hn, x₀ ^ n, hx₀n, y, hy, rfl⟩
  have hq : (QuotientGroup.mk x₀ : Γ ⧸ walkKernelSubgroup μ hirr) ^ (n : ℤ) =
      QuotientGroup.mk y := by
    rw [zpow_natCast, ← QuotientGroup.mk_pow]
    exact QuotientGroup.eq.mpr hmem
  exact hq ▸ (Subgroup.zpowers (QuotientGroup.mk x₀)).zpow_mem (Subgroup.mem_zpowers _) (n : ℤ)

/-- The quotient `Γ ⧸ walkKernelSubgroup μ hirr` is a cyclic group. -/
theorem isCyclic_quotient_walkKernelSubgroup (μ : Measure Γ) (hirr : IsIrreducibleWalk μ) :
    IsCyclic (Γ ⧸ walkKernelSubgroup μ hirr) := by
  obtain ⟨x₀, hx₀⟩ := atomSupport_nonempty_of_isIrreducibleWalk hirr
  exact isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨QuotientGroup.mk x₀, zpowers_mk_walkKernelSubgroup_eq_top hirr hx₀⟩

end KernelSet

/-! ### Period divisibility and cyclic quotient order -/

section PeriodDivisibility

variable {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

/-- The `walkPeriod μ`-th pointwise power of `atomSupport μ` is contained in
`walkKernelSubgroup μ hirr`. -/
theorem pow_atomSupport_walkPeriod_subset_walkKernelSubgroup {μ : Measure Γ} [SFinite μ]
    (hirr : IsIrreducibleWalk μ) :
    (atomSupport μ) ^ walkPeriod μ ⊆ (walkKernelSubgroup μ hirr : Set Γ) := by
  have hev := hirr.eventually_mem_walkReturnTimes_of_dvd
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  let k := max K 1
  have hk1 : walkPeriod μ * k ∈ walkReturnTimes μ := hK k (le_max_left K 1)
  have hk2 : walkPeriod μ * (k + 1) ∈ walkReturnTimes μ := hK (k + 1) (by omega)
  have h1_k : (1 : Γ) ∈ (atomSupport μ) ^ (walkPeriod μ * k) :=
    (mem_pow_atomSupport_iff _ 1).mpr hk1.2
  have h1_k1 : (1 : Γ) ∈ (atomSupport μ) ^ (walkPeriod μ * (k + 1)) :=
    (mem_pow_atomSupport_iff _ 1).mpr hk2.2
  intro x hx
  have hx_mul : x ∈ (atomSupport μ) ^ (walkPeriod μ * (k + 1)) := by
    rw [mul_add, mul_one, pow_add]
    exact ⟨1, h1_k, x, hx, one_mul x⟩
  have hpos : 1 ≤ walkPeriod μ * (k + 1) :=
    Nat.mul_pos hirr.walkPeriod_pos (Nat.succ_pos k)
  exact mem_walkKernelSubgroup_iff.mpr <| mem_walkKernelSet_iff_exists.mpr
    ⟨walkPeriod μ * (k + 1), hpos, 1, h1_k1, x, hx_mul, by simp⟩

/-- Every multiple of `walkPeriod μ` yields a power of `atomSupport μ` contained in
`walkKernelSubgroup μ hirr`. -/
theorem pow_atomSupport_walkPeriod_mul_subset_walkKernelSubgroup {μ : Measure Γ} [SFinite μ]
    (hirr : IsIrreducibleWalk μ) (n : ℕ) :
    (atomSupport μ) ^ (n * walkPeriod μ) ⊆ (walkKernelSubgroup μ hirr : Set Γ) := by
  rw [mul_comm, pow_mul]
  intro x hx
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Set.mem_one] at hx
    subst hx
    exact (walkKernelSubgroup μ hirr).one_mem
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
    exact (walkKernelSubgroup μ hirr).mul_mem (ih ha)
      (pow_atomSupport_walkPeriod_subset_walkKernelSubgroup hirr hb)

/-- If two pointwise powers of `atomSupport μ` overlap, then `walkPeriod μ` divides the
difference of their exponents. -/
theorem walkPeriod_dvd_sub_of_mem_pow_inter {μ : Measure Γ} [SFinite μ]
    (hirr : IsIrreducibleWalk μ) {k m : ℕ} {x : Γ}
    (hk : x ∈ (atomSupport μ) ^ k) (hm : x ∈ (atomSupport μ) ^ m) :
    (walkPeriod μ : ℤ) ∣ (m : ℤ) - k := by
  obtain ⟨n, hn, hinv⟩ := isIrreducibleWalk_iff.mp hirr x⁻¹
  have h1k : (1 : Γ) ∈ (atomSupport μ) ^ (k + n) := by
    rw [pow_add]
    exact ⟨x, hk, x⁻¹, hinv, mul_inv_cancel x⟩
  have h1m : (1 : Γ) ∈ (atomSupport μ) ^ (m + n) := by
    rw [pow_add]
    exact ⟨x, hm, x⁻¹, hinv, mul_inv_cancel x⟩
  have hretk : k + n ∈ walkReturnTimes μ :=
    ⟨by omega, (mem_pow_atomSupport_iff (k + n) 1).mp h1k⟩
  have hretm : m + n ∈ walkReturnTimes μ :=
    ⟨by omega, (mem_pow_atomSupport_iff (m + n) 1).mp h1m⟩
  have hdvd1 : (walkPeriod μ : ℤ) ∣ (k : ℤ) + n :=
    Int.natCast_dvd_natCast.mpr (walkPeriod_dvd_of_mem_walkReturnTimes hretk)
  have hdvd2 : (walkPeriod μ : ℤ) ∣ (m : ℤ) + n :=
    Int.natCast_dvd_natCast.mpr (walkPeriod_dvd_of_mem_walkReturnTimes hretm)
  have hsub := dvd_sub hdvd2 hdvd1
  simpa using hsub

private lemma modEq_of_mem_pow_inter {μ : Measure Γ} [SFinite μ]
    (hirr : IsIrreducibleWalk μ) {k m : ℕ} {x : Γ}
    (hk : x ∈ (atomSupport μ) ^ k) (hm : x ∈ (atomSupport μ) ^ m) :
    k ≡ m [MOD walkPeriod μ] := by
  rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
  exact walkPeriod_dvd_sub_of_mem_pow_inter hirr hk hm

/-- For every `x₀ ∈ atomSupport μ`, its image in `Γ ⧸ walkKernelSubgroup μ hirr` has order
`walkPeriod μ`. -/
theorem orderOf_mk_walkKernelSubgroup {μ : Measure Γ} [SFinite μ]
    (hirr : IsIrreducibleWalk μ) {x₀ : Γ} (hx₀ : x₀ ∈ atomSupport μ) :
    orderOf (QuotientGroup.mk x₀ : Γ ⧸ walkKernelSubgroup μ hirr) = walkPeriod μ := by
  rw [orderOf_eq_iff hirr.walkPeriod_pos]
  refine ⟨?_, fun m hm_lt hm_pos hpow ↦ ?_⟩
  · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact pow_atomSupport_walkPeriod_subset_walkKernelSubgroup hirr (Set.pow_mem_pow hx₀)
  · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hpow
    obtain ⟨n, hn, a, ha, b, hb, hab⟩ := mem_walkKernelSet_iff_exists.mp hpow
    have hmul : a * x₀ ^ m = b := by
      rw [← hab]
      group
    have hb_mn : b ∈ (atomSupport μ) ^ (n + m) := by
      rw [← hmul, pow_add]
      exact Set.mul_mem_mul ha (Set.pow_mem_pow hx₀)
    have hdvd := walkPeriod_dvd_sub_of_mem_pow_inter hirr hb hb_mn
    have hdvd_nat : walkPeriod μ ∣ m := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
    exact Nat.not_dvd_of_pos_of_lt hm_pos hm_lt hdvd_nat

/-- The quotient `Γ ⧸ walkKernelSubgroup μ hirr` has cardinality `walkPeriod μ`. -/
theorem natCard_quotient_walkKernelSubgroup {μ : Measure Γ} [SFinite μ]
    (hirr : IsIrreducibleWalk μ) :
    Nat.card (Γ ⧸ walkKernelSubgroup μ hirr) = walkPeriod μ := by
  obtain ⟨x₀, hx₀⟩ := atomSupport_nonempty_of_isIrreducibleWalk hirr
  rw [← orderOf_mk_walkKernelSubgroup hirr hx₀]
  exact (orderOf_eq_card_of_zpowers_eq_top (zpowers_mk_walkKernelSubgroup_eq_top hirr hx₀)).symm

/-- The normal subgroup `walkKernelSubgroup μ hirr` has index `walkPeriod μ` in `Γ`. -/
theorem index_walkKernelSubgroup {μ : Measure Γ} [SFinite μ]
    (hirr : IsIrreducibleWalk μ) :
    (walkKernelSubgroup μ hirr).index = walkPeriod μ :=
  natCard_quotient_walkKernelSubgroup hirr

end PeriodDivisibility

/-! ### Cyclic periodicity classes -/

section CyclicClasses

section Defs

variable {Γ : Type*} [Group Γ] [MeasurableSpace Γ]

/-- The `j`-th cyclic class of an irreducible random walk, consisting of elements reachable from `1`
in `n ≥ 1` steps with `n ≡ j [MOD walkPeriod μ]`. -/
@[expose] def walkCyclicClass (μ : Measure Γ) (_hirr : IsIrreducibleWalk μ) (j : ℕ) : Set Γ :=
  {x : Γ | ∃ n : ℕ, 1 ≤ n ∧ x ∈ (atomSupport μ) ^ n ∧ n ≡ j [MOD walkPeriod μ]}

/-- Defining identity of `walkCyclicClass`. -/
theorem walkCyclicClass_def (μ : Measure Γ) (hirr : IsIrreducibleWalk μ) (j : ℕ) :
    walkCyclicClass μ hirr j =
      {x : Γ | ∃ n : ℕ, 1 ≤ n ∧ x ∈ (atomSupport μ) ^ n ∧ n ≡ j [MOD walkPeriod μ]} := rfl

/-- Membership in `walkCyclicClass μ hirr j`. -/
@[simp, grind =]
theorem mem_walkCyclicClass_iff {μ : Measure Γ} {hirr : IsIrreducibleWalk μ} {j : ℕ} {x : Γ} :
    x ∈ walkCyclicClass μ hirr j ↔
      ∃ n : ℕ, 1 ≤ n ∧ x ∈ (atomSupport μ) ^ n ∧ n ≡ j [MOD walkPeriod μ] := Iff.rfl

/-- If `x` lies in the `j`-th cyclic class and `0 < μ {x⁻¹ * y}`, then `y` lies in the `(j + 1)`-th
cyclic class. -/
theorem mem_walkCyclicClass_succ_of_pos {μ : Measure Γ} {hirr : IsIrreducibleWalk μ}
    {j : ℕ} {x y : Γ} (hx : x ∈ walkCyclicClass μ hirr j) (hxy : 0 < μ {x⁻¹ * y}) :
    y ∈ walkCyclicClass μ hirr (j + 1) := by
  obtain ⟨n, hn, hxn, hmod⟩ := mem_walkCyclicClass_iff.mp hx
  refine mem_walkCyclicClass_iff.mpr ⟨n + 1, by omega, ?_, hmod.add_right 1⟩
  rw [pow_succ]
  exact Set.mem_mul.mpr ⟨x, hxn, x⁻¹ * y, mem_atomSupport_iff.mpr hxy, mul_inv_cancel_left x y⟩

end Defs

section Properties

variable {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

/-- The `0`-th cyclic class equals the normal kernel subgroup `walkKernelSubgroup μ hirr`. -/
theorem walkCyclicClass_zero_eq {μ : Measure Γ} [SFinite μ] (hirr : IsIrreducibleWalk μ) :
    walkCyclicClass μ hirr 0 = (walkKernelSubgroup μ hirr : Set Γ) := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, _, hxn, hmod⟩ := mem_walkCyclicClass_iff.mp hx
    obtain ⟨k, rfl⟩ := Nat.modEq_zero_iff_dvd.mp hmod
    rw [mul_comm] at hxn
    exact pow_atomSupport_walkPeriod_mul_subset_walkKernelSubgroup hirr k hxn
  · intro hx
    obtain ⟨k, hk, a, ha, b, hb, rfl⟩ := mem_walkKernelSet_iff_exists.mp hx
    obtain ⟨m, hm, hainv⟩ := isIrreducibleWalk_iff.mp hirr a⁻¹
    have h1 : (1 : Γ) ∈ (atomSupport μ) ^ (m + k) := by
      rw [pow_add]
      exact ⟨a⁻¹, hainv, a, ha, inv_mul_cancel a⟩
    have hret : m + k ∈ walkReturnTimes μ :=
      ⟨by omega, (mem_pow_atomSupport_iff (m + k) 1).mp h1⟩
    have hdvd : walkPeriod μ ∣ m + k := walkPeriod_dvd_of_mem_walkReturnTimes hret
    refine mem_walkCyclicClass_iff.mpr ⟨m + k, by omega, ?_, Nat.modEq_zero_iff_dvd.mpr hdvd⟩
    rw [pow_add]
    exact Set.mul_mem_mul hainv hb

/-- For any `x₀ ∈ atomSupport μ`, the `j`-th cyclic class equals the left coset
`x₀ ^ j * walkKernelSubgroup μ hirr`. -/
theorem walkCyclicClass_eq_leftCoset {μ : Measure Γ} [SFinite μ]
    (hirr : IsIrreducibleWalk μ) {x₀ : Γ} (hx₀ : x₀ ∈ atomSupport μ) (j : ℕ) :
    walkCyclicClass μ hirr j = (fun g ↦ x₀ ^ j * g) '' (walkKernelSubgroup μ hirr : Set Γ) := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, _, hxn, hmod⟩ := mem_walkCyclicClass_iff.mp hx
    have hx₀n : x₀ ^ n ∈ (atomSupport μ) ^ n := Set.pow_mem_pow hx₀
    have hdiff : (x₀ ^ n)⁻¹ * x ∈ walkKernelSubgroup μ hirr :=
      mem_walkKernelSubgroup_iff.mpr <| mem_walkKernelSet_iff_exists.mpr
        ⟨n, by omega, x₀ ^ n, hx₀n, x, hxn, rfl⟩
    let q₀ : Γ ⧸ walkKernelSubgroup μ hirr := QuotientGroup.mk x₀
    have hqn : q₀ ^ n = QuotientGroup.mk x := by
      rw [show q₀ ^ n = QuotientGroup.mk (x₀ ^ n) from
        (QuotientGroup.mk_pow (walkKernelSubgroup μ hirr) x₀ n).symm]
      exact QuotientGroup.eq.mpr hdiff
    have hmod_ord : n ≡ j [MOD orderOf q₀] := by
      rwa [orderOf_mk_walkKernelSubgroup hirr hx₀]
    have hpow_eq : q₀ ^ n = q₀ ^ j := pow_eq_pow_iff_modEq.mpr hmod_ord
    have hcoset : (x₀ ^ j)⁻¹ * x ∈ walkKernelSubgroup μ hirr := by
      apply QuotientGroup.eq.mp
      rw [QuotientGroup.mk_pow]
      exact hpow_eq.symm.trans hqn
    exact ⟨(x₀ ^ j)⁻¹ * x, hcoset, mul_inv_cancel_left (x₀ ^ j) x⟩
  · rintro ⟨g, hg, rfl⟩
    have hg0 : g ∈ walkCyclicClass μ hirr 0 := (walkCyclicClass_zero_eq hirr).symm ▸ hg
    obtain ⟨m, hm, hgm, hmod⟩ := mem_walkCyclicClass_iff.mp hg0
    refine mem_walkCyclicClass_iff.mpr ⟨j + m, by omega, ?_, ?_⟩
    · rw [pow_add]
      exact Set.mul_mem_mul (Set.pow_mem_pow hx₀) hgm
    · simpa using hmod.add_left j

/-- The cyclic classes indexed by `Fin (walkPeriod μ)` are pairwise disjoint. -/
theorem pairwise_disjoint_walkCyclicClass {μ : Measure Γ} [SFinite μ]
    (hirr : IsIrreducibleWalk μ) :
    Pairwise (Disjoint on fun j : Fin (walkPeriod μ) ↦ walkCyclicClass μ hirr j.1) := by
  intro j₁ j₂ hne
  dsimp only [onFun]
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨n₁, _, hn₁, hmod₁⟩ := mem_walkCyclicClass_iff.mp hx₁
  obtain ⟨n₂, _, hn₂, hmod₂⟩ := mem_walkCyclicClass_iff.mp hx₂
  have hmod12 := modEq_of_mem_pow_inter hirr hn₁ hn₂
  have hj : j₁.1 ≡ j₂.1 [MOD walkPeriod μ] := (hmod₁.symm.trans hmod12).trans hmod₂
  rw [Nat.ModEq, Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hj
  exact hne (Fin.ext hj)

/-- The cyclic classes indexed by `Fin (walkPeriod μ)` cover `Γ`. -/
theorem iUnion_walkCyclicClass_eq_univ {μ : Measure Γ} [SFinite μ]
    (hirr : IsIrreducibleWalk μ) :
    (⋃ j : Fin (walkPeriod μ), walkCyclicClass μ hirr j.1) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  obtain ⟨n, hn, hxn⟩ := isIrreducibleWalk_iff.mp hirr x
  refine Set.mem_iUnion.mpr ⟨⟨n % walkPeriod μ, Nat.mod_lt n hirr.walkPeriod_pos⟩, ?_⟩
  exact mem_walkCyclicClass_iff.mpr ⟨n, hn, hxn, (Nat.mod_modEq n (walkPeriod μ)).symm⟩

/-- If `x ∈ C_j`, `y ∈ C_k`, and `(mconvolutionPower μ n) {x⁻¹ * y} > 0`, then
`j + n ≡ k [MOD walkPeriod μ]`. -/
theorem modEq_of_mem_walkCyclicClass_of_pos_mconvolutionPower {μ : Measure Γ} [SFinite μ]
    (hirr : IsIrreducibleWalk μ) {j k n : ℕ} {x y : Γ}
    (hx : x ∈ walkCyclicClass μ hirr j) (hy : y ∈ walkCyclicClass μ hirr k)
    (hxy : 0 < (mconvolutionPower μ n) {x⁻¹ * y}) :
    j + n ≡ k [MOD walkPeriod μ] := by
  obtain ⟨a, _, hxa, hmoda⟩ := mem_walkCyclicClass_iff.mp hx
  obtain ⟨b, _, hyb, hmodb⟩ := mem_walkCyclicClass_iff.mp hy
  have hstep : x⁻¹ * y ∈ (atomSupport μ) ^ n := (mem_pow_atomSupport_iff n _).mpr hxy
  have hy_an : y ∈ (atomSupport μ) ^ (a + n) := by
    rw [pow_add]
    exact ⟨x, hxa, x⁻¹ * y, hstep, mul_inv_cancel_left x y⟩
  have hmod_an_b := modEq_of_mem_pow_inter hirr hy_an hyb
  exact ((hmoda.symm.add_right n).trans hmod_an_b).trans hmodb

/-- If `x ∈ C_j` and `y ∈ C_k`, then `(mconvolutionPower μ n) {x⁻¹ * y} > 0` holds for all
sufficiently large `n` satisfying `j + n ≡ k [MOD walkPeriod μ]`. -/
theorem eventually_pos_mconvolutionPower_of_mem_walkCyclicClass {μ : Measure Γ} [SFinite μ]
    (hirr : IsIrreducibleWalk μ) {j k : ℕ} {x y : Γ}
    (hx : x ∈ walkCyclicClass μ hirr j) (hy : y ∈ walkCyclicClass μ hirr k) :
    ∀ᶠ n in Filter.atTop,
      j + n ≡ k [MOD walkPeriod μ] → 0 < (mconvolutionPower μ n) {x⁻¹ * y} := by
  obtain ⟨r, _, hr⟩ := hirr.exists_pos_mconvolutionPower (x⁻¹ * y)
  have hmod_r : j + r ≡ k [MOD walkPeriod μ] :=
    modEq_of_mem_walkCyclicClass_of_pos_mconvolutionPower hirr hx hy hr
  have hmem := Nat.eventually_mem_of_setGcd_dvd (s := walkReturnTimes μ)
    fun a ha b hb ↦ add_mem_walkReturnTimes ha hb
  rw [Filter.eventually_atTop] at hmem ⊢
  obtain ⟨N, hN⟩ := hmem
  refine ⟨N + r, fun n hn hmod_n ↦ ?_⟩
  let m := n - r
  have hm_ge : N ≤ m := by omega
  have hmn : m + r = n := Nat.sub_add_cancel (by omega)
  have hmod_mr : j + m + r ≡ j + r [MOD walkPeriod μ] := by
    rw [add_assoc, hmn]
    exact hmod_n.trans hmod_r.symm
  have hmod_m : m ≡ 0 [MOD walkPeriod μ] := by
    have h1 : j + m ≡ j + 0 [MOD walkPeriod μ] := Nat.ModEq.add_right_cancel' r hmod_mr
    exact Nat.ModEq.add_left_cancel' j h1
  have hdvd : walkPeriod μ ∣ m := Nat.modEq_zero_iff_dvd.mp hmod_m
  have hret_m : m ∈ walkReturnTimes μ := hN m hm_ge (by rwa [← walkPeriod_def])
  have hmul : 0 < (mconvolutionPower μ m) {1} * (mconvolutionPower μ r) {x⁻¹ * y} :=
    ENNReal.mul_pos hret_m.2.ne' hr.ne'
  rw [← hmn]
  exact hmul.trans_le (by simpa using mul_le_mconvolutionPower_add μ m r 1 (x⁻¹ * y))

end Properties

end CyclicClasses

/-! ### Restriction of `μ^{(d)}` to the kernel subgroup -/

section KernelMeasure

section Defs

variable {Γ : Type*} [Group Γ] [MeasurableSpace Γ]

/-- The `walkPeriod μ`-th convolution power restricted to `walkKernelSubgroup μ hirr` by pullback
along `Subtype.val`. -/
@[expose] noncomputable def walkKernelMeasure (μ : Measure Γ) (hirr : IsIrreducibleWalk μ) :
    Measure (walkKernelSubgroup μ hirr) :=
  (mconvolutionPower μ (walkPeriod μ)).comap Subtype.val

/-- Defining identity of `walkKernelMeasure`. -/
theorem walkKernelMeasure_def (μ : Measure Γ) (hirr : IsIrreducibleWalk μ) :
    walkKernelMeasure μ hirr = (mconvolutionPower μ (walkPeriod μ)).comap Subtype.val := rfl

end Defs

section Properties

variable {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

private lemma measurableEmbedding_walkKernelSubgroup (μ : Measure Γ)
    (hirr : IsIrreducibleWalk μ) :
    MeasurableEmbedding (Subtype.val : walkKernelSubgroup μ hirr → Γ) :=
  MeasurableEmbedding.subtype_coe (.of_discrete)

/-- Evaluation of `walkKernelMeasure μ hirr` on any subset `s` of `walkKernelSubgroup μ hirr`. -/
theorem walkKernelMeasure_apply (μ : Measure Γ) (hirr : IsIrreducibleWalk μ)
    (s : Set (walkKernelSubgroup μ hirr)) :
    (walkKernelMeasure μ hirr) s =
      (mconvolutionPower μ (walkPeriod μ)) (Subtype.val '' s) := by
  rw [walkKernelMeasure_def, (measurableEmbedding_walkKernelSubgroup μ hirr).comap_apply _ s]

/-- Singleton masses under `walkKernelMeasure μ hirr` agree with singleton masses of
`mconvolutionPower μ (walkPeriod μ)`. -/
@[simp]
theorem walkKernelMeasure_apply_singleton (μ : Measure Γ) (hirr : IsIrreducibleWalk μ)
    (g : walkKernelSubgroup μ hirr) :
    (walkKernelMeasure μ hirr) {g} = (mconvolutionPower μ (walkPeriod μ)) {g.1} := by
  rw [walkKernelMeasure_apply, Set.image_singleton]

/-- The atomic support of `mconvolutionPower μ (walkPeriod μ)` is contained in
`walkKernelSubgroup μ hirr`. -/
theorem atomSupport_mconvolutionPower_walkPeriod_subset {μ : Measure Γ} [SFinite μ]
    (hirr : IsIrreducibleWalk μ) :
    atomSupport (mconvolutionPower μ (walkPeriod μ)) ⊆ (walkKernelSubgroup μ hirr : Set Γ) := by
  rw [atomSupport_mconvolutionPower_eq_pow]
  exact pow_atomSupport_walkPeriod_subset_walkKernelSubgroup hirr

/-- The complement of `walkKernelSubgroup μ hirr` has zero measure under
`mconvolutionPower μ (walkPeriod μ)`. -/
theorem mconvolutionPower_walkPeriod_compl_eq_zero {μ : Measure Γ} [SFinite μ]
    (hirr : IsIrreducibleWalk μ) :
    mconvolutionPower μ (walkPeriod μ) (walkKernelSubgroup μ hirr : Set Γ)ᶜ = 0 := by
  rw [← Set.biUnion_of_singleton (walkKernelSubgroup μ hirr : Set Γ)ᶜ]
  refine (measure_biUnion_null_iff (Set.to_countable _)).mpr fun x hx ↦ ?_
  have hnot : x ∉ atomSupport (mconvolutionPower μ (walkPeriod μ)) :=
    fun hmem ↦ hx (atomSupport_mconvolutionPower_walkPeriod_subset hirr hmem)
  simpa [mem_atomSupport_iff] using hnot

/-- `walkKernelMeasure μ hirr` is s-finite whenever `μ` is s-finite. -/
instance instSFiniteWalkKernelMeasure {μ : Measure Γ} [SFinite μ]
    (hirr : IsIrreducibleWalk μ) : SFinite (walkKernelMeasure μ hirr) := by
  let ν := mconvolutionPower μ (walkPeriod μ)
  have hsum : (walkKernelMeasure μ hirr) =
      Measure.sum fun n ↦ (sfiniteSeq ν n).comap Subtype.val := by
    ext s _
    rw [walkKernelMeasure_apply, Measure.sum_apply _ (.of_discrete)]
    have hsub : ∀ n, ((sfiniteSeq ν n).comap (Subtype.val : walkKernelSubgroup μ hirr → Γ)) s =
        sfiniteSeq ν n (Subtype.val '' s) := fun n ↦
      (measurableEmbedding_walkKernelSubgroup μ hirr).comap_apply _ _
    simp_rw [hsub]
    rw [← Measure.sum_apply _ (.of_discrete), sum_sfiniteSeq]
  rw [hsum]
  infer_instance

/-- When `μ` is a probability measure, `walkKernelMeasure μ hirr` is a probability measure on
`walkKernelSubgroup μ hirr`. -/
instance instIsProbabilityMeasureWalkKernelMeasure {μ : Measure Γ} [IsProbabilityMeasure μ]
    (hirr : IsIrreducibleWalk μ) : IsProbabilityMeasure (walkKernelMeasure μ hirr) := by
  refine (measurableEmbedding_walkKernelSubgroup μ hirr).isProbabilityMeasure_comap ?_
  rw [ae_iff, Subtype.range_coe]
  exact mconvolutionPower_walkPeriod_compl_eq_zero hirr

/-- Pushing `walkKernelMeasure μ hirr` forward to `Γ` along `Subtype.val` recovers
`mconvolutionPower μ (walkPeriod μ)`. -/
theorem map_walkKernelMeasure_subtype {μ : Measure Γ} [SFinite μ]
    (hirr : IsIrreducibleWalk μ) :
    (walkKernelMeasure μ hirr).map (Subtype.val : walkKernelSubgroup μ hirr → Γ) =
      mconvolutionPower μ (walkPeriod μ) := by
  rw [walkKernelMeasure_def, (measurableEmbedding_walkKernelSubgroup μ hirr).map_comap,
    Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem
    (ae_iff.mpr (mconvolutionPower_walkPeriod_compl_eq_zero hirr))

/-- Pushing forward the `n`-th convolution power of `walkKernelMeasure μ hirr` along
`Subtype.val` gives `mconvolutionPower μ (n * walkPeriod μ)`. -/
theorem map_mconvolutionPower_walkKernelMeasure_subtype {μ : Measure Γ} [SFinite μ]
    (hirr : IsIrreducibleWalk μ) (n : ℕ) :
    (mconvolutionPower (walkKernelMeasure μ hirr) n).map
        (walkKernelSubgroup μ hirr).subtype =
      mconvolutionPower μ (n * walkPeriod μ) := by
  induction n with
  | zero =>
    rw [mconvolutionPower_zero, zero_mul, mconvolutionPower_zero,
      Measure.map_dirac' (measurable_of_countable _), map_one]
  | succ n ih =>
    rw [mconvolutionPower_succ,
      Measure.map_mconv_monoidHom (walkKernelSubgroup μ hirr).subtype (measurable_of_countable _),
      ih, show (walkKernelSubgroup μ hirr).subtype =
        (Subtype.val : walkKernelSubgroup μ hirr → Γ) from rfl,
      map_walkKernelMeasure_subtype hirr, ← mconvolutionPower_add, Nat.succ_mul]

/-- The `n`-step convolution power mass of a singleton `{g}` under `walkKernelMeasure μ hirr`
equals the `(n * walkPeriod μ)`-step convolution power mass of `{g.1}` under `μ`. -/
theorem mconvolutionPower_walkKernelMeasure_apply_singleton {μ : Measure Γ} [SFinite μ]
    (hirr : IsIrreducibleWalk μ) (n : ℕ) (g : walkKernelSubgroup μ hirr) :
    (mconvolutionPower (walkKernelMeasure μ hirr) n) {g} =
      (mconvolutionPower μ (n * walkPeriod μ)) {g.1} := by
  have hmap := congrArg (fun ν : Measure Γ ↦ ν {g.1})
    (map_mconvolutionPower_walkKernelMeasure_subtype hirr n)
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton g.1)] at hmap
  have hpre : (walkKernelSubgroup μ hirr).subtype ⁻¹' {g.1} = {g} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subgroup.coe_subtype, Subtype.coe_inj]
  rwa [hpre] at hmap

/-- The restricted `walkPeriod μ`-step walk `walkKernelMeasure μ hirr` is irreducible on
`walkKernelSubgroup μ hirr`. -/
theorem isIrreducibleWalk_walkKernelMeasure {μ : Measure Γ} [SFinite μ]
    (hirr : IsIrreducibleWalk μ) :
    IsIrreducibleWalk (walkKernelMeasure μ hirr) := by
  rw [isIrreducibleWalk_iff_forall_exists_pos]
  intro g
  have hg0 : g.1 ∈ walkCyclicClass μ hirr 0 := (walkCyclicClass_zero_eq hirr).symm ▸ g.2
  obtain ⟨m, hm, hgm, hmod⟩ := mem_walkCyclicClass_iff.mp hg0
  obtain ⟨n, rfl⟩ := Nat.modEq_zero_iff_dvd.mp hmod
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_zero : n = 0 := by omega
    subst hn_zero
    omega
  refine ⟨n, hn_pos, ?_⟩
  rw [mconvolutionPower_walkKernelMeasure_apply_singleton hirr n g, mul_comm]
  exact (mem_pow_atomSupport_iff _ g.1).mp hgm

/-- The restricted `walkPeriod μ`-step walk `walkKernelMeasure μ hirr` is aperiodic on
`walkKernelSubgroup μ hirr`. -/
theorem isAperiodicWalk_walkKernelMeasure {μ : Measure Γ} [SFinite μ]
    (hirr : IsIrreducibleWalk μ) :
    IsAperiodicWalk (walkKernelMeasure μ hirr) := by
  rw [isAperiodicWalk_def]
  have hev := hirr.eventually_mem_walkReturnTimes_of_dvd
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  let k := max K 1
  have hk1 : walkPeriod μ * k ∈ walkReturnTimes μ := hK k (le_max_left K 1)
  have hk2 : walkPeriod μ * (k + 1) ∈ walkReturnTimes μ := hK (k + 1) (by omega)
  have hret1 : k ∈ walkReturnTimes (walkKernelMeasure μ hirr) := by
    refine mem_walkReturnTimes.mpr ⟨by omega, ?_⟩
    rw [mconvolutionPower_walkKernelMeasure_apply_singleton, mul_comm]
    exact hk1.2
  have hret2 : k + 1 ∈ walkReturnTimes (walkKernelMeasure μ hirr) := by
    refine mem_walkReturnTimes.mpr ⟨by omega, ?_⟩
    rw [mconvolutionPower_walkKernelMeasure_apply_singleton, mul_comm]
    exact hk2.2
  have hdvd1 := walkPeriod_dvd_of_mem_walkReturnTimes hret1
  have hdvd2 := walkPeriod_dvd_of_mem_walkReturnTimes hret2
  have hdvd_one : walkPeriod (walkKernelMeasure μ hirr) ∣ 1 := by
    simpa using (Nat.dvd_add_right hdvd1).mp hdvd2
  exact Nat.dvd_one.mp hdvd_one

end Properties

end KernelMeasure

/-! ### Non-aperiodic witness -/

section Witness

private lemma atomSupport_simpleSymmetricWalkInt :
    let _ : MeasurableSingletonClass (Multiplicative ℤ) :=
      inferInstanceAs (MeasurableSingletonClass ℤ)
    let μ : Measure (Multiplicative ℤ) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (Multiplicative.ofAdd 1) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (Multiplicative.ofAdd (-1))
    atomSupport μ = {Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)} := by
  let _ : MeasurableSingletonClass (Multiplicative ℤ) :=
    inferInstanceAs (MeasurableSingletonClass ℤ)
  intro μ
  ext x
  rw [mem_atomSupport_iff, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton x),
    Measure.dirac_apply' _ (measurableSet_singleton x)]
  simp only [Set.indicator_apply, Pi.one_apply, Set.mem_singleton_iff, Set.mem_insert_iff]
  rcases eq_or_ne x (Multiplicative.ofAdd 1) with rfl | hx1
  · simp
  · rcases eq_or_ne x (Multiplicative.ofAdd (-1)) with rfl | hx2
    · simp
    · simp only [hx1.symm, hx2.symm, ↓reduceIte, mul_zero, add_zero, lt_self_iff_false,
        hx1, hx2, or_self]

private lemma simpleSymmetricWalkInt_pow_parity (n : ℕ) (x : Multiplicative ℤ)
    (hx : x ∈ ({Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)} :
      Set (Multiplicative ℤ)) ^ n) :
    (2 : ℤ) ∣ x.toAdd - n := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Set.mem_one] at hx
    subst hx
    simp
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
    have ha_div := ih a ha
    have hb_div : (2 : ℤ) ∣ b.toAdd - 1 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl <;> norm_num
    have hsum := dvd_add ha_div hb_div
    simpa [toAdd_mul, Nat.cast_succ, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsum

/-- On `Multiplicative ℤ`, the symmetric step measure supported on `{±1}` is an irreducible
probability measure of period `2`, whose kernel subgroup `walkKernelSubgroup` is nontrivial of
index `2` and whose restricted two-step law `walkKernelMeasure` has period `1`. -/
theorem exists_nontrivial_walkKernelSubgroup_period_two :
    ∃ (μ : Measure (Multiplicative ℤ)) (hirr : IsIrreducibleWalk μ),
      μ = (1 / 2 : ℝ≥0∞) • Measure.dirac (Multiplicative.ofAdd 1) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac (Multiplicative.ofAdd (-1)) ∧
      IsProbabilityMeasure μ ∧
      walkPeriod μ = 2 ∧
      (walkKernelSubgroup μ hirr).index = 2 ∧
      Nontrivial (walkKernelSubgroup μ hirr) ∧
      walkPeriod (walkKernelMeasure μ hirr) = 1 := by
  let _ : MeasurableSingletonClass (Multiplicative ℤ) :=
    inferInstanceAs (MeasurableSingletonClass ℤ)
  let _ : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  let μ : Measure (Multiplicative ℤ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (Multiplicative.ofAdd 1) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (Multiplicative.ofAdd (-1))
  have hsupp : atomSupport μ = {Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)} :=
    atomSupport_simpleSymmetricWalkInt
  have hirr : IsIrreducibleWalk μ := by
    rw [isIrreducibleWalk_iff]
    intro x
    have hmem1 : Multiplicative.ofAdd (1 : ℤ) ∈ atomSupport μ := by simp [hsupp]
    have hmem_neg1 : Multiplicative.ofAdd (-1 : ℤ) ∈ atomSupport μ := by simp [hsupp]
    rcases Int.lt_trichotomy x.toAdd 0 with hneg | hzero | hpos
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, x.toAdd = -(m + 1 : ℕ) := ⟨(-x.toAdd).toNat - 1, by omega⟩
      refine ⟨m + 1, Nat.succ_pos m, ?_⟩
      have hpow : (Multiplicative.ofAdd (-1 : ℤ)) ^ (m + 1) = x := by
        apply Multiplicative.ext
        rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_neg_one, hm]
      exact hpow ▸ Set.pow_mem_pow hmem_neg1
    · refine ⟨2, by omega, ?_⟩
      have hx1 : x = 1 := Multiplicative.ext (hzero.trans toAdd_one.symm)
      have hmul : Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (-1 : ℤ) = x := by
        rw [hx1]
        apply Multiplicative.ext
        simp
      rw [pow_two, ← hmul]
      exact Set.mul_mem_mul hmem1 hmem_neg1
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hpos.le
      have hm_pos : 0 < m := by omega
      refine ⟨m, hm_pos, ?_⟩
      have hpow : (Multiplicative.ofAdd (1 : ℤ)) ^ m = x := by
        apply Multiplicative.ext
        rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ← hm]
      exact hpow ▸ Set.pow_mem_pow hmem1
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1
  have hret2 : 2 ∈ walkReturnTimes μ := by
    refine mem_walkReturnTimes.mpr ⟨by omega, (mem_pow_atomSupport_iff 2 1).mp ?_⟩
    have hmem1 : Multiplicative.ofAdd (1 : ℤ) ∈ atomSupport μ := by simp [hsupp]
    have hmem_neg1 : Multiplicative.ofAdd (-1 : ℤ) ∈ atomSupport μ := by simp [hsupp]
    have h1 : Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (-1 : ℤ) = 1 := by
      apply Multiplicative.ext
      simp
    rw [pow_two, ← h1]
    exact Set.mul_mem_mul hmem1 hmem_neg1
  have hdvd2 : walkPeriod μ ∣ 2 := walkPeriod_dvd_of_mem_walkReturnTimes hret2
  have h2dvd : 2 ∣ walkPeriod μ := by
    rw [walkPeriod_def]
    refine Nat.dvd_setGcd_iff.mpr fun n hn ↦ ?_
    have h1n : (1 : Multiplicative ℤ) ∈ _ :=
      (mem_pow_atomSupport_iff n (1 : Multiplicative ℤ)).mpr hn.2
    rw [hsupp] at h1n
    have hdiv := simpleSymmetricWalkInt_pow_parity n 1 h1n
    rw [toAdd_one, zero_sub, dvd_neg] at hdiv
    exact Int.natCast_dvd_natCast.mp hdiv
  have hper : walkPeriod μ = 2 := Nat.dvd_antisymm hdvd2 h2dvd
  have hidx : (walkKernelSubgroup μ hirr).index = 2 :=
    (index_walkKernelSubgroup hirr).trans hper
  have hnt : Nontrivial (walkKernelSubgroup μ hirr) := by
    have hmem1 : Multiplicative.ofAdd (1 : ℤ) ∈ atomSupport μ := by simp [hsupp]
    have h2mem : Multiplicative.ofAdd (2 : ℤ) ∈ walkKernelSubgroup μ hirr := by
      have hpow2 : (Multiplicative.ofAdd (1 : ℤ)) ^ 2 = Multiplicative.ofAdd (2 : ℤ) := by
        apply Multiplicative.ext
        simp [toAdd_pow]
      have hmem_pow : Multiplicative.ofAdd (2 : ℤ) ∈ (atomSupport μ) ^ walkPeriod μ := by
        rw [hper, ← hpow2]
        exact Set.pow_mem_pow hmem1
      exact pow_atomSupport_walkPeriod_subset_walkKernelSubgroup hirr hmem_pow
    refine ⟨⟨⟨1, (walkKernelSubgroup μ hirr).one_mem⟩,
      ⟨Multiplicative.ofAdd 2, h2mem⟩, ?_⟩⟩
    intro heq
    have hval : (1 : Multiplicative ℤ) = Multiplicative.ofAdd 2 := congrArg Subtype.val heq
    have hadd := congrArg Multiplicative.toAdd hval
    simp at hadd
  have hker_per : walkPeriod (walkKernelMeasure μ hirr) = 1 :=
    isAperiodicWalk_def.mp (isAperiodicWalk_walkKernelMeasure hirr)
  exact ⟨μ, hirr, rfl, hprob, hper, hidx, hnt, hker_per⟩

end Witness

end Papers.arxiv_2209_00319
