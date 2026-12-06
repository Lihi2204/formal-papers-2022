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

public import PaperLib.Probability.MarkovChain.RatioLimit
public import Papers.arxiv_2209_00319.SpectralRadius

/-!
# Ratio Limit Theorem for Irreducible Aperiodic Random Walks on Groups

This module formalizes Section 3 (`RWold-2026-02-02.tex:419-579`, Theorem 1 and the Section 3
Remark) of Wolfgang Woess's note on random walks on countable discrete groups
(`arXiv:2209.00319v2`):
* the group-walk bridge identifying `walkReturnTimes μ` with the uniform diagonal
  `strongReturnTimes` of `multiplicativeWalk μ` for every finite measure `μ` on a countable
  discrete group, and hence showing that `IsAperiodicWalk μ` is equivalent to
  `(multiplicativeWalk μ).IsStronglyAperiodic`;
* Theorem 1: for an irreducible aperiodic probability walk `μ` on a
  countable discrete group `Γ`, the ratio
  `((mconvolutionPower μ (n + 1)) {x}).toReal / ((mconvolutionPower μ n) {x}).toReal`
  converges to `walkSpectralRadius μ` for every `x : Γ`;
* Remark: the countable-state Markov chain ratio limit theorem for
  irreducible strongly aperiodic Markov kernels (`rmk_nogroups`);
* concrete `[Nontrivial]` witnesses on `Multiplicative ℤ`: the lazy nearest-neighbor walk
  (`exists_nontrivial_lazyWalkInt_thm_ratio`) and the period-2 simple symmetric walk showing
  sharpness of the aperiodicity hypothesis (`exists_nontrivial_simpleWalkInt_not_tendsto_ratio`).

## Main declarations

* `Papers.arxiv_2209_00319.walkReturnTimes_eq_strongReturnTimes`,
  `Papers.arxiv_2209_00319.isAperiodicWalk_iff_isStronglyAperiodic`.
* `Papers.arxiv_2209_00319.IsAperiodicWalk.tendsto_div_mconvolutionPower`.
* `Papers.arxiv_2209_00319.rmk_nogroups`.
* `Papers.arxiv_2209_00319.exists_nontrivial_lazyWalkInt_thm_ratio`,
  `Papers.arxiv_2209_00319.exists_nontrivial_simpleWalkInt_not_tendsto_ratio`.

## Source correspondence

* `RWold-2026-02-02.tex` (`arXiv:2209.00319v2`):
  * Theorem 1 (`RWold-2026-02-02.tex:419-425`): `IsAperiodicWalk.tendsto_div_mconvolutionPower`
    (via `walkReturnTimes_eq_strongReturnTimes` and `isAperiodicWalk_iff_isStronglyAperiodic`).
  * Section 3 Remark (`RWold-2026-02-02.tex:567-579`): `rmk_nogroups`.

## Formalization Notes

* Both Theorem 1 (`IsAperiodicWalk.tendsto_div_mconvolutionPower`) and the Section 3 Remark
  (`rmk_nogroups`) invoke the general countable-state Markov-chain Kingman–Orey–Gerl ratio limit
  theorem `ProbabilityTheory.Kernel.IsStronglyAperiodic.tendsto_div_pow_apply_singleton` proved
  under standard Lean axioms in `PaperLib.Probability.MarkovChain.RatioLimit` (using
  `isAperiodicWalk_iff_isStronglyAperiodic` to show that group-walk aperiodicity implies strong
  aperiodicity of `multiplicativeWalk μ`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2209_00319

/-! ### Strong aperiodicity bridge and ratio limit theorem -/

section RatioLimit

variable {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

/-- For a finite measure `μ` on a countable discrete group, the positive return times of the walk
at `1` coincide with the strong return times of the left-invariant kernel `multiplicativeWalk μ`. -/
theorem walkReturnTimes_eq_strongReturnTimes (μ : Measure Γ) [IsFiniteMeasure μ] :
    walkReturnTimes μ = (multiplicativeWalk μ).strongReturnTimes := by
  have hinf : ∀ n : ℕ,
      (⨅ x : Γ, ((multiplicativeWalk μ ^ n) x {x}).toReal) =
        ((mconvolutionPower μ n) {1}).toReal := fun n ↦ by
    simp_rw [multiplicativeWalk_pow_apply_singleton_self]
    exact ciInf_const
  ext n
  rw [mem_walkReturnTimes, Kernel.mem_strongReturnTimes_iff, hinf n,
    toReal_mconvolutionPower_pos_iff]

/-- For a finite measure `μ` on a countable discrete group, walk aperiodicity is equivalent to
strong aperiodicity of the left-invariant random walk kernel `multiplicativeWalk μ`. -/
theorem isAperiodicWalk_iff_isStronglyAperiodic {μ : Measure Γ} [IsFiniteMeasure μ] :
    IsAperiodicWalk μ ↔ (multiplicativeWalk μ).IsStronglyAperiodic := by
  rw [isAperiodicWalk_def, walkPeriod_def, Kernel.isStronglyAperiodic_iff,
    walkReturnTimes_eq_strongReturnTimes μ]

/-- For an irreducible aperiodic probability walk `μ` on a countable discrete group `Γ`, the
consecutive mass ratios `((mconvolutionPower μ (n + 1)) {x}).toReal /
((mconvolutionPower μ n) {x}).toReal` converge to `walkSpectralRadius μ` for every `x : Γ`. -/
theorem IsAperiodicWalk.tendsto_div_mconvolutionPower {μ : Measure Γ} [IsProbabilityMeasure μ]
    (ha : IsAperiodicWalk μ) (hirr : IsIrreducibleWalk μ) (x : Γ) :
    Tendsto (fun n : ℕ ↦
      ((mconvolutionPower μ (n + 1)) {x}).toReal / ((mconvolutionPower μ n) {x}).toReal)
      atTop (𝓝 (walkSpectralRadius μ)) := by
  have hirr_ker : (multiplicativeWalk μ).IsIrreducible Measure.count :=
    isIrreducibleWalk_iff_isIrreducible_count.mp hirr
  have ha_ker : (multiplicativeWalk μ).IsStronglyAperiodic :=
    isAperiodicWalk_iff_isStronglyAperiodic.mp ha
  have hfun :
      (fun n : ℕ ↦
        ((mconvolutionPower μ (n + 1)) {x}).toReal / ((mconvolutionPower μ n) {x}).toReal) =
        (fun n : ℕ ↦
          (((multiplicativeWalk μ) ^ (n + 1)) 1 {x}).toReal /
            (((multiplicativeWalk μ) ^ n) 1 {x}).toReal) := by
    ext n
    simp only [multiplicativeWalk_pow_apply_singleton, inv_one, one_mul]
  rw [hfun, walkSpectralRadius_def]
  exact Kernel.IsStronglyAperiodic.tendsto_div_pow_apply_singleton ha_ker 1 x

end RatioLimit

/-! ### General countable Markov chains -/

section NoGroupsRemark

/-- Countable-state Markov chain ratio limit theorem without group structure: if `κ` is an
irreducible, strongly aperiodic Markov transition kernel on a space `S` with measurable
singletons (automatically countable by irreducibility), then
`((κ ^ (n + 1)) x {y}).toReal / ((κ ^ n) x {y}).toReal` converges to `κ.spectralRadius x` for
all `x, y : S`. -/
theorem rmk_nogroups {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    {κ : Kernel S S} [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    (hκ : κ.IsStronglyAperiodic) (x y : S) :
    Tendsto (fun n : ℕ ↦ ((κ ^ (n + 1)) x {y}).toReal / ((κ ^ n) x {y}).toReal)
      atTop (𝓝 (κ.spectralRadius x)) :=
  hκ.tendsto_div_pow_apply_singleton x y

end NoGroupsRemark

/-! ### Concrete `[Nontrivial]` positive and sharpness witnesses -/

section Witnesses

private lemma simpleWalkInt_pow_parity (n : ℕ) (x : Multiplicative ℤ)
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

/-- Concrete `[Nontrivial]` positive witness: the lazy nearest-neighbor walk on
`Multiplicative ℤ` with step law `(1 / 2) • δ₁ + (1 / 4) • δ_{ofAdd 1} + (1 / 4) • δ_{ofAdd (-1)}`
is irreducible and aperiodic, its left-invariant kernel is strongly aperiodic, and its step mass
ratios converge to `walkSpectralRadius μ` at every group element. -/
theorem exists_nontrivial_lazyWalkInt_thm_ratio :
    ∃ (μ : Measure (Multiplicative ℤ)),
      μ = (1 / 2 : ℝ≥0∞) • Measure.dirac 1 +
          (1 / 4 : ℝ≥0∞) • Measure.dirac (Multiplicative.ofAdd 1) +
          (1 / 4 : ℝ≥0∞) • Measure.dirac (Multiplicative.ofAdd (-1)) ∧
      Nontrivial (Multiplicative ℤ) ∧
      IsProbabilityMeasure μ ∧
      IsIrreducibleWalk μ ∧
      IsAperiodicWalk μ ∧
      (multiplicativeWalk μ).IsStronglyAperiodic ∧
      (∀ x : Multiplicative ℤ,
        Tendsto (fun n : ℕ ↦
          ((mconvolutionPower μ (n + 1)) {x}).toReal / ((mconvolutionPower μ n) {x}).toReal)
          atTop (𝓝 (walkSpectralRadius μ))) := by
  have hmsc : MeasurableSingletonClass (Multiplicative ℤ) :=
    inferInstanceAs (MeasurableSingletonClass ℤ)
  have hcnt : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  obtain ⟨μ, hμ, hnt, hprob, hirr, ha, _⟩ := exists_nontrivial_lazyWalkInt_lem_roots
  exact ⟨μ, hμ, hnt, hprob, hirr, ha,
    isAperiodicWalk_iff_isStronglyAperiodic.mp ha,
    ha.tendsto_div_mconvolutionPower hirr⟩

/-- Concrete `[Nontrivial]` sharpness witness: the simple symmetric walk
`(1 / 2) • δ_{ofAdd 1} + (1 / 2) • δ_{ofAdd (-1)}` on `Multiplicative ℤ` is irreducible with
`walkPeriod μ = 2` and `0 < walkSpectralRadius μ`, yet is not aperiodic, has positive return mass
at `1` at every even step `2 * k` and zero return mass at every odd step `2 * k + 1` (so the
genuine even-index return mass ratios vanish), and fails ratio-limit convergence to
`walkSpectralRadius μ`. -/
theorem exists_nontrivial_simpleWalkInt_not_tendsto_ratio :
    ∃ (μ : Measure (Multiplicative ℤ)),
      μ = (1 / 2 : ℝ≥0∞) • Measure.dirac (Multiplicative.ofAdd 1) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac (Multiplicative.ofAdd (-1)) ∧
      Nontrivial (Multiplicative ℤ) ∧
      IsProbabilityMeasure μ ∧
      IsIrreducibleWalk μ ∧
      walkPeriod μ = 2 ∧
      ¬ IsAperiodicWalk μ ∧
      0 < walkSpectralRadius μ ∧
      (∀ k : ℕ,
        0 < ((mconvolutionPower μ (2 * k)) {1}).toReal ∧
        ((mconvolutionPower μ (2 * k + 1)) {1}).toReal = 0 ∧
        ((mconvolutionPower μ (2 * k + 1)) {1}).toReal /
          ((mconvolutionPower μ (2 * k)) {1}).toReal = 0) ∧
      ¬ Tendsto (fun n : ℕ ↦
          ((mconvolutionPower μ (n + 1)) {1}).toReal / ((mconvolutionPower μ n) {1}).toReal)
        atTop (𝓝 (walkSpectralRadius μ)) := by
  have hmsc : MeasurableSingletonClass (Multiplicative ℤ) :=
    inferInstanceAs (MeasurableSingletonClass ℤ)
  have hcnt : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  let μ : Measure (Multiplicative ℤ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (Multiplicative.ofAdd 1) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (Multiplicative.ofAdd (-1))
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1
  have hsupp : atomSupport μ = {Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)} := by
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
      refine ⟨m, by omega, ?_⟩
      have hpow : (Multiplicative.ofAdd (1 : ℤ)) ^ m = x := by
        apply Multiplicative.ext
        rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ← hm]
      exact hpow ▸ Set.pow_mem_pow hmem1
  have hdvd_ret : ∀ n : ℕ, 0 < (mconvolutionPower μ n) {1} → 2 ∣ n := fun n hn ↦ by
    have h1n : (1 : Multiplicative ℤ) ∈ _ := (mem_pow_atomSupport_iff n 1).mpr hn
    rw [hsupp] at h1n
    have hdiv := simpleWalkInt_pow_parity n 1 h1n
    rw [toAdd_one, zero_sub, dvd_neg] at hdiv
    exact Int.natCast_dvd_natCast.mp hdiv
  have hret2 : 2 ∈ walkReturnTimes μ := by
    refine mem_walkReturnTimes.mpr ⟨by omega, (mem_pow_atomSupport_iff 2 1).mp ?_⟩
    have hmem1 : Multiplicative.ofAdd (1 : ℤ) ∈ atomSupport μ := by simp [hsupp]
    have hmem_neg1 : Multiplicative.ofAdd (-1 : ℤ) ∈ atomSupport μ := by simp [hsupp]
    have h1 : Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (-1 : ℤ) = 1 := by
      apply Multiplicative.ext
      simp
    rw [pow_two, ← h1]
    exact Set.mul_mem_mul hmem1 hmem_neg1
  have hper : walkPeriod μ = 2 := by
    have hdvd2 : walkPeriod μ ∣ 2 := walkPeriod_dvd_of_mem_walkReturnTimes hret2
    have h2dvd : 2 ∣ walkPeriod μ := by
      rw [walkPeriod_def]
      exact Nat.dvd_setGcd_iff.mpr fun n hn ↦ hdvd_ret n hn.2
    exact Nat.dvd_antisymm hdvd2 h2dvd
  have hna : ¬ IsAperiodicWalk μ := by
    rw [isAperiodicWalk_def, hper]
    decide
  have hrho_pos : 0 < walkSpectralRadius μ := walkSpectralRadius_pos hirr
  have heven_pos : ∀ k : ℕ, 0 < ((mconvolutionPower μ (2 * k)) {1}).toReal := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have h2pos : 0 < ((mconvolutionPower μ 2) {1}).toReal :=
        (toReal_mconvolutionPower_pos_iff μ 2 {1}).mpr (mem_walkReturnTimes.mp hret2).2
      have hmul := toReal_mul_le_toReal_mconvolutionPower_add μ (2 * k) 2 1 1
      rw [mul_one, show 2 * k + 2 = 2 * (k + 1) by omega] at hmul
      exact lt_of_lt_of_le (mul_pos ih h2pos) hmul
  have hodd_zero : ∀ k : ℕ, ((mconvolutionPower μ (2 * k + 1)) {1}).toReal = 0 := by
    intro k
    have h0 : (mconvolutionPower μ (2 * k + 1)) {1} = 0 := by
      by_contra hne
      have hdvd : 2 ∣ 2 * k + 1 := hdvd_ret (2 * k + 1) (pos_iff_ne_zero.mpr hne)
      omega
    rw [h0, ENNReal.toReal_zero]
  have heven_ratio : ∀ k : ℕ,
      ((mconvolutionPower μ (2 * k + 1)) {1}).toReal /
        ((mconvolutionPower μ (2 * k)) {1}).toReal = 0 := fun k ↦ by
    rw [hodd_zero k, zero_div]
  have hparity : ∀ k : ℕ,
      0 < ((mconvolutionPower μ (2 * k)) {1}).toReal ∧
      ((mconvolutionPower μ (2 * k + 1)) {1}).toReal = 0 ∧
      ((mconvolutionPower μ (2 * k + 1)) {1}).toReal /
        ((mconvolutionPower μ (2 * k)) {1}).toReal = 0 :=
    fun k ↦ ⟨heven_pos k, hodd_zero k, heven_ratio k⟩
  have hnt : Nontrivial (Multiplicative ℤ) := inferInstance
  refine ⟨μ, rfl, hnt, hprob, hirr, hper, hna, hrho_pos, hparity, fun htend ↦ ?_⟩
  have hsub : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have htend_even := htend.comp hsub
  simp only [Function.comp_def, heven_ratio] at htend_even
  exact hrho_pos.ne' (tendsto_const_nhds_iff.mp htend_even).symm

end Witnesses

end Papers.arxiv_2209_00319
