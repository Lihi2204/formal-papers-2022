module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Infanger, Peter W. Glynn, "On
   Convergence of a Truncation Scheme for Approximating Stationary Distributions of Continuous
   State Space Markov Chains and Processes", arXiv:2206.11738, https://arxiv.org/abs/2206.11738.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11738.ExcursionUniqueness

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Strong-Minorization Truncation Convergence (Section 2)

Formalization of Section 2 of Alex Infanger and Peter W. Glynn, *On Convergence of a Truncation
Scheme for Approximating Stationary Distributions of Continuous State Space Markov Chains and
Processes* (`arXiv:2206.11738`): truncated excursion measures, regeneration/exit mass balance,
Theorem 1 (`thm-1`), Theorem 2 (`thm::generalized-fixed-distribution-convergence`), and Remark 1
(countable irreducible chains).

## Main declarations

- `Papers.arxiv_2206_11738.truncExcursionMeasure`: Truncated pre-regeneration excursion measure
  $\sum_{k=0}^\infty K_A^k \xi$ for `K_A = truncSplitSubKernel P hC hA lam φ hmin`.
- `Papers.arxiv_2206_11738.truncRegenProb`, `Papers.arxiv_2206_11738.truncExitProb`,
  `Papers.arxiv_2206_11738.truncRegenProb_add_truncExitProb`: Regeneration and exit probabilities
  before exiting $A$ and their exact mass balance.
- `Papers.arxiv_2206_11738.tendsto_truncRegenProb_one`,
  `Papers.arxiv_2206_11738.tendsto_truncExitProb_zero`: Convergence along a truncation sequence.
- `Papers.arxiv_2206_11738.truncAugKernel_comp_truncExcursionMeasure`: Exact invariance balance
  for `truncAugKernel P hA ν` acting on `truncExcursionMeasure`.
- `Papers.arxiv_2206_11738.lintegral_splitExcursion_le`: Upper bound on the $r$-reward of the
  untruncated pre-regeneration excursion from an arbitrary probability measure $\nu$.
- `Papers.arxiv_2206_11738.theorem_1_strong_minorization_phi_truncation`: Theorem 1 (`thm-1`).
- `Papers.arxiv_2206_11738.theorem_2_generalized_fixed_distribution_convergence`: Theorem 2
  (`thm::generalized-fixed-distribution-convergence`).
- `Papers.arxiv_2206_11738.remark_1_countable_irreducible`: Remark 1 (countable irreducible
  Markov chains satisfy Assumption A1).
-/

public section

namespace Papers.arxiv_2206_11738

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

universe u

variable {S : Type u} [MeasurableSpace S]

/-! ### Private Helpers -/

private lemma ennreal_tsum_eq_zero_add (f : ℕ → ℝ≥0∞) :
    (∑' j : ℕ, f j) = f 0 + ∑' j : ℕ, f (j + 1) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine le_antisymm (iSup_le fun N ↦ ?_) (iSup_le fun N ↦ ?_)
  · cases N with
    | zero => simp
    | succ N =>
      rw [Finset.sum_range_succ', add_comm]
      exact le_iSup (fun m ↦ f 0 + ∑ i ∈ Finset.range m, f (i + 1)) N
  · rw [add_comm, ← Finset.sum_range_succ' f N]
    exact le_iSup (fun m ↦ ∑ i ∈ Finset.range m, f i) (N + 1)

private lemma finset_sum_iSup_of_monotone {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ≥0∞) (hf : ∀ i ∈ s, Monotone (f i)) :
    (∑ i ∈ s, ⨆ n, f i n) = ⨆ n, ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
    have hfa : Monotone (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Monotone fun n ↦ ∑ i ∈ s, f i n := fun m n hmn ↦
      Finset.sum_le_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) hmn
    refine le_antisymm ?_ ?_
    · rw [ENNReal.iSup_add]
      refine iSup_le fun m ↦ ?_
      rw [ENNReal.add_iSup]
      refine iSup_le fun n ↦ ?_
      set N := max m n
      calc f a m + ∑ i ∈ s, f i n ≤ f a N + ∑ i ∈ s, f i N :=
            add_le_add (hfa (le_max_left m n)) (hfs (le_max_right m n))
        _ = ∑ i ∈ insert a s, f i N := (Finset.sum_insert (f := fun i ↦ f i N) ha).symm
        _ ≤ ⨆ k, ∑ i ∈ insert a s, f i k := le_iSup (fun k ↦ ∑ i ∈ insert a s, f i k) N
    · refine iSup_le fun n ↦ ?_
      rw [Finset.sum_insert ha]
      exact add_le_add (le_iSup (f a) n) (le_iSup (fun k ↦ ∑ i ∈ s, f i k) n)

private lemma lintegral_finset_sum_meas {ι : Type*} (s : Finset ι) {f : ι → S → ℝ≥0∞}
    (hf : ∀ i ∈ s, Measurable (f i)) (μ : Measure S) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    rw [lintegral_add_left (hf a (Finset.mem_cons_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private lemma iSup_lintegral_measure_eq {μseq : ℕ → Measure S} {μ : Measure S}
    (hmono : Monotone μseq)
    (hsup : ∀ ⦃B : Set S⦄, MeasurableSet B → (⨆ n, μseq n B) = μ B)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    (⨆ n, ∫⁻ y, f y ∂(μseq n)) = ∫⁻ y, f y ∂μ := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ lintegral_mono' (Measure.le_iff.mpr fun B hB ↦ ?_) le_rfl
    rw [← hsup hB]; exact le_iSup (fun m ↦ μseq m B) n
  · have h_simple : ∀ (s : SimpleFunc S ℝ≥0∞),
        ∫⁻ y, s y ∂μ ≤ ⨆ n, ∫⁻ y, s y ∂(μseq n) := by
      intro s
      rw [SimpleFunc.lintegral_eq_lintegral]
      simp_rw [SimpleFunc.lintegral_eq_lintegral]
      change ∑ c ∈ s.range, c * μ (s ⁻¹' {c}) ≤
        ⨆ n, ∑ c ∈ s.range, c * μseq n (s ⁻¹' {c})
      have heq1 : ∑ c ∈ s.range, c * μ (s ⁻¹' {c}) =
          ∑ c ∈ s.range, ⨆ n, c * μseq n (s ⁻¹' {c}) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← hsup (s.measurableSet_fiber c), ENNReal.mul_iSup]
      rw [heq1, finset_sum_iSup_of_monotone]
      intro c _ m n hmn
      dsimp only
      gcongr
      exact hmono hmn
    have heapprox : (fun y ↦ ⨆ m, SimpleFunc.eapprox f m y) = f := by
      funext y; exact SimpleFunc.iSup_eapprox_apply hf y
    conv_lhs => rw [← heapprox]
    rw [lintegral_iSup (fun m ↦ (SimpleFunc.eapprox f m).measurable)
      (SimpleFunc.monotone_eapprox f)]
    refine iSup_le fun m ↦ (h_simple (SimpleFunc.eapprox f m)).trans ?_
    refine iSup_mono fun n ↦ lintegral_mono fun y ↦ ?_
    rw [← SimpleFunc.iSup_eapprox_apply hf y]
    exact le_iSup (fun j ↦ SimpleFunc.eapprox f j y) m

private lemma truncSplitSubKernel_apply_add (P : Kernel S S) {C A : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A) (hCA : C ⊆ A)
    {lam : ℝ} {φ ν : Measure S} (hmin : IsSmallSetDoeblinMinorized P C lam φ)
    (hφC : φ Cᶜ = 0) {x : S} (hx : x ∈ A) {B : Set S} :
    truncAugKernel P hA ν x B =
      truncSplitSubKernel P hC hA lam φ hmin x B +
        C.indicator (fun _ ↦ ENNReal.ofReal lam * φ B) x +
        P x Aᶜ * ν B := by
  have h := congrArg (fun m : Measure S ↦ m B)
    (truncSplitSubKernel_add_eq P hC hA hCA hmin hφC (ν := ν) hx).symm
  rw [add_apply, add_apply, smul_apply, smul_eq_mul] at h
  rw [h]
  congr 2
  by_cases hxC : x ∈ C
  · rw [indicator_of_mem hxC, indicator_of_mem hxC, smul_apply, smul_eq_mul]
  · rw [indicator_of_notMem hxC, indicator_of_notMem hxC]; rfl

private lemma truncSplitSubKernel_apply_compl (P : Kernel S S) {C A : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A)
    {lam : ℝ} {φ : Measure S} (hmin : IsSmallSetDoeblinMinorized P C lam φ) (x : S) :
    truncSplitSubKernel P hC hA lam φ hmin x Aᶜ = 0 := by
  rw [truncSplitSubKernel_def, killedKernel_apply_set _ hA x hA.compl]
  simp

private lemma isSmallSetDoeblinMinorized_truncAugKernel (P : Kernel S S) {C A : Set S}
    (hA : MeasurableSet A) (hCA : C ⊆ A) {lam : ℝ} {φ ν : Measure S}
    (hmin : IsSmallSetDoeblinMinorized P C lam φ) (hφC : φ Cᶜ = 0) :
    IsSmallSetDoeblinMinorized (truncAugKernel P hA ν) C lam φ := by
  rw [isSmallSetDoeblinMinorized_iff]
  refine ⟨(isSmallSetDoeblinMinorized_iff.mp hmin).1, hmin.isProbabilityMeasure, fun x hx B hB ↦ ?_⟩
  have hφA : φ Aᶜ = 0 := measure_mono_null (compl_subset_compl.mpr hCA) hφC
  have hφ_inter : φ (B ∩ A) = φ B := by
    rw [← Measure.restrict_apply hB, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hφA)]
  rw [truncAugKernel_apply P hA ν x hB, ← hφ_inter]
  exact (hmin.le_apply hx (hB.inter hA)).trans le_self_add

private lemma lintegral_rewardSumUntil_firstHitTime_eq_of_notMem (P : Kernel S S)
    [IsMarkovKernel P] {C : Set S} (hC : MeasurableSet C) {r : S → ℝ} (hr : Measurable r)
    {x : S} (hx : x ∉ C) :
    ∫⁻ ω, rewardSumUntil r (firstHitTime C) ω ∂markovChainLaw (Measure.dirac x) P =
      ENNReal.ofReal (r x) +
        ∫⁻ y, (∫⁻ ω, rewardSumUntil r (firstHitTime C) ω
          ∂markovChainLaw (Measure.dirac y) P) ∂(P x) := by
  rw [← lintegral_rewardSumUntil_firstReturnTime_eq P hC hr x]
  have hae0 : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P, ω 0 ∉ C := by
    rw [ae_iff]
    have h0 := congrArg (fun m : Measure S ↦ m C)
      (markovChainLaw_map_eval_zero (Measure.dirac x) P)
    rw [Measure.map_apply (measurable_pi_apply 0) hC,
      Measure.dirac_apply' _ hC, indicator_of_notMem hx] at h0
    convert h0 using 2
    ext ω; simp
  refine lintegral_congr_ae ?_
  filter_upwards [hae0] with ω hω0
  simp only [rewardSumUntil_def]
  refine tsum_congr fun j ↦ ?_
  have hiff : (j : WithTop ℕ) < firstReturnTime C ω ↔ (j : WithTop ℕ) < firstHitTime C ω := by
    rw [coe_lt_firstReturnTime_iff, coe_lt_firstHitTime_iff]
    constructor
    · intro h i hi
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact hω0
      · exact h i hpos hi
    · intro h i _ hi; exact h i hi
  by_cases hj : (j : WithTop ℕ) < firstHitTime C ω
  · simp [hj, hiff.mpr hj]
  · simp [hj, mt hiff.mp hj]

private lemma splitSubKernel_apply_univ_of_mem' (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} (hC : MeasurableSet C) {lam : ℝ} (hlam : 0 < lam) {φ : Measure S}
    (hmin : IsSmallSetDoeblinMinorized P C lam φ) {x : S} (hx : x ∈ C) :
    splitSubKernel P hC lam φ hmin x univ = ENNReal.ofReal (1 - lam) := by
  have := hmin.isProbabilityMeasure
  have hlam1 : lam ≤ 1 := hmin.eps_le_one ⟨x, hx⟩
  have hadd := congrArg (fun m : Measure S ↦ m univ) (splitSubKernel_add_eq P hC hmin x).symm
  rw [add_apply, indicator_of_mem hx, smul_apply, smul_eq_mul, measure_univ (μ := P x),
    measure_univ (μ := φ), mul_one] at hadd
  have h1 : ENNReal.ofReal (1 - lam) + ENNReal.ofReal lam = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hlam1) hlam.le, sub_add_cancel, ENNReal.ofReal_one]
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (hadd.symm.trans h1.symm)

/-! ### Truncated Excursion Measure and Mass-Balance Identities -/

/-- **Truncated pre-regeneration excursion measure**
$\mu_{A,\xi}(\cdot) = \sum_{k=0}^\infty (K_A^k \xi)(\cdot)$ for
`K_A = truncSplitSubKernel P hC hA lam φ hmin`, representing
$E_\xi \sum_{j=0}^{(\tau \wedge T_A) - 1} I(X_j \in \cdot)$. -/
noncomputable def truncExcursionMeasure (P : Kernel S S) {C A : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A) (lam : ℝ) (φ : Measure S)
    (hmin : IsSmallSetDoeblinMinorized P C lam φ) (ξ : Measure S) : Measure S :=
  Measure.sum fun k : ℕ ↦ ((truncSplitSubKernel P hC hA lam φ hmin) ^ k : Kernel S S) ∘ₘ ξ

/-- Definitional unfolding of `truncExcursionMeasure`. -/
theorem truncExcursionMeasure_def (P : Kernel S S) {C A : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A) (lam : ℝ) (φ : Measure S)
    (hmin : IsSmallSetDoeblinMinorized P C lam φ) (ξ : Measure S) :
    truncExcursionMeasure P hC hA lam φ hmin ξ =
      Measure.sum fun k : ℕ ↦ ((truncSplitSubKernel P hC hA lam φ hmin) ^ k : Kernel S S) ∘ₘ ξ :=
  by rfl

/-- Evaluation of `truncExcursionMeasure` on a measurable set. -/
theorem truncExcursionMeasure_apply (P : Kernel S S) {C A : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A) {lam : ℝ} {φ : Measure S}
    (hmin : IsSmallSetDoeblinMinorized P C lam φ) (ξ : Measure S)
    {B : Set S} (hB : MeasurableSet B) :
    truncExcursionMeasure P hC hA lam φ hmin ξ B =
      ∑' k : ℕ, (((truncSplitSubKernel P hC hA lam φ hmin) ^ k : Kernel S S) ∘ₘ ξ) B := by
  rw [truncExcursionMeasure_def, Measure.sum_apply _ hB]

/-- Upper bound `truncExcursionMeasure ≤ ∑ k, (splitSubKernel ^ k) ∘ₘ ξ`. -/
theorem truncExcursionMeasure_le (P : Kernel S S) [IsMarkovKernel P] {C A : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A) {lam : ℝ} {φ : Measure S}
    (hmin : IsSmallSetDoeblinMinorized P C lam φ) (ξ : Measure S) :
    truncExcursionMeasure P hC hA lam φ hmin ξ ≤
      Measure.sum fun k : ℕ ↦ ((splitSubKernel P hC lam φ hmin) ^ k : Kernel S S) ∘ₘ ξ := by
  have := isFiniteKernel_splitSubKernel P hC hmin
  have := isFiniteKernel_truncSplitSubKernel P hC hA hmin
  refine Measure.le_iff.mpr fun B hB ↦ ?_
  rw [truncExcursionMeasure_apply P hC hA hmin ξ hB, Measure.sum_apply _ hB]
  exact tsum_le_tsum fun k ↦
    kernel_pow_comp_mono (truncSplitSubKernel_le_splitSubKernel P hC hA hmin) le_rfl k B

/-- Monotonicity of `truncExcursionMeasure` in the truncation set `A`. -/
theorem truncExcursionMeasure_mono (P : Kernel S S) [IsMarkovKernel P] {C A B : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B)
    {lam : ℝ} {φ : Measure S} (hmin : IsSmallSetDoeblinMinorized P C lam φ) (ξ : Measure S) :
    truncExcursionMeasure P hC hA lam φ hmin ξ ≤
      truncExcursionMeasure P hC hB lam φ hmin ξ := by
  have := isFiniteKernel_truncSplitSubKernel P hC hA hmin
  have := isFiniteKernel_truncSplitSubKernel P hC hB hmin
  refine Measure.le_iff.mpr fun E hE ↦ ?_
  rw [truncExcursionMeasure_apply P hC hA hmin ξ hE, truncExcursionMeasure_apply P hC hB hmin ξ hE]
  exact tsum_le_tsum fun k ↦
    kernel_pow_comp_mono (truncSplitSubKernel_mono P hC hA hB hAB hmin) le_rfl k E

/-- When `ξ Aᶜ = 0`, `truncExcursionMeasure` is supported on `A`. -/
theorem truncExcursionMeasure_compl_eq_zero (P : Kernel S S) [IsMarkovKernel P] {C A : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A) {lam : ℝ} {φ : Measure S}
    (hmin : IsSmallSetDoeblinMinorized P C lam φ) {ξ : Measure S} (hξA : ξ Aᶜ = 0) :
    truncExcursionMeasure P hC hA lam φ hmin ξ Aᶜ = 0 := by
  have := isFiniteKernel_truncSplitSubKernel P hC hA hmin
  rw [truncExcursionMeasure_apply P hC hA hmin ξ hA.compl]
  refine tsum_eq_zero_iff.mpr fun k ↦ ?_
  cases k with
  | zero => simpa [pow_zero, Kernel.one_def] using hξA
  | succ k =>
    rw [kernel_pow_succ_eq', ← Measure.comp_assoc,
      Measure.bind_apply hA.compl (truncSplitSubKernel P hC hA lam φ hmin).aemeasurable]
    simp [truncSplitSubKernel_apply_compl P hC hA hmin]

/-- Monotone convergence of `truncExcursionMeasure` on measurable sets along a truncation
sequence `A n ↑ univ`. -/
theorem iSup_truncExcursionMeasure_apply (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} {A : ℕ → Set S} (hC : MeasurableSet C) (hA : IsTruncationSeq C A)
    {lam : ℝ} {φ : Measure S} (hmin : IsSmallSetDoeblinMinorized P C lam φ) (ξ : Measure S)
    {B : Set S} (hB : MeasurableSet B) :
    (⨆ n, truncExcursionMeasure P hC (hA.measurableSet n) lam φ hmin ξ B) =
      (Measure.sum fun k : ℕ ↦ ((splitSubKernel P hC lam φ hmin) ^ k : Kernel S S) ∘ₘ ξ) B := by
  have := isFiniteKernel_splitSubKernel P hC hmin
  have hfin : ∀ n, IsSFiniteKernel (truncSplitSubKernel P hC (hA.measurableSet n) lam φ hmin) :=
    fun n ↦ have := isFiniteKernel_truncSplitSubKernel P hC (hA.measurableSet n) hmin; inferInstance
  have hterm : ∀ k : ℕ,
      (⨆ n, (((truncSplitSubKernel P hC (hA.measurableSet n) lam φ hmin) ^ k : Kernel S S) ∘ₘ ξ) B)
        = (((splitSubKernel P hC lam φ hmin) ^ k : Kernel S S) ∘ₘ ξ) B := by
    intro k
    simp_rw [Measure.bind_apply hB
      ((truncSplitSubKernel P hC (hA.measurableSet _) lam φ hmin) ^ k).aemeasurable]
    rw [Measure.bind_apply hB ((splitSubKernel P hC lam φ hmin) ^ k).aemeasurable]
    have hmeas : ∀ n, Measurable fun x : S ↦
        ((truncSplitSubKernel P hC (hA.measurableSet n) lam φ hmin) ^ k : Kernel S S) x B :=
      fun n ↦ ((truncSplitSubKernel P hC (hA.measurableSet n) lam φ hmin) ^ k).measurable_coe hB
    have hmono : Monotone fun n (x : S) ↦
        ((truncSplitSubKernel P hC (hA.measurableSet n) lam φ hmin) ^ k : Kernel S S) x B :=
      fun m n hmn x ↦
        kernel_pow_mono (truncSplitSubKernel_mono P hC (hA.measurableSet m)
          (hA.measurableSet n) (hA.mono hmn) hmin) k x B
    rw [← lintegral_iSup hmeas hmono]
    refine lintegral_congr fun x ↦ ?_
    exact iSup_kernel_pow_apply_eq
      (fun n y ↦ truncSplitSubKernel_mono P hC (hA.measurableSet n) (hA.measurableSet (n + 1))
        (hA.mono (Nat.le_succ n)) hmin y)
      (fun y E hE ↦ iSup_truncSplitSubKernel_apply_eq P hC hA hmin y hE) k x hB
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ truncExcursionMeasure_le P hC (hA.measurableSet n) hmin ξ B
  · rw [Measure.sum_apply _ hB, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ ?_
    have heq : ∑ k ∈ Finset.range N, (((splitSubKernel P hC lam φ hmin) ^ k : Kernel S S) ∘ₘ ξ) B =
        ∑ k ∈ Finset.range N,
          ⨆ n, (((truncSplitSubKernel P hC (hA.measurableSet n) lam φ hmin) ^ k : Kernel S S)
            ∘ₘ ξ) B :=
      Finset.sum_congr rfl fun k _ ↦ (hterm k).symm
    rw [heq, finset_sum_iSup_of_monotone]
    · refine iSup_mono fun n ↦ ?_
      rw [truncExcursionMeasure_apply P hC (hA.measurableSet n) hmin ξ hB]
      exact sum_le_tsum (Finset.range N)
    · intro k _ m n hmn
      exact kernel_pow_comp_mono
        (truncSplitSubKernel_mono P hC (hA.measurableSet m) (hA.measurableSet n)
          (hA.mono hmn) hmin) le_rfl k B

/-- Monotone convergence of `lintegral` with respect to `truncExcursionMeasure` along a truncation
sequence `A n ↑ univ`. -/
theorem iSup_lintegral_truncExcursionMeasure (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} {A : ℕ → Set S} (hC : MeasurableSet C) (hA : IsTruncationSeq C A)
    {lam : ℝ} {φ : Measure S} (hmin : IsSmallSetDoeblinMinorized P C lam φ) (ξ : Measure S)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    (⨆ n, ∫⁻ x, f x ∂(truncExcursionMeasure P hC (hA.measurableSet n) lam φ hmin ξ)) =
      ∫⁻ x, f x ∂(Measure.sum fun k : ℕ ↦ ((splitSubKernel P hC lam φ hmin) ^ k : Kernel S S) ∘ₘ ξ)
    := by
  refine iSup_lintegral_measure_eq ?_ ?_ hf
  · intro m n hmn
    exact truncExcursionMeasure_mono P hC (hA.measurableSet m) (hA.measurableSet n)
      (hA.mono hmn) hmin ξ
  · intro B hB
    exact iSup_truncExcursionMeasure_apply P hC hA hmin ξ hB

/-- Probability $P_\xi(\tau \le T_A)$ that regeneration occurs before exiting $A$. -/
noncomputable def truncRegenProb (P : Kernel S S) {C A : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A) (lam : ℝ) (φ : Measure S)
    (hmin : IsSmallSetDoeblinMinorized P C lam φ) (ξ : Measure S) : ℝ≥0∞ :=
  ENNReal.ofReal lam * truncExcursionMeasure P hC hA lam φ hmin ξ C

/-- Definitional unfolding of `truncRegenProb`. -/
theorem truncRegenProb_def (P : Kernel S S) {C A : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A) (lam : ℝ) (φ : Measure S)
    (hmin : IsSmallSetDoeblinMinorized P C lam φ) (ξ : Measure S) :
    truncRegenProb P hC hA lam φ hmin ξ =
      ENNReal.ofReal lam * truncExcursionMeasure P hC hA lam φ hmin ξ C := by rfl

/-- Probability $P_\xi(T_A < \tau)$ that the chain exits $A$ before regenerating. -/
noncomputable def truncExitProb (P : Kernel S S) {C A : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A) (lam : ℝ) (φ : Measure S)
    (hmin : IsSmallSetDoeblinMinorized P C lam φ) (ξ : Measure S) : ℝ≥0∞ :=
  ∫⁻ x, P x Aᶜ ∂(truncExcursionMeasure P hC hA lam φ hmin ξ)

/-- Definitional unfolding of `truncExitProb`. -/
theorem truncExitProb_def (P : Kernel S S) {C A : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A) (lam : ℝ) (φ : Measure S)
    (hmin : IsSmallSetDoeblinMinorized P C lam φ) (ξ : Measure S) :
    truncExitProb P hC hA lam φ hmin ξ =
      ∫⁻ x, P x Aᶜ ∂(truncExcursionMeasure P hC hA lam φ hmin ξ) := by rfl

/-- Exact mass balance `truncRegenProb + truncExitProb = ξ univ` when `C ⊆ A`, `φ Cᶜ = 0`,
`ξ Aᶜ = 0`, `[IsFiniteMeasure ξ]`, and `C` is hit almost surely. -/
theorem truncRegenProb_add_truncExitProb (P : Kernel S S) [IsMarkovKernel P]
    {C A : Set S} (hC : MeasurableSet C) (hA : MeasurableSet A) (hCA : C ⊆ A)
    {lam : ℝ} (hlam : 0 < lam) {φ : Measure S} (hmin : IsSmallSetDoeblinMinorized P C lam φ)
    (hφC : φ Cᶜ = 0) {ξ : Measure S} [IsFiniteMeasure ξ] (hξA : ξ Aᶜ = 0)
    (hhit : ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P, firstHitTime C ω < ⊤) :
    truncRegenProb P hC hA lam φ hmin ξ + truncExitProb P hC hA lam φ hmin ξ = ξ univ := by
  have := hmin.isProbabilityMeasure
  have := isMarkovKernel_truncAugKernel P hA φ
  have := isFiniteKernel_splitSubKernel P hC hmin
  have := isFiniteKernel_truncSplitSubKernel P hC hA hmin
  set KA := truncSplitSubKernel P hC hA lam φ hmin
  set K := splitSubKernel P hC lam φ hmin
  have hstep : ∀ μ : Measure S, μ Aᶜ = 0 →
      ENNReal.ofReal lam * μ C + ∫⁻ x, P x Aᶜ ∂μ + (KA ∘ₘ μ) univ = μ univ := by
    intro μ hμA
    have hm12 : Measurable fun x : S ↦ C.indicator (fun _ ↦ ENNReal.ofReal lam) x + P x Aᶜ :=
      (measurable_const.indicator hC).add (P.measurable_coe hA.compl)
    rw [Measure.bind_apply MeasurableSet.univ KA.aemeasurable, ← lintegral_indicator_const hC,
      ← lintegral_add_left (measurable_const.indicator hC), ← lintegral_add_left hm12]
    have hae : ∀ᵐ x ∂μ, x ∈ A := ae_iff.mpr hμA
    calc ∫⁻ x, (C.indicator (fun _ ↦ ENNReal.ofReal lam) x + P x Aᶜ + KA x univ) ∂μ
        = ∫⁻ _, (1 : ℝ≥0∞) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with x hx
          have hadd := truncSplitSubKernel_apply_add P hC hA hCA hmin hφC hx
            (ν := φ) (B := univ)
          rw [measure_univ (μ := truncAugKernel P hA φ x), measure_univ (μ := φ), mul_one,
            mul_one] at hadd
          calc C.indicator (fun _ ↦ ENNReal.ofReal lam) x + P x Aᶜ + KA x univ
              = KA x univ + C.indicator (fun _ ↦ ENNReal.ofReal lam) x + P x Aᶜ := by ring
            _ = 1 := hadd.symm
      _ = μ univ := by simp
  have hsupp_pow : ∀ k : ℕ, (((KA ^ k : Kernel S S) ∘ₘ ξ) Aᶜ) = 0 := by
    intro k
    cases k with
    | zero => simpa [pow_zero, Kernel.one_def] using hξA
    | succ k =>
      rw [kernel_pow_succ_eq', ← Measure.comp_assoc, Measure.bind_apply hA.compl KA.aemeasurable]
      simp [KA, truncSplitSubKernel_apply_compl P hC hA hmin]
  have htele : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, ENNReal.ofReal lam * ((KA ^ k : Kernel S S) ∘ₘ ξ) C) +
      (∑ k ∈ Finset.range N, ∫⁻ x, P x Aᶜ ∂((KA ^ k : Kernel S S) ∘ₘ ξ)) +
      ((KA ^ N : Kernel S S) ∘ₘ ξ) univ = ξ univ := by
    intro N
    induction N with
    | zero => simp [pow_zero, Kernel.one_def]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, kernel_pow_succ_eq', ← Measure.comp_assoc]
      have hN := hstep ((KA ^ N : Kernel S S) ∘ₘ ξ) (hsupp_pow N)
      calc (∑ k ∈ Finset.range N, ENNReal.ofReal lam * ((KA ^ k : Kernel S S) ∘ₘ ξ) C) +
              ENNReal.ofReal lam * ((KA ^ N : Kernel S S) ∘ₘ ξ) C +
            ((∑ k ∈ Finset.range N, ∫⁻ x, P x Aᶜ ∂((KA ^ k : Kernel S S) ∘ₘ ξ)) +
              ∫⁻ x, P x Aᶜ ∂((KA ^ N : Kernel S S) ∘ₘ ξ)) +
            (KA ∘ₘ ((KA ^ N : Kernel S S) ∘ₘ ξ)) univ
          = (∑ k ∈ Finset.range N, ENNReal.ofReal lam * ((KA ^ k : Kernel S S) ∘ₘ ξ) C) +
              (∑ k ∈ Finset.range N, ∫⁻ x, P x Aᶜ ∂((KA ^ k : Kernel S S) ∘ₘ ξ)) +
              (ENNReal.ofReal lam * ((KA ^ N : Kernel S S) ∘ₘ ξ) C +
                ∫⁻ x, P x Aᶜ ∂((KA ^ N : Kernel S S) ∘ₘ ξ) +
                (KA ∘ₘ ((KA ^ N : Kernel S S) ∘ₘ ξ)) univ) := by ring
        _ = (∑ k ∈ Finset.range N, ENNReal.ofReal lam * ((KA ^ k : Kernel S S) ∘ₘ ξ) C) +
              (∑ k ∈ Finset.range N, ∫⁻ x, P x Aᶜ ∂((KA ^ k : Kernel S S) ∘ₘ ξ)) +
              ((KA ^ N : Kernel S S) ∘ₘ ξ) univ := by rw [hN]
        _ = ξ univ := ih
  have ht_K : Tendsto (fun N : ℕ ↦ ((K ^ N : Kernel S S) ∘ₘ ξ) univ) atTop (𝓝 0) := by
    simp_rw [Measure.bind_apply MeasurableSet.univ (K ^ _).aemeasurable]
    have hzero : (0 : ℝ≥0∞) = ∫⁻ _, (0 : ℝ≥0∞) ∂ξ := by simp
    rw [hzero]
    refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞))
      (fun N ↦ (K ^ N : Kernel S S).measurable_coe MeasurableSet.univ)
      (fun N ↦ ae_of_all _ fun x ↦
        (kernel_pow_mono (splitSubKernel_le P hC hmin) N x univ).trans (by simp))
      (by simp [measure_ne_top])
      (ae_of_all _ (tendsto_splitSubKernel_pow_univ_zero P hC hlam hmin hhit))
  have ht_KA : Tendsto (fun N : ℕ ↦ ((KA ^ N : Kernel S S) ∘ₘ ξ) univ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_K (fun _ ↦ zero_le) fun N ↦
      kernel_pow_comp_mono (truncSplitSubKernel_le_splitSubKernel P hC hA hmin) le_rfl N univ
  have ht_regen : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      ENNReal.ofReal lam * ((KA ^ k : Kernel S S) ∘ₘ ξ) C) atTop
      (𝓝 (truncRegenProb P hC hA lam φ hmin ξ)) := by
    rw [truncRegenProb_def, truncExcursionMeasure_apply P hC hA hmin ξ hC, ← ENNReal.tsum_mul_left]
    exact ENNReal.tendsto_nat_tsum _
  have ht_exit : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      ∫⁻ x, P x Aᶜ ∂((KA ^ k : Kernel S S) ∘ₘ ξ)) atTop
      (𝓝 (truncExitProb P hC hA lam φ hmin ξ)) := by
    rw [truncExitProb_def, truncExcursionMeasure_def, lintegral_sum_measure]
    exact ENNReal.tendsto_nat_tsum _
  have hsum := (ht_regen.add ht_exit).add ht_KA
  have hconst : (fun N : ℕ ↦
      (∑ k ∈ Finset.range N, ENNReal.ofReal lam * ((KA ^ k : Kernel S S) ∘ₘ ξ) C) +
      (∑ k ∈ Finset.range N, ∫⁻ x, P x Aᶜ ∂((KA ^ k : Kernel S S) ∘ₘ ξ)) +
      ((KA ^ N : Kernel S S) ∘ₘ ξ) univ) = fun _ ↦ ξ univ := funext htele
  rw [hconst, add_zero] at hsum
  exact tendsto_nhds_unique hsum tendsto_const_nhds

/-- Along a truncation sequence `A n ↑ univ`, the truncated regeneration probability
`truncRegenProb` converges monotonically to `1`. -/
theorem tendsto_truncRegenProb_one (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} {A : ℕ → Set S} (hC : MeasurableSet C) (hA : IsTruncationSeq C A)
    {lam : ℝ} (hlam : 0 < lam) {φ : Measure S} (hmin : IsSmallSetDoeblinMinorized P C lam φ)
    {ξ : Measure S} [IsProbabilityMeasure ξ]
    (hhit : ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P, firstHitTime C ω < ⊤) :
    Tendsto (fun n ↦ truncRegenProb P hC (hA.measurableSet n) lam φ hmin ξ) atTop (𝓝 1) := by
  have := isFiniteKernel_splitSubKernel P hC hmin
  set K := splitSubKernel P hC lam φ hmin
  have hmono : Monotone fun n ↦ truncRegenProb P hC (hA.measurableSet n) lam φ hmin ξ := by
    intro m n hmn
    simp only [truncRegenProb_def]
    gcongr
    exact truncExcursionMeasure_mono P hC (hA.measurableSet m) (hA.measurableSet n)
      (hA.mono hmn) hmin ξ
  have hfull : ENNReal.ofReal lam *
      (Measure.sum fun k : ℕ ↦ ((K ^ k : Kernel S S) ∘ₘ ξ)) C = 1 := by
    have ht_univ : Tendsto (fun N : ℕ ↦ ((K ^ N : Kernel S S) ∘ₘ ξ) univ) atTop (𝓝 0) := by
      simp_rw [Measure.bind_apply MeasurableSet.univ (K ^ _).aemeasurable]
      have hzero : (0 : ℝ≥0∞) = ∫⁻ _, (0 : ℝ≥0∞) ∂ξ := by simp
      rw [hzero]
      refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞))
        (fun N ↦ (K ^ N : Kernel S S).measurable_coe MeasurableSet.univ)
        (fun N ↦ ae_of_all _ fun x ↦
          (kernel_pow_mono (splitSubKernel_le P hC hmin) N x univ).trans (by simp))
        (by simp) (ae_of_all _ (tendsto_splitSubKernel_pow_univ_zero P hC hlam hmin hhit))
    have ht_sum : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        ENNReal.ofReal lam * ((K ^ k : Kernel S S) ∘ₘ ξ) C) atTop
        (𝓝 (ENNReal.ofReal lam * (Measure.sum fun k : ℕ ↦ ((K ^ k : Kernel S S) ∘ₘ ξ)) C)) := by
      rw [Measure.sum_apply _ hC, ← ENNReal.tsum_mul_left]
      exact ENNReal.tendsto_nat_tsum _
    have hadd := ht_sum.add ht_univ
    have hconst : (fun N : ℕ ↦ (∑ k ∈ Finset.range N,
        ENNReal.ofReal lam * ((K ^ k : Kernel S S) ∘ₘ ξ) C) + ((K ^ N : Kernel S S) ∘ₘ ξ) univ) =
        fun _ ↦ (1 : ℝ≥0∞) := by
      funext N; rw [splitSubKernel_telescope P hC hmin ξ N, measure_univ]
    rw [hconst, add_zero] at hadd
    exact tendsto_nhds_unique hadd tendsto_const_nhds
  have hsup : (⨆ n, truncRegenProb P hC (hA.measurableSet n) lam φ hmin ξ) = 1 := by
    simp only [truncRegenProb_def]
    rw [← ENNReal.mul_iSup, iSup_truncExcursionMeasure_apply P hC hA hmin ξ hC, hfull]
  rw [← hsup]
  exact tendsto_atTop_iSup hmono

/-- Along a truncation sequence `A n ↑ univ`, the truncated exit probability
`truncExitProb` converges to `0`. -/
theorem tendsto_truncExitProb_zero (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} {A : ℕ → Set S} (hC : MeasurableSet C) (hA : IsTruncationSeq C A)
    {lam : ℝ} (hlam : 0 < lam) {φ : Measure S} (hmin : IsSmallSetDoeblinMinorized P C lam φ)
    (hφC : φ Cᶜ = 0) {ξ : Measure S} [IsProbabilityMeasure ξ] (hξA0 : ξ (A 0)ᶜ = 0)
    (hhit : ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P, firstHitTime C ω < ⊤) :
    Tendsto (fun n ↦ truncExitProb P hC (hA.measurableSet n) lam φ hmin ξ) atTop (𝓝 0) := by
  have hregen := tendsto_truncRegenProb_one P hC hA hlam hmin (ξ := ξ) hhit
  have heq : (fun n ↦ truncExitProb P hC (hA.measurableSet n) lam φ hmin ξ) =
      fun n ↦ 1 - truncRegenProb P hC (hA.measurableSet n) lam φ hmin ξ := by
    funext n
    have hξAn : ξ (A n)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr (hA.mono (Nat.zero_le n))) hξA0
    have hbal := truncRegenProb_add_truncExitProb P hC (hA.measurableSet n) (hA.subset n) hlam
      hmin hφC hξAn hhit
    rw [measure_univ] at hbal
    have hfin : truncRegenProb P hC (hA.measurableSet n) lam φ hmin ξ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hbal.le)
    rw [← hbal, ENNReal.add_sub_cancel_left hfin]
  rw [heq]
  have hsub : Tendsto (fun n ↦ 1 - truncRegenProb P hC (hA.measurableSet n) lam φ hmin ξ)
      atTop (𝓝 (1 - 1)) :=
    ENNReal.Tendsto.sub tendsto_const_nhds hregen (Or.inl ENNReal.one_ne_top)
  simpa using hsub

/-- Exact invariance balance for `truncAugKernel P hA ν` acting on `truncExcursionMeasure`:
`(P_A ∘ₘ μ_{A,ξ}) B + ξ B = μ_{A,ξ} B + truncRegenProb * φ B + truncExitProb * ν B`. -/
theorem truncAugKernel_comp_truncExcursionMeasure (P : Kernel S S) [IsMarkovKernel P]
    {C A : Set S} (hC : MeasurableSet C) (hA : MeasurableSet A) (hCA : C ⊆ A)
    {lam : ℝ} {φ ν : Measure S} (hmin : IsSmallSetDoeblinMinorized P C lam φ)
    (hφC : φ Cᶜ = 0) {ξ : Measure S} (hξA : ξ Aᶜ = 0)
    {B : Set S} (hB : MeasurableSet B) :
    (truncAugKernel P hA ν ∘ₘ truncExcursionMeasure P hC hA lam φ hmin ξ) B + ξ B =
      truncExcursionMeasure P hC hA lam φ hmin ξ B +
        truncRegenProb P hC hA lam φ hmin ξ * φ B +
        truncExitProb P hC hA lam φ hmin ξ * ν B := by
  have := isFiniteKernel_truncSplitSubKernel P hC hA hmin
  set KA := truncSplitSubKernel P hC hA lam φ hmin
  set μ := truncExcursionMeasure P hC hA lam φ hmin ξ
  have hμA : ∀ᵐ x ∂μ, x ∈ A := ae_iff.mpr (truncExcursionMeasure_compl_eq_zero P hC hA hmin hξA)
  rw [Measure.bind_apply hB (truncAugKernel P hA ν).aemeasurable]
  have hcongr : ∫⁻ x, truncAugKernel P hA ν x B ∂μ =
      ∫⁻ x, (KA x B + C.indicator (fun _ ↦ ENNReal.ofReal lam * φ B) x + P x Aᶜ * ν B) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hμA] with x hx
    exact truncSplitSubKernel_apply_add P hC hA hCA hmin hφC hx
  have hm12 : Measurable fun x : S ↦
      KA x B + C.indicator (fun _ ↦ ENNReal.ofReal lam * φ B) x :=
    (KA.measurable_coe hB).add (measurable_const.indicator hC)
  rw [hcongr, lintegral_add_left hm12, lintegral_add_left (KA.measurable_coe hB),
    lintegral_indicator_const hC, lintegral_mul_const _ (P.measurable_coe hA.compl)]
  have hshift : (∫⁻ x, KA x B ∂μ) + ξ B = μ B := by
    rw [show μ = truncExcursionMeasure P hC hA lam φ hmin ξ from rfl,
      truncExcursionMeasure_def, lintegral_sum_measure, Measure.sum_apply _ hB,
      ennreal_tsum_eq_zero_add (fun i : ℕ ↦ ((KA ^ i : Kernel S S) ∘ₘ ξ) B), add_comm]
    congr 1
    · simp [pow_zero, Kernel.one_def]
    · refine tsum_congr fun k ↦ ?_
      rw [kernel_pow_succ_eq', ← Measure.comp_assoc, Measure.bind_apply hB KA.aemeasurable]
  calc ∫⁻ x, KA x B ∂μ + ENNReal.ofReal lam * φ B * μ C + (∫⁻ x, P x Aᶜ ∂μ) * ν B + ξ B
      = ((∫⁻ x, KA x B ∂μ) + ξ B) + (ENNReal.ofReal lam * μ C) * φ B +
          (∫⁻ x, P x Aᶜ ∂μ) * ν B := by ring
    _ = μ B + truncRegenProb P hC hA lam φ hmin ξ * φ B +
          truncExitProb P hC hA lam φ hmin ξ * ν B := by
        rw [hshift, truncRegenProb_def, truncExitProb_def]

/-! ### $r$-Regularity Bound on Untruncated Pre-Regeneration Excursions -/

/-- Upper bound on the $r$-reward of the untruncated pre-regeneration excursion starting from any
probability measure `ν`: if `E_x ∑_{j < S(C)} r(X_j) ≤ s` for all `x ∈ C`, then
`∫⁻ y, ofReal (r y) ∂(∑_k K^k ν) ≤ E_ν ∑_{j < T(C)} r(X_j) + s / λ`. -/
theorem lintegral_splitExcursion_le (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} (hC : MeasurableSet C) (hCne : C.Nonempty)
    {lam s : ℝ} (hlam : 0 < lam) (hs : 0 ≤ s)
    {φ ν : Measure S} [IsProbabilityMeasure ν]
    (hmin : IsSmallSetDoeblinMinorized P C lam φ)
    {r : S → ℝ} (hr : Measurable r)
    (hS : ∀ x ∈ C, ∫⁻ ω, rewardSumUntil r (firstReturnTime C) ω
      ∂markovChainLaw (Measure.dirac x) P ≤ ENNReal.ofReal s) :
    ∫⁻ y, ENNReal.ofReal (r y)
        ∂(Measure.sum fun k : ℕ ↦ ((splitSubKernel P hC lam φ hmin) ^ k : Kernel S S) ∘ₘ ν) ≤
      ∫⁻ ω, rewardSumUntil r (firstHitTime C) ω ∂markovChainLaw ν P + ENNReal.ofReal (s / lam) := by
  have := hmin.isProbabilityMeasure
  have := isFiniteKernel_splitSubKernel P hC hmin
  set K := splitSubKernel P hC lam φ hmin
  have hr_meas : Measurable fun z : S ↦ ENNReal.ofReal (r z) := ENNReal.measurable_ofReal.comp hr
  have hlam1 : lam ≤ 1 := hmin.eps_le_one hCne
  set F : ℕ → S → ℝ≥0∞ := fun N x ↦
    ∑ k ∈ Finset.range N, ∫⁻ z, ENNReal.ofReal (r z) ∂((K ^ k : Kernel S S) x)
  have hF_mono : ∀ x, Monotone fun N ↦ F N x := fun x m n hmn ↦
    Finset.sum_le_sum_of_subset (Finset.range_mono hmn)
  have hF_rec_all : ∀ (N : ℕ) (x : S),
      F (N + 1) x = ENNReal.ofReal (r x) + ∫⁻ y, F N y ∂(K x) := by
    intro N x
    simp only [F, Finset.sum_range_succ', pow_zero, Kernel.one_def, Kernel.id_apply]
    rw [lintegral_dirac' _ hr_meas, add_comm]
    congr 1
    rw [lintegral_finset_sum_meas _ (fun k _ ↦ hr_meas.lintegral_kernel)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [kernel_pow_succ_eq, Kernel.comp_apply,
      Measure.lintegral_bind (K ^ k).aemeasurable hr_meas.aemeasurable]
  have hF_outside : ∀ (N : ℕ) (M : ℝ≥0∞), (∀ z ∈ C, F N z ≤ M) →
      ∀ x : S, F N x ≤
        ∫⁻ ω, rewardSumUntil r (firstHitTime C) ω ∂markovChainLaw (Measure.dirac x) P + M := by
    intro N M hM
    induction N with
    | zero => intro x; simp [F]
    | succ N ih =>
      intro x
      by_cases hx : x ∈ C
      · exact (hM x hx).trans le_add_self
      · have hM' : ∀ z ∈ C, F N z ≤ M := fun z hz ↦ (hF_mono z (Nat.le_succ N)).trans (hM z hz)
        rw [hF_rec_all N x, show K x = P x from splitSubKernel_apply_of_notMem P hC hmin hx]
        calc ENNReal.ofReal (r x) + ∫⁻ y, F N y ∂(P x)
            ≤ ENNReal.ofReal (r x) +
                ∫⁻ y, (∫⁻ ω, rewardSumUntil r (firstHitTime C) ω
                  ∂markovChainLaw (Measure.dirac y) P + M) ∂(P x) := by
              gcongr with y; exact ih hM' y
          _ = ENNReal.ofReal (r x) +
                ∫⁻ y, (∫⁻ ω, rewardSumUntil r (firstHitTime C) ω
                  ∂markovChainLaw (Measure.dirac y) P) ∂(P x) + M := by
              rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
                add_assoc]
          _ = ∫⁻ ω, rewardSumUntil r (firstHitTime C) ω
                ∂markovChainLaw (Measure.dirac x) P + M := by
              rw [← lintegral_rewardSumUntil_firstHitTime_eq_of_notMem P hC hr hx]
  have hF_on_C : ∀ N : ℕ, ∀ x ∈ C, F N x ≤ ENNReal.ofReal (s / lam) := by
    intro N
    induction N with
    | zero => intro x _; simp [F]
    | succ N ih =>
      intro x hx
      rw [hF_rec_all N x]
      have hKx_univ : K x univ = ENNReal.ofReal (1 - lam) :=
        splitSubKernel_apply_univ_of_mem' P hC hlam hmin hx
      calc ENNReal.ofReal (r x) + ∫⁻ y, F N y ∂(K x)
          ≤ ENNReal.ofReal (r x) +
              ∫⁻ y, (∫⁻ ω, rewardSumUntil r (firstHitTime C) ω
                ∂markovChainLaw (Measure.dirac y) P + ENNReal.ofReal (s / lam)) ∂(K x) := by
            gcongr with y; exact hF_outside N _ ih y
        _ = ENNReal.ofReal (r x) +
              ∫⁻ y, (∫⁻ ω, rewardSumUntil r (firstHitTime C) ω
                ∂markovChainLaw (Measure.dirac y) P) ∂(K x) +
              ENNReal.ofReal (s / lam) * ENNReal.ofReal (1 - lam) := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, hKx_univ, add_assoc]
        _ ≤ ENNReal.ofReal (r x) +
              ∫⁻ y, (∫⁻ ω, rewardSumUntil r (firstHitTime C) ω
                ∂markovChainLaw (Measure.dirac y) P) ∂(P x) +
              ENNReal.ofReal (s / lam) * ENNReal.ofReal (1 - lam) := by
            gcongr; exact splitSubKernel_le P hC hmin x
        _ = ∫⁻ ω, rewardSumUntil r (firstReturnTime C) ω ∂markovChainLaw (Measure.dirac x) P +
              ENNReal.ofReal (s / lam) * ENNReal.ofReal (1 - lam) := by
            rw [lintegral_rewardSumUntil_firstReturnTime_eq P hC hr x]
        _ ≤ ENNReal.ofReal s + ENNReal.ofReal (s / lam) * ENNReal.ofReal (1 - lam) := by
            gcongr; exact hS x hx
        _ = ENNReal.ofReal (s / lam) := by
            rw [← ENNReal.ofReal_mul (div_nonneg hs hlam.le),
              ← ENNReal.ofReal_add hs (mul_nonneg (div_nonneg hs hlam.le) (sub_nonneg.mpr hlam1))]
            congr 1; field_simp [hlam.ne']; ring
  rw [lintegral_sum_measure, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  have hsum_eq : ∑ k ∈ Finset.range N,
      ∫⁻ y, ENNReal.ofReal (r y) ∂((K ^ k : Kernel S S) ∘ₘ ν) = ∫⁻ x, F N x ∂ν := by
    simp only [F]
    rw [lintegral_finset_sum_meas _ (fun k _ ↦ hr_meas.lintegral_kernel)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Measure.lintegral_bind (K ^ k).aemeasurable hr_meas.aemeasurable]
  rw [hsum_eq]
  calc ∫⁻ x, F N x ∂ν
      ≤ ∫⁻ x, (∫⁻ ω, rewardSumUntil r (firstHitTime C) ω
          ∂markovChainLaw (Measure.dirac x) P + ENNReal.ofReal (s / lam)) ∂ν :=
        lintegral_mono (hF_outside N _ (hF_on_C N))
    _ = ∫⁻ x, (∫⁻ ω, rewardSumUntil r (firstHitTime C) ω
          ∂markovChainLaw (Measure.dirac x) P) ∂ν + ENNReal.ofReal (s / lam) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ ω, rewardSumUntil r (firstHitTime C) ω ∂markovChainLaw ν P +
          ENNReal.ofReal (s / lam) := by
        congr 1
        rw [Measure.markovChainLaw_eq_comp,
          Measure.lintegral_bind P.markovChainKernel.aemeasurable
            (measurable_rewardSumUntil_firstHitTime hC hr).aemeasurable]
        refine lintegral_congr fun x ↦ ?_
        rw [Kernel.markovChainKernel_apply]

/-! ### Private Auxiliary Lemmas for Theorems 1 and 2 -/

private lemma a1_excursion_summary (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} {g r : S → ℝ} {lam b : ℝ} {φ : Measure S}
    (hA1 : StrongMinorizationLyapunov P C g r lam b φ) :
    let μ := excursionMeasure P hA1.measurableSet_C lam φ hA1.minorization
    let π := (μ univ)⁻¹ • μ
    (∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P, firstHitTime C ω < ⊤) ∧
    (∫⁻ y, ENNReal.ofReal (r y) ∂μ < ⊤) ∧
    (μ univ < ⊤) ∧
    IsProbabilityMeasure π ∧ P.Invariant π ∧ P.IsHarrisRecurrent π ∧
    (∀ π', IsProbabilityMeasure π' → P.Invariant π' → π' = π) := by
  have := hA1.prob_φ
  have hdrift_compl : ∀ x, x ∉ C →
      ∫⁻ y, ENNReal.ofReal (g y) ∂(P x) + ENNReal.ofReal (r x) ≤ ENNReal.ofReal (g x) := by
    intro x hx; simpa [hx] using hA1.drift x
  have hhit : ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P, firstHitTime C ω < ⊤ :=
    firstHitTime_lt_top_ae_of_drift P hA1.measurableSet_C hA1.measurable_g hA1.measurable_r
      hA1.one_le_r hdrift_compl
  obtain ⟨M, hM⟩ := hA1.bdd_g_on_C
  obtain ⟨x₀, hx₀⟩ := hA1.nonempty_C
  have hM0 : 0 ≤ M := le_trans (hA1.nonneg_g x₀) (hM x₀ hx₀)
  have hS : ∀ x ∈ C, ∫⁻ ω, rewardSumUntil r (firstReturnTime C) ω
      ∂markovChainLaw (Measure.dirac x) P ≤ ENNReal.ofReal (b + M) := fun x hx ↦
    lintegral_rewardSumUntil_firstReturnTime_le P hA1.measurableSet_C hA1.measurable_g
      hA1.nonneg_g hA1.measurable_r hA1.nonneg_b hM hA1.drift hx
  set μ := excursionMeasure P hA1.measurableSet_C lam φ hA1.minorization
  have hμ_r : ∫⁻ y, ENNReal.ofReal (r y) ∂μ < ⊤ :=
    lt_of_le_of_lt (lintegral_excursionMeasure_le P hA1.measurableSet_C hA1.pos_lam
      (add_nonneg hA1.nonneg_b hM0) hA1.minorization hA1.support_φ hA1.measurable_r hS)
      ENNReal.ofReal_lt_top
  have hμ_fin : μ univ < ⊤ := by
    calc μ univ = ∫⁻ _, (1 : ℝ≥0∞) ∂μ := by simp
      _ ≤ ∫⁻ y, ENNReal.ofReal (r y) ∂μ := lintegral_mono fun y ↦ by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hA1.one_le_r y)
      _ < ⊤ := hμ_r
  obtain ⟨hπ_prob, hπ_inv, hπ_harris⟩ :=
    isHarrisRecurrent_of_excursion P hA1.measurableSet_C hA1.pos_lam hA1.minorization hhit hμ_fin
  have hπ_uniq : ∀ π', IsProbabilityMeasure π' → P.Invariant π' → π' = (μ univ)⁻¹ • μ := by
    intro π' hπ'_prob hπ'_inv
    exact eq_of_invariant_of_mStepMinorized P (m := 1) hA1.measurableSet_C hA1.pos_lam
      (by simpa [pow_one] using hA1.minorization)
      (exists_pow_apply_pos_of_hit_ae P hA1.measurableSet_C hhit) hπ'_inv hπ_inv
  exact ⟨hhit, hμ_r, hμ_fin, hπ_prob, hπ_inv, hπ_harris, hπ_uniq⟩

/-! ### Theorem 1: Strong Minorization with $\phi$-Augmentation -/

/-- **Theorem 1 (`thm-1`, `FixedStateConvergence-input.tex:148-194`)**:
Under Assumption A1 (`StrongMinorizationLyapunov`) and a truncation sequence `A n ↑ univ`,
the untruncated chain $P$ and every $\phi$-augmented truncated chain
$P_n(x, B) = P(x, B \cap A_n) + P(x, A_n^c)\phi(B)$ are positive Harris recurrent with unique
stationary probability distributions $\pi$ and $\pi_n$, and
$\|\pi_n - \pi\|_r \to 0$ as $n \to \infty$. -/
theorem theorem_1_strong_minorization_phi_truncation (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} {A : ℕ → Set S} {g r : S → ℝ} {lam b : ℝ} {φ : Measure S}
    (hA1 : StrongMinorizationLyapunov P C g r lam b φ) (hA : IsTruncationSeq C A) :
    ∃ π : Measure S,
      IsProbabilityMeasure π ∧ P.Invariant π ∧ P.IsHarrisRecurrent π ∧
      (∀ π', IsProbabilityMeasure π' → P.Invariant π' → π' = π) ∧
      ∃ π_n : ℕ → Measure S,
        (∀ n : ℕ,
          let P_n := truncAugKernel P (hA.measurableSet n) φ
          IsProbabilityMeasure (π_n n) ∧ P_n.Invariant (π_n n) ∧
          @Kernel.IsHarrisRecurrent S _ P_n
            (@isMarkovKernel_truncAugKernel S _ P _ _ (hA.measurableSet n) φ hA1.prob_φ)
            (π_n n) ∧
          (∀ π', IsProbabilityMeasure π' → P_n.Invariant π' → π' = π_n n)) ∧
        Tendsto (fun n ↦ weightedTVDist r (π_n n) π) atTop (𝓝 0) := by
  have := hA1.prob_φ
  have hC := hA1.measurableSet_C
  obtain ⟨hhit, hμ_r, hμ_fin, hπ_prob, hπ_inv, hπ_harris, hπ_uniq⟩ := a1_excursion_summary P hA1
  set μ := excursionMeasure P hC lam φ hA1.minorization
  set π := (μ univ)⁻¹ • μ
  set μ_n : ℕ → Measure S := fun n ↦
    truncExcursionMeasure P hC (hA.measurableSet n) lam φ hA1.minorization φ
  set π_n : ℕ → Measure S := fun n ↦ (μ_n n univ)⁻¹ • μ_n n
  have hdrift_compl : ∀ x, x ∉ C →
      ∫⁻ y, ENNReal.ofReal (g y) ∂(P x) + ENNReal.ofReal (r x) ≤ ENNReal.ofReal (g x) := by
    intro x hx; simpa [hx] using hA1.drift x
  have hφ_le_μn : ∀ n, φ ≤ μ_n n := fun n ↦ Measure.le_iff.mpr fun B hB ↦ by
    rw [truncExcursionMeasure_apply P hC (hA.measurableSet n) hA1.minorization φ hB]
    calc φ B = (((truncSplitSubKernel P hC (hA.measurableSet n) lam φ hA1.minorization) ^ 0
            : Kernel S S) ∘ₘ φ) B := by simp [pow_zero, Kernel.one_def]
      _ ≤ _ := le_tsum (fun k : ℕ ↦
            (((truncSplitSubKernel P hC (hA.measurableSet n) lam φ hA1.minorization) ^ k
              : Kernel S S) ∘ₘ φ) B) 0
  have hμn_le : ∀ n, μ_n n ≤ μ := fun n ↦ by
    rw [show μ = Measure.sum fun k : ℕ ↦
      ((splitSubKernel P hC lam φ hA1.minorization) ^ k : Kernel S S) ∘ₘ φ from
        excursionMeasure_def P hC lam φ hA1.minorization]
    exact truncExcursionMeasure_le P hC (hA.measurableSet n) hA1.minorization φ
  have hμn_pos : ∀ n, 0 < μ_n n univ := fun n ↦ by
    calc (0 : ℝ≥0∞) < 1 := zero_lt_one
      _ = φ univ := measure_univ.symm
      _ ≤ μ_n n univ := hφ_le_μn n univ
  have hμn_fin : ∀ n, μ_n n univ < ⊤ := fun n ↦ lt_of_le_of_lt (hμn_le n univ) hμ_fin
  have hφC_one : φ C = 1 := by
    have hadd := measure_add_measure_compl (μ := φ) hC
    rw [hA1.support_φ, add_zero, measure_univ] at hadd; exact hadd
  refine ⟨π, hπ_prob, hπ_inv, hπ_harris, hπ_uniq, π_n, fun n ↦ ?_, ?_⟩
  · set P_n := truncAugKernel P (hA.measurableSet n) φ
    have hPn_markov : IsMarkovKernel P_n := isMarkovKernel_truncAugKernel P (hA.measurableSet n) φ
    have hφAn : φ (A n)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr (hA.subset n)) hA1.support_φ
    have hμn_inv : P_n.Invariant (μ_n n) := by
      rw [Kernel.Invariant]
      ext B hB
      have hcomp := truncAugKernel_comp_truncExcursionMeasure P hC (hA.measurableSet n)
        (hA.subset n) hA1.minorization hA1.support_φ (ν := φ) hφAn hB
      have hbal := truncRegenProb_add_truncExitProb P hC (hA.measurableSet n) (hA.subset n)
        hA1.pos_lam hA1.minorization hA1.support_φ hφAn hhit
      rw [measure_univ] at hbal
      have hcomb : truncRegenProb P hC (hA.measurableSet n) lam φ hA1.minorization φ * φ B +
          truncExitProb P hC (hA.measurableSet n) lam φ hA1.minorization φ * φ B = φ B := by
        rw [← add_mul, hbal, one_mul]
      rw [add_assoc, hcomb] at hcomp
      exact (ENNReal.add_left_inj (measure_ne_top φ B)).mp hcomp
    have hπn_prob : IsProbabilityMeasure (π_n n) := ⟨by
      simp only [π_n, smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (hμn_pos n).ne' (hμn_fin n).ne⟩
    have hπn_inv : P_n.Invariant (π_n n) := by
      rw [Kernel.Invariant, Measure.comp_smul, hμn_inv.def]
    have hmin_n : IsSmallSetDoeblinMinorized P_n C lam φ :=
      isSmallSetDoeblinMinorized_truncAugKernel P (hA.measurableSet n) (hA.subset n)
        hA1.minorization hA1.support_φ
    have hkill_le : ∀ x : S, killedKernel P_n hC.compl x ≤ killedKernel P hC.compl x := by
      intro x
      refine Measure.le_iff.mpr fun B hB ↦ ?_
      by_cases hx : x ∈ Cᶜ
      · rw [killedKernel_apply_of_mem P_n hC.compl hx, killedKernel_apply_of_mem P hC.compl hx,
          Measure.restrict_apply hB, Measure.restrict_apply hB,
          truncAugKernel_apply P (hA.measurableSet n) φ x (hB.inter hC.compl)]
        have hφ0 : φ (B ∩ Cᶜ) = 0 := measure_mono_null inter_subset_right hA1.support_φ
        rw [hφ0, mul_zero, add_zero]
        exact measure_mono inter_subset_left
      · rw [killedKernel_apply_of_notMem P_n hC.compl hx,
          killedKernel_apply_of_notMem P hC.compl hx]
    have hhit_n : ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P_n, firstHitTime C ω < ⊤ := by
      intro x
      have := isSFiniteKernel_killedKernel P hC.compl
      have := isSFiniteKernel_killedKernel P_n hC.compl
      have hfin_hit : ∫⁻ ω, rewardSumUntil (fun _ ↦ (1 : ℝ)) (firstHitTime C) ω
          ∂markovChainLaw (Measure.dirac x) P_n < ⊤ := by
        rw [lintegral_rewardSumUntil_firstHitTime_eq_tsum P_n hC measurable_const (Measure.dirac x)]
        calc ∑' k : ℕ, ∫⁻ _, ENNReal.ofReal (1 : ℝ)
                ∂(((killedKernel P_n hC.compl) ^ k : Kernel S S) ∘ₘ (Measure.dirac x).restrict Cᶜ)
            ≤ ∑' k : ℕ, ∫⁻ _, ENNReal.ofReal (1 : ℝ)
                ∂(((killedKernel P hC.compl) ^ k : Kernel S S) ∘ₘ (Measure.dirac x).restrict Cᶜ) :=
              tsum_le_tsum fun k ↦
                lintegral_mono' (kernel_pow_comp_mono hkill_le le_rfl k) le_rfl
          _ = ∫⁻ ω, rewardSumUntil (fun _ ↦ (1 : ℝ)) (firstHitTime C) ω
                ∂markovChainLaw (Measure.dirac x) P :=
              (lintegral_rewardSumUntil_firstHitTime_eq_tsum P hC measurable_const
                (Measure.dirac x)).symm
          _ ≤ ∫⁻ ω, rewardSumUntil r (firstHitTime C) ω ∂markovChainLaw (Measure.dirac x) P := by
              refine lintegral_mono fun ω ↦ ?_
              rw [rewardSumUntil_def, rewardSumUntil_def]
              refine tsum_le_tsum fun j ↦ ?_
              by_cases hj : ω ∈ {ω' : ℕ → S | (j : WithTop ℕ) < firstHitTime C ω'}
              · simp only [indicator_of_mem hj]
                exact ENNReal.ofReal_le_ofReal (hA1.one_le_r (ω j))
              · simp [hj]
          _ ≤ ENNReal.ofReal (g x) :=
              lintegral_rewardSumUntil_firstHitTime_le P hC hA1.measurable_g hA1.measurable_r
                hdrift_compl x
          _ < ⊤ := ENNReal.ofReal_lt_top
      filter_upwards [ae_lt_top (measurable_rewardSumUntil_firstHitTime hC measurable_const)
        hfin_hit.ne] with ω hω
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      have hinf : rewardSumUntil (fun _ ↦ (1 : ℝ)) (firstHitTime C) ω = ⊤ := by
        rw [rewardSumUntil_def, eq_top_iff]
        calc (⊤ : ℝ≥0∞) = ∑' (_ : ℕ), (1 : ℝ≥0∞) := by
              rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
          _ ≤ _ := tsum_le_tsum fun j ↦ by
              have hmem : ω ∈ {ω' : ℕ → S | (j : WithTop ℕ) < firstHitTime C ω'} := by simp [htop]
              simp [indicator_of_mem hmem]
      exact hω.ne hinf
    set μ_Pn := excursionMeasure P_n hC lam φ hmin_n
    have hπn_eq_smul : π_n n = (ENNReal.ofReal lam * π_n n C) • μ_Pn :=
      eq_smul_excursionMeasure_of_invariant P_n hC hA1.pos_lam hmin_n hhit_n hπn_inv
        (measure_lt_top _ _)
        ⟨fun _ ↦ univ, fun _ ↦ MeasurableSet.univ, iUnion_const _, fun _ ↦ measure_lt_top _ _⟩
    have hπn_C_pos : 0 < π_n n C := by
      simp only [π_n, smul_apply, smul_eq_mul]
      have hμnC_pos : 0 < μ_n n C := by
        calc (0 : ℝ≥0∞) < 1 := zero_lt_one
          _ = φ C := hφC_one.symm
          _ ≤ μ_n n C := hφ_le_μn n C
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (hμn_fin n).ne) hμnC_pos.ne'
    have hc_pos : 0 < ENNReal.ofReal lam * π_n n C :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hA1.pos_lam).ne' hπn_C_pos.ne'
    have hc_mul : (ENNReal.ofReal lam * π_n n C) * μ_Pn univ = 1 := by
      have h := congrArg (fun m : Measure S ↦ m univ) hπn_eq_smul.symm
      rw [smul_apply, smul_eq_mul, measure_univ (μ := π_n n)] at h
      exact h
    have hμPn_fin : μ_Pn univ < ⊤ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hc_pos.ne'] at hc_mul
      exact ENNReal.top_ne_one hc_mul
    have hμPn_pos : 0 < μ_Pn univ := by
      calc (0 : ℝ≥0∞) < 1 := zero_lt_one
        _ = φ univ := measure_univ.symm
        _ ≤ μ_Pn univ := le_excursionMeasure P_n hC hmin_n univ
    have hπn_eq_ex : π_n n = (μ_Pn univ)⁻¹ • μ_Pn := by
      have hc_eq : ENNReal.ofReal lam * π_n n C = (μ_Pn univ)⁻¹ := by
        calc ENNReal.ofReal lam * π_n n C
            = (ENNReal.ofReal lam * π_n n C) * (μ_Pn univ * (μ_Pn univ)⁻¹) := by
              rw [ENNReal.mul_inv_cancel hμPn_pos.ne' hμPn_fin.ne, mul_one]
          _ = ((ENNReal.ofReal lam * π_n n C) * μ_Pn univ) * (μ_Pn univ)⁻¹ := by ring
          _ = (μ_Pn univ)⁻¹ := by rw [hc_mul, one_mul]
      rw [hπn_eq_smul, hc_eq]
    obtain ⟨_, _, hPn_harris⟩ :=
      isHarrisRecurrent_of_excursion P_n hC hA1.pos_lam hmin_n hhit_n hμPn_fin
    have hπn_uniq : ∀ π', IsProbabilityMeasure π' → P_n.Invariant π' → π' = π_n n := by
      intro π' hπ'_prob hπ'_inv
      exact eq_of_invariant_of_mStepMinorized P_n (m := 1) hC hA1.pos_lam
        (by simpa [pow_one] using hmin_n)
        (exists_pow_apply_pos_of_hit_ae P_n hC hhit_n) hπ'_inv hπn_inv
    refine ⟨hπn_prob, hπn_inv, ?_, hπn_uniq⟩
    rw [hπn_eq_ex]; exact hPn_harris
  · have hμn_r_tendsto : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (r x) ∂(μ_n n)) atTop
        (𝓝 (∫⁻ x, ENNReal.ofReal (r x) ∂μ)) := by
      have hsup : (⨆ n, ∫⁻ x, ENNReal.ofReal (r x) ∂(μ_n n)) =
          ∫⁻ x, ENNReal.ofReal (r x) ∂μ := by
        rw [show μ = Measure.sum fun k : ℕ ↦
          ((splitSubKernel P hC lam φ hA1.minorization) ^ k : Kernel S S) ∘ₘ φ from
            excursionMeasure_def P hC lam φ hA1.minorization]
        exact iSup_lintegral_truncExcursionMeasure P hC hA hA1.minorization φ
          (f := fun x ↦ ENNReal.ofReal (r x)) (ENNReal.measurable_ofReal.comp hA1.measurable_r)
      rw [← hsup]
      exact tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono'
        (truncExcursionMeasure_mono P hC (hA.measurableSet m) (hA.measurableSet n)
          (hA.mono hmn) hA1.minorization φ) le_rfl
    have hμn_univ_tendsto : Tendsto (fun n ↦ μ_n n univ) atTop (𝓝 (μ univ)) := by
      have hsup : (⨆ n, μ_n n univ) = μ univ := by
        rw [show μ = Measure.sum fun k : ℕ ↦
          ((splitSubKernel P hC lam φ hA1.minorization) ^ k : Kernel S S) ∘ₘ φ from
            excursionMeasure_def P hC lam φ hA1.minorization]
        exact iSup_truncExcursionMeasure_apply P hC hA hA1.minorization φ MeasurableSet.univ
      rw [← hsup]
      exact tendsto_atTop_iSup fun m n hmn ↦
        truncExcursionMeasure_mono P hC (hA.measurableSet m) (hA.measurableSet n)
          (hA.mono hmn) hA1.minorization φ univ
    have ht := tendsto_weightedTVDist_ratio_add hA1.measurable_r hA1.one_le_r (μ := μ) (μ₁ := μ_n)
      (μ₂ := fun _ ↦ 0) hμn_le (Eventually.of_forall hμn_pos) hμ_r hμn_r_tendsto
      hμn_univ_tendsto (by simp)
    simpa [π_n, π] using ht

/-! ### Theorem 2: Generalized Fixed-Distribution Augmentation -/

/-- **Theorem 2 (`thm::generalized-fixed-distribution-convergence`,
`FixedStateConvergence-input.tex:221-266`)**:
Under Assumption A1 (`StrongMinorizationLyapunov`), a truncation sequence `A n ↑ univ`, and an
$r$-regular probability distribution $\nu$ supported on $A_1$ (`ν (A 0)ᶜ = 0`), for all
sufficiently large $n$, the truncated-augmented kernel
$P_n(x, B) = P(x, B \cap A_n) + P(x, A_n^c)\nu(B)$ has a unique stationary probability
distribution $\pi_n$, and $\|\pi_n - \pi\|_r \to 0$ as $n \to \infty$. -/
theorem theorem_2_generalized_fixed_distribution_convergence (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} {A : ℕ → Set S} {g r : S → ℝ} {lam b : ℝ} {φ ν : Measure S}
    (hA1 : StrongMinorizationLyapunov P C g r lam b φ) (hA : IsTruncationSeq C A)
    [IsProbabilityMeasure ν] (hνA0 : ν (A 0)ᶜ = 0) (hreg : IsRRegular P C r ν) :
    ∃ π : Measure S,
      IsProbabilityMeasure π ∧ P.Invariant π ∧ P.IsHarrisRecurrent π ∧
      (∀ π', IsProbabilityMeasure π' → P.Invariant π' → π' = π) ∧
      ∃ (N : ℕ) (π_n : ℕ → Measure S),
        (∀ n ≥ N,
          let P_n := truncAugKernel P (hA.measurableSet n) ν
          IsProbabilityMeasure (π_n n) ∧ P_n.Invariant (π_n n) ∧
          (∀ π', IsProbabilityMeasure π' → P_n.Invariant π' → π' = π_n n)) ∧
        Tendsto (fun n ↦ weightedTVDist r (π_n n) π) atTop (𝓝 0) := by
  have := hA1.prob_φ
  have hC := hA1.measurableSet_C
  obtain ⟨hhit, hμ_r, hμ_fin, hπ_prob, hπ_inv, hπ_harris, hπ_uniq⟩ := a1_excursion_summary P hA1
  set μ := excursionMeasure P hC lam φ hA1.minorization
  set π := (μ univ)⁻¹ • μ
  set μ_φ : ℕ → Measure S := fun n ↦
    truncExcursionMeasure P hC (hA.measurableSet n) lam φ hA1.minorization φ
  set μ_ν : ℕ → Measure S := fun n ↦
    truncExcursionMeasure P hC (hA.measurableSet n) lam φ hA1.minorization ν
  set p_φ : ℕ → ℝ≥0∞ := fun n ↦ truncRegenProb P hC (hA.measurableSet n) lam φ hA1.minorization φ
  set q_φ : ℕ → ℝ≥0∞ := fun n ↦ truncExitProb P hC (hA.measurableSet n) lam φ hA1.minorization φ
  set p_ν : ℕ → ℝ≥0∞ := fun n ↦ truncRegenProb P hC (hA.measurableSet n) lam φ hA1.minorization ν
  set q_ν : ℕ → ℝ≥0∞ := fun n ↦ truncExitProb P hC (hA.measurableSet n) lam φ hA1.minorization ν
  set c : ℕ → ℝ≥0∞ := fun n ↦ q_φ n * (p_ν n)⁻¹
  set μ₂ : ℕ → Measure S := fun n ↦ c n • μ_ν n
  set π_n : ℕ → Measure S := fun n ↦ ((μ_φ n + μ₂ n) univ)⁻¹ • (μ_φ n + μ₂ n)
  have hp_ν_tendsto : Tendsto p_ν atTop (𝓝 1) :=
    tendsto_truncRegenProb_one P hC hA hA1.pos_lam hA1.minorization (ξ := ν) hhit
  have hφA0 : φ (A 0)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (hA.subset 0)) hA1.support_φ
  have hq_φ_tendsto : Tendsto q_φ atTop (𝓝 0) :=
    tendsto_truncExitProb_zero P hC hA hA1.pos_lam hA1.minorization hA1.support_φ hφA0 hhit
  have hp_ν_ev : ∀ᶠ n in atTop, (0 : ℝ≥0∞) < p_ν n :=
    hp_ν_tendsto.eventually (Ioi_mem_nhds zero_lt_one)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hp_ν_ev
  obtain ⟨M, hM⟩ := hA1.bdd_g_on_C
  obtain ⟨x₀, hx₀⟩ := hA1.nonempty_C
  have hM0 : 0 ≤ M := le_trans (hA1.nonneg_g x₀) (hM x₀ hx₀)
  have hS : ∀ x ∈ C, ∫⁻ ω, rewardSumUntil r (firstReturnTime C) ω
      ∂markovChainLaw (Measure.dirac x) P ≤ ENNReal.ofReal (b + M) := fun x hx ↦
    lintegral_rewardSumUntil_firstReturnTime_le P hC hA1.measurable_g hA1.nonneg_g
      hA1.measurable_r hA1.nonneg_b hM hA1.drift hx
  set μ_ν_full : Measure S :=
    Measure.sum fun k : ℕ ↦ ((splitSubKernel P hC lam φ hA1.minorization) ^ k : Kernel S S) ∘ₘ ν
  have hμν_full_r : ∫⁻ y, ENNReal.ofReal (r y) ∂μ_ν_full < ⊤ := by
    refine lt_of_le_of_lt
      (lintegral_splitExcursion_le P hC hA1.nonempty_C hA1.pos_lam (add_nonneg hA1.nonneg_b hM0)
        hA1.minorization hA1.measurable_r hS) ?_
    exact ENNReal.add_lt_top.mpr ⟨isRRegular_iff.mp hreg, ENNReal.ofReal_lt_top⟩
  have hμν_full_fin : μ_ν_full univ < ⊤ := by
    calc μ_ν_full univ = ∫⁻ _, (1 : ℝ≥0∞) ∂μ_ν_full := by simp
      _ ≤ ∫⁻ y, ENNReal.ofReal (r y) ∂μ_ν_full := lintegral_mono fun y ↦ by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hA1.one_le_r y)
      _ < ⊤ := hμν_full_r
  have hμφ_le : ∀ n, μ_φ n ≤ μ := fun n ↦ by
    rw [show μ = Measure.sum fun k : ℕ ↦
      ((splitSubKernel P hC lam φ hA1.minorization) ^ k : Kernel S S) ∘ₘ φ from
        excursionMeasure_def P hC lam φ hA1.minorization]
    exact truncExcursionMeasure_le P hC (hA.measurableSet n) hA1.minorization φ
  have hμν_le : ∀ n, μ_ν n ≤ μ_ν_full := fun n ↦
    truncExcursionMeasure_le P hC (hA.measurableSet n) hA1.minorization ν
  have hμφ_pos : ∀ n, 0 < μ_φ n univ := fun n ↦ by
    calc (0 : ℝ≥0∞) < 1 := zero_lt_one
      _ = φ univ := measure_univ.symm
      _ ≤ μ_φ n univ := by
          rw [truncExcursionMeasure_apply P hC (hA.measurableSet n) hA1.minorization φ
            MeasurableSet.univ]
          calc φ univ = (((truncSplitSubKernel P hC (hA.measurableSet n) lam φ
                  hA1.minorization) ^ 0 : Kernel S S) ∘ₘ φ) univ := by
                  simp [pow_zero, Kernel.one_def]
            _ ≤ _ := le_tsum (fun k : ℕ ↦
                  (((truncSplitSubKernel P hC (hA.measurableSet n) lam φ
                    hA1.minorization) ^ k : Kernel S S) ∘ₘ φ) univ) 0
  refine ⟨π, hπ_prob, hπ_inv, hπ_harris, hπ_uniq, N, π_n, fun n hn ↦ ?_, ?_⟩
  · set P_n := truncAugKernel P (hA.measurableSet n) ν
    have hPn_markov : IsMarkovKernel P_n := isMarkovKernel_truncAugKernel P (hA.measurableSet n) ν
    have hφAn : φ (A n)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr (hA.subset n)) hA1.support_φ
    have hνAn : ν (A n)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr (hA.mono (Nat.zero_le n))) hνA0
    have hbal_φ : p_φ n + q_φ n = 1 := by
      have h := truncRegenProb_add_truncExitProb P hC (hA.measurableSet n) (hA.subset n)
        hA1.pos_lam hA1.minorization hA1.support_φ hφAn hhit
      rwa [measure_univ] at h
    have hbal_ν : p_ν n + q_ν n = 1 := by
      have h := truncRegenProb_add_truncExitProb P hC (hA.measurableSet n) (hA.subset n)
        hA1.pos_lam hA1.minorization hA1.support_φ hνAn hhit
      rwa [measure_univ] at h
    have hpν_pos : 0 < p_ν n := hN n hn
    have hpν_ne_top : p_ν n ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hbal_ν.le)
    have hqφ_ne_top : q_φ n ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans hbal_φ.le)
    have hc_ne_top : c n ≠ ⊤ :=
      ENNReal.mul_ne_top hqφ_ne_top (ENNReal.inv_ne_top.mpr hpν_pos.ne')
    have hc_mul_p : c n * p_ν n = q_φ n := by
      simp only [c, mul_assoc, ENNReal.inv_mul_cancel hpν_pos.ne' hpν_ne_top, mul_one]
    have hμtilde_inv : P_n.Invariant (μ_φ n + μ₂ n) := by
      rw [Kernel.Invariant]
      ext B hB
      have h1 := truncAugKernel_comp_truncExcursionMeasure P hC (hA.measurableSet n) (hA.subset n)
        hA1.minorization hA1.support_φ (ν := ν) hφAn hB
      have h2 := congrArg (c n * ·)
        (truncAugKernel_comp_truncExcursionMeasure P hC (hA.measurableSet n) (hA.subset n)
          hA1.minorization hA1.support_φ (ν := ν) hνAn hB)
      have hadd_eq :
          (P_n ∘ₘ (μ_φ n + μ₂ n)) B + (φ B + c n * ν B) =
          (μ_φ n + μ₂ n) B + (φ B + c n * ν B) := by
        rw [Measure.comp_add, Measure.comp_smul, add_apply, add_apply, smul_apply, smul_apply,
          smul_eq_mul, smul_eq_mul]
        calc (P_n ∘ₘ μ_φ n) B + c n * (P_n ∘ₘ μ_ν n) B + (φ B + c n * ν B)
            = ((P_n ∘ₘ μ_φ n) B + φ B) + c n * ((P_n ∘ₘ μ_ν n) B + ν B) := by ring
          _ = (μ_φ n B + p_φ n * φ B + q_φ n * ν B) +
                c n * (μ_ν n B + p_ν n * φ B + q_ν n * ν B) := by rw [h1, ← h2]
          _ = μ_φ n B + c n * μ_ν n B + (p_φ n + c n * p_ν n) * φ B +
                (q_φ n + c n * q_ν n) * ν B := by ring
          _ = μ_φ n B + c n * μ_ν n B + (p_φ n + q_φ n) * φ B +
                (c n * (p_ν n + q_ν n)) * ν B := by
              rw [hc_mul_p]; congr 2; rw [mul_add, hc_mul_p]
          _ = μ_φ n B + c n * μ_ν n B + (φ B + c n * ν B) := by
              rw [hbal_φ, hbal_ν, one_mul, mul_one, add_assoc]
      have hfin_rhs : φ B + c n * ν B ≠ ⊤ :=
        ENNReal.add_ne_top.mpr
          ⟨measure_ne_top φ B, ENNReal.mul_ne_top hc_ne_top (measure_ne_top ν B)⟩
      exact (ENNReal.add_left_inj hfin_rhs).mp hadd_eq
    have hμtilde_pos : 0 < (μ_φ n + μ₂ n) univ := by
      rw [add_apply]; exact lt_of_lt_of_le (hμφ_pos n) le_self_add
    have hμtilde_fin : (μ_φ n + μ₂ n) univ < ⊤ := by
      rw [add_apply, smul_apply, smul_eq_mul]
      exact ENNReal.add_lt_top.mpr
        ⟨lt_of_le_of_lt (hμφ_le n univ) hμ_fin,
          ENNReal.mul_lt_top hc_ne_top.lt_top (lt_of_le_of_lt (hμν_le n univ) hμν_full_fin)⟩
    have hπn_prob : IsProbabilityMeasure (π_n n) := ⟨by
      simp only [π_n, smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hμtilde_pos.ne' hμtilde_fin.ne⟩
    have hπn_inv : P_n.Invariant (π_n n) := by
      rw [Kernel.Invariant, Measure.comp_smul, hμtilde_inv.def]
    have hmin_n : IsSmallSetDoeblinMinorized P_n C lam φ :=
      isSmallSetDoeblinMinorized_truncAugKernel P (hA.measurableSet n) (hA.subset n)
        hA1.minorization hA1.support_φ
    have hKA_le_Pn : ∀ y : S,
        truncSplitSubKernel P hC (hA.measurableSet n) lam φ hA1.minorization y ≤ P_n y := by
      intro y
      by_cases hy : y ∈ A n
      · rw [truncSplitSubKernel_def, killedKernel_apply_of_mem _ (hA.measurableSet n) hy]
        calc (splitSubKernel P hC lam φ hA1.minorization y).restrict (A n)
            ≤ (P y).restrict (A n) :=
              Measure.restrict_mono le_rfl (splitSubKernel_le P hC hA1.minorization y)
          _ ≤ P_n y := by rw [truncAugKernel_def]; exact Measure.le_add_right le_rfl
      · rw [truncSplitSubKernel_def, killedKernel_apply_of_notMem _ (hA.measurableSet n) hy]
        exact bot_le
    have hν_reach : ∃ j₀ : ℕ, 0 < ((P_n ^ j₀ : Kernel S S) ∘ₘ ν) C := by
      have := isFiniteKernel_truncSplitSubKernel P hC (hA.measurableSet n) hA1.minorization
      have hμνC_pos : 0 < μ_ν n C := by
        by_contra h0; push Not at h0
        have heq0 : μ_ν n C = 0 := le_antisymm h0 zero_le
        have : p_ν n = 0 := by simp [p_ν, truncRegenProb_def, μ_ν, heq0]
        exact hpν_pos.ne' this
      rw [truncExcursionMeasure_apply P hC (hA.measurableSet n) hA1.minorization ν hC] at hμνC_pos
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ,
          0 < (((truncSplitSubKernel P hC (hA.measurableSet n) lam φ hA1.minorization) ^ j₀
            : Kernel S S) ∘ₘ ν) C := by
        by_contra hall; push Not at hall
        exact hμνC_pos.ne' (tsum_eq_zero_iff.mpr fun j ↦ le_antisymm (hall j) zero_le)
      exact ⟨j₀, lt_of_lt_of_le hj₀ (kernel_pow_comp_mono hKA_le_Pn le_rfl j₀ C)⟩
    obtain ⟨j₀, hj₀⟩ := hν_reach
    have hacc_n : ∀ x : S, ∃ k : ℕ, 0 < (P_n ^ k : Kernel S S) x C := by
      intro x
      obtain ⟨k, hk⟩ := exists_pow_apply_pos_of_hit_ae P hC hhit x
      by_cases hexit : ∃ m < k, 0 < ∫⁻ y, P y (A n)ᶜ ∂((P_n ^ m : Kernel S S) x)
      · obtain ⟨m, _, hm⟩ := hexit
        refine ⟨j₀ + 1 + m, ?_⟩
        have hstep : ∀ y : S,
            P y (A n)ᶜ * ((P_n ^ j₀ : Kernel S S) ∘ₘ ν) C ≤
              ((P_n ^ j₀ : Kernel S S) ∘ₖ P_n) y C := by
          intro y
          rw [Kernel.comp_apply' _ _ _ hC, Measure.bind_apply hC (P_n ^ j₀).aemeasurable]
          calc P y (A n)ᶜ * ∫⁻ z, (P_n ^ j₀ : Kernel S S) z C ∂ν
              = ∫⁻ z, (P_n ^ j₀ : Kernel S S) z C ∂(P y (A n)ᶜ • ν) := by
                rw [lintegral_smul_measure, smul_eq_mul]
            _ ≤ ∫⁻ z, (P_n ^ j₀ : Kernel S S) z C ∂(P_n y) :=
                lintegral_mono' (by rw [truncAugKernel_def]; exact Measure.le_add_left le_rfl)
                  le_rfl
        have hprod_pos : 0 < (∫⁻ y, P y (A n)ᶜ ∂((P_n ^ m : Kernel S S) x)) *
            ((P_n ^ j₀ : Kernel S S) ∘ₘ ν) C :=
          ENNReal.mul_pos hm.ne' hj₀.ne'
        refine lt_of_lt_of_le hprod_pos ?_
        rw [kernel_pow_add_eq, kernel_pow_add_eq, pow_one, Kernel.comp_apply' _ _ _ hC,
          ← lintegral_mul_const _ (P.measurable_coe (hA.measurableSet n).compl)]
        exact lintegral_mono hstep
      · push Not at hexit
        have hzero : ∀ m < k, ∫⁻ y, P y (A n)ᶜ ∂((P_n ^ m : Kernel S S) x) = 0 :=
          fun m hm ↦ le_antisymm (hexit m hm) zero_le
        have hpow_eq : ∀ m ≤ k, (P_n ^ m : Kernel S S) x = (P ^ m : Kernel S S) x := by
          intro m
          induction m with
          | zero => intro _; simp [pow_zero]
          | succ m ih =>
            intro hmk
            have hm_eq := ih (Nat.le_of_succ_le hmk)
            have hae0 : ∀ᵐ y ∂((P_n ^ m : Kernel S S) x), P y (A n)ᶜ = 0 :=
              (lintegral_eq_zero_iff (P.measurable_coe (hA.measurableSet n).compl)).mp
                (hzero m (Nat.lt_of_succ_le hmk))
            ext B hB
            rw [kernel_pow_succ_eq', kernel_pow_succ_eq',
              Kernel.comp_apply' _ _ _ hB, Kernel.comp_apply' _ _ _ hB, ← hm_eq]
            refine lintegral_congr_ae ?_
            filter_upwards [hae0] with y hy
            rw [truncAugKernel_apply P (hA.measurableSet n) ν y hB, hy, zero_mul, add_zero,
              ← Measure.restrict_apply hB, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hy)]
        exact ⟨k, by rwa [hpow_eq k le_rfl]⟩
    refine ⟨hπn_prob, hπn_inv, fun π' hπ'_prob hπ'_inv ↦ ?_⟩
    exact eq_of_invariant_of_mStepMinorized P_n (m := 1) hC hA1.pos_lam
      (by simpa [pow_one] using hmin_n) hacc_n hπ'_inv hπn_inv
  · have hμφ_r_tendsto : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (r x) ∂(μ_φ n)) atTop
        (𝓝 (∫⁻ x, ENNReal.ofReal (r x) ∂μ)) := by
      have hsup : (⨆ n, ∫⁻ x, ENNReal.ofReal (r x) ∂(μ_φ n)) =
          ∫⁻ x, ENNReal.ofReal (r x) ∂μ := by
        rw [show μ = Measure.sum fun k : ℕ ↦
          ((splitSubKernel P hC lam φ hA1.minorization) ^ k : Kernel S S) ∘ₘ φ from
            excursionMeasure_def P hC lam φ hA1.minorization]
        exact iSup_lintegral_truncExcursionMeasure P hC hA hA1.minorization φ
          (f := fun x ↦ ENNReal.ofReal (r x)) (ENNReal.measurable_ofReal.comp hA1.measurable_r)
      rw [← hsup]
      exact tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono'
        (truncExcursionMeasure_mono P hC (hA.measurableSet m) (hA.measurableSet n)
          (hA.mono hmn) hA1.minorization φ) le_rfl
    have hμφ_univ_tendsto : Tendsto (fun n ↦ μ_φ n univ) atTop (𝓝 (μ univ)) := by
      have hsup : (⨆ n, μ_φ n univ) = μ univ := by
        rw [show μ = Measure.sum fun k : ℕ ↦
          ((splitSubKernel P hC lam φ hA1.minorization) ^ k : Kernel S S) ∘ₘ φ from
            excursionMeasure_def P hC lam φ hA1.minorization]
        exact iSup_truncExcursionMeasure_apply P hC hA hA1.minorization φ MeasurableSet.univ
      rw [← hsup]
      exact tendsto_atTop_iSup fun m n hmn ↦
        truncExcursionMeasure_mono P hC (hA.measurableSet m) (hA.measurableSet n)
          (hA.mono hmn) hA1.minorization φ univ
    have hc_tendsto : Tendsto c atTop (𝓝 0) := by
      have hlt : (2 : ℝ≥0∞)⁻¹ < 1 := by
        rw [← ENNReal.ofReal_one, show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
          rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
        exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num)
      have hp_half : ∀ᶠ n in atTop, (2 : ℝ≥0∞)⁻¹ ≤ p_ν n :=
        (hp_ν_tendsto.eventually (Ioi_mem_nhds hlt)).mono fun _ h ↦ h.le
      have hupper : Tendsto (fun n ↦ q_φ n * 2) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.mul_const hq_φ_tendsto (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (Eventually.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [hp_half] with n hn
      have hinv_le : (p_ν n)⁻¹ ≤ 2 := by simpa using ENNReal.inv_le_inv.mpr hn
      calc c n = q_φ n * (p_ν n)⁻¹ := rfl
        _ ≤ q_φ n * 2 := by gcongr
    have hμ₂_tendsto : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (r x) ∂(μ₂ n)) atTop (𝓝 0) := by
      have hupper : Tendsto (fun n ↦ c n * ∫⁻ y, ENNReal.ofReal (r y) ∂μ_ν_full) atTop (𝓝 0) := by
        have h := ENNReal.Tendsto.mul_const hc_tendsto (Or.inr hμν_full_r.ne)
        simpa using h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ ↦ zero_le)
        fun n ↦ ?_
      simp only [μ₂, lintegral_smul_measure, smul_eq_mul]
      gcongr
      exact hμν_le n
    exact tendsto_weightedTVDist_ratio_add hA1.measurable_r hA1.one_le_r (μ := μ) (μ₁ := μ_φ)
      (μ₂ := μ₂) hμφ_le (Eventually.of_forall hμφ_pos) hμ_r hμφ_r_tendsto hμφ_univ_tendsto
      hμ₂_tendsto

/-! ### Remark 1: Countable Irreducible Markov Chains -/

/-- **Remark 1 (`FixedStateConvergence-input.tex:30-39`)**:
On a countable measurable space with measurable singletons, an irreducible Markov chain `P` with
stationary probability distribution `π`, a state `z` with `0 < P z {z}`, and a weight `r ≥ 1` with
`∫ r dπ < ∞` satisfies Assumption A1 (`StrongMinorizationLyapunov`) with `C = {z}`,
`λ = (P z {z}).toReal`, `φ = dirac z`, and
`g(x) = E_x ∑_{j=0}^{T({z})-1} r(X_j)`. -/
theorem remark_1_countable_irreducible (P : Kernel S S) [IsMarkovKernel P]
    [Countable S] [MeasurableSingletonClass S]
    (hirr : ∀ x y : S, ∃ k : ℕ, 0 < (P ^ k : Kernel S S) x {y})
    {z : S} (hPzz : 0 < P z {z})
    {π : Measure S} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {r : S → ℝ} (hr : Measurable r) (hr1 : ∀ x, 1 ≤ r x)
    (hπr : ∫⁻ x, ENNReal.ofReal (r x) ∂π < ⊤) :
    ∃ (g : S → ℝ) (b : ℝ),
      (∀ x : S, g x =
        (∫⁻ ω, rewardSumUntil r (firstHitTime {z}) ω
          ∂markovChainLaw (Measure.dirac x) P).toReal) ∧
      StrongMinorizationLyapunov P {z} g r (P z {z}).toReal b (Measure.dirac z) := by
  have hz_meas : MeasurableSet ({z} : Set S) := measurableSet_singleton z
  have := isSFiniteKernel_killedKernel P hz_meas.compl
  set Kc := killedKernel P hz_meas.compl
  have hπ_pos : ∀ x : S, 0 < π {x} := by
    intro x
    obtain ⟨w, hw⟩ : ∃ w : S, 0 < π {w} := by
      by_contra hall; push Not at hall
      have h0 : π univ = 0 := by
        rw [show (univ : Set S) = ⋃ w : S, {w} by ext; simp]
        exact measure_iUnion_null fun w ↦ le_antisymm (hall w) zero_le
      rw [measure_univ] at h0; exact one_ne_zero h0
    obtain ⟨k, hk⟩ := hirr w x
    have hinv_k := congrArg (fun m : Measure S ↦ m {x}) (hπ.pow k).def.symm
    rw [Measure.bind_apply (measurableSet_singleton x) (P ^ k).aemeasurable] at hinv_k
    rw [hinv_k]
    calc (0 : ℝ≥0∞) < (P ^ k : Kernel S S) w {x} * π {w} := ENNReal.mul_pos hk.ne' hw.ne'
      _ = ∫⁻ y in {w}, (P ^ k : Kernel S S) y {x} ∂π := by
          rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
            mul_comm]
      _ ≤ ∫⁻ y, (P ^ k : Kernel S S) y {x} ∂π := setLIntegral_le_lintegral _ _
  set πz : Measure S := π {z} • Measure.dirac z
  set πc : Measure S := π.restrict {z}ᶜ
  have hπ_split : πz + πc = π := by
    ext B hB
    rw [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB, Measure.restrict_apply hB]
    have h2 : π {z} * B.indicator 1 z = π (B ∩ {z}) := by
      by_cases hzB : z ∈ B
      · simp [hzB]
      · have hinter : B ∩ {z} = ∅ := inter_singleton_eq_empty.mpr hzB
        simp [hzB, hinter]
    rw [h2, ← sdiff_eq, measure_inter_add_sdiff B hz_meas]
  have hπc_eq : π {z} • ((P z).restrict {z}ᶜ) + Kc ∘ₘ πc = πc := by
    ext B hB
    have h1 := congrArg (fun m : Measure S ↦ m (B ∩ {z}ᶜ)) hπ.def
    rw [← hπ_split, Measure.comp_add, add_apply, Measure.comp_smul, smul_apply, smul_eq_mul,
      Measure.dirac_bind P.measurable, Measure.bind_apply (hB.inter hz_meas.compl) P.aemeasurable]
      at h1
    rw [add_apply, smul_apply, smul_eq_mul, Measure.restrict_apply hB, Measure.restrict_apply hB,
      Measure.bind_apply hB Kc.aemeasurable]
    have hKc_int : ∫⁻ x, Kc x B ∂πc = ∫⁻ x, P x (B ∩ {z}ᶜ) ∂πc := by
      have hae : ∀ᵐ x ∂πc, x ∈ ({z}ᶜ : Set S) :=
        ae_restrict_mem hz_meas.compl
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [killedKernel_apply_of_mem P hz_meas.compl hx, Measure.restrict_apply hB]
    rw [hKc_int]
    exact h1.trans (by
      rw [← hπ_split, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (hB.inter hz_meas.compl),
        indicator_of_notMem (by simp), mul_zero, zero_add,
        Measure.restrict_apply (hB.inter hz_meas.compl), inter_assoc, inter_self,
        ← Measure.restrict_apply hB])
  have hiter_le : ∀ N : ℕ,
      π {z} • Measure.sum (fun k : Fin N ↦ ((Kc ^ k.1 : Kernel S S) ∘ₘ ((P z).restrict {z}ᶜ))) ≤
        πc := by
    intro N
    induction N with
    | zero =>
      refine Measure.le_iff.mpr fun B hB ↦ ?_
      simp
    | succ N ih =>
      refine Measure.le_iff.mpr fun B hB ↦ ?_
      have hstep : (π {z} • ((P z).restrict {z}ᶜ) + Kc ∘ₘ
          (π {z} • Measure.sum (fun k : Fin N ↦
            ((Kc ^ k.1 : Kernel S S) ∘ₘ ((P z).restrict {z}ᶜ))))) B ≤ πc B := by
        rw [← hπc_eq, add_apply, add_apply]
        refine add_le_add le_rfl ?_
        rw [Measure.bind_apply hB Kc.aemeasurable, Measure.bind_apply hB Kc.aemeasurable]
        exact lintegral_mono' ih le_rfl
      refine le_trans ?_ hstep
      rw [add_apply, Measure.comp_smul, smul_apply, smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, ← mul_add, Measure.sum_apply _ hB, Measure.bind_apply hB
          Kc.aemeasurable, lintegral_sum_measure, tsum_fintype, tsum_fintype, Fin.sum_univ_succ]
      refine le_of_eq (congrArg (π {z} * ·) ?_)
      congr 1
      · simp [pow_zero, Kernel.one_def]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Fin.val_succ, kernel_pow_succ_eq', ← Measure.comp_assoc,
          Measure.bind_apply hB Kc.aemeasurable]
  set μz : Measure S :=
    Measure.dirac z + Measure.sum fun k : ℕ ↦ ((Kc ^ k : Kernel S S) ∘ₘ ((P z).restrict {z}ᶜ))
  have hμz_le : π {z} • μz ≤ π := by
    conv_rhs => rw [← hπ_split]
    rw [smul_add]
    refine add_le_add le_rfl (Measure.le_iff.mpr fun B hB ↦ ?_)
    rw [smul_apply, smul_eq_mul, Measure.sum_apply _ hB, ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]
    refine iSup_le fun N ↦ ?_
    have hN := hiter_le N B
    rw [smul_apply, smul_eq_mul, Measure.sum_apply _ hB, tsum_fintype,
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((Kc ^ k : Kernel S S) ∘ₘ ((P z).restrict {z}ᶜ)) B)]
      at hN
    exact hN
  set G : S → ℝ≥0∞ := fun x ↦
    ∫⁻ ω, rewardSumUntil r (firstHitTime {z}) ω ∂markovChainLaw (Measure.dirac x) P
  set Gz_ret : ℝ≥0∞ :=
    ∫⁻ ω, rewardSumUntil r (firstReturnTime {z}) ω ∂markovChainLaw (Measure.dirac z) P
  have hGz_ret_eq : Gz_ret = ∫⁻ y, ENNReal.ofReal (r y) ∂μz := by
    rw [show Gz_ret = ENNReal.ofReal (r z) + ∫⁻ y, G y ∂(P z) from
      lintegral_rewardSumUntil_firstReturnTime_eq P hz_meas hr z,
      lintegral_add_measure, lintegral_dirac,
      lintegral_sum_measure, ← lintegral_rewardSumUntil_firstHitTime_eq_tsum P hz_meas hr (P z),
      Measure.markovChainLaw_eq_comp,
      Measure.lintegral_bind P.markovChainKernel.aemeasurable
        (measurable_rewardSumUntil_firstHitTime hz_meas hr).aemeasurable]
    congr 1
    refine lintegral_congr fun y ↦ ?_
    rw [Kernel.markovChainKernel_apply]
  have hGz_ret_lt_top : Gz_ret < ⊤ := by
    have hmul_lt : π {z} * Gz_ret < ⊤ := by
      rw [hGz_ret_eq, ← smul_eq_mul, ← lintegral_smul_measure]
      exact lt_of_le_of_lt (lintegral_mono' hμz_le le_rfl) hπr
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (hπ_pos z).ne'] at hmul_lt
    exact lt_irrefl _ hmul_lt
  have hGz_zero : G z = 0 := by
    simp only [G]
    rw [lintegral_rewardSumUntil_firstHitTime_eq_tsum P hz_meas hr (Measure.dirac z)]
    have hres0 : (Measure.dirac z).restrict ({z}ᶜ : Set S) = 0 := by
      ext B hB; rw [Measure.restrict_apply hB, Measure.dirac_apply' _ (hB.inter hz_meas.compl)]
      simp
    simp [hres0]
  have hstep_fin : ∀ w x : S, G w < ⊤ → 0 < P w {x} → G x < ⊤ := by
    intro w x hGw hPwx
    have hint_lt : ∫⁻ y, G y ∂(P w) < ⊤ := by
      by_cases hw : w = z
      · rw [hw]
        have hle : ∫⁻ y, G y ∂(P z) ≤ Gz_ret := by
          rw [show Gz_ret = ENNReal.ofReal (r z) + ∫⁻ y, G y ∂(P z) from
            lintegral_rewardSumUntil_firstReturnTime_eq P hz_meas hr z]
          exact le_add_self
        exact lt_of_le_of_lt hle hGz_ret_lt_top
      · have hle : ∫⁻ y, G y ∂(P w) ≤ G w := by
          rw [show G w = ENNReal.ofReal (r w) + ∫⁻ y, G y ∂(P w) from
            lintegral_rewardSumUntil_firstHitTime_eq_of_notMem P hz_meas hr hw]
          exact le_add_self
        exact lt_of_le_of_lt hle hGw
    have hmul_lt : G x * P w {x} < ⊤ := by
      calc G x * P w {x} = ∫⁻ y in {x}, G y ∂(P w) := by
            rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
              mul_comm]
        _ ≤ ∫⁻ y, G y ∂(P w) := setLIntegral_le_lintegral _ _
        _ < ⊤ := hint_lt
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_mul hPwx.ne'] at hmul_lt
    exact lt_irrefl _ hmul_lt
  have hG_pow_fin : ∀ (k : ℕ) (x : S), 0 < (P ^ k : Kernel S S) z {x} → G x < ⊤ := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [pow_zero, Kernel.one_def, Kernel.id_apply,
        Measure.dirac_apply' _ (measurableSet_singleton x)] at hx
      by_cases hxz : z = x
      · rw [← hxz, hGz_zero]; exact ENNReal.zero_lt_top
      · simp [hxz] at hx
    | succ k ih =>
      intro x hx
      rw [kernel_pow_succ_eq', Kernel.comp_apply' _ _ _ (measurableSet_singleton x),
        lintegral_countable'] at hx
      obtain ⟨w, hw⟩ : ∃ w : S, 0 < P w {x} * (P ^ k : Kernel S S) z {w} := by
        by_contra hall; push Not at hall
        exact hx.ne' (tsum_eq_zero_iff.mpr fun w ↦ le_antisymm (hall w) zero_le)
      have hPwx : 0 < P w {x} := pos_iff_ne_zero.mpr (left_ne_zero_of_mul hw.ne')
      have hPzw : 0 < (P ^ k : Kernel S S) z {w} :=
        pos_iff_ne_zero.mpr (right_ne_zero_of_mul hw.ne')
      exact hstep_fin w x (ih w hPzw) hPwx
  have hG_lt_top : ∀ x : S, G x < ⊤ := fun x ↦ by
    obtain ⟨k, hk⟩ := hirr z x
    exact hG_pow_fin k x hk
  set g : S → ℝ := fun x ↦ (G x).toReal
  set b : ℝ := Gz_ret.toReal
  have hofReal_g : ∀ x : S, ENNReal.ofReal (g x) = G x :=
    fun x ↦ ENNReal.ofReal_toReal (hG_lt_top x).ne
  refine ⟨g, b, fun _ ↦ rfl, ?_⟩
  refine
    { nonempty_C := singleton_nonempty z
      measurableSet_C := hz_meas
      measurable_g := measurable_of_countable g
      nonneg_g := fun _ ↦ ENNReal.toReal_nonneg
      measurable_r := hr
      one_le_r := hr1
      pos_lam := ENNReal.toReal_pos hPzz.ne' (measure_ne_top _ _)
      nonneg_b := ENNReal.toReal_nonneg
      prob_φ := inferInstance
      support_φ := by simp
      bdd_g_on_C := ⟨0, fun x hx ↦ by rw [mem_singleton_iff.mp hx]; simp [g, hGz_zero]⟩
      drift := fun x ↦ ?_
      minorization := ?_ }
  · simp_rw [hofReal_g]
    by_cases hx : x = z
    · rw [hx, hGz_zero, zero_add, indicator_of_mem (mem_singleton z), Pi.one_apply, mul_one,
        ENNReal.ofReal_toReal hGz_ret_lt_top.ne, add_comm]
      exact le_of_eq (lintegral_rewardSumUntil_firstReturnTime_eq P hz_meas hr z).symm
    · rw [indicator_of_notMem (by simpa using hx), mul_zero, ENNReal.ofReal_zero, add_zero,
        add_comm]
      exact le_of_eq (lintegral_rewardSumUntil_firstHitTime_eq_of_notMem P hz_meas hr
        (by simpa using hx)).symm
  · rw [isSmallSetDoeblinMinorized_iff]
    refine ⟨ENNReal.toReal_nonneg, inferInstance, fun x hx B hB ↦ ?_⟩
    rw [mem_singleton_iff.mp hx, ENNReal.ofReal_toReal (measure_ne_top _ _),
      Measure.dirac_apply' _ hB]
    by_cases hzB : z ∈ B
    · simp only [indicator_of_mem hzB, Pi.one_apply, mul_one]
      exact measure_mono (singleton_subset_iff.mpr hzB)
    · simp [hzB]

end Papers.arxiv_2206_11738
