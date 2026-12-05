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

public import Papers.arxiv_2206_11738.LyapunovHits
public import PaperLib.Probability.MarkovChain.HarrisErgodic
public import PaperLib.Probability.MarkovChain.NummelinSplitting

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Regenerative Excursion Measure, Harris Recurrence, and Uniqueness

Regenerative excursion measure $\mu_\pi = \sum_{k=0}^\infty K^k \phi$, finite $r$-cycle bound
(eq. (2.2)), invariance (eq. (2.6)), $\sigma$-finite uniqueness, Harris recurrence, and
resolvent-based $m$-step uniqueness for `arXiv:2206.11738`.

## Main declarations

- `Papers.arxiv_2206_11738.excursionMeasure`: Regenerative excursion measure
  $\mu_\pi = \sum_{k=0}^\infty K^k \phi$ (eq. (2.6)).
- `Papers.arxiv_2206_11738.splitSubKernel_telescope`,
  `Papers.arxiv_2206_11738.tendsto_splitSubKernel_pow_univ_zero`: Telescoping mass balance
  and decay of survival probability $(K^N)(x, S) \to 0$.
- `Papers.arxiv_2206_11738.excursionMeasure_C_eq_inv`,
  `Papers.arxiv_2206_11738.invariant_excursionMeasure`: Eq. (2.6), invariance of $\mu_\pi$
  under $P$ (valid even when $\mu_\pi(S) = \infty$, as needed in Section 4).
- `Papers.arxiv_2206_11738.lintegral_excursionMeasure_le`: Eq. (2.2), finite mean $r$-reward
  over a regenerative cycle ($\le s / \lambda \le 2s/\lambda$).
- `Papers.arxiv_2206_11738.eq_smul_excursionMeasure_of_invariant`: Uniqueness of $\sigma$-finite
  $P$-invariant measures with $\mu(C) < \infty$.
- `Papers.arxiv_2206_11738.isHarrisRecurrent_of_excursion`: Harris recurrence of $P$ from
  strong minorization and almost-sure hitting of $C$.
- `Papers.arxiv_2206_11738.resolventKernel`,
  `Papers.arxiv_2206_11738.eq_of_invariant_of_mStepMinorized`: Uniqueness of stationary
  probability distributions under $m$-step small-set minorization.
-/

public section

namespace Papers.arxiv_2206_11738

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

universe u

variable {S : Type u} [MeasurableSpace S]

/-! ### Regenerative Excursion Measure and Mass-Balance Identities -/

/-- **Regenerative excursion measure** $\mu_\pi = \sum_{k=0}^\infty K^k \phi$ for
the Nummelin pre-regeneration kernel $K = \text{splitSubKernel } P \, hC \, \lambda \, \phi$
(eq. (2.6)). -/
noncomputable def excursionMeasure (P : Kernel S S) {C : Set S} (hC : MeasurableSet C)
    (lam : ℝ) (φ : Measure S) (hmin : IsSmallSetDoeblinMinorized P C lam φ) : Measure S :=
  Measure.sum fun k : ℕ ↦ ((splitSubKernel P hC lam φ hmin) ^ k : Kernel S S) ∘ₘ φ

/-- Definitional unfolding of `excursionMeasure`. -/
theorem excursionMeasure_def (P : Kernel S S) {C : Set S} (hC : MeasurableSet C)
    (lam : ℝ) (φ : Measure S) (hmin : IsSmallSetDoeblinMinorized P C lam φ) :
    excursionMeasure P hC lam φ hmin =
      Measure.sum fun k : ℕ ↦ ((splitSubKernel P hC lam φ hmin) ^ k : Kernel S S) ∘ₘ φ := by rfl

/-- Evaluation of `excursionMeasure` on a measurable set. -/
theorem excursionMeasure_apply (P : Kernel S S) {C : Set S} (hC : MeasurableSet C)
    {lam : ℝ} {φ : Measure S} (hmin : IsSmallSetDoeblinMinorized P C lam φ)
    {B : Set S} (hB : MeasurableSet B) :
    excursionMeasure P hC lam φ hmin B =
      ∑' k : ℕ, (((splitSubKernel P hC lam φ hmin) ^ k : Kernel S S) ∘ₘ φ) B := by
  rw [excursionMeasure_def, Measure.sum_apply _ hB]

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

private lemma lintegral_finset_sum_meas {ι : Type*} (s : Finset ι) {f : ι → S → ℝ≥0∞}
    (hf : ∀ i ∈ s, Measurable (f i)) (μ : Measure S) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    rw [lintegral_add_left (hf a (Finset.mem_cons_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- Lower bound `φ ≤ excursionMeasure` (the `k = 0` term). -/
theorem le_excursionMeasure (P : Kernel S S) {C : Set S} (hC : MeasurableSet C)
    {lam : ℝ} {φ : Measure S} (hmin : IsSmallSetDoeblinMinorized P C lam φ) :
    φ ≤ excursionMeasure P hC lam φ hmin := by
  refine Measure.le_iff.mpr fun B hB ↦ ?_
  rw [excursionMeasure_apply P hC hmin hB]
  calc φ B = (((splitSubKernel P hC lam φ hmin) ^ 0 : Kernel S S) ∘ₘ φ) B := by
        simp [pow_zero, Kernel.one_def]
    _ ≤ ∑' k : ℕ, (((splitSubKernel P hC lam φ hmin) ^ k : Kernel S S) ∘ₘ φ) B :=
        le_tsum (fun k : ℕ ↦ (((splitSubKernel P hC lam φ hmin) ^ k : Kernel S S) ∘ₘ φ) B) 0

private lemma splitSubKernel_apply_add (P : Kernel S S) {C : Set S} (hC : MeasurableSet C)
    {lam : ℝ} {φ : Measure S} (hmin : IsSmallSetDoeblinMinorized P C lam φ)
    (x : S) {B : Set S} :
    P x B = splitSubKernel P hC lam φ hmin x B +
      C.indicator (fun _ ↦ ENNReal.ofReal lam * φ B) x := by
  have h := congrArg (fun m : Measure S ↦ m B) (splitSubKernel_add_eq P hC hmin x).symm
  rw [add_apply] at h
  rw [h]
  congr 1
  by_cases hx : x ∈ C
  · rw [indicator_of_mem hx, indicator_of_mem hx, smul_apply, smul_eq_mul]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]; rfl

private lemma splitSubKernel_apply_univ_of_mem (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} (hC : MeasurableSet C) {lam : ℝ} (hlam : 0 < lam) {φ : Measure S}
    (hmin : IsSmallSetDoeblinMinorized P C lam φ) {x : S} (hx : x ∈ C) :
    splitSubKernel P hC lam φ hmin x univ = ENNReal.ofReal (1 - lam) := by
  have := hmin.isProbabilityMeasure
  have hlam1 : lam ≤ 1 := hmin.eps_le_one ⟨x, hx⟩
  have hadd := splitSubKernel_apply_add P hC hmin x (B := univ)
  rw [measure_univ (μ := P x), indicator_of_mem hx, measure_univ (μ := φ), mul_one] at hadd
  have h1 : ENNReal.ofReal (1 - lam) + ENNReal.ofReal lam = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hlam1) hlam.le, sub_add_cancel, ENNReal.ofReal_one]
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (hadd.symm.trans h1.symm)

/-- Telescoping balance for `splitSubKernel` powers on any starting measure `ξ`:
`∑_{k=0}^{N-1} λ (K^k ξ)(C) + (K^N ξ)(univ) = ξ(univ)`. -/
theorem splitSubKernel_telescope (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} (hC : MeasurableSet C) {lam : ℝ} {φ : Measure S}
    (hmin : IsSmallSetDoeblinMinorized P C lam φ) (ξ : Measure S) (N : ℕ) :
    (∑ k ∈ Finset.range N,
        ENNReal.ofReal lam * (((splitSubKernel P hC lam φ hmin) ^ k : Kernel S S) ∘ₘ ξ) C) +
      (((splitSubKernel P hC lam φ hmin) ^ N : Kernel S S) ∘ₘ ξ) univ = ξ univ := by
  have := hmin.isProbabilityMeasure
  have := isFiniteKernel_splitSubKernel P hC hmin
  set K := splitSubKernel P hC lam φ hmin
  have hstep : ∀ μ : Measure S,
      ENNReal.ofReal lam * μ C + (K ∘ₘ μ) univ = μ univ := by
    intro μ
    rw [Measure.bind_apply MeasurableSet.univ K.aemeasurable, ← lintegral_indicator_const hC,
      ← lintegral_add_left (measurable_const.indicator hC)]
    calc ∫⁻ x, (C.indicator (fun _ ↦ ENNReal.ofReal lam) x + K x univ) ∂μ
        = ∫⁻ _, (1 : ℝ≥0∞) ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          have hadd := splitSubKernel_apply_add P hC hmin x (B := univ)
          rw [measure_univ (μ := P x), measure_univ (μ := φ), mul_one] at hadd
          rw [add_comm, ← hadd]
      _ = μ univ := by simp
  induction N with
  | zero => simp [pow_zero, Kernel.one_def]
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc, kernel_pow_succ_eq', ← Measure.comp_assoc,
      hstep ((K ^ N : Kernel S S) ∘ₘ ξ), ih]

/-- Under almost-sure hitting of `C`, `(splitSubKernel ^ N) x univ → 0` for every `x ∈ S`. -/
theorem tendsto_splitSubKernel_pow_univ_zero (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} (hC : MeasurableSet C) {lam : ℝ} (hlam : 0 < lam) {φ : Measure S}
    (hmin : IsSmallSetDoeblinMinorized P C lam φ)
    (hhit : ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P, firstHitTime C ω < ⊤) :
    ∀ x : S, Tendsto (fun N : ℕ ↦ ((splitSubKernel P hC lam φ hmin) ^ N : Kernel S S) x univ)
      atTop (𝓝 0) := by
  have := hmin.isProbabilityMeasure
  have := isFiniteKernel_splitSubKernel P hC hmin
  have := isSFiniteKernel_killedKernel P hC.compl
  set K := splitSubKernel P hC lam φ hmin
  set Kc := killedKernel P hC.compl
  have hanti : ∀ x, Antitone fun N : ℕ ↦ (K ^ N : Kernel S S) x univ := by
    intro x
    refine antitone_nat_of_succ_le fun N ↦ ?_
    rw [kernel_pow_succ_eq', Kernel.comp_apply' _ _ _ MeasurableSet.univ]
    calc ∫⁻ y, K y univ ∂((K ^ N : Kernel S S) x)
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂((K ^ N : Kernel S S) x) :=
          lintegral_mono fun y ↦ (splitSubKernel_le P hC hmin y univ).trans (by simp)
      _ = (K ^ N : Kernel S S) x univ := by simp
  set L : S → ℝ≥0∞ := fun x ↦ ⨅ N : ℕ, (K ^ N : Kernel S S) x univ
  have hL_le_one : ∀ x, L x ≤ 1 := fun x ↦
    (iInf_le (fun N ↦ (K ^ N : Kernel S S) x univ) 0).trans (by simp [pow_zero, Kernel.one_def])
  have hL_meas : Measurable L :=
    Measurable.iInf fun N ↦ (K ^ N : Kernel S S).measurable_coe MeasurableSet.univ
  have hL_tendsto : ∀ x, Tendsto (fun N : ℕ ↦ (K ^ N : Kernel S S) x univ) atTop (𝓝 (L x)) :=
    fun x ↦ tendsto_atTop_iInf (hanti x)
  have hL_harm : ∀ x : S, L x = ∫⁻ y, L y ∂(K x) := by
    intro x
    have hK_fin : IsFiniteMeasure (K x) := ⟨lt_of_le_of_lt
      (splitSubKernel_le P hC hmin x univ) (by simp)⟩
    have hstep : ∀ N : ℕ, (K ^ (N + 1) : Kernel S S) x univ =
        ∫⁻ y, (K ^ N : Kernel S S) y univ ∂(K x) := by
      intro N
      rw [kernel_pow_succ_eq, Kernel.comp_apply' _ _ _ MeasurableSet.univ]
    have ht1 : Tendsto (fun N ↦ (K ^ (N + 1) : Kernel S S) x univ) atTop (𝓝 (L x)) :=
      (hL_tendsto x).comp (tendsto_add_atTop_nat 1)
    have ht2 : Tendsto (fun N ↦ ∫⁻ y, (K ^ N : Kernel S S) y univ ∂(K x)) atTop
        (𝓝 (∫⁻ y, L y ∂(K x))) := by
      refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞))
        (fun N ↦ (K ^ N : Kernel S S).measurable_coe MeasurableSet.univ)
        (fun N ↦ ae_of_all _ fun y ↦
          (hanti y (Nat.zero_le N)).trans (by simp [pow_zero, Kernel.one_def]))
        (by simp [measure_ne_top]) (ae_of_all _ hL_tendsto)
    simp_rw [hstep] at ht1
    exact tendsto_nhds_unique ht1 ht2
  set M : ℝ≥0∞ := ⨆ x : S, L x
  have hM_le_one : M ≤ 1 := iSup_le hL_le_one
  have hL_le_M : ∀ x, L x ≤ M := fun x ↦ le_iSup L x
  have hL_on_C : ∀ x ∈ C, L x ≤ ENNReal.ofReal (1 - lam) * M := by
    intro x hx
    rw [hL_harm x]
    calc ∫⁻ y, L y ∂(K x) ≤ ∫⁻ _, M ∂(K x) := lintegral_mono hL_le_M
      _ = M * K x univ := by simp
      _ = ENNReal.ofReal (1 - lam) * M := by
          rw [splitSubKernel_apply_univ_of_mem P hC hlam hmin hx, mul_comm]
  have hL_bound : ∀ (N : ℕ) (x : S),
      L x ≤ M * (Kc ^ N : Kernel S S) x univ + ENNReal.ofReal (1 - lam) * M := by
    intro N
    induction N with
    | zero =>
      intro x
      simp only [pow_zero, Kernel.one_def, Kernel.id_apply, measure_univ, mul_one]
      exact (hL_le_M x).trans le_self_add
    | succ N ih =>
      intro x
      by_cases hx : x ∈ C
      · exact (hL_on_C x hx).trans le_add_self
      · rw [hL_harm x, show K x = P x from splitSubKernel_apply_of_notMem P hC hmin hx]
        have hsplit : ∫⁻ y, L y ∂(P x) =
            ∫⁻ y in Cᶜ, L y ∂(P x) + ∫⁻ y in C, L y ∂(P x) := by
          rw [← lintegral_add_compl L hC, add_comm]
        rw [hsplit]
        have h1 : ∫⁻ y in Cᶜ, L y ∂(P x) ≤
            M * (Kc ^ (N + 1) : Kernel S S) x univ +
              ENNReal.ofReal (1 - lam) * M * P x Cᶜ := by
          calc ∫⁻ y in Cᶜ, L y ∂(P x)
              ≤ ∫⁻ y in Cᶜ, (M * (Kc ^ N : Kernel S S) y univ +
                  ENNReal.ofReal (1 - lam) * M) ∂(P x) := lintegral_mono ih
            _ = ∫⁻ y in Cᶜ, M * (Kc ^ N : Kernel S S) y univ ∂(P x) +
                  ENNReal.ofReal (1 - lam) * M * P x Cᶜ := by
                rw [lintegral_add_right _ measurable_const, lintegral_const,
                  Measure.restrict_apply_univ]
            _ = M * (Kc ^ (N + 1) : Kernel S S) x univ +
                  ENNReal.ofReal (1 - lam) * M * P x Cᶜ := by
                rw [lintegral_const_mul _ ((Kc ^ N : Kernel S S).measurable_coe MeasurableSet.univ)]
                congr 2
                rw [kernel_pow_succ_eq, Kernel.comp_apply' _ _ _ MeasurableSet.univ,
                  killedKernel_apply_of_mem P hC.compl (by simpa using hx)]
        have h2 : ∫⁻ y in C, L y ∂(P x) ≤ ENNReal.ofReal (1 - lam) * M * P x C := by
          calc ∫⁻ y in C, L y ∂(P x)
              ≤ ∫⁻ _ in C, ENNReal.ofReal (1 - lam) * M ∂(P x) :=
                setLIntegral_mono' hC fun y hy ↦ hL_on_C y hy
            _ = ENNReal.ofReal (1 - lam) * M * P x C := by
                rw [lintegral_const, Measure.restrict_apply_univ]
        calc ∫⁻ y in Cᶜ, L y ∂(P x) + ∫⁻ y in C, L y ∂(P x)
            ≤ (M * (Kc ^ (N + 1) : Kernel S S) x univ +
                ENNReal.ofReal (1 - lam) * M * P x Cᶜ) +
                ENNReal.ofReal (1 - lam) * M * P x C := add_le_add h1 h2
          _ = M * (Kc ^ (N + 1) : Kernel S S) x univ +
                ENNReal.ofReal (1 - lam) * M * (P x Cᶜ + P x C) := by ring
          _ = M * (Kc ^ (N + 1) : Kernel S S) x univ +
                ENNReal.ofReal (1 - lam) * M := by
              rw [add_comm (P x Cᶜ), measure_add_measure_compl hC, measure_univ (μ := P x), mul_one]
  have hL_le_all : ∀ x : S, L x ≤ ENNReal.ofReal (1 - lam) * M := by
    intro x
    have hM_ne : M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hM_le_one
    have ht : Tendsto (fun N ↦ M * (Kc ^ N : Kernel S S) x univ + ENNReal.ofReal (1 - lam) * M)
        atTop (𝓝 (M * 0 + ENNReal.ofReal (1 - lam) * M)) :=
      (ENNReal.Tendsto.const_mul (tendsto_killedKernel_compl_pow_univ_zero P hC hhit x)
        (Or.inr hM_ne)).add tendsto_const_nhds
    rw [mul_zero, zero_add] at ht
    exact ge_of_tendsto' ht fun N ↦ hL_bound N x
  have hM_le : M ≤ ENNReal.ofReal (1 - lam) * M := iSup_le hL_le_all
  have hM_zero : M = 0 := by
    by_contra hM0
    have hM_ne : M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hM_le_one
    have hlt : ENNReal.ofReal (1 - lam) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by linarith)
    have hstrict : ENNReal.ofReal (1 - lam) * M < 1 * M := by
      rw [mul_comm, mul_comm (1 : ℝ≥0∞) M]
      exact ENNReal.mul_lt_mul_right hM0 hM_ne hlt
    rw [one_mul] at hstrict
    exact not_lt_of_ge hM_le hstrict
  intro x
  have hLx : L x = 0 := le_antisymm ((hL_le_M x).trans hM_zero.le) zero_le
  rw [← hLx]; exact hL_tendsto x

/-- **Equation (2.6)** mass identity: `λ * excursionMeasure C = 1`. -/
theorem excursionMeasure_C_eq_inv (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} (hC : MeasurableSet C) {lam : ℝ} (hlam : 0 < lam) {φ : Measure S}
    (hmin : IsSmallSetDoeblinMinorized P C lam φ)
    (hhit : ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P, firstHitTime C ω < ⊤) :
    ENNReal.ofReal lam * excursionMeasure P hC lam φ hmin C = 1 := by
  have := hmin.isProbabilityMeasure
  have := isFiniteKernel_splitSubKernel P hC hmin
  set K := splitSubKernel P hC lam φ hmin
  have ht_univ : Tendsto (fun N : ℕ ↦ ((K ^ N : Kernel S S) ∘ₘ φ) univ) atTop (𝓝 0) := by
    simp_rw [Measure.bind_apply MeasurableSet.univ (K ^ _).aemeasurable]
    have hzero : (0 : ℝ≥0∞) = ∫⁻ _, (0 : ℝ≥0∞) ∂φ := by simp
    rw [hzero]
    refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞))
      (fun N ↦ (K ^ N : Kernel S S).measurable_coe MeasurableSet.univ)
      (fun N ↦ ae_of_all _ fun x ↦
        (kernel_pow_mono (splitSubKernel_le P hC hmin) N x univ).trans (by simp))
      (by simp) (ae_of_all _ (tendsto_splitSubKernel_pow_univ_zero P hC hlam hmin hhit))
  have ht_sum : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      ENNReal.ofReal lam * ((K ^ k : Kernel S S) ∘ₘ φ) C) atTop
      (𝓝 (ENNReal.ofReal lam * excursionMeasure P hC lam φ hmin C)) := by
    rw [excursionMeasure_apply P hC hmin hC, ← ENNReal.tsum_mul_left]
    exact ENNReal.tendsto_nat_tsum _
  have hadd := ht_sum.add ht_univ
  have hconst : (fun N : ℕ ↦ (∑ k ∈ Finset.range N,
      ENNReal.ofReal lam * ((K ^ k : Kernel S S) ∘ₘ φ) C) + ((K ^ N : Kernel S S) ∘ₘ φ) univ) =
      fun _ ↦ (1 : ℝ≥0∞) := by
    funext N; rw [splitSubKernel_telescope P hC hmin φ N, measure_univ]
  rw [hconst, add_zero] at hadd
  exact tendsto_nhds_unique hadd tendsto_const_nhds

/-- **Equation (2.6)**: `excursionMeasure` is `P`-invariant whenever `C` is hit almost surely
(valid even when `excursionMeasure univ = ⊤`, as needed for unbounded rates in Section 4). -/
theorem invariant_excursionMeasure (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} (hC : MeasurableSet C) {lam : ℝ} (hlam : 0 < lam) {φ : Measure S}
    (hmin : IsSmallSetDoeblinMinorized P C lam φ)
    (hhit : ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P, firstHitTime C ω < ⊤) :
    P.Invariant (excursionMeasure P hC lam φ hmin) := by
  have := hmin.isProbabilityMeasure
  have := isFiniteKernel_splitSubKernel P hC hmin
  set K := splitSubKernel P hC lam φ hmin
  set μ := excursionMeasure P hC lam φ hmin
  rw [Kernel.Invariant]
  ext B hB
  rw [Measure.bind_apply hB P.aemeasurable]
  simp_rw [splitSubKernel_apply_add P hC hmin _ (B := B)]
  rw [lintegral_add_left (K.measurable_coe hB), lintegral_indicator_const hC,
    mul_comm (ENNReal.ofReal lam * φ B), ← mul_assoc, mul_comm (μ C),
    excursionMeasure_C_eq_inv P hC hlam hmin hhit, one_mul]
  rw [show μ = excursionMeasure P hC lam φ hmin from rfl, excursionMeasure_def,
    lintegral_sum_measure, Measure.sum_apply _ hB]
  rw [ennreal_tsum_eq_zero_add (fun i : ℕ ↦ ((K ^ i : Kernel S S) ∘ₘ φ) B), add_comm]
  congr 1
  · simp [pow_zero, Kernel.one_def]
  · refine tsum_congr fun k ↦ ?_
    rw [kernel_pow_succ_eq', ← Measure.comp_assoc, Measure.bind_apply hB K.aemeasurable]

/-- **Equation (2.2)**: Finite mean $r$-reward over a regenerative cycle:
if `E_x ∑_{j < S(C)} r(X_j) ≤ s` for all `x ∈ C`, then
`∫⁻ y, ofReal (r y) ∂(excursionMeasure P hC lam φ hmin) ≤ ofReal (s / lam) < ⊤`.
Valid for any non-negative measurable `r`, including `r / β` in Section 4. -/
theorem lintegral_excursionMeasure_le (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} (hC : MeasurableSet C) {lam s : ℝ} (hlam : 0 < lam) (hs : 0 ≤ s)
    {φ : Measure S} (hmin : IsSmallSetDoeblinMinorized P C lam φ) (hφC : φ Cᶜ = 0)
    {r : S → ℝ} (hr : Measurable r)
    (hS : ∀ x ∈ C, ∫⁻ ω, rewardSumUntil r (firstReturnTime C) ω
      ∂markovChainLaw (Measure.dirac x) P ≤ ENNReal.ofReal s) :
    ∫⁻ y, ENNReal.ofReal (r y) ∂(excursionMeasure P hC lam φ hmin) ≤
      ENNReal.ofReal (s / lam) := by
  have := hmin.isProbabilityMeasure
  have := isFiniteKernel_splitSubKernel P hC hmin
  set K := splitSubKernel P hC lam φ hmin
  have hr_meas : Measurable fun z : S ↦ ENNReal.ofReal (r z) := ENNReal.measurable_ofReal.comp hr
  have hlam1 : lam ≤ 1 := by
    have hne : C.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have h1 : φ univ = 0 := by rw [← compl_empty, ← hempty]; exact hφC
      rw [measure_univ] at h1; exact one_ne_zero h1
    exact hmin.eps_le_one hne
  set F : ℕ → S → ℝ≥0∞ := fun N x ↦
    ∑ k ∈ Finset.range N, ∫⁻ z, ENNReal.ofReal (r z) ∂((K ^ k : Kernel S S) x)
  have hF_mono : ∀ x, Monotone fun N ↦ F N x := fun x m n hmn ↦
    Finset.sum_le_sum_of_subset (Finset.range_mono hmn)
  have hF_rec_all : ∀ (N : ℕ) (x : S), F (N + 1) x = ENNReal.ofReal (r x) + ∫⁻ y, F N y ∂(K x) := by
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
          _ = ∫⁻ ω, rewardSumUntil r (firstReturnTime C) ω
                ∂markovChainLaw (Measure.dirac x) P + M := by
              rw [lintegral_rewardSumUntil_firstReturnTime_eq P hC hr x]
          _ = ∫⁻ ω, rewardSumUntil r (firstHitTime C) ω
                ∂markovChainLaw (Measure.dirac x) P + M := by
              congr 1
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
              have hiff : (j : WithTop ℕ) < firstReturnTime C ω ↔
                  (j : WithTop ℕ) < firstHitTime C ω := by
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
  have hF_on_C : ∀ N : ℕ, ∀ x ∈ C, F N x ≤ ENNReal.ofReal (s / lam) := by
    intro N
    induction N with
    | zero => intro x _; simp [F]
    | succ N ih =>
      intro x hx
      rw [hF_rec_all N x]
      have hKx_univ : K x univ = ENNReal.ofReal (1 - lam) :=
        splitSubKernel_apply_univ_of_mem P hC hlam hmin hx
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
  rw [excursionMeasure_def, lintegral_sum_measure, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  have hsum_eq : ∑ k ∈ Finset.range N,
      ∫⁻ y, ENNReal.ofReal (r y) ∂((K ^ k : Kernel S S) ∘ₘ φ) = ∫⁻ x, F N x ∂φ := by
    simp only [F]
    rw [lintegral_finset_sum_meas _ (fun k _ ↦ hr_meas.lintegral_kernel)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Measure.lintegral_bind (K ^ k).aemeasurable hr_meas.aemeasurable]
  rw [hsum_eq]
  have hφ_C_eq : φ C = 1 := by
    have hadd := measure_add_measure_compl (μ := φ) hC
    rw [hφC, add_zero, measure_univ] at hadd; exact hadd
  calc ∫⁻ x, F N x ∂φ = ∫⁻ x in C, F N x ∂φ := by
        rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hφC)]
    _ ≤ ∫⁻ _ in C, ENNReal.ofReal (s / lam) ∂φ := setLIntegral_mono' hC (hF_on_C N)
    _ = ENNReal.ofReal (s / lam) := by
        rw [lintegral_const, Measure.restrict_apply_univ, hφ_C_eq, mul_one]

/-! ### $\sigma$-Finite Uniqueness, Harris Recurrence, and $m$-Step Uniqueness -/

/-- **Uniqueness of $\sigma$-finite $P$-invariant measures**:
if `P.Invariant μ`, `μ C < ⊤`, `μ` admits a measurable finite-measure cover `E m`, and `C` is
hit almost surely from every `x`, then `μ = (λ * μ C) • excursionMeasure`. -/
theorem eq_smul_excursionMeasure_of_invariant (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} (hC : MeasurableSet C) {lam : ℝ} (hlam : 0 < lam) {φ : Measure S}
    (hmin : IsSmallSetDoeblinMinorized P C lam φ)
    (hhit : ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P, firstHitTime C ω < ⊤)
    {μ : Measure S} (hμ : P.Invariant μ) (hμC : μ C < ⊤)
    (hcover : ∃ E : ℕ → Set S, (∀ m, MeasurableSet (E m)) ∧ (⋃ m, E m) = univ ∧
      ∀ m, μ (E m) < ⊤) :
    μ = (ENNReal.ofReal lam * μ C) • excursionMeasure P hC lam φ hmin := by
  have := hmin.isProbabilityMeasure
  have := isFiniteKernel_splitSubKernel P hC hmin
  set K := splitSubKernel P hC lam φ hmin
  set a : ℝ≥0∞ := ENNReal.ofReal lam * μ C
  set μ₀ := excursionMeasure P hC lam φ hmin
  have hstep_meas : μ = K ∘ₘ μ + a • φ := by
    ext B hB
    have h1 := congrArg (fun m : Measure S ↦ m B) hμ.def.symm
    rw [Measure.bind_apply hB P.aemeasurable] at h1
    simp_rw [splitSubKernel_apply_add P hC hmin _ (B := B)] at h1
    rw [lintegral_add_left (K.measurable_coe hB), lintegral_indicator_const hC,
      ← Measure.bind_apply hB K.aemeasurable] at h1
    rw [h1, add_apply, smul_apply, smul_eq_mul]
    congr 1; ring
  have hiter : ∀ N : ℕ, μ = (K ^ N : Kernel S S) ∘ₘ μ +
      a • Measure.sum (fun k : Fin N ↦ ((K ^ k.1 : Kernel S S) ∘ₘ φ)) := by
    intro N
    induction N with
    | zero => ext B hB; simp [pow_zero, Kernel.one_def]
    | succ N ih =>
      ext B hB
      have hcomp := congrArg (fun m : Measure S ↦ (K ∘ₘ m) B) ih
      rw [Measure.comp_add, Measure.comp_smul] at hcomp
      have h1 := congrArg (fun m : Measure S ↦ m B) hstep_meas
      rw [add_apply, hcomp, add_apply, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul] at h1
      rw [h1, add_apply, smul_apply, smul_eq_mul, kernel_pow_succ_eq', ← Measure.comp_assoc,
        add_assoc]
      congr 1
      rw [Measure.sum_apply _ hB, Measure.bind_apply hB K.aemeasurable, lintegral_sum_measure,
        tsum_fintype, tsum_fintype, Fin.sum_univ_succ, mul_add, add_comm]
      congr 1
      · simp [pow_zero, Kernel.one_def]
      · congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Fin.val_succ, kernel_pow_succ_eq', ← Measure.comp_assoc,
          Measure.bind_apply hB K.aemeasurable]
  have hle : a • μ₀ ≤ μ := by
    refine Measure.le_iff.mpr fun B hB ↦ ?_
    rw [smul_apply, smul_eq_mul, excursionMeasure_apply P hC hmin hB, ENNReal.tsum_eq_iSup_nat,
      ENNReal.mul_iSup]
    refine iSup_le fun N ↦ ?_
    have hN := congrArg (fun m : Measure S ↦ m B) (hiter N)
    rw [add_apply, smul_apply, smul_eq_mul, Measure.sum_apply _ hB, tsum_fintype,
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((K ^ k : Kernel S S) ∘ₘ φ) B)] at hN
    rw [hN]; exact le_add_self
  have hC_eq : (a • μ₀) C = μ C := by
    rw [smul_apply, smul_eq_mul, show a * μ₀ C = μ C * (ENNReal.ofReal lam * μ₀ C) by ring,
      excursionMeasure_C_eq_inv P hC hlam hmin hhit, mul_one]
  obtain ⟨E, hE_meas, hE_union, hE_fin⟩ := hcover
  set D : ℕ → Set S := disjointed E
  have hD_meas : ∀ m, MeasurableSet (D m) := MeasurableSet.disjointed hE_meas
  have hD_disj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed E
  have hD_union : (⋃ m, D m) = univ := by rw [iUnion_disjointed, hE_union]
  have hD_fin : ∀ m, μ (D m) < ⊤ := fun m ↦ lt_of_le_of_lt (measure_mono (disjointed_subset E m))
    (hE_fin m)
  have hD_fin_sub : ∀ m, IsFiniteMeasure ((a • μ₀).restrict (D m)) := fun m ↦
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (hle (D m)) (hD_fin m)⟩
  set η : Measure S := Measure.sum fun m ↦ μ.restrict (D m) - (a • μ₀).restrict (D m)
  have hsplit_cover : ∀ (ν : Measure S) {B : Set S}, MeasurableSet B →
      ν B = ∑' m, ν (B ∩ D m) := by
    intro ν B hB
    have hB_eq : B = ⋃ m, (B ∩ D m) := by rw [← inter_iUnion, hD_union, inter_univ]
    conv_lhs => rw [hB_eq]
    exact measure_iUnion (hD_disj.mono fun _ _ h ↦ h.mono inter_subset_right inter_subset_right)
      fun m ↦ hB.inter (hD_meas m)
  have hdecomp : a • μ₀ + η = μ := by
    ext B hB
    rw [add_apply, Measure.sum_apply _ hB, hsplit_cover μ hB, hsplit_cover (a • μ₀) hB,
      ← tsum_add]
    refine tsum_congr fun m ↦ ?_
    have := hD_fin_sub m
    have hle_m : (a • μ₀).restrict (D m) ≤ μ.restrict (D m) := Measure.restrict_mono le_rfl hle
    rw [Measure.sub_apply hB hle_m, Measure.restrict_apply hB, Measure.restrict_apply hB,
      add_comm, tsub_add_cancel_of_le (hle (B ∩ D m))]
  have hηC : η C = 0 := by
    have h := congrArg (fun m : Measure S ↦ m C) hdecomp
    rw [add_apply, hC_eq] at h
    exact (ENNReal.add_right_inj hμC.ne).mp (h.trans (add_zero _).symm)
  have hμ₀_inv : P.Invariant (a • μ₀) := by
    rw [Kernel.Invariant, Measure.comp_smul, (invariant_excursionMeasure P hC hlam hmin hhit).def]
  have hη_inv : P.Invariant η := by
    rw [Kernel.Invariant]
    ext B hB
    rw [hsplit_cover (P ∘ₘ η) hB, hsplit_cover η hB]
    refine tsum_congr fun m ↦ ?_
    set Bm := B ∩ D m
    have hfin_m : (a • μ₀) Bm ≠ ⊤ :=
      (lt_of_le_of_lt (hle Bm) (lt_of_le_of_lt (measure_mono inter_subset_right) (hD_fin m))).ne
    have hsum_inv : (a • μ₀) Bm + (P ∘ₘ η) Bm = (a • μ₀) Bm + η Bm := by
      have h1 := congrArg (fun m' : Measure S ↦ (P ∘ₘ m') Bm) hdecomp
      rw [Measure.comp_add, add_apply, hμ₀_inv.def, hμ.def] at h1
      have h2 := congrArg (fun m' : Measure S ↦ m' Bm) hdecomp
      rw [add_apply] at h2
      exact h1.trans h2.symm
    exact (ENNReal.add_right_inj hfin_m).mp hsum_inv
  have hη_zero : η = 0 := by
    have hsum0 : ∫⁻ x, (∑' k : ℕ, (P ^ k : Kernel S S) x C) ∂η = 0 := by
      rw [lintegral_tsum fun k ↦ ((P ^ k : Kernel S S).measurable_coe hC).aemeasurable]
      refine tsum_eq_zero_iff.mpr fun k ↦ ?_
      rw [← Measure.bind_apply hC (P ^ k).aemeasurable, (hη_inv.pow k).def, hηC]
    have hpos : ∀ x : S, 0 < ∑' k : ℕ, (P ^ k : Kernel S S) x C := by
      intro x
      obtain ⟨k, hk⟩ := exists_pow_apply_pos_of_hit_ae P hC hhit x
      exact lt_of_lt_of_le hk (le_tsum (fun j : ℕ ↦ (P ^ j : Kernel S S) x C) k)
    have hae : ∀ᵐ x ∂η, ∑' k : ℕ, (P ^ k : Kernel S S) x C = 0 :=
      (lintegral_eq_zero_iff (Measurable.tsum fun k ↦ (P ^ k : Kernel S S).measurable_coe hC)).mp
        hsum0
    have huniv : η univ = 0 := by
      rw [ae_iff] at hae
      have heq : {x : S | ¬∑' k : ℕ, (P ^ k : Kernel S S) x C = 0} = univ :=
        eq_univ_of_forall fun x ↦ (hpos x).ne'
      rwa [heq] at hae
    exact Measure.measure_univ_eq_zero.mp huniv
  rw [← hdecomp, hη_zero, add_zero]

/-- **Harris recurrence** from strong minorization and almost-sure hitting of `C`:
the normalized excursion probability measure `π` is invariant and `P.IsHarrisRecurrent π`. -/
theorem isHarrisRecurrent_of_excursion (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} (hC : MeasurableSet C) {lam : ℝ} (hlam : 0 < lam) {φ : Measure S}
    (hmin : IsSmallSetDoeblinMinorized P C lam φ)
    (hhit : ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P, firstHitTime C ω < ⊤)
    (hfin : excursionMeasure P hC lam φ hmin univ < ⊤) :
    let π := (excursionMeasure P hC lam φ hmin univ)⁻¹ • excursionMeasure P hC lam φ hmin
    IsProbabilityMeasure π ∧ P.Invariant π ∧ P.IsHarrisRecurrent π := by
  have := hmin.isProbabilityMeasure
  have := isFiniteKernel_splitSubKernel P hC hmin
  set μ := excursionMeasure P hC lam φ hmin
  have hμ_pos : 0 < μ univ := by
    calc (0 : ℝ≥0∞) < 1 := zero_lt_one
      _ = φ univ := measure_univ.symm
      _ ≤ μ univ := le_excursionMeasure P hC hmin univ
  set π := (μ univ)⁻¹ • μ
  have hπ_prob : IsProbabilityMeasure π := ⟨by
    simp only [π, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hμ_pos.ne' hfin.ne⟩
  have hπ_inv : P.Invariant π := by
    rw [Kernel.Invariant, Measure.comp_smul,
      (invariant_excursionMeasure P hC hlam hmin hhit).def]
  have hπ_irred : Kernel.IsIrreducible π P := by
    refine ⟨fun B hB hπB x ↦ ?_⟩
    have hμB : 0 < μ B := by
      by_contra h0; push Not at h0
      have hB0 : μ B = 0 := le_antisymm h0 zero_le
      simp [π, smul_apply, hB0] at hπB
    rw [excursionMeasure_apply P hC hmin hB] at hμB
    obtain ⟨j, hj⟩ : ∃ j : ℕ, 0 < (((splitSubKernel P hC lam φ hmin) ^ j : Kernel S S) ∘ₘ φ) B := by
      by_contra hall; push Not at hall
      have h0 : ∑' j : ℕ, (((splitSubKernel P hC lam φ hmin) ^ j : Kernel S S) ∘ₘ φ) B = 0 :=
        tsum_eq_zero_iff.mpr fun j ↦ le_antisymm (hall j) zero_le
      exact hμB.ne' h0
    have hPjφ : 0 < ((P ^ j : Kernel S S) ∘ₘ φ) B :=
      lt_of_lt_of_le hj (kernel_pow_comp_mono (splitSubKernel_le P hC hmin) le_rfl j B)
    obtain ⟨k, hk⟩ := exists_pow_apply_pos_of_hit_ae P hC hhit x
    refine ⟨j + 1 + k, ?_⟩
    have hcomp_step : ∀ y ∈ C,
        ENNReal.ofReal lam * ((P ^ j : Kernel S S) ∘ₘ φ) B ≤
          ((P ^ j : Kernel S S) ∘ₖ P) y B := by
      intro y hy
      rw [Kernel.comp_apply' _ _ _ hB, Measure.bind_apply hB (P ^ j).aemeasurable]
      calc ENNReal.ofReal lam * ∫⁻ z, (P ^ j : Kernel S S) z B ∂φ
          = ∫⁻ z, (P ^ j : Kernel S S) z B ∂(ENNReal.ofReal lam • φ) := by
            rw [lintegral_smul_measure, smul_eq_mul]
        _ ≤ ∫⁻ z, (P ^ j : Kernel S S) z B ∂(P y) :=
            lintegral_mono' (hmin.smul_le hy) le_rfl
    have hpos_prod : 0 < (P ^ k : Kernel S S) x C *
        (ENNReal.ofReal lam * ((P ^ j : Kernel S S) ∘ₘ φ) B) :=
      ENNReal.mul_pos hk.ne' (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hlam).ne' hPjφ.ne').ne'
    refine lt_of_lt_of_le hpos_prod ?_
    rw [kernel_pow_add_eq, kernel_pow_add_eq, pow_one, Kernel.comp_apply' _ _ _ hB]
    calc (P ^ k : Kernel S S) x C * (ENNReal.ofReal lam * ((P ^ j : Kernel S S) ∘ₘ φ) B)
        = ∫⁻ _ in C, ENNReal.ofReal lam * ((P ^ j : Kernel S S) ∘ₘ φ) B
            ∂((P ^ k : Kernel S S) x) := by
          rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
      _ ≤ ∫⁻ y in C, ((P ^ j : Kernel S S) ∘ₖ P) y B ∂((P ^ k : Kernel S S) x) :=
          setLIntegral_mono' hC hcomp_step
      _ ≤ ∫⁻ y, ((P ^ j : Kernel S S) ∘ₖ P) y B ∂((P ^ k : Kernel S S) x) :=
          setLIntegral_le_lintegral _ _
  refine ⟨hπ_prob, hπ_inv, ?_⟩
  rw [Kernel.isHarrisRecurrent_iff]
  intro x B hB hπB
  set E : Set (ℕ → S) := {ω : ℕ → S | ∃ᶠ n in atTop, ω n ∈ B}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋂ m : ℕ, ⋃ n ≥ m, {ω : ℕ → S | ω n ∈ B} := by
      ext ω; simp [E, Filter.frequently_atTop]
    rw [heq]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun _ ↦ (measurable_pi_apply n) hB
  have hE_shift : (fun ω : ℕ → S ↦ fun n ↦ ω (n + 1)) ⁻¹' E = E := by
    ext ω
    simp only [mem_preimage, E, mem_ofPred_eq, Filter.frequently_atTop]
    exact ⟨fun h m ↦ let ⟨n, hn, hB'⟩ := h m; ⟨n + 1, by omega, hB'⟩,
      fun h m ↦ let ⟨n, hn, hB'⟩ := h (m + 1); ⟨n - 1, by omega, by
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]⟩⟩
  set h : S → ℝ≥0∞ := fun y ↦ markovChainLaw (Measure.dirac y) P E
  have hh_meas : Measurable h := by
    have heq : h = fun y ↦ P.markovChainKernel y E := by
      funext y; rw [Kernel.markovChainKernel_apply]
    rw [heq]; exact P.markovChainKernel.measurable_coe hE_meas
  have hh_harm : ∀ y : S, h y = ∫⁻ z, h z ∂(P y) := by
    intro y
    change markovChainLaw (Measure.dirac y) P E = _
    rw [← hE_shift, ← Measure.map_apply
      (Measurable.of_eval fun n ↦ measurable_pi_apply (n + 1)) hE_meas,
      markovChainLaw_map_shift_eq P y, Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hE_meas P.markovChainKernel.aemeasurable]
    refine lintegral_congr fun z ↦ ?_
    rw [Kernel.markovChainKernel_apply]
  have hπ_E : markovChainLaw π P E = 1 :=
    hπ_inv.markovChainLaw_frequently_eq_one_of_isIrreducible hB hπB
  set u : S → ℝ≥0∞ := fun y ↦ 1 - h y
  have hu_meas : Measurable u := measurable_const.sub hh_meas
  have hu_le_one : ∀ y, u y ≤ 1 := fun y ↦ tsub_le_self
  have hh_ae_π : ∀ᵐ y ∂π, h y = 1 := by
    have hint : ∫⁻ y, h y ∂π = 1 := by
      rw [← hπ_E, Measure.markovChainLaw_eq_comp,
        Measure.bind_apply hE_meas P.markovChainKernel.aemeasurable]
      refine lintegral_congr fun y ↦ ?_; rw [Kernel.markovChainKernel_apply]
    have hsub : ∫⁻ y, u y ∂π = 0 := by
      have hadd : ∫⁻ y, u y ∂π + ∫⁻ y, h y ∂π = 1 := by
        rw [← lintegral_add_left hu_meas]
        have h1 : ∀ y, u y + h y = 1 := fun y ↦ tsub_add_cancel_of_le prob_le_one
        simp_rw [h1]; simp
      rw [hint] at hadd
      exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp (hadd.trans (zero_add 1).symm)
    filter_upwards [(lintegral_eq_zero_iff hu_meas).mp hsub] with y hy
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hy)
  have hh_ae_φ : ∀ᵐ y ∂φ, h y = 1 := by
    have hφ_le : φ ≤ (μ univ) • π := by
      have hμ_eq : (μ univ) • π = μ := by
        simp only [π, smul_smul, ENNReal.mul_inv_cancel hμ_pos.ne' hfin.ne, one_smul]
      rw [hμ_eq]; exact le_excursionMeasure P hC hmin
    rw [ae_iff] at hh_ae_π ⊢
    have h0 : ((μ univ) • π) {y | ¬h y = 1} = 0 := by simp [smul_apply, hh_ae_π]
    exact le_antisymm ((hφ_le _).trans h0.le) zero_le
  set K := splitSubKernel P hC lam φ hmin
  have hu_φ : ∫⁻ y, u y ∂φ = 0 := by
    refine (lintegral_eq_zero_iff hu_meas).mpr ?_
    filter_upwards [hh_ae_φ] with y hy; simp [u, hy]
  have hu_K : ∀ y : S, u y = ∫⁻ z, u z ∂(K y) := by
    intro y
    have hP_u : u y = ∫⁻ z, u z ∂(P y) := by
      have hadd : ∫⁻ z, u z ∂(P y) + ∫⁻ z, h z ∂(P y) = 1 := by
        rw [← lintegral_add_left hu_meas]
        have h1 : ∀ z, u z + h z = 1 := fun z ↦ tsub_add_cancel_of_le prob_le_one
        simp_rw [h1]; simp
      rw [← hh_harm y] at hadd
      have h1 : u y + h y = 1 := tsub_add_cancel_of_le prob_le_one
      exact (ENNReal.add_left_inj (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)).mp
        (h1.trans hadd.symm)
    rw [hP_u, ← splitSubKernel_add_eq P hC hmin y, lintegral_add_measure]
    by_cases hy : y ∈ C
    · rw [indicator_of_mem hy, lintegral_smul_measure, smul_eq_mul, hu_φ, mul_zero, add_zero]
    · rw [indicator_of_notMem hy, lintegral_zero_measure, add_zero]
  have hu_pow : ∀ (N : ℕ) (y : S), u y = ∫⁻ z, u z ∂((K ^ N : Kernel S S) y) := by
    intro N
    induction N with
    | zero => intro y; rw [pow_zero, Kernel.one_def, Kernel.id_apply, lintegral_dirac' _ hu_meas]
    | succ N ih =>
      intro y
      rw [hu_K y]
      have hstep : (fun z ↦ u z) = fun z ↦ ∫⁻ w, u w ∂((K ^ N : Kernel S S) z) :=
        funext ih
      conv_lhs => rw [hstep]
      rw [kernel_pow_succ_eq, Kernel.comp_apply,
        Measure.lintegral_bind (K ^ N).aemeasurable hu_meas.aemeasurable]
  have hu_le_pow : ∀ N : ℕ, u x ≤ (K ^ N : Kernel S S) x univ := by
    intro N
    rw [hu_pow N x]
    calc ∫⁻ z, u z ∂((K ^ N : Kernel S S) x)
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂((K ^ N : Kernel S S) x) := lintegral_mono hu_le_one
      _ = (K ^ N : Kernel S S) x univ := by simp
  have hu_zero : u x = 0 :=
    le_antisymm (ge_of_tendsto' (tendsto_splitSubKernel_pow_univ_zero P hC hlam hmin hhit x)
      hu_le_pow) zero_le
  exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hu_zero)

/-! ### Resolvent Kernel and Uniqueness for $m$-Step Minorization -/

/-- Dyadic resolvent kernel $K_{1/2}(x, B) = \sum_{j=0}^\infty 2^{-(j+1)} (P^j)(x, B)$. -/
noncomputable def resolventKernel (P : Kernel S S) : Kernel S S where
  toFun x := Measure.sum fun j : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (j + 1)) • (P ^ j : Kernel S S) x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    simp_rw [Measure.sum_apply _ hB, smul_apply, smul_eq_mul]
    exact Measurable.tsum fun j ↦ measurable_const.mul ((P ^ j : Kernel S S).measurable_coe hB)

private lemma resolventKernel_apply_set (P : Kernel S S) (x : S) {B : Set S}
    (hB : MeasurableSet B) :
    resolventKernel P x B = ∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (j + 1) * (P ^ j : Kernel S S) x B := by
  change (Measure.sum fun j : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (j + 1)) • (P ^ j : Kernel S S) x) B = _
  rw [Measure.sum_apply _ hB]
  simp_rw [smul_apply, smul_eq_mul]

private lemma half_geom_eq_one :
    (2 : ℝ≥0∞)⁻¹ * (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ = 1 := by
  have h1 : (1 - (2 : ℝ≥0∞)⁻¹) = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_one, show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_sub 1 (by norm_num)]
    norm_num
  rw [h1]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

/-- `resolventKernel P` is a Markov kernel whenever `P` is a Markov kernel. -/
theorem isMarkovKernel_resolventKernel (P : Kernel S S) [IsMarkovKernel P] :
    IsMarkovKernel (resolventKernel P) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [resolventKernel_apply_set P x MeasurableSet.univ]
  have hterm : ∀ j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (j + 1) * (P ^ j : Kernel S S) x univ =
      (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ j := by
    intro j
    rw [measure_univ, mul_one, pow_succ']
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact half_geom_eq_one

/-- Every `P`-invariant measure is `resolventKernel P`-invariant. -/
theorem invariant_resolventKernel {P : Kernel S S}
    {π : Measure S} (hπ : P.Invariant π) : (resolventKernel P).Invariant π := by
  rw [Kernel.Invariant]
  ext B hB
  rw [Measure.bind_apply hB (resolventKernel P).aemeasurable]
  simp_rw [resolventKernel_apply_set P _ hB]
  rw [lintegral_tsum (f := fun j x ↦ (2 : ℝ≥0∞)⁻¹ ^ (j + 1) * (P ^ j : Kernel S S) x B) fun j ↦
    (measurable_const.mul ((P ^ j : Kernel S S).measurable_coe hB)).aemeasurable]
  have hterm : ∀ j : ℕ,
      ∫⁻ x, (2 : ℝ≥0∞)⁻¹ ^ (j + 1) * (P ^ j : Kernel S S) x B ∂π =
        ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ j) * π B := by
    intro j
    rw [lintegral_const_mul _ ((P ^ j : Kernel S S).measurable_coe hB),
      ← Measure.bind_apply hB (P ^ j).aemeasurable, (hπ.pow j).def, pow_succ']
  simp_rw [hterm, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    half_geom_eq_one, one_mul]

/-- **Uniqueness of stationary probability distributions under $m$-step minorization**:
if `P ^ m` is small-set minorized on `C` with `λ > 0` and every `x` can reach `C` in some
finite number of steps (not necessarily a multiple of `m`), then `P` has at most one
stationary probability measure. -/
theorem eq_of_invariant_of_mStepMinorized (P : Kernel S S) [IsMarkovKernel P]
    {m : ℕ} {C : Set S} (hC : MeasurableSet C) {lam : ℝ} (hlam : 0 < lam) {φ : Measure S}
    (hmin : IsSmallSetDoeblinMinorized (P ^ m : Kernel S S) C lam φ)
    (hacc : ∀ x : S, ∃ k : ℕ, 0 < (P ^ k : Kernel S S) x C)
    {π₁ π₂ : Measure S} [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (h₁ : P.Invariant π₁) (h₂ : P.Invariant π₂) : π₁ = π₂ := by
  have := isMarkovKernel_resolventKernel P
  have := hmin.isProbabilityMeasure
  set δ : ℝ := (2 : ℝ)⁻¹ ^ (m + 1) * lam
  have hδ_pos : 0 < δ := by positivity
  have hmin_res : IsSmallSetDoeblinMinorized (resolventKernel P) C δ φ := by
    rw [isSmallSetDoeblinMinorized_iff]
    refine ⟨hδ_pos.le, hmin.isProbabilityMeasure, fun x hx B hB ↦ ?_⟩
    rw [resolventKernel_apply_set P x hB]
    have hcoeff : ENNReal.ofReal δ = (2 : ℝ≥0∞)⁻¹ ^ (m + 1) * ENNReal.ofReal lam := by
      simp only [δ]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [hcoeff, mul_assoc]
    calc (2 : ℝ≥0∞)⁻¹ ^ (m + 1) * (ENNReal.ofReal lam * φ B)
        ≤ (2 : ℝ≥0∞)⁻¹ ^ (m + 1) * (P ^ m : Kernel S S) x B := by
          gcongr; exact hmin.le_apply hx hB
      _ ≤ ∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (j + 1) * (P ^ j : Kernel S S) x B :=
          le_tsum (fun j : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (j + 1) * (P ^ j : Kernel S S) x B) m
  have hacc_res : IsAccessibleSmallSetMinorized (resolventKernel P) 1 C δ φ := by
    rw [isAccessibleSmallSetMinorized_iff]
    refine ⟨one_pos, hδ_pos, hC, by simpa [pow_one] using hmin_res, fun x ↦ ⟨1, ?_⟩⟩
    rw [one_mul, pow_one, resolventKernel_apply_set P x hC]
    obtain ⟨k, hk⟩ := hacc x
    refine lt_of_lt_of_le ?_
      (le_tsum (fun j : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (j + 1) * (P ^ j : Kernel S S) x C) k)
    exact ENNReal.mul_pos (pow_ne_zero _ (by simp)) hk.ne'
  exact hacc_res.eq_of_invariant (invariant_resolventKernel h₁) (invariant_resolventKernel h₂)

end Papers.arxiv_2206_11738
