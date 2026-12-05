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

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Continuous-Time Markov Jump Processes (Section 4)

Repaired Theorem 4 (`thm::Markov-jump-process-fixed-state-convergence`) and a
counterexample to literal Theorem 4 under `JumpProcessLyapunovLiteral` for `arXiv:2206.11738`.

## Main declarations

- `Papers.arxiv_2206_11738.eq_of_isJumpProcessStationary`: Uniqueness of stationary
  probability distributions of a Markov jump process from strong minorization and almost-sure
  hitting of `C` by the embedded chain.
- `Papers.arxiv_2206_11738.theorem_4_markov_jump_process_convergence`: Repaired Theorem 4
  establishing uniqueness of the untruncated and truncated stationary distributions and
  $r$-weighted total variation convergence $\|\pi_n - \pi\|_r \to 0$.
- `Papers.arxiv_2206_11738.counterexample_literal_theorem_4`: Concrete counterexample on `ℝ`
  satisfying literal Assumption A4 (`JumpProcessLyapunovLiteral`) for which $r \notin L^1(\pi)$,
  $r \notin L^1(\pi_n)$, and $\sup_{|f| \le r,\, f \text{ bounded}} |\pi_n(f) - \pi(f)| = \infty$
  for every $n$.
-/

public section

namespace Papers.arxiv_2206_11738

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

universe u

section JumpProcessTheory

variable {S : Type u} [MeasurableSpace S]

/-! ### Rate-Weighting (`withDensity`) and Excursion-Sum Helpers -/

private noncomputable def kernelPowSum (K : Kernel S S) (ξ : Measure S) : Measure S :=
  Measure.sum fun k : ℕ ↦ ((K ^ k : Kernel S S) ∘ₘ ξ)

private lemma withDensity_withDensity_of_mul_eq_one (μ : Measure S)
    {f g : S → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ x, f x * g x = 1) :
    (μ.withDensity f).withDensity g = μ := by
  ext B hB
  rw [withDensity_apply _ hB, ← lintegral_indicator hB,
    lintegral_withDensity_eq_lintegral_mul _ hf (hg.indicator hB)]
  have heq : ∫⁻ x, (f * B.indicator g) x ∂μ = ∫⁻ x, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ B
    · simp [hx, hfg x]
    · simp [hx]
  rw [heq, lintegral_indicator_const hB, one_mul]

private lemma withDensity_smul_measure (a : ℝ≥0∞) (μ : Measure S) {f : S → ℝ≥0∞} :
    (a • μ).withDensity f = a • (μ.withDensity f) := by
  ext B hB
  rw [withDensity_apply _ hB, smul_apply, smul_eq_mul, withDensity_apply _ hB,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

private lemma withDensity_add_measure (μ₁ μ₂ : Measure S) {f : S → ℝ≥0∞} :
    (μ₁ + μ₂).withDensity f = μ₁.withDensity f + μ₂.withDensity f := by
  ext B hB
  rw [withDensity_apply _ hB, add_apply, withDensity_apply _ hB, withDensity_apply _ hB,
    Measure.restrict_add, lintegral_add_measure]

private lemma ofReal_mul_ofReal_inv {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal x * ENNReal.ofReal x⁻¹ = 1 := by
  rw [← ENNReal.ofReal_mul hx.le, mul_inv_cancel₀ hx.ne', ENNReal.ofReal_one]

private lemma ofReal_inv_mul_ofReal {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal x⁻¹ * ENNReal.ofReal x = 1 := by
  rw [mul_comm, ofReal_mul_ofReal_inv hx]

private lemma lintegral_inv_beta_pos {β : S → ℝ} (hβ : Measurable β) (hβ_pos : ∀ x, 0 < β x)
    {φ : Measure S} [IsProbabilityMeasure φ] :
    0 < ∫⁻ y, ENNReal.ofReal ((β y)⁻¹) ∂φ := by
  by_contra h0
  push Not at h0
  have heq : ∫⁻ y, ENNReal.ofReal ((β y)⁻¹) ∂φ = 0 := le_antisymm h0 zero_le
  have hae : ∀ᵐ y ∂φ, ENNReal.ofReal ((β y)⁻¹) = 0 :=
    (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hβ.inv)).mp heq
  rw [ae_iff] at hae
  have huniv : {y : S | ¬ENNReal.ofReal ((β y)⁻¹) = 0} = univ :=
    eq_univ_of_forall fun y ↦ (ENNReal.ofReal_pos.mpr (inv_pos.mpr (hβ_pos y))).ne'
  rw [huniv, measure_univ] at hae
  exact one_ne_zero hae

/-! ### Uniqueness of Stationary Distributions for Markov Jump Processes -/

/-- If the embedded jump kernel `K` is strongly minorized on `C` by `lam • φ` (`lam > 0`), hits
`C` almost surely from every state, and `β > 0` is measurable, then any two stationary probability
distributions of the jump process `(β, K)` coincide. -/
theorem eq_of_isJumpProcessStationary {β : S → ℝ} {K : Kernel S S} [IsMarkovKernel K]
    {C : Set S} (hC : MeasurableSet C) {lam : ℝ} (hlam : 0 < lam) {φ : Measure S}
    (hmin : IsSmallSetDoeblinMinorized K C lam φ)
    (hhit : ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) K, firstHitTime C ω < ⊤)
    (hβ : Measurable β) (hβ_pos : ∀ x, 0 < β x)
    {π₁ π₂ : Measure S}
    (h₁ : IsJumpProcessStationary β K π₁) (h₂ : IsJumpProcessStationary β K π₂) :
    π₁ = π₂ := by
  have := hmin.isProbabilityMeasure
  set μ₀ : Measure S :=
    (excursionMeasure K hC lam φ hmin).withDensity (fun x ↦ ENNReal.ofReal ((β x)⁻¹))
  have hchar : ∀ π' : Measure S, IsJumpProcessStationary β K π' → π' = (μ₀ univ)⁻¹ • μ₀ := by
    intro π' hπ'
    rw [isJumpProcessStationary_iff] at hπ'
    obtain ⟨hπ'_prob, hη'_inv⟩ := hπ'
    set η' : Measure S := π'.withDensity (fun x ↦ ENNReal.ofReal (β x))
    have hη'_back : η'.withDensity (fun x ↦ ENNReal.ofReal ((β x)⁻¹)) = π' :=
      withDensity_withDensity_of_mul_eq_one π' (ENNReal.measurable_ofReal.comp hβ)
        (ENNReal.measurable_ofReal.comp hβ.inv) (fun x ↦ ofReal_mul_ofReal_inv (hβ_pos x))
    have hη'C : η' C < ⊤ := by
      have hc0_pos : 0 < ENNReal.ofReal lam * ∫⁻ y, ENNReal.ofReal ((β y)⁻¹) ∂φ :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hlam).ne'
          (lintegral_inv_beta_pos hβ hβ_pos).ne'
      have h1 : (ENNReal.ofReal lam * ∫⁻ y, ENNReal.ofReal ((β y)⁻¹) ∂φ) * η' C ≤ 1 := by
        calc (ENNReal.ofReal lam * ∫⁻ y, ENNReal.ofReal ((β y)⁻¹) ∂φ) * η' C
            = ∫⁻ _ in C, ENNReal.ofReal lam * ∫⁻ y, ENNReal.ofReal ((β y)⁻¹) ∂φ ∂η' := by
              rw [lintegral_const, Measure.restrict_apply_univ]
          _ = ∫⁻ _ in C, ∫⁻ y, ENNReal.ofReal ((β y)⁻¹) ∂(ENNReal.ofReal lam • φ) ∂η' := by
              simp_rw [lintegral_smul_measure, smul_eq_mul]
          _ ≤ ∫⁻ x in C, ∫⁻ y, ENNReal.ofReal ((β y)⁻¹) ∂(K x) ∂η' :=
              setLIntegral_mono' hC fun x hx ↦ lintegral_mono' (hmin.smul_le hx) le_rfl
          _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((β y)⁻¹) ∂(K x) ∂η' :=
              setLIntegral_le_lintegral _ _
          _ = ∫⁻ y, ENNReal.ofReal ((β y)⁻¹) ∂(K ∘ₘ η') :=
              (Measure.lintegral_bind (f := fun y ↦ ENNReal.ofReal ((β y)⁻¹)) K.aemeasurable
                (ENNReal.measurable_ofReal.comp hβ.inv).aemeasurable).symm
          _ = ∫⁻ y, ENNReal.ofReal ((β y)⁻¹) ∂η' := by rw [hη'_inv.def]
          _ = π' univ := by
              rw [← hη'_back, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
          _ = 1 := measure_univ
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hc0_pos.ne'] at h1
      exact not_le_of_gt ENNReal.one_lt_top h1
    have hcover : ∃ E : ℕ → Set S, (∀ m, MeasurableSet (E m)) ∧ (⋃ m, E m) = univ ∧
        ∀ m, η' (E m) < ⊤ := by
      refine ⟨fun m ↦ {x : S | β x ≤ (m : ℝ) + 1}, fun m ↦ hβ measurableSet_Iic, ?_, fun m ↦ ?_⟩
      · refine eq_univ_of_forall fun x ↦ mem_iUnion.mpr ?_
        obtain ⟨m, hm⟩ := exists_nat_gt (β x)
        exact ⟨m, show β x ≤ (m : ℝ) + 1 by linarith⟩
      · have hEm : MeasurableSet {x : S | β x ≤ (m : ℝ) + 1} := hβ measurableSet_Iic
        dsimp only [η']
        rw [withDensity_apply _ hEm]
        calc ∫⁻ x in {x : S | β x ≤ (m : ℝ) + 1}, ENNReal.ofReal (β x) ∂π'
            ≤ ∫⁻ _ in {x : S | β x ≤ (m : ℝ) + 1}, ENNReal.ofReal ((m : ℝ) + 1) ∂π' :=
              setLIntegral_mono' hEm fun x hx ↦ ENNReal.ofReal_le_ofReal hx
          _ = ENNReal.ofReal ((m : ℝ) + 1) * π' {x : S | β x ≤ (m : ℝ) + 1} := by
              rw [lintegral_const, Measure.restrict_apply_univ]
          _ ≤ ENNReal.ofReal ((m : ℝ) + 1) * 1 := by
              gcongr; exact (measure_mono (subset_univ _)).trans measure_univ.le
          _ < ⊤ := by rw [mul_one]; exact ENNReal.ofReal_lt_top
    have hη'_eq := eq_smul_excursionMeasure_of_invariant K hC hlam hmin hhit hη'_inv hη'C hcover
    set a : ℝ≥0∞ := ENNReal.ofReal lam * η' C
    have hπ'_eq : π' = a • μ₀ := by rw [← hη'_back, hη'_eq, withDensity_smul_measure]
    have hmul1 : a * μ₀ univ = 1 := by
      have h := congrArg (fun m : Measure S ↦ m univ) hπ'_eq
      rw [measure_univ, smul_apply, smul_eq_mul] at h; exact h.symm
    have hμ₀_ne0 : μ₀ univ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul1; exact zero_ne_one hmul1
    have hμ₀_ne_top : μ₀ univ ≠ ⊤ := fun htop ↦ by
      have ha0 : a ≠ 0 := fun ha ↦ by rw [ha, zero_mul] at hmul1; exact zero_ne_one hmul1
      rw [htop, ENNReal.mul_top ha0] at hmul1; exact ENNReal.top_ne_one hmul1
    have ha_eq : a = (μ₀ univ)⁻¹ := by
      calc a = (a * μ₀ univ) * (μ₀ univ)⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hμ₀_ne0 hμ₀_ne_top, mul_one]
        _ = (μ₀ univ)⁻¹ := by rw [hmul1, one_mul]
    rw [hπ'_eq, ha_eq]
  rw [hchar π₁ h₁, hchar π₂ h₂]

/-! ### Private Truncated-Chain Helpers for Repaired Theorem 4 -/

private lemma ennreal_tsum_eq_zero_add' (f : ℕ → ℝ≥0∞) :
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

private lemma lintegral_finset_sum_meas' {ι : Type*} (s : Finset ι) {f : ι → S → ℝ≥0∞}
    (hf : ∀ i ∈ s, Measurable (f i)) (μ : Measure S) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    rw [lintegral_add_left (hf a (Finset.mem_cons_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private lemma isSmallSetDoeblinMinorized_truncAugKernel (R : Kernel S S) {C A : Set S}
    (hA : MeasurableSet A) (hCA : C ⊆ A) {lam : ℝ} (hlam : 0 < lam) {φ ν : Measure S}
    (hmin : IsSmallSetDoeblinMinorized R C lam φ) (hφC : φ Cᶜ = 0) :
    IsSmallSetDoeblinMinorized (truncAugKernel R hA ν) C lam φ := by
  have hφA : φ Aᶜ = 0 := measure_mono_null (compl_subset_compl.mpr hCA) hφC
  rw [isSmallSetDoeblinMinorized_iff]
  refine ⟨hlam.le, hmin.isProbabilityMeasure, fun x hx B hB ↦ ?_⟩
  rw [truncAugKernel_apply R hA ν x hB]
  have hφB : φ (B ∩ A) = φ B := by
    rw [← Measure.restrict_apply hB, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hφA)]
  calc ENNReal.ofReal lam * φ B = ENNReal.ofReal lam * φ (B ∩ A) := by rw [hφB]
    _ ≤ R x (B ∩ A) := hmin.le_apply hx (hB.inter hA)
    _ ≤ R x (B ∩ A) + R x Aᶜ * ν B := le_self_add

private lemma tendsto_splitSubKernel_comp_univ_zero (R : Kernel S S) [IsMarkovKernel R]
    {C : Set S} (hC : MeasurableSet C) {lam : ℝ} (hlam : 0 < lam) {φ : Measure S}
    (hmin : IsSmallSetDoeblinMinorized R C lam φ)
    (hhit : ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) R, firstHitTime C ω < ⊤)
    (ξ : Measure S) [IsProbabilityMeasure ξ] :
    Tendsto (fun N : ℕ ↦ (((splitSubKernel R hC lam φ hmin) ^ N : Kernel S S) ∘ₘ ξ) univ)
      atTop (𝓝 0) := by
  have := isFiniteKernel_splitSubKernel R hC hmin
  simp_rw [Measure.bind_apply MeasurableSet.univ
    ((splitSubKernel R hC lam φ hmin) ^ _).aemeasurable]
  rw [show (0 : ℝ≥0∞) = ∫⁻ _, (0 : ℝ≥0∞) ∂ξ by simp]
  refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞))
    (fun N ↦ ((splitSubKernel R hC lam φ hmin) ^ N : Kernel S S).measurable_coe MeasurableSet.univ)
    (fun N ↦ ae_of_all _ fun x ↦
      (kernel_pow_mono (splitSubKernel_le R hC hmin) N x univ).trans (by simp))
    (by simp) (ae_of_all _ (tendsto_splitSubKernel_pow_univ_zero R hC hlam hmin hhit))

private lemma truncSplitSubKernel_pow_compl_eq_zero (R : Kernel S S) [IsMarkovKernel R]
    {C A : Set S} (hC : MeasurableSet C) (hA : MeasurableSet A) {lam : ℝ} {φ : Measure S}
    (hmin : IsSmallSetDoeblinMinorized R C lam φ)
    {ξ : Measure S} (hξ : ξ Aᶜ = 0) (k : ℕ) :
    (((truncSplitSubKernel R hC hA lam φ hmin) ^ k : Kernel S S) ∘ₘ ξ) Aᶜ = 0 := by
  have := isFiniteKernel_truncSplitSubKernel R hC hA hmin
  cases k with
  | zero => simpa [pow_zero, Kernel.one_def] using hξ
  | succ k =>
    rw [kernel_pow_succ_eq', ← Measure.comp_assoc,
      Measure.bind_apply hA.compl (truncSplitSubKernel R hC hA lam φ hmin).aemeasurable]
    have hzero : ∀ y : S, truncSplitSubKernel R hC hA lam φ hmin y Aᶜ = 0 := fun y ↦ by
      simp [truncSplitSubKernel_def, killedKernel_apply_set _ hA y hA.compl]
    simp [hzero]

private lemma truncSplitSubKernel_balance (R : Kernel S S) [IsMarkovKernel R]
    {C A : Set S} (hC : MeasurableSet C) (hA : MeasurableSet A) (hCA : C ⊆ A)
    {lam : ℝ} (hlam : 0 < lam) {φ : Measure S}
    (hmin : IsSmallSetDoeblinMinorized R C lam φ) (hφC : φ Cᶜ = 0)
    (hhit : ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) R, firstHitTime C ω < ⊤)
    {ξ : Measure S} [IsProbabilityMeasure ξ] (hξ : ξ Aᶜ = 0) :
    ENNReal.ofReal lam * kernelPowSum (truncSplitSubKernel R hC hA lam φ hmin) ξ C +
      ∫⁻ x, R x Aᶜ ∂kernelPowSum (truncSplitSubKernel R hC hA lam φ hmin) ξ = 1 := by
  have := hmin.isProbabilityMeasure
  have := isFiniteKernel_splitSubKernel R hC hmin
  have := isFiniteKernel_truncSplitSubKernel R hC hA hmin
  set Kn := truncSplitSubKernel R hC hA lam φ hmin
  have hstep : ∀ μ : Measure S, μ Aᶜ = 0 →
      (ENNReal.ofReal lam * μ C + ∫⁻ x, R x Aᶜ ∂μ) + (Kn ∘ₘ μ) univ = μ univ := by
    intro μ hμA
    have hres : μ.restrict A = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμA)
    have hsum_int : (ENNReal.ofReal lam * μ C + ∫⁻ x, R x Aᶜ ∂μ) + (Kn ∘ₘ μ) univ =
        ∫⁻ x in A, (C.indicator (fun _ ↦ ENNReal.ofReal lam) x + R x Aᶜ + Kn x univ) ∂μ := by
      rw [hres, Measure.bind_apply MeasurableSet.univ Kn.aemeasurable,
        ← lintegral_indicator_const hC, ← lintegral_add_left (measurable_const.indicator hC)]
      exact (lintegral_add_left ((measurable_const.indicator hC).add
        (R.measurable_coe hA.compl)) _).symm
    rw [hsum_int]
    calc ∫⁻ x in A, (C.indicator (fun _ ↦ ENNReal.ofReal lam) x + R x Aᶜ + Kn x univ) ∂μ
        = ∫⁻ _ in A, (1 : ℝ≥0∞) ∂μ := by
          refine setLIntegral_congr_fun hA fun x hx ↦ ?_
          have hadd := congrArg (fun m : Measure S ↦ m univ)
            (truncSplitSubKernel_add_eq R hC hA hCA hmin hφC (ν := φ) hx)
          rw [add_apply, add_apply, smul_apply, smul_eq_mul, measure_univ (μ := φ), mul_one,
            truncAugKernel_apply R hA φ x MeasurableSet.univ, univ_inter,
            measure_univ (μ := φ), mul_one, measure_add_measure_compl hA,
            measure_univ (μ := R x)] at hadd
          have hind : (C.indicator (fun _ ↦ ENNReal.ofReal lam • φ) x) univ =
              C.indicator (fun _ ↦ ENNReal.ofReal lam) x := by
            by_cases hxC : x ∈ C <;> simp [hxC, measure_univ]
          rw [hind] at hadd
          change C.indicator (fun _ ↦ ENNReal.ofReal lam) x + R x Aᶜ +
            truncSplitSubKernel R hC hA lam φ hmin x univ = 1
          rw [← hadd]; ring
      _ = μ univ := by rw [lintegral_const, Measure.restrict_apply_univ, one_mul,
          ← Measure.restrict_apply_univ, hres]
  have htele : ∀ N : ℕ,
      (∑ k ∈ Finset.range N,
        (ENNReal.ofReal lam * ((Kn ^ k : Kernel S S) ∘ₘ ξ) C +
          ∫⁻ x, R x Aᶜ ∂((Kn ^ k : Kernel S S) ∘ₘ ξ))) +
      ((Kn ^ N : Kernel S S) ∘ₘ ξ) univ = 1 := by
    intro N
    induction N with
    | zero => simp [pow_zero, Kernel.one_def, measure_univ]
    | succ N ih =>
      rw [Finset.sum_range_succ, add_assoc, kernel_pow_succ_eq', ← Measure.comp_assoc,
        hstep _ (truncSplitSubKernel_pow_compl_eq_zero R hC hA hmin hξ N), ih]
  have ht_univ : Tendsto (fun N : ℕ ↦ ((Kn ^ N : Kernel S S) ∘ₘ ξ) univ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_splitSubKernel_comp_univ_zero R hC hlam hmin hhit ξ) (fun _ ↦ zero_le)
      (fun N ↦ kernel_pow_comp_mono (truncSplitSubKernel_le_splitSubKernel R hC hA hmin) le_rfl N _)
  have ht_sum : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      (ENNReal.ofReal lam * ((Kn ^ k : Kernel S S) ∘ₘ ξ) C +
        ∫⁻ x, R x Aᶜ ∂((Kn ^ k : Kernel S S) ∘ₘ ξ))) atTop
      (𝓝 (ENNReal.ofReal lam * kernelPowSum Kn ξ C + ∫⁻ x, R x Aᶜ ∂kernelPowSum Kn ξ)) := by
    have heq : ENNReal.ofReal lam * kernelPowSum Kn ξ C + ∫⁻ x, R x Aᶜ ∂kernelPowSum Kn ξ =
        ∑' k : ℕ, (ENNReal.ofReal lam * ((Kn ^ k : Kernel S S) ∘ₘ ξ) C +
          ∫⁻ x, R x Aᶜ ∂((Kn ^ k : Kernel S S) ∘ₘ ξ)) := by
      rw [kernelPowSum, Measure.sum_apply _ hC, ← ENNReal.tsum_mul_left, lintegral_sum_measure,
        ← tsum_add]
    rw [heq]; exact ENNReal.tendsto_nat_tsum _
  have hadd := ht_sum.add ht_univ
  have hconst : (fun N : ℕ ↦
      (∑ k ∈ Finset.range N, (ENNReal.ofReal lam * ((Kn ^ k : Kernel S S) ∘ₘ ξ) C +
        ∫⁻ x, R x Aᶜ ∂((Kn ^ k : Kernel S S) ∘ₘ ξ))) +
      ((Kn ^ N : Kernel S S) ∘ₘ ξ) univ) = fun _ ↦ (1 : ℝ≥0∞) := funext htele
  rw [hconst, add_zero] at hadd
  exact tendsto_nhds_unique hadd tendsto_const_nhds

private lemma truncAugKernel_comp_kernelPowSum (R : Kernel S S) [IsMarkovKernel R]
    {C A : Set S} (hC : MeasurableSet C) (hA : MeasurableSet A) (hCA : C ⊆ A)
    {lam : ℝ} {φ ν : Measure S} (hmin : IsSmallSetDoeblinMinorized R C lam φ) (hφC : φ Cᶜ = 0)
    {ξ : Measure S} (hξ : ξ Aᶜ = 0) {B : Set S} (hB : MeasurableSet B) :
    (truncAugKernel R hA ν ∘ₘ kernelPowSum (truncSplitSubKernel R hC hA lam φ hmin) ξ) B =
      (truncSplitSubKernel R hC hA lam φ hmin ∘ₘ
        kernelPowSum (truncSplitSubKernel R hC hA lam φ hmin) ξ) B +
      (ENNReal.ofReal lam * kernelPowSum (truncSplitSubKernel R hC hA lam φ hmin) ξ C) * φ B +
      (∫⁻ x, R x Aᶜ ∂kernelPowSum (truncSplitSubKernel R hC hA lam φ hmin) ξ) * ν B := by
  have := isFiniteKernel_truncSplitSubKernel R hC hA hmin
  set Kn := truncSplitSubKernel R hC hA lam φ hmin
  set μn := kernelPowSum Kn ξ
  have hμnA : μn Aᶜ = 0 := by
    rw [show μn = Measure.sum fun k : ℕ ↦ ((Kn ^ k : Kernel S S) ∘ₘ ξ) from rfl,
      Measure.sum_apply _ hA.compl]
    exact tsum_eq_zero_iff.mpr fun k ↦ truncSplitSubKernel_pow_compl_eq_zero R hC hA hmin hξ k
  have hres : μn.restrict A = μn := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμnA)
  rw [Measure.bind_apply hB (truncAugKernel R hA ν).aemeasurable]
  conv_lhs => rw [← hres]
  have hcongr : ∫⁻ x in A, truncAugKernel R hA ν x B ∂μn =
      ∫⁻ x in A, (Kn x B + C.indicator (fun _ ↦ ENNReal.ofReal lam * φ B) x +
        R x Aᶜ * ν B) ∂μn := by
    refine setLIntegral_congr_fun hA fun x hx ↦ ?_
    have hadd := congrArg (fun m : Measure S ↦ m B)
      (truncSplitSubKernel_add_eq R hC hA hCA hmin hφC (ν := ν) hx).symm
    rw [add_apply, add_apply, smul_apply, smul_eq_mul] at hadd
    rw [hadd]; congr 2
    by_cases hxC : x ∈ C <;> simp [hxC, smul_apply, smul_eq_mul]
  rw [hcongr, hres,
    lintegral_add_left (f := fun x ↦ Kn x B + C.indicator (fun _ ↦ ENNReal.ofReal lam * φ B) x)
      ((Kn.measurable_coe hB).add (measurable_const.indicator hC)),
    lintegral_add_left (Kn.measurable_coe hB),
    ← Measure.bind_apply hB Kn.aemeasurable,
    lintegral_indicator_const hC, lintegral_mul_const _ (R.measurable_coe hA.compl)]
  congr 1; congr 1; ring

private lemma truncAugKernel_invariant_sum (R : Kernel S S) [IsMarkovKernel R]
    {C A : Set S} (hC : MeasurableSet C) (hA : MeasurableSet A) (hCA : C ⊆ A)
    {lam : ℝ} (hlam : 0 < lam) {φ ν : Measure S} [IsProbabilityMeasure ν]
    (hmin : IsSmallSetDoeblinMinorized R C lam φ) (hφC : φ Cᶜ = 0) (hνA : ν Aᶜ = 0)
    (hhit : ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) R, firstHitTime C ω < ⊤)
    (hpν_pos : 0 < ENNReal.ofReal lam *
      kernelPowSum (truncSplitSubKernel R hC hA lam φ hmin) ν C) :
    (truncAugKernel R hA ν).Invariant
      (kernelPowSum (truncSplitSubKernel R hC hA lam φ hmin) φ +
        ((∫⁻ x, R x Aᶜ ∂kernelPowSum (truncSplitSubKernel R hC hA lam φ hmin) φ) /
          (ENNReal.ofReal lam * kernelPowSum (truncSplitSubKernel R hC hA lam φ hmin) ν C)) •
        kernelPowSum (truncSplitSubKernel R hC hA lam φ hmin) ν) := by
  have := hmin.isProbabilityMeasure
  have := isFiniteKernel_truncSplitSubKernel R hC hA hmin
  set Kn := truncSplitSubKernel R hC hA lam φ hmin
  set μφ := kernelPowSum Kn φ
  set μν := kernelPowSum Kn ν
  set pφ := ENNReal.ofReal lam * μφ C
  set qφ := ∫⁻ x, R x Aᶜ ∂μφ
  set pν := ENNReal.ofReal lam * μν C
  set qν := ∫⁻ x, R x Aᶜ ∂μν
  have hφA : φ Aᶜ = 0 := measure_mono_null (compl_subset_compl.mpr hCA) hφC
  have hbal_φ : pφ + qφ = 1 := truncSplitSubKernel_balance R hC hA hCA hlam hmin hφC hhit hφA
  have hbal_ν : pν + qν = 1 := truncSplitSubKernel_balance R hC hA hCA hlam hmin hφC hhit hνA
  have hpν_ne_top : pν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hbal_ν ▸ le_self_add)
  have hadd_Kn : ∀ (ξ : Measure S) {B : Set S}, MeasurableSet B →
      (Kn ∘ₘ kernelPowSum Kn ξ) B + ξ B = kernelPowSum Kn ξ B := by
    intro ξ B hB
    rw [kernelPowSum, Measure.bind_apply hB Kn.aemeasurable, lintegral_sum_measure,
      Measure.sum_apply _ hB, ennreal_tsum_eq_zero_add' (fun k ↦ ((Kn ^ k : Kernel S S) ∘ₘ ξ) B),
      add_comm]
    congr 1
    · simp [pow_zero, Kernel.one_def]
    · refine tsum_congr fun k ↦ ?_
      rw [kernel_pow_succ_eq', ← Measure.comp_assoc, Measure.bind_apply hB Kn.aemeasurable]
  rw [Kernel.Invariant]
  ext B hB
  rw [Measure.comp_add, Measure.comp_smul, add_apply, smul_apply, smul_eq_mul,
    truncAugKernel_comp_kernelPowSum R hC hA hCA hmin hφC hφA hB,
    truncAugKernel_comp_kernelPowSum R hC hA hCA hmin hφC hνA hB]
  set c := qφ / pν
  have hc_pν : c * pν = qφ := ENNReal.div_mul_cancel hpν_pos.ne' hpν_ne_top
  have hcoeff_φ : pφ + c * pν = 1 := by rw [hc_pν, hbal_φ]
  have hcoeff_ν : qφ + c * qν = c := by rw [← hc_pν, ← mul_add, hbal_ν, mul_one]
  calc ((Kn ∘ₘ μφ) B + pφ * φ B + qφ * ν B) + c * ((Kn ∘ₘ μν) B + pν * φ B + qν * ν B)
      = ((Kn ∘ₘ μφ) B + (pφ + c * pν) * φ B) + (c * (Kn ∘ₘ μν) B + (qφ + c * qν) * ν B) := by
          ring
    _ = ((Kn ∘ₘ μφ) B + φ B) + c * ((Kn ∘ₘ μν) B + ν B) := by
          rw [hcoeff_φ, one_mul, hcoeff_ν, mul_add]
    _ = (μφ + c • μν) B := by rw [hadd_Kn φ hB, hadd_Kn ν hB, add_apply, smul_apply, smul_eq_mul]

private lemma truncAugKernel_hit_ae (R : Kernel S S) [IsMarkovKernel R]
    {C A : Set S} (hC : MeasurableSet C) (hA : MeasurableSet A) (hCA : C ⊆ A)
    {lam : ℝ} (hlam : 0 < lam) {φ ν : Measure S} [IsProbabilityMeasure ν]
    (hmin : IsSmallSetDoeblinMinorized R C lam φ) (hφC : φ Cᶜ = 0) (hνA : ν Aᶜ = 0)
    (hhit : ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) R, firstHitTime C ω < ⊤)
    (hpν_pos : 0 < ENNReal.ofReal lam *
      kernelPowSum (truncSplitSubKernel R hC hA lam φ hmin) ν C)
    [IsMarkovKernel (truncAugKernel R hA ν)] :
    ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (truncAugKernel R hA ν),
      firstHitTime C ω < ⊤ := by
  have := hmin.isProbabilityMeasure
  have := isFiniteKernel_truncSplitSubKernel R hC hA hmin
  have := isSFiniteKernel_killedKernel R hC.compl
  have := isSFiniteKernel_killedKernel (truncAugKernel R hA ν) hC.compl
  have := isSFiniteKernel_killedKernel R (hA.diff hC)
  set Rn := truncAugKernel R hA ν; set Kcn := killedKernel Rn hC.compl
  set Kc := killedKernel R hC.compl; set Kn := truncSplitSubKernel R hC hA lam φ hmin
  set J := killedKernel R (hA.diff hC)
  have hanti : ∀ x, Antitone fun N : ℕ ↦ (Kcn ^ N : Kernel S S) x univ := fun x ↦
    antitone_nat_of_succ_le fun N ↦ by
      rw [kernel_pow_succ_eq', Kernel.comp_apply' _ _ _ MeasurableSet.univ]
      exact (lintegral_mono (g := fun _ ↦ (1 : ℝ≥0∞)) fun y ↦
        (killedKernel_le Rn hC.compl y univ).trans (by simp)).trans_eq (by simp)
  set L : S → ℝ≥0∞ := fun x ↦ ⨅ N : ℕ, (Kcn ^ N : Kernel S S) x univ
  have hL_le_one : ∀ x, L x ≤ 1 := fun x ↦
    (iInf_le (fun N ↦ (Kcn ^ N : Kernel S S) x univ) 0).trans (by simp [pow_zero, Kernel.one_def])
  have hL_tendsto : ∀ x, Tendsto (fun N : ℕ ↦ (Kcn ^ N : Kernel S S) x univ) atTop (𝓝 (L x)) :=
    fun x ↦ tendsto_atTop_iInf (hanti x)
  have hL_on_C : ∀ x ∈ C, L x = 0 := fun x hx ↦
    le_antisymm ((iInf_le (fun N ↦ (Kcn ^ N : Kernel S S) x univ) 1).trans (by
      simp [Kcn, pow_one, killedKernel_apply_of_notMem Rn hC.compl (by simpa using hx)])) zero_le
  have hL_harm_Rn : ∀ x, x ∉ C → L x = ∫⁻ y, L y ∂(Rn x) := fun x hx ↦ by
    have : IsFiniteMeasure (Kcn x) :=
      ⟨lt_of_le_of_lt (killedKernel_le Rn hC.compl x univ) (by simp)⟩
    have hharm : L x = ∫⁻ y, L y ∂(Kcn x) := by
      have ht1 : Tendsto (fun N ↦ (Kcn ^ (N + 1) : Kernel S S) x univ) atTop (𝓝 (L x)) :=
        (hL_tendsto x).comp (tendsto_add_atTop_nat 1)
      have ht2 := tendsto_lintegral_of_dominated_convergence (μ := Kcn x) (fun _ ↦ (1 : ℝ≥0∞))
        (fun N ↦ (Kcn ^ N : Kernel S S).measurable_coe MeasurableSet.univ)
        (fun N ↦ ae_of_all _ fun y ↦
          (hanti y (Nat.zero_le N)).trans (by simp [pow_zero, Kernel.one_def]))
        (by simp [measure_ne_top]) (ae_of_all _ hL_tendsto)
      simp_rw [kernel_pow_succ_eq, Kernel.comp_apply' _ _ _ MeasurableSet.univ] at ht1
      exact tendsto_nhds_unique ht1 ht2
    rw [hharm, killedKernel_apply_of_mem Rn hC.compl (by simpa using hx)]
    have hsplit := lintegral_add_compl L hC (μ := Rn x)
    rwa [setLIntegral_congr_fun hC hL_on_C, lintegral_zero, zero_add] at hsplit
  set I : ℝ≥0∞ := ∫⁻ y, L y ∂ν
  have hI_le_one : I ≤ 1 := (lintegral_mono hL_le_one).trans (by simp)
  have hL_on_diff : ∀ x ∈ A \ C, L x = ∫⁻ y, L y ∂(J x) + R x Aᶜ * I := fun x ⟨hxA, hxC⟩ ↦ by
    rw [hL_harm_Rn x hxC, truncAugKernel_def, lintegral_add_measure, lintegral_smul_measure,
      smul_eq_mul]; congr 1
    rw [killedKernel_apply_of_mem R (hA.diff hC) ⟨hxA, hxC⟩,
      show A \ C = Cᶜ ∩ A by ext y; simp [and_comm], ← Measure.restrict_restrict hC.compl]
    have hsplit := lintegral_add_compl L hC (μ := (R x).restrict A)
    rw [setLIntegral_congr_fun hC hL_on_C, lintegral_zero, zero_add] at hsplit; exact hsplit.symm
  have hJ_le_Kc : ∀ x, J x ≤ Kc x := fun x ↦
    killedKernel_mono R (hA.diff hC) hC.compl (fun _ h ↦ h.2) x
  have hJ_le_Kn : ∀ x, J x ≤ Kn x := fun x ↦ by
    by_cases hx : x ∈ A \ C
    · rw [killedKernel_apply_of_mem R (hA.diff hC) hx,
        show Kn x = truncSplitSubKernel R hC hA lam φ hmin x from rfl, truncSplitSubKernel_def,
        killedKernel_apply_of_mem _ hA hx.1, splitSubKernel_apply_of_notMem R hC hmin hx.2]
      exact Measure.restrict_mono sdiff_subset le_rfl
    · rw [killedKernel_apply_of_notMem R (hA.diff hC) hx]; exact bot_le
  have hbound : ∀ (N : ℕ) (x : S), x ∈ A →
      L x ≤ (J ^ N : Kernel S S) x univ +
        (∑ k ∈ Finset.range N, ∫⁻ z, R z Aᶜ ∂((J ^ k : Kernel S S) x)) * I := by
    intro N; induction N with
    | zero => intro x _; simpa [pow_zero, Kernel.one_def] using hL_le_one x
    | succ N ih =>
      intro x hxA; by_cases hxC : x ∈ C
      · rw [hL_on_C x hxC]; exact zero_le
      · rw [hL_on_diff x ⟨hxA, hxC⟩]
        have hJ_supp : J x Aᶜ = 0 := by
          rw [killedKernel_apply_of_mem R (hA.diff hC) ⟨hxA, hxC⟩, Measure.restrict_apply hA.compl,
            show Aᶜ ∩ (A \ C) = ∅ by ext y; simp; tauto, measure_empty]
        have hstep1 : ∫⁻ y, L y ∂(J x) ≤ (J ^ (N + 1) : Kernel S S) x univ +
            (∑ k ∈ Finset.range N, ∫⁻ z, R z Aᶜ ∂((J ^ (k + 1) : Kernel S S) x)) * I := by
          rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hJ_supp)]
          refine (setLIntegral_mono' hA ih).trans_eq ?_
          rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hJ_supp),
            lintegral_add_left ((J ^ N : Kernel S S).measurable_coe MeasurableSet.univ),
            lintegral_mul_const _ (Finset.measurable_sum _ fun k _ ↦
              (R.measurable_coe hA.compl).lintegral_kernel),
            lintegral_finset_sum_meas' _ (fun k _ ↦ (R.measurable_coe hA.compl).lintegral_kernel),
            ← Kernel.comp_apply' _ _ _ MeasurableSet.univ, ← kernel_pow_succ_eq]
          congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [kernel_pow_succ_eq, Kernel.comp_apply,
            Measure.lintegral_bind (J ^ k).aemeasurable (R.measurable_coe hA.compl).aemeasurable]
        refine (add_le_add hstep1 le_rfl).trans_eq ?_
        rw [Finset.sum_range_succ', pow_zero, Kernel.one_def, Kernel.id_apply,
          lintegral_dirac' _ (R.measurable_coe hA.compl)]; ring
  set qν := ∫⁻ x, R x Aᶜ ∂kernelPowSum Kn ν
  have hI_le_N : ∀ N : ℕ, I ≤ ((Kc ^ N : Kernel S S) ∘ₘ ν) univ + qν * I := fun N ↦ by
    have hν_res : ν.restrict A = ν := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hνA)
    calc I = ∫⁻ x in A, L x ∂ν := by rw [hν_res]
      _ ≤ ∫⁻ x in A, ((J ^ N : Kernel S S) x univ +
            (∑ k ∈ Finset.range N, ∫⁻ z, R z Aᶜ ∂((J ^ k : Kernel S S) x)) * I) ∂ν :=
          setLIntegral_mono' hA (hbound N)
      _ = ((J ^ N : Kernel S S) ∘ₘ ν) univ +
            (∑ k ∈ Finset.range N, ∫⁻ z, R z Aᶜ ∂((J ^ k : Kernel S S) ∘ₘ ν)) * I := by
          rw [hν_res, lintegral_add_left ((J ^ N : Kernel S S).measurable_coe MeasurableSet.univ),
            ← Measure.bind_apply MeasurableSet.univ (J ^ N).aemeasurable,
            lintegral_mul_const _ (Finset.measurable_sum _ fun k _ ↦
              (R.measurable_coe hA.compl).lintegral_kernel),
            lintegral_finset_sum_meas' _ (fun k _ ↦ (R.measurable_coe hA.compl).lintegral_kernel)]
          congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Measure.lintegral_bind (J ^ k).aemeasurable (R.measurable_coe hA.compl).aemeasurable]
      _ ≤ ((Kc ^ N : Kernel S S) ∘ₘ ν) univ + qν * I := by
          refine add_le_add (kernel_pow_comp_mono hJ_le_Kc le_rfl N univ) ?_; gcongr
          dsimp only [qν, kernelPowSum]; rw [lintegral_sum_measure]
          exact (Finset.sum_le_sum fun k _ ↦
            lintegral_mono' (kernel_pow_comp_mono hJ_le_Kn le_rfl k) le_rfl).trans (sum_le_tsum _)
  have hKc_tendsto : Tendsto (fun N : ℕ ↦ ((Kc ^ N : Kernel S S) ∘ₘ ν) univ) atTop (𝓝 0) := by
    simp_rw [Measure.bind_apply MeasurableSet.univ (Kc ^ _).aemeasurable]
    rw [show (0 : ℝ≥0∞) = ∫⁻ _, (0 : ℝ≥0∞) ∂ν by simp]
    exact tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞))
      (fun N ↦ (Kc ^ N : Kernel S S).measurable_coe MeasurableSet.univ)
      (fun N ↦ ae_of_all _ fun x ↦ (kernel_pow_mono (killedKernel_le R hC.compl) N x univ).trans
        (by simp)) (by simp) (ae_of_all _ (tendsto_killedKernel_compl_pow_univ_zero R hC hhit))
  have hI_le : I ≤ qν * I := ge_of_tendsto'
    (by simpa using hKc_tendsto.add (tendsto_const_nhds (x := qν * I))) hI_le_N
  have hqν_lt_one : qν < 1 := by
    by_contra hge; push Not at hge
    have h1 : ENNReal.ofReal lam * kernelPowSum Kn ν C + 1 ≤ 1 :=
      (add_le_add le_rfl hge).trans_eq (truncSplitSubKernel_balance R hC hA hCA hlam hmin hφC
        hhit hνA)
    exact hpν_pos.ne' (le_antisymm ((ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp
      (by simpa only [zero_add] using h1)) zero_le)
  have hI_zero : I = 0 := by
    by_contra hI0
    have hstrict := ENNReal.mul_lt_mul_right hI0
      (ne_top_of_le_ne_top ENNReal.one_ne_top hI_le_one) hqν_lt_one
    rw [mul_comm, mul_one] at hstrict; exact not_lt_of_ge hI_le hstrict
  have hL_zero_on_A : ∀ x ∈ A, L x = 0 := fun x hxA ↦
    le_antisymm (ge_of_tendsto' (tendsto_killedKernel_compl_pow_univ_zero R hC hhit x) fun N ↦ by
      have h1 := hbound N x hxA; rw [hI_zero, mul_zero, add_zero] at h1
      exact h1.trans (kernel_pow_mono hJ_le_Kc N x univ)) zero_le
  have hL_zero : ∀ x : S, L x = 0 := fun x ↦ by
    by_cases hxC : x ∈ C
    · exact hL_on_C x hxC
    · rw [hL_harm_Rn x hxC,
        ← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (truncAugKernel_apply_compl R hA hνA x)),
        setLIntegral_congr_fun hA hL_zero_on_A]; simp
  intro x; by_cases hxC : x ∈ C
  · have hae0 : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) Rn, ω 0 ∈ C := by
      rw [ae_iff]
      have h0 := congrArg (fun m : Measure S ↦ m Cᶜ)
        (markovChainLaw_map_eval_zero (Measure.dirac x) Rn)
      rwa [Measure.map_apply (measurable_pi_apply 0) hC.compl,
        Measure.dirac_apply' _ hC.compl, indicator_of_notMem (by simpa using hxC)] at h0
    filter_upwards [hae0] with ω hω0
    by_contra htop; rw [not_lt, top_le_iff] at htop
    exact (coe_lt_firstHitTime_iff.mp (by rw [htop]; exact WithTop.coe_lt_top 0) 0 le_rfl) hω0
  · have heq : ∀ N : ℕ, (Kcn ^ N : Kernel S S) x univ =
        markovChainLaw (Measure.dirac x) Rn {ω : ℕ → S | (N : WithTop ℕ) < firstHitTime C ω} :=
      fun N ↦ by
        rw [killedKernel_pow_apply_eq_markovChainLaw Rn hC.compl (by simpa using hxC : x ∈ Cᶜ) N
          MeasurableSet.univ]
        congr 1; ext ω; simp [coe_lt_firstHitTime_iff, coe_lt_exitTime_iff]
    have hinter : (⋂ N : ℕ, {ω : ℕ → S | (N : WithTop ℕ) < firstHitTime C ω}) =
        {ω : ℕ → S | firstHitTime C ω = ⊤} := by
      ext ω; simp only [mem_iInter, mem_ofPred_eq]
      refine ⟨fun h ↦ ?_, fun h N ↦ by rw [h]; exact WithTop.coe_lt_top N⟩
      cases hT : firstHitTime C ω with
      | top => rfl
      | coe m => exact absurd (h m) (by rw [hT]; exact lt_irrefl _)
    have ht_meas : Tendsto (fun N : ℕ ↦ (Kcn ^ N : Kernel S S) x univ) atTop
        (𝓝 (markovChainLaw (Measure.dirac x) Rn {ω : ℕ → S | firstHitTime C ω = ⊤})) := by
      simp_rw [heq]; rw [← hinter]
      exact tendsto_measure_iInter_atTop
        (fun N ↦ (measurableSet_coe_lt_firstHitTime hC N).nullMeasurableSet)
        (fun m n hmn ω hω ↦ lt_of_le_of_lt (WithTop.coe_le_coe.mpr hmn) hω) ⟨0, measure_ne_top _ _⟩
    rw [ae_iff]
    simpa only [not_lt, top_le_iff] using
      (tendsto_nhds_unique ht_meas (hL_tendsto x)).trans (hL_zero x)

private lemma lintegral_kernelPowSum_le_of_drift (R : Kernel S S) [IsMarkovKernel R]
    {C : Set S} (hC : MeasurableSet C) {lam s : ℝ} (hlam : 0 < lam) (hs : 0 ≤ s)
    {φ : Measure S} (hmin : IsSmallSetDoeblinMinorized R C lam φ) (hC_ne : C.Nonempty)
    {g rtilde : S → ℝ} (hrtilde : Measurable rtilde)
    (hdrift : ∀ x, x ∉ C →
      ∫⁻ y, ENNReal.ofReal (g y) ∂(R x) + ENNReal.ofReal (rtilde x) ≤ ENNReal.ofReal (g x))
    (hC_bdd : ∀ x ∈ C,
      ENNReal.ofReal (rtilde x) + ∫⁻ y, ENNReal.ofReal (g y) ∂(R x) ≤ ENNReal.ofReal s)
    (ξ : Measure S) [IsProbabilityMeasure ξ] :
    ∫⁻ y, ENNReal.ofReal (rtilde y) ∂kernelPowSum (splitSubKernel R hC lam φ hmin) ξ ≤
      ∫⁻ x, ENNReal.ofReal (g x) ∂ξ + ENNReal.ofReal (s / lam) := by
  have := hmin.isProbabilityMeasure
  have := isFiniteKernel_splitSubKernel R hC hmin
  set K := splitSubKernel R hC lam φ hmin
  have hlam1 : lam ≤ 1 := hmin.eps_le_one hC_ne
  have hrtilde_meas : Measurable fun z : S ↦ ENNReal.ofReal (rtilde z) :=
    ENNReal.measurable_ofReal.comp hrtilde
  have hKx_univ_C : ∀ x ∈ C, K x univ = ENNReal.ofReal (1 - lam) := fun x hx ↦ by
    have hadd := congrArg (fun m : Measure S ↦ m univ) (splitSubKernel_add_eq R hC hmin x)
    rw [add_apply, indicator_of_mem hx, smul_apply, smul_eq_mul, measure_univ (μ := φ), mul_one,
      measure_univ (μ := R x)] at hadd
    have h1 : ENNReal.ofReal (1 - lam) + ENNReal.ofReal lam = 1 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hlam1) hlam.le, sub_add_cancel, ENNReal.ofReal_one]
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (hadd.trans h1.symm)
  set F : ℕ → S → ℝ≥0∞ := fun N x ↦
    ∑ k ∈ Finset.range N, ∫⁻ z, ENNReal.ofReal (rtilde z) ∂((K ^ k : Kernel S S) x)
  have hF_rec : ∀ (N : ℕ) (x : S),
      F (N + 1) x = ENNReal.ofReal (rtilde x) + ∫⁻ y, F N y ∂(K x) := fun N x ↦ by
    simp only [F, Finset.sum_range_succ', pow_zero, Kernel.one_def, Kernel.id_apply]
    rw [lintegral_dirac' _ hrtilde_meas, add_comm]
    congr 1
    rw [lintegral_finset_sum_meas' _ (fun k _ ↦ hrtilde_meas.lintegral_kernel)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [kernel_pow_succ_eq, Kernel.comp_apply,
      Measure.lintegral_bind (K ^ k).aemeasurable hrtilde_meas.aemeasurable]
  have hF_le : ∀ (N : ℕ) (x : S),
      F N x ≤ ENNReal.ofReal (g x) + ENNReal.ofReal (s / lam) := by
    intro N
    induction N with
    | zero => intro x; simp [F]
    | succ N ih =>
      intro x
      rw [hF_rec N x]
      by_cases hx : x ∈ C
      · calc ENNReal.ofReal (rtilde x) + ∫⁻ y, F N y ∂(K x)
            ≤ ENNReal.ofReal (rtilde x) +
                ∫⁻ y, (ENNReal.ofReal (g y) + ENNReal.ofReal (s / lam)) ∂(K x) := by
              gcongr with y; exact ih y
          _ = ENNReal.ofReal (rtilde x) + ∫⁻ y, ENNReal.ofReal (g y) ∂(K x) +
                ENNReal.ofReal (s / lam) * ENNReal.ofReal (1 - lam) := by
              rw [lintegral_add_right _ measurable_const, lintegral_const, hKx_univ_C x hx,
                add_assoc]
          _ ≤ ENNReal.ofReal (rtilde x) + ∫⁻ y, ENNReal.ofReal (g y) ∂(R x) +
                ENNReal.ofReal (s / lam) * ENNReal.ofReal (1 - lam) := by
              gcongr; exact splitSubKernel_le R hC hmin x
          _ ≤ ENNReal.ofReal s + ENNReal.ofReal (s / lam) * ENNReal.ofReal (1 - lam) := by
              gcongr; exact hC_bdd x hx
          _ = ENNReal.ofReal (s / lam) := by
              rw [← ENNReal.ofReal_mul (div_nonneg hs hlam.le),
                ← ENNReal.ofReal_add hs
                  (mul_nonneg (div_nonneg hs hlam.le) (sub_nonneg.mpr hlam1))]
              congr 1; field_simp [hlam.ne']; ring
          _ ≤ ENNReal.ofReal (g x) + ENNReal.ofReal (s / lam) := le_add_self
      · rw [splitSubKernel_apply_of_notMem R hC hmin hx]
        calc ENNReal.ofReal (rtilde x) + ∫⁻ y, F N y ∂(R x)
            ≤ ENNReal.ofReal (rtilde x) +
                ∫⁻ y, (ENNReal.ofReal (g y) + ENNReal.ofReal (s / lam)) ∂(R x) := by
              gcongr with y; exact ih y
          _ = (∫⁻ y, ENNReal.ofReal (g y) ∂(R x) + ENNReal.ofReal (rtilde x)) +
                ENNReal.ofReal (s / lam) := by
              rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
              ring
          _ ≤ ENNReal.ofReal (g x) + ENNReal.ofReal (s / lam) := by gcongr; exact hdrift x hx
  rw [kernelPowSum, lintegral_sum_measure, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  have hsum_eq : ∑ k ∈ Finset.range N,
      ∫⁻ y, ENNReal.ofReal (rtilde y) ∂((K ^ k : Kernel S S) ∘ₘ ξ) = ∫⁻ x, F N x ∂ξ := by
    simp only [F]
    rw [lintegral_finset_sum_meas' _ (fun k _ ↦ hrtilde_meas.lintegral_kernel)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Measure.lintegral_bind (K ^ k).aemeasurable hrtilde_meas.aemeasurable]
  rw [hsum_eq]
  calc ∫⁻ x, F N x ∂ξ ≤ ∫⁻ x, (ENNReal.ofReal (g x) + ENNReal.ofReal (s / lam)) ∂ξ :=
        lintegral_mono (hF_le N)
    _ = ∫⁻ x, ENNReal.ofReal (g x) ∂ξ + ENNReal.ofReal (s / lam) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

private lemma iSup_lintegral_kernelPowSum_eq (R : Kernel S S) [IsMarkovKernel R]
    {C : Set S} {A : ℕ → Set S} (hC : MeasurableSet C) (hA : IsTruncationSeq C A)
    {lam : ℝ} {φ : Measure S} (hmin : IsSmallSetDoeblinMinorized R C lam φ)
    (ξ : Measure S) {f : S → ℝ≥0∞} (hf : Measurable f) :
    (⨆ n : ℕ, ∫⁻ y, f y ∂kernelPowSum
        (truncSplitSubKernel R hC (hA.measurableSet n) lam φ hmin) ξ) =
      ∫⁻ y, f y ∂kernelPowSum (splitSubKernel R hC lam φ hmin) ξ := by
  have := isFiniteKernel_splitSubKernel R hC hmin
  have := fun n ↦ isFiniteKernel_truncSplitSubKernel R hC (hA.measurableSet n) hmin
  set Kn : ℕ → Kernel S S := fun n ↦ truncSplitSubKernel R hC (hA.measurableSet n) lam φ hmin
  set K : Kernel S S := splitSubKernel R hC lam φ hmin
  have hmono_Kn : ∀ n x, Kn n x ≤ Kn (n + 1) x := fun n x ↦
    truncSplitSubKernel_mono R hC (hA.measurableSet n) (hA.measurableSet (n + 1))
      (hA.mono (Nat.le_succ n)) hmin x
  have hsup_Kn : ∀ x ⦃B : Set S⦄, MeasurableSet B → (⨆ n, Kn n x B) = K x B := fun x _ hB ↦
    iSup_truncSplitSubKernel_apply_eq R hC hA hmin x hB
  simp_rw [kernelPowSum, lintegral_sum_measure, ENNReal.tsum_eq_iSup_nat]
  rw [iSup_comm]
  refine iSup_congr fun N ↦ ?_
  have hmono_term : ∀ k : ℕ, Monotone fun n ↦ ∫⁻ y, f y ∂(((Kn n) ^ k : Kernel S S) ∘ₘ ξ) :=
    fun k m n hmn ↦ lintegral_mono'
      (kernel_pow_comp_mono (fun x ↦ truncSplitSubKernel_mono R hC (hA.measurableSet m)
        (hA.measurableSet n) (hA.mono hmn) hmin x) le_rfl k) le_rfl
  have hsum_iSup : (⨆ n : ℕ, ∑ k ∈ Finset.range N,
      ∫⁻ y, f y ∂(((Kn n) ^ k : Kernel S S) ∘ₘ ξ)) =
      ∑ k ∈ Finset.range N, ⨆ n : ℕ, ∫⁻ y, f y ∂(((Kn n) ^ k : Kernel S S) ∘ₘ ξ) := by
    refine le_antisymm (iSup_le fun n ↦ Finset.sum_le_sum fun k _ ↦
      le_iSup (fun j ↦ ∫⁻ y, f y ∂(((Kn j) ^ k : Kernel S S) ∘ₘ ξ)) n) ?_
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      refine (add_le_add ih le_rfl).trans ?_
      rw [ENNReal.iSup_add]; refine iSup_le fun m ↦ ?_
      rw [ENNReal.add_iSup]; refine iSup_le fun n ↦ ?_
      set M := max m n
      refine (add_le_add (Finset.sum_le_sum fun k _ ↦ hmono_term k (le_max_left m n))
        (hmono_term N (le_max_right m n))).trans ?_
      rw [← Finset.sum_range_succ]
      exact le_iSup (fun j ↦ ∑ k ∈ Finset.range (N + 1),
        ∫⁻ y, f y ∂(((Kn j) ^ k : Kernel S S) ∘ₘ ξ)) M
  rw [hsum_iSup]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [Measure.lintegral_bind ((Kn _) ^ k).aemeasurable hf.aemeasurable]
  rw [Measure.lintegral_bind (K ^ k).aemeasurable hf.aemeasurable,
    ← lintegral_iSup (fun n ↦ hf.lintegral_kernel) (fun m n hmn x ↦ lintegral_mono'
      (kernel_pow_mono (fun y ↦ truncSplitSubKernel_mono R hC (hA.measurableSet m)
        (hA.measurableSet n) (hA.mono hmn) hmin y) k x) le_rfl)]
  exact lintegral_congr fun x ↦
    iSup_lintegral_kernel_eq (fun n y ↦ kernel_pow_mono (hmono_Kn n) k y)
      (fun y _ hB ↦ iSup_kernel_pow_apply_eq hmono_Kn hsup_Kn k y hB) x hf

/-! ### Part 1: Repaired Theorem 4 -/

/-- **Repaired Theorem 4** (`thm::Markov-jump-process-fixed-state-convergence`):
Under repaired Assumption A4 (`JumpProcessLyapunov`), non-explosiveness (`IsNonExplosiveJump`),
and $\int_{A_1} g \, d\nu < \infty$, the continuous-time Markov jump process has a unique
stationary probability distribution $\pi$, the truncated-augmented jump process on $A_n$ has a
unique stationary probability distribution $\pi_n$ for all sufficiently large $n$, and
$\|\pi_n - \pi\|_r \to 0$ as $n \to \infty$. -/
theorem theorem_4_markov_jump_process_convergence
    {β : S → ℝ} {R : Kernel S S} [IsMarkovKernel R] {A : ℕ → Set S} {C : Set S}
    {g r : S → ℝ} {lam : ℝ} {φ ν : Measure S} [IsProbabilityMeasure ν]
    (hA : IsTruncationSeq C A)
    (hA4 : JumpProcessLyapunov β R (A 0) C g r lam φ)
    (hnonexp : IsNonExplosiveJump β R)
    (hνA0 : ν (A 0)ᶜ = 0)
    (hνg : ∫⁻ x, ENNReal.ofReal (g x) ∂ν < ⊤) :
    ∃ π : Measure S,
      IsJumpProcessStationary β R π ∧
      (∀ π' : Measure S, IsJumpProcessStationary β R π' → π' = π) ∧
      ∃ N : ℕ, ∃ π_n : ℕ → Measure S,
        (∀ n ≥ N,
          IsJumpProcessStationary β (truncAugKernel R (hA.measurableSet n) ν) (π_n n) ∧
          ∀ π' : Measure S,
            IsJumpProcessStationary β (truncAugKernel R (hA.measurableSet n) ν) π' →
              π' = π_n n) ∧
        Tendsto (fun n ↦ weightedTVDist r (π_n n) π) atTop (𝓝 0) := by
  have hC := hA4.measurableSet_C; have hβ := hA4.measurable_β; have hβ_pos := hA4.pos_β
  have hg := hA4.measurable_g; have hg0 := hA4.nonneg_g; have hr := hA4.measurable_r
  have hr1 := hA4.one_le_r; have hlam := hA4.pos_lam; have := hA4.prob_φ
  have hφC := hA4.support_φ; have hmin := hA4.minorization
  have := isFiniteKernel_splitSubKernel R hC hmin
  have := fun n ↦ isFiniteKernel_truncSplitSubKernel R hC (hA.measurableSet n) hmin
  -- Step 1: Embedded drift for rtilde = r / β and β⁻¹
  set rtilde : S → ℝ := fun x ↦ r x / β x
  have hrtilde_meas : Measurable rtilde := hr.div hβ
  have hdrift_rtilde : ∀ x, x ∉ C →
      ∫⁻ y, ENNReal.ofReal (g y) ∂(R x) + ENNReal.ofReal (rtilde x) ≤ ENNReal.ofReal (g x) := by
    intro x hx
    have hmul := mul_le_mul_right (hA4.drift_compl x hx) (ENNReal.ofReal ((β x)⁻¹))
    rw [mul_add, ← mul_assoc, ofReal_inv_mul_ofReal (hβ_pos x), one_mul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (hβ_pos x).le),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (hβ_pos x).le),
      inv_mul_eq_div, inv_mul_cancel_left₀ (hβ_pos x).ne'] at hmul
    exact hmul
  have hdrift_inv : ∀ x, x ∉ C →
      ∫⁻ y, ENNReal.ofReal (g y) ∂(R x) + ENNReal.ofReal ((β x)⁻¹) ≤ ENNReal.ofReal (g x) :=
    fun x hx ↦ (add_le_add_right (ENNReal.ofReal_le_ofReal <| by
      rw [← one_div]; exact div_le_div_of_nonneg_right (hr1 x) (hβ_pos x).le) _).trans
      (hdrift_rtilde x hx)
  obtain ⟨M, hM⟩ := hA4.bdd_on_C; obtain ⟨M_r, hM_r⟩ := hA4.bdd_r_on_C
  obtain ⟨x₀, hx₀⟩ := hA4.nonempty_C
  have hβ_inv_le_M : ∀ x ∈ C, (β x)⁻¹ ≤ M := fun x hx ↦ by
    have hle : ENNReal.ofReal ((β x)⁻¹) ≤ ENNReal.ofReal M :=
      (ENNReal.ofReal_le_ofReal (by have := hβ_pos x; have := hg0 x; nlinarith)).trans
        (le_self_add.trans (hM x hx))
    by_contra hgt; push Not at hgt
    exact not_lt_of_ge hle ((ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr (hβ_pos x))).mpr hgt)
  have hM_nonneg : 0 ≤ M := (inv_pos.mpr (hβ_pos x₀)).le.trans (hβ_inv_le_M x₀ hx₀)
  have hMr_nonneg : 0 ≤ M_r := le_trans zero_le_one ((hr1 x₀).trans (hM_r x₀ hx₀))
  set s : ℝ := M_r * M + M * M
  have hs_nonneg : 0 ≤ s := by positivity
  have hC_bdd : ∀ x ∈ C,
      ENNReal.ofReal (rtilde x) + ∫⁻ y, ENNReal.ofReal (g y) ∂(R x) ≤ ENNReal.ofReal s := by
    intro x hx
    have hRg_le : ∫⁻ y, ENNReal.ofReal (g y) ∂(R x) ≤ ENNReal.ofReal (M * M) := by
      have hmul := mul_le_mul_right (le_add_self.trans (hM x hx)) (ENNReal.ofReal ((β x)⁻¹))
      rw [← mul_assoc, ofReal_inv_mul_ofReal (hβ_pos x), one_mul] at hmul
      exact hmul.trans <| (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hβ_inv_le_M x hx)) _).trans_eq
        (ENNReal.ofReal_mul hM_nonneg).symm
    have hrtilde_le : rtilde x ≤ M_r * M := by
      rw [show rtilde x = r x * (β x)⁻¹ by simp [rtilde, div_eq_mul_inv]]
      exact mul_le_mul (hM_r x hx) (hβ_inv_le_M x hx) (inv_nonneg.mpr (hβ_pos x).le) hMr_nonneg
    exact (add_le_add (ENNReal.ofReal_le_ofReal hrtilde_le) hRg_le).trans_eq
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  -- Step 2: Almost-sure hitting of C by R
  have hhit_R : ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) R, firstHitTime C ω < ⊤ := by
    intro x
    have hfin : ∫⁻ ω, rewardSumUntil β⁻¹ (firstHitTime C) ω
        ∂markovChainLaw (Measure.dirac x) R < ⊤ :=
      lt_of_le_of_lt (lintegral_rewardSumUntil_firstHitTime_le R hC hg hβ.inv hdrift_inv x)
        ENNReal.ofReal_lt_top
    rw [isNonExplosiveJump_iff] at hnonexp
    filter_upwards [ae_lt_top (measurable_rewardSumUntil_firstHitTime hC hβ.inv) hfin.ne,
      hnonexp x] with ω hω_fin hω_top
    by_contra htop; rw [not_lt, top_le_iff] at htop
    have heq : rewardSumUntil β⁻¹ (firstHitTime C) ω = ∑' j : ℕ, ENNReal.ofReal ((β (ω j))⁻¹) := by
      rw [rewardSumUntil_def]
      exact tsum_congr fun j ↦
        indicator_of_mem (by simp [htop] : ω ∈ {ω' | (j : WithTop ℕ) < firstHitTime C ω'}) _
    rw [heq, hω_top] at hω_fin; exact lt_irrefl ⊤ hω_fin
  -- Step 3: Untruncated stationary distribution π
  set μR : Measure S := excursionMeasure R hC lam φ hmin
  set μ : Measure S := μR.withDensity (fun x ↦ ENNReal.ofReal ((β x)⁻¹))
  have hwd_r : ∀ m : Measure S,
      ∫⁻ x, ENNReal.ofReal (r x) ∂(m.withDensity (fun x ↦ ENNReal.ofReal ((β x)⁻¹))) =
        ∫⁻ x, ENNReal.ofReal (rtilde x) ∂m := fun m ↦ by
    rw [lintegral_withDensity_eq_lintegral_mul (f := fun x ↦ ENNReal.ofReal ((β x)⁻¹))
      (g := fun x ↦ ENNReal.ofReal (r x)) m (ENNReal.measurable_ofReal.comp hβ.inv)
      (ENNReal.measurable_ofReal.comp hr)]
    exact lintegral_congr fun x ↦ by
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (inv_nonneg.mpr (hβ_pos x).le), inv_mul_eq_div]
  have hμ_r : ∫⁻ x, ENNReal.ofReal (r x) ∂μ < ⊤ := by
    rw [hwd_r μR, show μR = kernelPowSum (splitSubKernel R hC lam φ hmin) φ from
      excursionMeasure_def R hC lam φ hmin]
    have hle := lintegral_kernelPowSum_le_of_drift R hC hlam hs_nonneg hmin hA4.nonempty_C
      hrtilde_meas hdrift_rtilde hC_bdd φ
    have hφg : ∫⁻ x, ENNReal.ofReal (g x) ∂φ ≤ ENNReal.ofReal M := by
      rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hφC)]
      refine (setLIntegral_mono' hC fun x hx ↦ (ENNReal.ofReal_le_ofReal (by
        have := hβ_pos x; have := inv_pos.mpr (hβ_pos x); have := hg0 x; nlinarith)).trans
        (le_self_add.trans (hM x hx))).trans ?_
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact (mul_le_mul_right ((measure_mono (subset_univ _)).trans measure_univ.le) _).trans_eq
        (mul_one _)
    exact lt_of_le_of_lt (hle.trans (add_le_add hφg le_rfl))
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
  have h1_le_r : ∀ x, (1 : ℝ≥0∞) ≤ ENNReal.ofReal (r x) := fun x ↦
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (hr1 x)
  have hμ_fin : μ univ < ⊤ :=
    lt_of_le_of_lt ((by simp : μ univ = ∫⁻ _, (1 : ℝ≥0∞) ∂μ) ▸ lintegral_mono h1_le_r) hμ_r
  have hμ_pos : 0 < μ univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lt_of_lt_of_le (lintegral_inv_beta_pos hβ hβ_pos)
      (lintegral_mono' (le_excursionMeasure R hC hmin) le_rfl)
  set π : Measure S := (μ univ)⁻¹ • μ
  have hπ_prob : IsProbabilityMeasure π := ⟨by
    simp only [π, smul_apply, smul_eq_mul]; exact ENNReal.inv_mul_cancel hμ_pos.ne' hμ_fin.ne⟩
  have hwd_back : ∀ m : Measure S,
      (m.withDensity (fun x ↦ ENNReal.ofReal ((β x)⁻¹))).withDensity
        (fun x ↦ ENNReal.ofReal (β x)) = m := fun m ↦
    withDensity_withDensity_of_mul_eq_one m (ENNReal.measurable_ofReal.comp hβ.inv)
      (ENNReal.measurable_ofReal.comp hβ) (fun x ↦ ofReal_inv_mul_ofReal (hβ_pos x))
  have hπ_stat : IsJumpProcessStationary β R π := by
    rw [isJumpProcessStationary_iff]; refine ⟨hπ_prob, ?_⟩
    dsimp only [π, μ]
    rw [withDensity_smul_measure, hwd_back μR, Kernel.Invariant, Measure.comp_smul,
      (invariant_excursionMeasure R hC hlam hmin hhit_R).def]
  have hπ_uniq : ∀ π' : Measure S, IsJumpProcessStationary β R π' → π' = π := fun π' hπ' ↦
    eq_of_isJumpProcessStationary hC hlam hmin hhit_R hβ hβ_pos hπ' hπ_stat
  -- Step 4: Truncated jump processes R_n
  set Kn : ℕ → Kernel S S := fun n ↦ truncSplitSubKernel R hC (hA.measurableSet n) lam φ hmin
  set μR_φ : ℕ → Measure S := fun n ↦ kernelPowSum (Kn n) φ
  set μR_ν : ℕ → Measure S := fun n ↦ kernelPowSum (Kn n) ν
  set p_ν : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal lam * μR_ν n C
  set q_φ : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ x, R x (A n)ᶜ ∂(μR_φ n)
  have hνAn : ∀ n, ν (A n)ᶜ = 0 := fun n ↦
    measure_mono_null (compl_subset_compl.mpr (hA.mono (Nat.zero_le n))) hνA0
  have hφAn : ∀ n, φ (A n)ᶜ = 0 := fun n ↦
    measure_mono_null (compl_subset_compl.mpr (hA.subset n)) hφC
  have hmono_sum : ∀ ξ : Measure S, Monotone fun n ↦ kernelPowSum (Kn n) ξ := fun ξ m n hmn ↦
    Measure.le_iff.mpr fun B hB ↦ by
      dsimp only [kernelPowSum]; rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB]
      exact tsum_le_tsum fun k ↦ kernel_pow_comp_mono (fun x ↦ truncSplitSubKernel_mono R hC
        (hA.measurableSet m) (hA.measurableSet n) (hA.mono hmn) hmin x) le_rfl k B
  have hle_sum : ∀ (ξ : Measure S) (n : ℕ),
      kernelPowSum (Kn n) ξ ≤ kernelPowSum (splitSubKernel R hC lam φ hmin) ξ := fun ξ n ↦
    Measure.le_iff.mpr fun B hB ↦ by
      dsimp only [kernelPowSum]; rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB]
      exact tsum_le_tsum fun k ↦ kernel_pow_comp_mono
        (truncSplitSubKernel_le_splitSubKernel R hC (hA.measurableSet n) hmin) le_rfl k B
  have hlam_ν_eq_one : ENNReal.ofReal lam * kernelPowSum (splitSubKernel R hC lam φ hmin) ν C =
      1 := by
    have ht_sum : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        ENNReal.ofReal lam * (((splitSubKernel R hC lam φ hmin) ^ k : Kernel S S) ∘ₘ ν) C) atTop
        (𝓝 (ENNReal.ofReal lam * kernelPowSum (splitSubKernel R hC lam φ hmin) ν C)) := by
      rw [kernelPowSum, Measure.sum_apply _ hC, ← ENNReal.tsum_mul_left]
      exact ENNReal.tendsto_nat_tsum _
    have hadd := ht_sum.add (tendsto_splitSubKernel_comp_univ_zero R hC hlam hmin hhit_R ν)
    have hconst : (fun N : ℕ ↦ (∑ k ∈ Finset.range N,
        ENNReal.ofReal lam * (((splitSubKernel R hC lam φ hmin) ^ k : Kernel S S) ∘ₘ ν) C) +
        (((splitSubKernel R hC lam φ hmin) ^ N : Kernel S S) ∘ₘ ν) univ) = fun _ ↦ (1 : ℝ≥0∞) :=
      funext fun N ↦ by rw [splitSubKernel_telescope R hC hmin ν N, measure_univ]
    rw [hconst, add_zero] at hadd; exact tendsto_nhds_unique hadd tendsto_const_nhds
  have htendsto_C : ∀ ξ : Measure S,
      Tendsto (fun n ↦ ENNReal.ofReal lam * kernelPowSum (Kn n) ξ C) atTop
        (𝓝 (ENNReal.ofReal lam * kernelPowSum (splitSubKernel R hC lam φ hmin) ξ C)) := fun ξ ↦ by
    have hsup : (⨆ n : ℕ, ENNReal.ofReal lam * kernelPowSum (Kn n) ξ C) =
        ENNReal.ofReal lam * kernelPowSum (splitSubKernel R hC lam φ hmin) ξ C := by
      rw [← ENNReal.mul_iSup]
      have h := iSup_lintegral_kernelPowSum_eq R hC hA hmin ξ
        ((measurable_const (a := (1 : ℝ≥0∞))).indicator hC)
      simpa [lintegral_indicator_const hC] using congrArg (ENNReal.ofReal lam * ·) h
    rw [← hsup]
    exact tendsto_atTop_iSup fun m n hmn ↦ mul_le_mul_right (hmono_sum ξ hmn C) _
  have hp_ν_tendsto : Tendsto p_ν atTop (𝓝 1) := hlam_ν_eq_one ▸ htendsto_C ν
  have hp_φ_tendsto : Tendsto (fun n ↦ ENNReal.ofReal lam * μR_φ n C) atTop (𝓝 1) := by
    have h1 := htendsto_C φ
    rw [show kernelPowSum (splitSubKernel R hC lam φ hmin) φ =
          excursionMeasure R hC lam φ hmin from (excursionMeasure_def R hC lam φ hmin).symm,
      excursionMeasure_C_eq_inv R hC hlam hmin hhit_R] at h1
    exact h1
  have hq_φ_tendsto : Tendsto q_φ atTop (𝓝 0) := by
    have heq : q_φ = fun n ↦ 1 - ENNReal.ofReal lam * μR_φ n C := funext fun n ↦ by
      have hbal := truncSplitSubKernel_balance R hC (hA.measurableSet n) (hA.subset n) hlam hmin
        hφC hhit_R (hφAn n)
      exact (ENNReal.sub_eq_of_eq_add_rev' ENNReal.one_ne_top hbal.symm).symm
    rw [heq]
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hp_φ_tendsto (Or.inl ENNReal.one_ne_top)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hp_ν_tendsto.eventually (isOpen_Ioi.mem_nhds zero_lt_one))
  set μ₁ : ℕ → Measure S := fun n ↦ (μR_φ n).withDensity (fun x ↦ ENNReal.ofReal ((β x)⁻¹))
  set μ₂ : ℕ → Measure S := fun n ↦
    ((q_φ n / p_ν n) • μR_ν n).withDensity (fun x ↦ ENNReal.ofReal ((β x)⁻¹))
  set π_n : ℕ → Measure S := fun n ↦ ((μ₁ n + μ₂ n) univ)⁻¹ • (μ₁ n + μ₂ n)
  have hμ₁_le : ∀ n, μ₁ n ≤ μ := fun n ↦ Measure.le_iff.mpr fun B hB ↦ by
    rw [withDensity_apply _ hB, withDensity_apply _ hB,
      show μR = kernelPowSum (splitSubKernel R hC lam φ hmin) φ from
        excursionMeasure_def R hC lam φ hmin]
    exact lintegral_mono' (Measure.restrict_mono le_rfl (hle_sum φ n)) le_rfl
  have hμ₁_pos : ∀ n, 0 < μ₁ n univ := fun n ↦ by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hφ_le : φ ≤ μR_φ n := Measure.le_iff.mpr fun B hB ↦ by
      dsimp only [μR_φ, kernelPowSum]; rw [Measure.sum_apply _ hB]
      exact (by simp [pow_zero, Kernel.one_def] : φ B = ((Kn n ^ 0 : Kernel S S) ∘ₘ φ) B) ▸
        le_tsum (fun k ↦ ((Kn n ^ k : Kernel S S) ∘ₘ φ) B) 0
    exact lt_of_lt_of_le (lintegral_inv_beta_pos hβ hβ_pos) (lintegral_mono' hφ_le le_rfl)
  set C_ν : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (g x) ∂ν + ENNReal.ofReal (s / lam)
  have hC_ν_lt_top : C_ν < ⊤ := ENNReal.add_lt_top.mpr ⟨hνg, ENNReal.ofReal_lt_top⟩
  have hμ₂_r_le : ∀ n, ∫⁻ x, ENNReal.ofReal (r x) ∂(μ₂ n) ≤ (q_φ n / p_ν n) * C_ν := fun n ↦ by
    rw [hwd_r, lintegral_smul_measure, smul_eq_mul]; gcongr
    exact (lintegral_mono' (hle_sum ν n) le_rfl).trans
      (lintegral_kernelPowSum_le_of_drift R hC hlam hs_nonneg hmin hA4.nonempty_C hrtilde_meas
        hdrift_rtilde hC_bdd ν)
  have hμ₂_r_tendsto : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (r x) ∂(μ₂ n)) atTop (𝓝 0) := by
    have hratio : Tendsto (fun n ↦ q_φ n / p_ν n) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.div hq_φ_tendsto (Or.inr one_ne_zero) hp_ν_tendsto
        (Or.inl ENNReal.one_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.mul_const hratio (Or.inr hC_ν_lt_top.ne))
      (fun _ ↦ zero_le) hμ₂_r_le
  have hμ₁_int_tendsto : ∀ {f : S → ℝ≥0∞}, Measurable f →
      Tendsto (fun n ↦ ∫⁻ x, f x ∂(μR_φ n)) atTop (𝓝 (∫⁻ x, f x ∂μR)) := fun hf ↦ by
    rw [show μR = kernelPowSum (splitSubKernel R hC lam φ hmin) φ from
      excursionMeasure_def R hC lam φ hmin, ← iSup_lintegral_kernelPowSum_eq R hC hA hmin φ hf]
    exact tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono' (hmono_sum φ hmn) le_rfl
  have hμ₁_r_tendsto : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (r x) ∂(μ₁ n)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (r x) ∂μ)) := by
    dsimp only [μ₁, μ]; simp_rw [hwd_r]
    exact hμ₁_int_tendsto (ENNReal.measurable_ofReal.comp hrtilde_meas)
  have hμ₁_univ_tendsto : Tendsto (fun n ↦ μ₁ n univ) atTop (𝓝 (μ univ)) := by
    dsimp only [μ₁, μ]; simp_rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hμ₁_int_tendsto (ENNReal.measurable_ofReal.comp hβ.inv)
  have hstat_n : ∀ n ≥ N,
      IsJumpProcessStationary β (truncAugKernel R (hA.measurableSet n) ν) (π_n n) ∧
      ∀ π' : Measure S,
        IsJumpProcessStationary β (truncAugKernel R (hA.measurableSet n) ν) π' →
          π' = π_n n := fun n hn ↦ by
    have hpν_pos : 0 < p_ν n := hN n hn
    have hqφ_le : q_φ n ≤ 1 := by
      rw [← truncSplitSubKernel_balance R hC (hA.measurableSet n) (hA.subset n) hlam hmin hφC
        hhit_R (hφAn n)]
      exact le_add_self
    have hμ₂_fin : μ₂ n univ < ⊤ :=
      lt_of_le_of_lt ((by simp : μ₂ n univ = ∫⁻ _, (1 : ℝ≥0∞) ∂(μ₂ n)) ▸ lintegral_mono h1_le_r)
        ((hμ₂_r_le n).trans_lt (ENNReal.mul_lt_top
          (ENNReal.div_lt_top (ne_top_of_le_ne_top ENNReal.one_ne_top hqφ_le) hpν_pos.ne')
          hC_ν_lt_top))
    have htot_pos : 0 < (μ₁ n + μ₂ n) univ := by
      rw [add_apply]; exact lt_of_lt_of_le (hμ₁_pos n) le_self_add
    have htot_fin : (μ₁ n + μ₂ n) univ < ⊤ := by
      rw [add_apply]; exact ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt (hμ₁_le n univ) hμ_fin, hμ₂_fin⟩
    have hinv_tot := truncAugKernel_invariant_sum R hC (hA.measurableSet n) (hA.subset n) hlam
      hmin hφC (hνAn n) hhit_R hpν_pos
    have hπn_stat :
        IsJumpProcessStationary β (truncAugKernel R (hA.measurableSet n) ν) (π_n n) := by
      rw [isJumpProcessStationary_iff]
      refine ⟨⟨by simp only [π_n, smul_apply, smul_eq_mul]; exact
        ENNReal.inv_mul_cancel htot_pos.ne' htot_fin.ne⟩, ?_⟩
      dsimp only [π_n, μ₁, μ₂]
      rw [withDensity_smul_measure, withDensity_add_measure, hwd_back, hwd_back,
        Kernel.Invariant, Measure.comp_smul, hinv_tot.def]
    have := isMarkovKernel_truncAugKernel R (hA.measurableSet n) ν
    exact ⟨hπn_stat, fun π' hπ' ↦ eq_of_isJumpProcessStationary hC hlam
      (isSmallSetDoeblinMinorized_truncAugKernel R (hA.measurableSet n) (hA.subset n) hlam hmin hφC)
      (truncAugKernel_hit_ae R hC (hA.measurableSet n) (hA.subset n) hlam hmin hφC (hνAn n)
        hhit_R hpν_pos) hβ hβ_pos hπ' hπn_stat⟩
  exact ⟨π, hπ_stat, hπ_uniq, N, π_n, hstat_n,
    tendsto_weightedTVDist_ratio_add hr hr1 hμ₁_le (Eventually.of_forall hμ₁_pos) hμ_r
      hμ₁_r_tendsto hμ₁_univ_tendsto hμ₂_r_tendsto⟩

end JumpProcessTheory

/-! ### Part 2: Counterexample to Literal Theorem 4 -/

section LiteralCounterexample

private lemma half_geom_sum_one :
    (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) = 1 := by
  simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_one, show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_sub 1 (by norm_num)]
    norm_num
  rw [hsub]; exact ENNReal.mul_inv_cancel (by simp) (by simp)

private lemma half_geom_tail (n : ℕ) :
    (∑' k : ℕ, if n ≤ k then (2 : ℝ≥0∞)⁻¹ ^ (k + 1) else 0) = (2 : ℝ≥0∞)⁻¹ ^ n := by
  induction n with
  | zero => simp [half_geom_sum_one]
  | succ n ih =>
    rw [ennreal_tsum_eq_zero_add', ite_eq_right (Nat.not_succ_le_zero n), zero_add]
    have h : ∀ m : ℕ, (if n + 1 ≤ m + 1 then (2 : ℝ≥0∞)⁻¹ ^ (m + 1 + 1) else 0) =
        (2 : ℝ≥0∞)⁻¹ * (if n ≤ m then (2 : ℝ≥0∞)⁻¹ ^ (m + 1) else 0) := fun m ↦ by
      by_cases hnm : n ≤ m
      · rw [ite_eq_left (Nat.succ_le_succ hnm), ite_eq_left hnm, pow_succ']
      · rw [ite_eq_right (fun h ↦ hnm (Nat.le_of_succ_le_succ h)), ite_eq_right hnm, mul_zero]
    simp_rw [h, ENNReal.tsum_mul_left, ih, pow_succ']

private lemma two_block_invariant_unique {C : Set ℝ} (hC : MeasurableSet C)
    {K : Kernel ℝ ℝ} {φ η : Measure ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hφ_univ : φ univ = 1) (hφC : φ C = 1) (hηC : η C = 0)
    (hη_univ : η univ = ENNReal.ofReal (2 * (1 - p)))
    (hK : ∀ (π' : Measure ℝ) {B : Set ℝ}, MeasurableSet B →
      (K ∘ₘ π') B = (π' C * ENNReal.ofReal p + π' Cᶜ) * φ B +
        (π' C * ENNReal.ofReal (1 / 2)) * η B) :
    let π₀ := ENNReal.ofReal (1 / (2 - p)) • φ + ENNReal.ofReal (1 / (2 * (2 - p))) • η
    IsProbabilityMeasure π₀ ∧ K.Invariant π₀ ∧
      ∀ π' : Measure ℝ, IsProbabilityMeasure π' → K.Invariant π' → π' = π₀ := by
  have h2p_pos : 0 < 2 - p := by linarith
  have h2p_ne : 2 - p ≠ 0 := h2p_pos.ne'
  set a : ℝ := 1 / (2 - p)
  set b : ℝ := 1 / (2 * (2 - p))
  have ha_pos : 0 < a := div_pos one_pos h2p_pos
  have ha_le : a ≤ 1 := by simp only [a]; rw [div_le_one h2p_pos]; linarith
  have hb_pos : 0 < b := div_pos one_pos (by linarith)
  set π₀ : Measure ℝ := ENNReal.ofReal a • φ + ENNReal.ofReal b • η
  have hπ₀_univ : π₀ univ = 1 := by
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hφ_univ, mul_one, hη_univ,
      ← ENNReal.ofReal_mul hb_pos.le,
      ← ENNReal.ofReal_add ha_pos.le (mul_nonneg hb_pos.le (by linarith)),
      show a + b * (2 * (1 - p)) = 1 by simp only [a, b]; field_simp [h2p_ne]; ring,
      ENNReal.ofReal_one]
  have hcomp_eq : ∀ π' : Measure ℝ, π' univ = 1 → π' C = ENNReal.ofReal a → K ∘ₘ π' = π₀ := by
    intro π' huniv hπ'C
    have hπ'Cc : π' Cᶜ = ENNReal.ofReal (1 - a) := by
      have hadd := measure_add_measure_compl (μ := π') hC
      rw [hπ'C, huniv] at hadd
      have h1 : ENNReal.ofReal a + ENNReal.ofReal (1 - a) = 1 := by
        rw [← ENNReal.ofReal_add ha_pos.le (sub_nonneg.mpr ha_le), add_sub_cancel,
          ENNReal.ofReal_one]
      exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (hadd.trans h1.symm)
    ext B hB
    rw [hK π' hB, hπ'C, hπ'Cc, ← ENNReal.ofReal_mul ha_pos.le, ← ENNReal.ofReal_mul ha_pos.le,
      ← ENNReal.ofReal_add (mul_nonneg ha_pos.le hp0) (sub_nonneg.mpr ha_le),
      show a * p + (1 - a) = a by simp only [a]; field_simp [h2p_ne]; ring,
      show a * (1 / 2) = b by simp only [a, b]; field_simp [h2p_ne],
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  have hπ₀_C : π₀ C = ENNReal.ofReal a := by
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hφC, hηC, mul_one, mul_zero,
      add_zero]
  refine ⟨⟨hπ₀_univ⟩, hcomp_eq π₀ hπ₀_univ hπ₀_C, fun π' hprob' hinv' ↦ ?_⟩
  rw [← hinv'.def]
  refine hcomp_eq π' measure_univ ?_
  have h1 := congrArg (fun m : Measure ℝ ↦ m C) hinv'.def.symm
  rw [hK π' hC, hφC, hηC, mul_one, mul_zero, add_zero] at h1
  have hsum : π' C + π' Cᶜ = 1 := by rw [measure_add_measure_compl hC, measure_univ]
  have hp1_add : ENNReal.ofReal p + ENNReal.ofReal (1 - p) = 1 := by
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]
  have h2 : ENNReal.ofReal (2 - p) * π' C = 1 := by
    rw [show 2 - p = 1 + (1 - p) by ring, ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hp1),
      ENNReal.ofReal_one, add_mul, one_mul, mul_comm (ENNReal.ofReal (1 - p))]
    calc π' C + π' C * ENNReal.ofReal (1 - p)
        = (π' C * ENNReal.ofReal p + π' Cᶜ) + π' C * ENNReal.ofReal (1 - p) := by rw [← h1]
      _ = π' C * (ENNReal.ofReal p + ENNReal.ofReal (1 - p)) + π' Cᶜ := by ring
      _ = 1 := by rw [hp1_add, mul_one, hsum]
  calc π' C = ENNReal.ofReal a * (ENNReal.ofReal (2 - p) * π' C) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul ha_pos.le,
          show a * (2 - p) = 1 by simp only [a]; field_simp [h2p_ne], ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal a := by rw [h2, mul_one]

private lemma trunc_inv_test_props {K : ℝ} (hK : 1 < K) :
    let f : ℝ → ℝ := (Ioo K⁻¹ 1).indicator (fun x : ℝ ↦ x⁻¹)
    Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, |f x| ≤ K) ∧
      (∀ x, |f x| ≤ if x ∈ Ioo (0 : ℝ) 1 then x⁻¹ else 1) ∧
      Integrable f (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      ∫ x in Ioo (0 : ℝ) 1, f x = Real.log K := by
  have hK0 : 0 < K := lt_trans zero_lt_one hK
  have hKinv_pos : 0 < K⁻¹ := inv_pos.mpr hK0
  have hKinv_lt : K⁻¹ < 1 := inv_lt_one_of_one_lt₀ hK
  have hsub : Ioo K⁻¹ 1 ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦ ⟨lt_trans hKinv_pos hx.1, hx.2⟩
  set f : ℝ → ℝ := (Ioo K⁻¹ 1).indicator (fun x : ℝ ↦ x⁻¹)
  have hf_meas : Measurable f := measurable_inv.indicator measurableSet_Ioo
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ by
    dsimp only [f]; by_cases hx : x ∈ Ioo K⁻¹ 1
    · rw [indicator_of_mem hx]; exact inv_nonneg.mpr (lt_trans hKinv_pos hx.1).le
    · rw [indicator_of_notMem hx]
  have hf_bdd : ∀ x, |f x| ≤ K := fun x ↦ by
    dsimp only [f]; by_cases hx : x ∈ Ioo K⁻¹ 1
    · rw [indicator_of_mem hx, abs_of_pos (inv_pos.mpr (lt_trans hKinv_pos hx.1))]
      exact ((inv_lt_comm₀ (lt_trans hKinv_pos hx.1) hK0).mpr hx.1).le
    · rw [indicator_of_notMem hx, abs_zero]; exact hK0.le
  have hf_le_r : ∀ x, |f x| ≤ if x ∈ Ioo (0 : ℝ) 1 then x⁻¹ else 1 := fun x ↦ by
    dsimp only [f]; by_cases hx : x ∈ Ioo K⁻¹ 1
    · have hxC : x ∈ Ioo (0 : ℝ) 1 := hsub hx
      rw [indicator_of_mem hx, ite_eq_left hxC, abs_of_pos (inv_pos.mpr hxC.1)]
    · rw [indicator_of_notMem hx, abs_zero]
      split_ifs with hxC
      · exact inv_nonneg.mpr hxC.1.le
      · exact zero_le_one
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioo]⟩
  have hf_int : Integrable f (volume.restrict (Ioo (0 : ℝ) 1)) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable K (ae_of_all _ hf_bdd)
  have hf_eq : ∫ x in Ioo (0 : ℝ) 1, f x = Real.log K := by
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left hsub, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hKinv_lt.le,
      integral_inv_of_pos hKinv_pos zero_lt_one, div_inv_eq_mul, one_mul]
  exact ⟨hf_meas, hf_nonneg, hf_bdd, hf_le_r, hf_int, hf_eq⟩

/-- **Counterexample to literal Theorem 4** (`FixedStateConvergence-input.tex:361-383`):
there exist a Markov jump process on `ℝ` with rate $\beta \equiv 1$, embedded kernel $R$,
truncation sequence $A_n = (-(n+2), n+2)$, small set $C = (0, 1)$, Lyapunov function
$g = I_{C^c}$, weight $r(x) = x^{-1}$ on $C$ and $1$ on $C^c$, minorization constant
$\lambda = 1/2$, and $\nu = \phi = \mathrm{Unif}(0,1)$ satisfying **all** hypotheses of literal
Assumption A4 (`JumpProcessLyapunovLiteral`), non-explosiveness, and $\int g\,d\nu < \infty$,
with unique stationary distributions $\pi$ and $\pi_n$, yet $r \notin L^1(\pi)$,
$r \notin L^1(\pi_n)$, and for every $n \ge 0$ and $B \in \mathbb{R}$ there exists a bounded
measurable test function $f$ with $|f| \le r$ such that
$\bigl|\int f\,d\pi_n - \int f\,d\pi\bigr| > B$. -/
theorem counterexample_literal_theorem_4 :
    ∃ (β : ℝ → ℝ) (R : Kernel ℝ ℝ) (A : ℕ → Set ℝ) (C : Set ℝ)
      (g r : ℝ → ℝ) (lam : ℝ) (φ ν : Measure ℝ)
      (hR : IsMarkovKernel R) (hA : IsTruncationSeq C A),
      IsProbabilityMeasure ν ∧
      @IsNonExplosiveJump ℝ _ β R hR ∧
      ν (A 0)ᶜ = 0 ∧
      ∫⁻ x, ENNReal.ofReal (g x) ∂ν < ⊤ ∧
      JumpProcessLyapunovLiteral β R (A 0) C g r lam φ ∧
      ∃ (π : Measure ℝ) (π_n : ℕ → Measure ℝ),
        IsJumpProcessStationary β R π ∧
        (∀ π' : Measure ℝ, IsJumpProcessStationary β R π' → π' = π) ∧
        (∀ n : ℕ,
          IsJumpProcessStationary β (truncAugKernel R (hA.measurableSet n) ν) (π_n n) ∧
          ∀ π' : Measure ℝ,
            IsJumpProcessStationary β (truncAugKernel R (hA.measurableSet n) ν) π' →
              π' = π_n n) ∧
        ¬ Integrable r π ∧
        (∀ n : ℕ, ¬ Integrable r (π_n n)) ∧
        ∀ (n : ℕ) (B : ℝ),
          ∃ f : ℝ → ℝ, Measurable f ∧
            (∃ M_f : ℝ, ∀ x, |f x| ≤ M_f) ∧
            (∀ x, |f x| ≤ r x) ∧
            B < |∫ x, f x ∂(π_n n) - ∫ x, f x ∂π| := by
  set C : Set ℝ := Ioo (0 : ℝ) 1
  set A : ℕ → Set ℝ := fun n ↦ Ioo (-((n : ℝ) + 2)) ((n : ℝ) + 2)
  set β : ℝ → ℝ := fun _ ↦ (1 : ℝ)
  set φ : Measure ℝ := volume.restrict C
  set ψ : Measure ℝ := Measure.sum fun k : ℕ ↦
    ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • volume.restrict (Ioo ((k : ℝ) + 2) ((k : ℝ) + 3))
  set g : ℝ → ℝ := Cᶜ.indicator (1 : ℝ → ℝ)
  set r : ℝ → ℝ := fun x ↦ if x ∈ C then x⁻¹ else 1
  have hC : MeasurableSet C := measurableSet_Ioo
  have hAn_meas : ∀ n, MeasurableSet (A n) := fun _ ↦ measurableSet_Ioo
  have hφ_univ : φ univ = 1 := by simp [φ, C, Real.volume_Ioo]
  have hφ_prob : IsProbabilityMeasure φ := ⟨hφ_univ⟩
  have hφC : φ Cᶜ = 0 := by rw [Measure.restrict_apply hC.compl, compl_inter_self, measure_empty]
  have hφC_one : φ C = 1 := by rw [Measure.restrict_apply hC, inter_self]; simp [C, Real.volume_Ioo]
  have hψ_univ : ψ univ = 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm : ∀ k : ℕ, (((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) •
        volume.restrict (Ioo ((k : ℝ) + 2) ((k : ℝ) + 3))) univ = (2 : ℝ≥0∞)⁻¹ ^ (k + 1) :=
      fun k ↦ by
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num
    simp_rw [hterm]; exact half_geom_sum_one
  have hψ_prob : IsProbabilityMeasure ψ := ⟨hψ_univ⟩
  have hψC : ψ C = 0 := by
    rw [Measure.sum_apply _ hC]
    refine tsum_eq_zero_iff.mpr fun k ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply hC]
    have hempty : C ∩ Ioo ((k : ℝ) + 2) ((k : ℝ) + 3) = ∅ := by
      ext x; simp only [C, mem_inter_iff, mem_Ioo, mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [hempty, measure_empty, mul_zero]
  have hψ_An_compl : ∀ n : ℕ, ψ (A n)ᶜ = (2 : ℝ≥0∞)⁻¹ ^ n := fun n ↦ by
    rw [Measure.sum_apply _ (hAn_meas n).compl]
    have hterm : ∀ k : ℕ, (((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) •
        volume.restrict (Ioo ((k : ℝ) + 2) ((k : ℝ) + 3))) (A n)ᶜ =
        if n ≤ k then (2 : ℝ≥0∞)⁻¹ ^ (k + 1) else 0 := fun k ↦ by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply (hAn_meas n).compl]
      by_cases hnk : n ≤ k
      · rw [ite_eq_left hnk]
        have hsub : Ioo ((k : ℝ) + 2) ((k : ℝ) + 3) ⊆ (A n)ᶜ := fun x hx hmem ↦ by
          have h1 : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hnk
          linarith [hx.1, hmem.2]
        rw [inter_eq_self_of_subset_right hsub, Real.volume_Ioo]; norm_num
      · rw [ite_eq_right hnk]
        have hkn : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show k + 1 ≤ n by omega)
        have hempty : (A n)ᶜ ∩ Ioo ((k : ℝ) + 2) ((k : ℝ) + 3) = ∅ := by
          ext x; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false]
          rintro ⟨hnot, hx⟩
          exact hnot ⟨by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n],
            by linarith [hx.2]⟩
        rw [hempty, measure_empty, mul_zero]
    simp_rw [hterm]; exact half_geom_tail n
  have hhalf_eq : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  let R : Kernel ℝ ℝ :=
    { toFun := fun x ↦ if x ∈ C then (2 : ℝ≥0∞)⁻¹ • φ + (2 : ℝ≥0∞)⁻¹ • ψ else φ
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun B _ ↦ ?_
        have heq : (fun x : ℝ ↦ (if x ∈ C then (2 : ℝ≥0∞)⁻¹ • φ + (2 : ℝ≥0∞)⁻¹ • ψ else φ) B) =
            fun x : ℝ ↦ if x ∈ C then ((2 : ℝ≥0∞)⁻¹ • φ + (2 : ℝ≥0∞)⁻¹ • ψ) B else φ B :=
          funext fun x ↦ by split_ifs <;> rfl
        rw [heq]; exact Measurable.ite hC measurable_const measurable_const }
  have hR_markov : IsMarkovKernel R := ⟨fun x ↦ ⟨by
    change (if x ∈ C then (2 : ℝ≥0∞)⁻¹ • φ + (2 : ℝ≥0∞)⁻¹ • ψ else φ) univ = 1
    split_ifs
    · rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hφ_univ, hψ_univ,
        mul_one, hhalf_eq, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · exact hφ_univ⟩⟩
  have hC_sub_A0 : C ⊆ A 0 := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hA_trunc : IsTruncationSeq C A := by
    rw [isTruncationSeq_iff]
    refine ⟨hAn_meas, hC_sub_A0, fun m n hmn x hx ↦ ?_, eq_univ_of_forall fun x ↦ ?_⟩
    · have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt |x|
      have h1 := abs_lt.mp hn
      exact mem_iUnion.mpr ⟨n, by linarith [h1.1], by linarith [h1.2]⟩
  have hnonexp : @IsNonExplosiveJump ℝ _ β R hR_markov := by
    rw [isNonExplosiveJump_iff]
    intro x; refine ae_of_all _ fun _ ↦ ?_
    simp [β, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
  have hφ_A0_compl : φ (A 0)ᶜ = 0 := measure_mono_null (compl_subset_compl.mpr hC_sub_A0) hφC
  have hφ_g_zero : ∫⁻ x, ENNReal.ofReal (g x) ∂φ = 0 := by
    have h0 : ∀ x ∈ C, ENNReal.ofReal (g x) = 0 := fun x hx ↦ by
      simp [g, indicator_of_notMem (by simpa using hx : x ∉ Cᶜ)]
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hφC), setLIntegral_congr_fun hC h0]; simp
  have hψ_g_one : ∫⁻ x, ENNReal.ofReal (g x) ∂ψ = 1 := by
    have hae : ∀ᵐ x ∂ψ, x ∈ Cᶜ := ae_iff.mpr (by simpa using hψC)
    have h1 : ∀ x ∈ Cᶜ, ENNReal.ofReal (g x) = 1 := fun x hx ↦ by simp [g, indicator_of_mem hx]
    rw [← Measure.restrict_eq_self_of_ae_mem hae, setLIntegral_congr_fun hC.compl h1,
      lintegral_const, Measure.restrict_apply_univ, one_mul]
    have hadd := measure_add_measure_compl (μ := ψ) hC
    rwa [hψC, zero_add, hψ_univ] at hadd
  have hA4_lit : JumpProcessLyapunovLiteral β R (A 0) C g r (1 / 2) φ :=
    { nonempty_C := ⟨1 / 2, by norm_num, by norm_num⟩
      measurableSet_C := hC
      measurableSet_A₁ := hAn_meas 0
      ssubset_A₁ := ⟨hC_sub_A0, fun hsub ↦
        lt_irrefl (1 : ℝ) (hsub (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈ A 0)).2⟩
      measurable_β := measurable_const
      pos_β := fun _ ↦ one_pos
      no_self_jump := fun x ↦ by
        have hφs : φ {x} = 0 := by
          rw [Measure.restrict_apply (measurableSet_singleton x)]
          exact measure_mono_null inter_subset_left Real.volume_singleton
        have hψs : ψ {x} = 0 := by
          rw [Measure.sum_apply _ (measurableSet_singleton x)]
          exact tsum_eq_zero_iff.mpr fun k ↦ by
            rw [smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton x),
              measure_mono_null inter_subset_left Real.volume_singleton, mul_zero]
        change (if x ∈ C then (2 : ℝ≥0∞)⁻¹ • φ + (2 : ℝ≥0∞)⁻¹ • ψ else φ) {x} = 0
        split_ifs <;> simp [hφs, hψs]
      measurable_g := measurable_const.indicator hC.compl
      nonneg_g := fun x ↦ by by_cases hx : x ∈ Cᶜ <;> simp [g, hx]
      measurable_r := Measurable.ite hC measurable_inv measurable_const
      one_le_r := fun x ↦ by
        dsimp only [r]; split_ifs with hx
        · exact (one_le_inv₀ hx.1).mpr hx.2.le
        · exact le_rfl
      pos_lam := by norm_num
      prob_φ := hφ_prob
      support_φ := hφC
      bdd_on_C := ⟨2, fun x hx ↦ by
        have hgx : g x = 0 := by simp [g, indicator_of_notMem (by simpa using hx : x ∉ Cᶜ)]
        have hRx : R x = (2 : ℝ≥0∞)⁻¹ • φ + (2 : ℝ≥0∞)⁻¹ • ψ := ite_eq_left hx
        rw [hgx, hRx, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
          smul_eq_mul, smul_eq_mul, hφ_g_zero, hψ_g_one, mul_zero, zero_add, mul_one, hhalf_eq]
        simp only [β, mul_zero, inv_one, zero_add, add_zero, ENNReal.ofReal_one, one_mul]
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)⟩
      drift_compl := fun x hx ↦ by
        have hgx : g x = 1 := by simp [g, indicator_of_mem (by simpa using hx : x ∈ Cᶜ)]
        have hrx : r x = 1 := ite_eq_right hx
        have hRx : R x = φ := ite_eq_right hx
        rw [hgx, hrx, hRx, hφ_g_zero]; simp [β]
      minorization := by
        rw [isSmallSetDoeblinMinorized_iff]
        refine ⟨by norm_num, hφ_prob, fun x hx B _ ↦ ?_⟩
        have hRx : R x = (2 : ℝ≥0∞)⁻¹ • φ + (2 : ℝ≥0∞)⁻¹ • ψ := ite_eq_left hx
        rw [hRx, add_apply, smul_apply, smul_eq_mul, hhalf_eq]; exact le_self_add }
  have hwd_id : ∀ μ : Measure ℝ, μ.withDensity (fun x ↦ ENNReal.ofReal (β x)) = μ := fun μ ↦ by
    ext B hB; simp [β]
  -- Apply two_block_invariant_unique to R (p = 1/2, η = ψ)
  have hR_comp : ∀ (π' : Measure ℝ) {B : Set ℝ}, MeasurableSet B →
      (R ∘ₘ π') B = (π' C * ENNReal.ofReal (1 / 2) + π' Cᶜ) * φ B +
        (π' C * ENNReal.ofReal (1 / 2)) * ψ B := fun π' B hB ↦ by
    rw [Measure.bind_apply hB R.aemeasurable, ← lintegral_add_compl _ hC]
    have hc1 : ∀ x ∈ C, R x B = ENNReal.ofReal (1 / 2) * φ B + ENNReal.ofReal (1 / 2) * ψ B :=
      fun x hx ↦ by
        change (if x ∈ C then (2 : ℝ≥0∞)⁻¹ • φ + (2 : ℝ≥0∞)⁻¹ • ψ else φ) B = _
        rw [ite_eq_left hx, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hhalf_eq]
    have hc2 : ∀ x ∈ Cᶜ, R x B = φ B := fun x hx ↦ by
      change (if x ∈ C then (2 : ℝ≥0∞)⁻¹ • φ + (2 : ℝ≥0∞)⁻¹ • ψ else φ) B = _
      rw [ite_eq_right (by simpa using hx)]
    rw [setLIntegral_congr_fun hC hc1, setLIntegral_congr_fun hC.compl hc2, lintegral_const,
      lintegral_const, Measure.restrict_apply_univ, Measure.restrict_apply_univ]; ring
  obtain ⟨hπ_prob, hπ_inv, hπ_uniq_inv⟩ := two_block_invariant_unique hC (p := 1 / 2)
    (by norm_num) (by norm_num) hφ_univ hφC_one hψC (by rw [hψ_univ]; norm_num) hR_comp
  set π : Measure ℝ := ENNReal.ofReal (1 / (2 - (1 / 2 : ℝ))) • φ +
    ENNReal.ofReal (1 / (2 * (2 - (1 / 2 : ℝ)))) • ψ
  have hπ_stat : IsJumpProcessStationary β R π := by
    rw [isJumpProcessStationary_iff, hwd_id]; exact ⟨hπ_prob, hπ_inv⟩
  have hπ_uniq : ∀ π' : Measure ℝ, IsJumpProcessStationary β R π' → π' = π := fun π' hπ' ↦ by
    rw [isJumpProcessStationary_iff, hwd_id] at hπ'; exact hπ_uniq_inv π' hπ'.1 hπ'.2
  -- Apply two_block_invariant_unique to R_n (p_n = (1 + 2⁻ⁿ)/2, η_n = ψ.restrict (A n))
  set p_n : ℕ → ℝ := fun n ↦ (1 + (2 : ℝ)⁻¹ ^ n) / 2
  set π_n : ℕ → Measure ℝ := fun n ↦
    ENNReal.ofReal (1 / (2 - p_n n)) • φ +
      ENNReal.ofReal (1 / (2 * (2 - p_n n))) • ψ.restrict (A n)
  have hp_n_nonneg : ∀ n : ℕ, 0 ≤ p_n n := fun n ↦ by dsimp only [p_n]; positivity
  have hp_n_le_one : ∀ n : ℕ, p_n n ≤ 1 := fun n ↦ by
    dsimp only [p_n]; linarith [pow_le_one₀ (a := (2 : ℝ)⁻¹) (n := n) (by norm_num) (by norm_num)]
  have hpow_ofReal : ∀ n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := fun n ↦ by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hψ_An : ∀ n : ℕ, (ψ.restrict (A n)) univ = ENNReal.ofReal (2 * (1 - p_n n)) := fun n ↦ by
    rw [Measure.restrict_apply_univ]
    have hadd := measure_add_measure_compl (μ := ψ) (hAn_meas n)
    rw [hψ_An_compl n, hψ_univ, hpow_ofReal n] at hadd
    have h1 : ENNReal.ofReal (2 * (1 - p_n n)) + ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) = 1 := by
      rw [← ENNReal.ofReal_add (by linarith [hp_n_le_one n]) (by positivity),
        show 2 * (1 - p_n n) + (2 : ℝ)⁻¹ ^ n = 1 by simp only [p_n]; ring, ENNReal.ofReal_one]
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (hadd.trans h1.symm)
  have hπn_stat_uniq : ∀ n : ℕ,
      IsJumpProcessStationary β (truncAugKernel R (hA_trunc.measurableSet n) φ) (π_n n) ∧
      ∀ π' : Measure ℝ,
        IsJumpProcessStationary β (truncAugKernel R (hA_trunc.measurableSet n) φ) π' →
          π' = π_n n := by
    intro n
    have hφAn : φ (A n)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr (hA_trunc.subset n)) hφC
    have hψresC : (ψ.restrict (A n)) C = 0 := by
      rw [Measure.restrict_apply hC]; exact measure_mono_null inter_subset_left hψC
    have hRn_comp : ∀ (π' : Measure ℝ) {B : Set ℝ}, MeasurableSet B →
        (truncAugKernel R (hA_trunc.measurableSet n) φ ∘ₘ π') B =
          (π' C * ENNReal.ofReal (p_n n) + π' Cᶜ) * φ B +
            (π' C * ENNReal.ofReal (1 / 2)) * (ψ.restrict (A n)) B := by
      intro π' B hB
      have hφB : φ (B ∩ A n) = φ B := by
        rw [← Measure.restrict_apply hB, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hφAn)]
      have hp_eq : ENNReal.ofReal (p_n n) =
          (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ n := by
        rw [hpow_ofReal n, hhalf_eq, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by positivity)]
        congr 1; simp only [p_n]; ring
      rw [Measure.bind_apply hB (truncAugKernel R (hA_trunc.measurableSet n) φ).aemeasurable,
        ← lintegral_add_compl _ hC]
      have hc1 : ∀ x ∈ C, truncAugKernel R (hA_trunc.measurableSet n) φ x B =
          ENNReal.ofReal (p_n n) * φ B + ENNReal.ofReal (1 / 2) * (ψ.restrict (A n)) B :=
        fun x hx ↦ by
          rw [truncAugKernel_apply R (hA_trunc.measurableSet n) φ x hB,
            show R x = (2 : ℝ≥0∞)⁻¹ • φ + (2 : ℝ≥0∞)⁻¹ • ψ from ite_eq_left hx,
            add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hφB, hφAn, hψ_An_compl n,
            mul_zero, zero_add, Measure.restrict_apply (μ := ψ) hB, hp_eq, ← hhalf_eq]; ring
      have hc2 : ∀ x ∈ Cᶜ, truncAugKernel R (hA_trunc.measurableSet n) φ x B = φ B :=
        fun x hx ↦ by
          rw [truncAugKernel_apply R (hA_trunc.measurableSet n) φ x hB,
            show R x = φ from ite_eq_right (by simpa using hx), hφB, hφAn, zero_mul, add_zero]
      rw [setLIntegral_congr_fun hC hc1, setLIntegral_congr_fun hC.compl hc2, lintegral_const,
        lintegral_const, Measure.restrict_apply_univ, Measure.restrict_apply_univ]; ring
    obtain ⟨hprob, hinv, huniq⟩ := two_block_invariant_unique hC (hp_n_nonneg n) (hp_n_le_one n)
      hφ_univ hφC_one hψresC (hψ_An n) hRn_comp
    exact ⟨by rw [isJumpProcessStationary_iff, hwd_id]; exact ⟨hprob, hinv⟩,
      fun π' hπ' ↦ by rw [isJumpProcessStationary_iff, hwd_id] at hπ'; exact huniq π' hπ'.1 hπ'.2⟩
  -- Non-integrability of r under φ, hence under π and π_n n
  have hr_lintegral_φ : ∫⁻ x, ENNReal.ofReal (r x) ∂φ = ⊤ := by
    by_contra hne
    set K : ℝ := Real.exp ((∫⁻ x, ENNReal.ofReal (r x) ∂φ).toReal + 1)
    have hK_gt : 1 < K := Real.one_lt_exp_iff.mpr (by linarith [ENNReal.toReal_nonneg (a :=
      ∫⁻ x, ENNReal.ofReal (r x) ∂φ)])
    obtain ⟨_, hfK_nonneg, _, hfK_le_r, hfK_int, hlogK⟩ := trunc_inv_test_props hK_gt
    have hle_lin : ENNReal.ofReal (Real.log K) ≤ ∫⁻ x, ENNReal.ofReal (r x) ∂φ := by
      rw [← hlogK, ofReal_integral_eq_lintegral_ofReal hfK_int (ae_of_all _ hfK_nonneg)]
      exact lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hfK_le_r x))
    have hle_real := ENNReal.toReal_mono hne hle_lin
    rw [ENNReal.toReal_ofReal (Real.log_pos hK_gt).le, Real.log_exp] at hle_real; linarith
  have hnot_int : ∀ (c : ℝ) (μ_rem : Measure ℝ), 0 < c →
      ¬ Integrable r (ENNReal.ofReal c • φ + μ_rem) := fun c μ_rem hc hint ↦ hint.2.ne <| by
    rw [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul,
      lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (le_trans zero_le_one (hA4_lit.one_le_r x)),
      hr_lintegral_φ, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne', top_add]
  -- Unboundedness over bounded measurable |f| ≤ r
  have hunbdd : ∀ (n : ℕ) (B : ℝ),
      ∃ f : ℝ → ℝ, Measurable f ∧ (∃ M_f : ℝ, ∀ x, |f x| ≤ M_f) ∧
        (∀ x, |f x| ≤ r x) ∧ B < |∫ x, f x ∂(π_n n) - ∫ x, f x ∂π| := by
    intro n B
    set a_n : ℝ := 1 / (2 - p_n n)
    set a_inf : ℝ := 1 / (2 - (1 / 2 : ℝ))
    have ha_n_pos : 0 < a_n := div_pos one_pos (by linarith [hp_n_le_one n])
    have hd_pos : 0 < a_n - a_inf := by
      have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
      exact sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith [hp_n_le_one n])
        (by dsimp only [p_n]; linarith))
    set d : ℝ := a_n - a_inf
    set K : ℝ := Real.exp (max 1 ((|B| + 1) / d))
    have hK_gt : 1 < K := Real.one_lt_exp_iff.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    obtain ⟨hf_meas, _, hf_bdd, hf_le_r, hf_int_φ, hlogK⟩ := trunc_inv_test_props hK_gt
    set f : ℝ → ℝ := (Ioo K⁻¹ 1).indicator (fun x : ℝ ↦ x⁻¹)
    have hf_int_ψ : Integrable f ψ :=
      Integrable.of_bound hf_meas.aestronglyMeasurable K (ae_of_all _ hf_bdd)
    have hf_ψ_ae : f =ᵐ[ψ] 0 := by
      filter_upwards [ae_iff.mpr (by simpa using hψC : ψ {x | ¬x ∉ C} = 0)] with x hx
      have hnot : x ∉ Ioo K⁻¹ 1 := fun hx' ↦
        hx ⟨lt_trans (inv_pos.mpr (lt_trans zero_lt_one hK_gt)) hx'.1, hx'.2⟩
      exact indicator_of_notMem hnot _
    have hI_π : ∫ x, f x ∂π = a_inf * Real.log K := by
      rw [integral_add_measure (hf_int_φ.smul_measure ENNReal.ofReal_ne_top)
        (hf_int_ψ.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_ofReal (by norm_num), integral_congr_ae hf_ψ_ae]
      simp only [Pi.zero_apply, integral_zero, mul_zero, add_zero, hlogK]; rfl
    have hI_πn : ∫ x, f x ∂(π_n n) = a_n * Real.log K := by
      rw [integral_add_measure (hf_int_φ.smul_measure ENNReal.ofReal_ne_top)
        (hf_int_ψ.restrict.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_ofReal ha_n_pos.le, integral_congr_ae (ae_restrict_of_ae hf_ψ_ae)]
      simp only [Pi.zero_apply, integral_zero, mul_zero, add_zero, hlogK]
    refine ⟨f, hf_meas, ⟨K, hf_bdd⟩, hf_le_r, ?_⟩
    rw [hI_πn, hI_π, ← sub_mul, abs_of_pos (mul_pos hd_pos (Real.log_pos hK_gt))]
    have hmul_ge : |B| + 1 ≤ d * Real.log K :=
      (mul_div_cancel₀ _ hd_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (by rw [Real.log_exp]; exact le_max_right _ _) hd_pos.le)
    linarith [le_abs_self B]
  exact ⟨β, R, A, C, g, r, 1 / 2, φ, φ, hR_markov, hA_trunc, hφ_prob, hnonexp, hφ_A0_compl,
    by rw [hφ_g_zero]; exact ENNReal.zero_lt_top, hA4_lit,
    π, π_n, hπ_stat, hπ_uniq, hπn_stat_uniq,
    hnot_int _ _ (by norm_num),
    fun n ↦ hnot_int _ _ (div_pos one_pos (by linarith [hp_n_le_one n])), hunbdd⟩

end LiteralCounterexample

end Papers.arxiv_2206_11738
