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
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# $m$-Step Minorization and Truncation Convergence (Section 3, Theorem 3)

Operator-renewal formalization of Theorem 3 (`thm::m-step-minorization-convergence`) of
Infanger & Glynn (`arXiv:2206.11738`) on an arbitrary measurable state space `(S, 𝒮)`.

## Main declarations

- `mStepResidualOn`, `preHitOn`, `hitCOn`, `blockOccOn`: $m$-step residual, pre-hit, hitting-$C$,
  and block occupation sub-Markov kernels killed outside $A$.
- `cycleOccOn`, `cycleResOn`: One-block cycle occupation and contractive residual kernels.
- `mStepExcursionOn`, `mStepRegenProbOn`, `mStepExitProbOn`: Neumann-series regenerative excursion
  measure and regeneration/exit probabilities (eq. (3.3)).
- `theorem_3_m_step_minorization_convergence`: Paper Theorem 3
  (`thm::m-step-minorization-convergence`), proving existence, uniqueness, and
  $\Vert\pi_n - \pi\Vert_r \to 0$ under Assumptions A2 and A3.
-/

public section

namespace Papers.arxiv_2206_11738

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

universe u

variable {S : Type u} [MeasurableSpace S]

/-! ### Auxiliary Kernel, Sum, and Monotone-Convergence Lemmas -/

local instance instIsFiniteKernel_killedKernel (P : Kernel S S) [IsMarkovKernel P]
    {A : Set S} (hA : MeasurableSet A) : IsFiniteKernel (killedKernel P hA) :=
  isFiniteKernel_killedKernel P hA

private lemma isFinite_smul_prob {lam : ℝ} {φ : Measure S} [IsProbabilityMeasure φ] :
    IsFiniteMeasure (ENNReal.ofReal lam • φ) := ⟨by simp [smul_eq_mul, measure_univ]⟩
private lemma killedKernel_univ (P : Kernel S S) : killedKernel P MeasurableSet.univ = P := by
  ext x; rw [killedKernel_apply_of_mem P MeasurableSet.univ (mem_univ x), Measure.restrict_univ]
private lemma truncAugKernel_univ (P : Kernel S S) (ν : Measure S) :
    truncAugKernel P MeasurableSet.univ ν = P := by
  ext x B hB; simp [truncAugKernel_apply P MeasurableSet.univ ν x hB]
private lemma killedKernel_le_truncAugKernel (P : Kernel S S) {A : Set S} (hA : MeasurableSet A)
    (ν : Measure S) (x : S) : killedKernel P hA x ≤ truncAugKernel P hA ν x := by
  by_cases hx : x ∈ A
  · rw [killedKernel_apply_of_mem P hA hx, truncAugKernel_def]; exact Measure.le_add_right le_rfl
  · rw [killedKernel_apply_of_notMem P hA hx]; exact bot_le
private lemma kernel_add_comp_measure (K L : Kernel S S) (ξ : Measure S) :
    (K + L) ∘ₘ ξ = K ∘ₘ ξ + L ∘ₘ ξ := by
  ext B hB; rw [Measure.bind_apply hB (K + L).aemeasurable, add_apply,
    Measure.bind_apply hB K.aemeasurable, Measure.bind_apply hB L.aemeasurable]
  exact lintegral_add_left (K.measurable_coe hB) (fun x ↦ L x B)
private lemma kernel_comp_measure_sum {ι : Type*} (K : Kernel S S)
    (μ : ι → Measure S) : K ∘ₘ Measure.sum μ = Measure.sum fun i ↦ K ∘ₘ μ i := by
  ext B hB; rw [Measure.bind_apply hB K.aemeasurable, Measure.sum_apply _ hB, lintegral_sum_measure]
  exact tsum_congr fun i ↦ (Measure.bind_apply hB K.aemeasurable).symm
private lemma kernel_sum_comp_measure {ι : Type*} [Countable ι] (K : ι → Kernel S S)
    (ξ : Measure S) : Kernel.sum K ∘ₘ ξ = Measure.sum fun i ↦ K i ∘ₘ ξ := by
  ext B hB; rw [Measure.bind_apply hB (Kernel.sum K).aemeasurable, Measure.sum_apply _ hB]
  simp_rw [Kernel.sum_apply' _ _ hB, Measure.bind_apply hB (K _).aemeasurable]
  exact lintegral_tsum fun i ↦ ((K i).measurable_coe hB).aemeasurable
private lemma tsum_zero_add (f : ℕ → ℝ≥0∞) : (∑' k, f k) = f 0 + ∑' k, f (k + 1) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_le fun n ↦ by
    rw [add_comm, ← Finset.sum_range_succ']; exact le_iSup (fun m ↦ ∑ k ∈ Finset.range m, f k) _)
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ', add_comm]
    exact le_iSup (fun m ↦ f 0 + ∑ k ∈ Finset.range m, f (k + 1)) n
private lemma exists_pos_of_tsum_pos {f : ℕ → ℝ≥0∞} (h : 0 < ∑' k, f k) : ∃ k, 0 < f k := by
  by_contra hall; push Not at hall
  exact h.ne' (tsum_eq_zero_iff.mpr fun k ↦ le_antisymm (hall k) zero_le)
private lemma add_pos_or {a b : ℝ≥0∞} (h : 0 < a + b) : 0 < a ∨ 0 < b := by
  by_contra h0; push Not at h0
  rw [le_antisymm h0.1 zero_le, le_antisymm h0.2 zero_le, add_zero] at h; exact lt_irrefl 0 h
private lemma restrict_lintegral_one {μ : Measure S} {A : Set S} (hA : MeasurableSet A)
    (hμ : μ Aᶜ = 0) {f : S → ℝ≥0∞} (hf : ∀ x ∈ A, f x = 1) : ∫⁻ x, f x ∂μ = μ univ := by
  have hres : μ.restrict A = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)
  rw [← hres, setLIntegral_congr_fun hA hf, lintegral_const, one_mul, Measure.restrict_apply_univ,
    ← Measure.restrict_apply_univ (s := A), hres]
private lemma measure_inter_diff_add_inter_C (μ : Measure S) {C A B : Set S}
    (hC : MeasurableSet C) (hCA : C ⊆ A) : μ (B ∩ (A ∩ Cᶜ)) + μ (B ∩ C) = μ (B ∩ A) := by
  rw [show B ∩ (A ∩ Cᶜ) = (B ∩ A) \ C by ext z; simp [and_assoc],
    show B ∩ C = (B ∩ A) ∩ C by ext z; exact ⟨fun h ↦ ⟨⟨h.1, hCA h.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩,
    add_comm, measure_inter_add_sdiff (B ∩ A) hC]
private lemma iSup_add_mono {f g : ℕ → ℝ≥0∞} (hf : Monotone f) (hg : Monotone g) :
    (⨆ n, (f n + g n)) = (⨆ n, f n) + ⨆ n, g n := by
  refine le_antisymm (iSup_le fun n ↦ add_le_add (le_iSup f n) (le_iSup g n)) ?_
  rw [ENNReal.iSup_add]; refine iSup_le fun m ↦ ?_; rw [ENNReal.add_iSup]; refine iSup_le fun n ↦ ?_
  exact (add_le_add (hf (le_max_left m n)) (hg (le_max_right m n))).trans
    (le_iSup (fun k ↦ f k + g k) (max m n))
private lemma finset_sum_iSup_mono {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞)
    (hf : ∀ i ∈ s, Monotone (f i)) : (∑ i ∈ s, ⨆ n, f i n) = ⨆ n, ∑ i ∈ s, f i n := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi),
      ← iSup_add_mono (hf a (Finset.mem_insert_self a s))
        (fun _ _ hmn ↦ Finset.sum_le_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) hmn)]
    simp_rw [Finset.sum_insert ha]
private lemma tsum_iSup_mono (f : ℕ → ℕ → ℝ≥0∞) (hf : ∀ k, Monotone (f k)) :
    (∑' k : ℕ, ⨆ n : ℕ, f k n) = ⨆ n : ℕ, ∑' k : ℕ, f k n := by
  refine le_antisymm ?_ (iSup_le fun n ↦ tsum_le_tsum fun k ↦ le_iSup (f k) n)
  rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun N ↦ ?_
  rw [finset_sum_iSup_mono _ _ fun k _ ↦ hf k]
  exact iSup_mono fun n ↦ (ENNReal.tsum_eq_iSup_nat (f := fun k ↦ f k n)).symm ▸
    le_iSup (fun M ↦ ∑ k ∈ Finset.range M, f k n) N
private lemma iSup_sub_const_eq (a : ℕ → ℝ≥0∞) {c : ℝ≥0∞} (hc : ∀ n, c ≤ a n) (hc_ne : c ≠ ⊤) :
    (⨆ n, (a n - c)) = (⨆ n, a n) - c := by
  refine (ENNReal.add_left_inj hc_ne).mp ?_
  rw [ENNReal.iSup_add]; simp_rw [fun n ↦ tsub_add_cancel_of_le (hc n)]
  rw [tsub_add_cancel_of_le ((hc 0).trans (le_iSup a 0))]
private lemma iSup_kernel_comp_apply_eq {Kseq Lseq : ℕ → Kernel S S} {K L : Kernel S S}
    (hKmono : ∀ n x, Kseq n x ≤ Kseq (n + 1) x) (hLmono : ∀ n x, Lseq n x ≤ Lseq (n + 1) x)
    (hKsup : ∀ x ⦃B : Set S⦄, MeasurableSet B → (⨆ n, Kseq n x B) = K x B)
    (hLsup : ∀ x ⦃B : Set S⦄, MeasurableSet B → (⨆ n, Lseq n x B) = L x B)
    (x : S) {B : Set S} (hB : MeasurableSet B) : (⨆ n, (Lseq n ∘ₖ Kseq n) x B) = (L ∘ₖ K) x B := by
  refine le_antisymm (iSup_le fun n ↦ kernel_comp_mono
    (fun y ↦ Measure.le_iff.mpr fun E hE ↦ (hKsup y hE) ▸ le_iSup (fun m ↦ Kseq m y E) n)
    (fun y ↦ Measure.le_iff.mpr fun E hE ↦ (hLsup y hE) ▸ le_iSup (fun m ↦ Lseq m y E) n) x B) ?_
  rw [Kernel.comp_apply' _ _ _ hB, ← iSup_lintegral_kernel_eq hKmono hKsup x (L.measurable_coe hB)]
  refine iSup_le fun m ↦ ?_
  rw [show (fun y ↦ L y B) = fun y ↦ ⨆ n, Lseq n y B from funext fun y ↦ (hLsup y hB).symm,
    lintegral_iSup (fun n ↦ (Lseq n).measurable_coe hB)
      (monotone_nat_of_le_succ fun n y ↦ hLmono n y B)]
  refine iSup_le fun n ↦ (lintegral_mono'
    (monotone_nat_of_le_succ (fun j ↦ hKmono j x) (le_max_left m n))
    fun y ↦ monotone_nat_of_le_succ (fun j ↦ hLmono j y) (le_max_right m n) B).trans ?_
  rw [← Kernel.comp_apply' _ _ _ hB]; exact le_iSup (fun j ↦ (Lseq j ∘ₖ Kseq j) x B) (max m n)
private lemma iSup_kernel_comp_pow_bind {Rseq Lseq : ℕ → Kernel S S} {R L : Kernel S S}
    (hRm : ∀ n x, Rseq n x ≤ Rseq (n + 1) x) (hLm : ∀ n x, Lseq n x ≤ Lseq (n + 1) x)
    (hRs : ∀ x ⦃E : Set S⦄, MeasurableSet E → (⨆ n, Rseq n x E) = R x E)
    (hLs : ∀ x ⦃E : Set S⦄, MeasurableSet E → (⨆ n, Lseq n x E) = L x E)
    (ξ : Measure S) (k : ℕ) {B : Set S} (hB : MeasurableSet B) :
    (⨆ n, (Lseq n ∘ₘ (((Rseq n) ^ k : Kernel S S) ∘ₘ ξ)) B) =
      (L ∘ₘ ((R ^ k : Kernel S S) ∘ₘ ξ)) B := by
  simp_rw [Measure.comp_assoc, Measure.bind_apply hB (_ ∘ₖ _).aemeasurable]
  rw [← lintegral_iSup (fun n ↦ (_ ∘ₖ _).measurable_coe hB)
    (monotone_nat_of_le_succ fun n x ↦ kernel_comp_mono (kernel_pow_mono (hRm n) k) (hLm n) x B)]
  exact lintegral_congr fun x ↦ iSup_kernel_comp_apply_eq (fun n y ↦ kernel_pow_mono (hRm n) k y)
    hLm (fun y E hE ↦ iSup_kernel_pow_apply_eq hRm hRs k y hE) hLs x hB
private lemma killedKernel_pow_compl_eq_zero (P : Kernel S S) {A : Set S} (hA : MeasurableSet A)
    {k : ℕ} (hk : 1 ≤ k) (x : S) : ((killedKernel P hA) ^ k : Kernel S S) x Aᶜ = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [kernel_pow_succ_eq', Kernel.comp_apply' _ _ _ hA.compl]
  simp [fun y ↦ show killedKernel P hA y Aᶜ = 0 by simp [killedKernel_apply_set P hA y hA.compl]]
private lemma killedKernel_pow_comp_compl_eq_zero (P : Kernel S S) {A : Set S}
    (hA : MeasurableSet A) {ξ : Measure S} (hξ : ξ Aᶜ = 0) :
    ∀ k : ℕ, (((killedKernel P hA) ^ k : Kernel S S) ∘ₘ ξ) Aᶜ = 0
  | 0 => by simpa [pow_zero, Kernel.one_def] using hξ
  | k + 1 => by
    rw [Measure.bind_apply hA.compl ((killedKernel P hA) ^ (k + 1)).aemeasurable]
    simp [killedKernel_pow_compl_eq_zero P hA (Nat.succ_pos k)]

/-! ### Step 1: Residual $m$-Step Sub-Markov Kernels on $C$ -/

/-- **Residual sub-Markov kernel on $C$**: equals `K x - ofReal lam • φ` on `C` and `0` outside.
-/
noncomputable def mStepResidualOn (K : Kernel S S) {C : Set S} (hC : MeasurableSet C)
    (lam : ℝ) (φ : Measure S) (hmin : IsSmallSetDoeblinMinorized K C lam φ) : Kernel S S where
  toFun x := by classical exact if x ∈ C then K x - ENNReal.ofReal lam • φ else 0
  measurable' := by
    classical
    have := hmin.isProbabilityMeasure; have := isFinite_smul_prob (lam := lam) (φ := φ)
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    rw [show (fun x : S ↦ (if x ∈ C then K x - ENNReal.ofReal lam • φ else 0) B) =
        fun x : S ↦ if x ∈ C then K x B - ENNReal.ofReal lam * φ B else 0 from funext fun x ↦ by
      by_cases hx : x ∈ C
      · simp only [ite_eq_left hx, Measure.sub_apply hB (hmin.smul_le hx), smul_apply, smul_eq_mul]
      · simp [hx]]
    exact Measurable.ite hC ((K.measurable_coe hB).sub measurable_const) measurable_const

section ResidualAPI
variable (K : Kernel S S) {C : Set S} (hC : MeasurableSet C) {lam : ℝ} {φ : Measure S}
  (hmin : IsSmallSetDoeblinMinorized K C lam φ)

/-- Evaluation of `mStepResidualOn` on `x ∈ C`. -/
@[simp] theorem mStepResidualOn_apply_of_mem {x : S} (hx : x ∈ C) :
    mStepResidualOn K hC lam φ hmin x = K x - ENNReal.ofReal lam • φ := by
  classical simp [mStepResidualOn, hx]

/-- Evaluation of `mStepResidualOn` on `x ∉ C`. -/
@[simp] theorem mStepResidualOn_apply_of_notMem {x : S} (hx : x ∉ C) :
    mStepResidualOn K hC lam φ hmin x = 0 := by classical simp [mStepResidualOn, hx]

/-- Exact splitting `mStepResidualOn K x + lam • φ = K x` for `x ∈ C`. -/
theorem mStepResidualOn_add_eq {x : S} (hx : x ∈ C) :
    mStepResidualOn K hC lam φ hmin x + ENNReal.ofReal lam • φ = K x := by
  have := hmin.isProbabilityMeasure; have := isFinite_smul_prob (lam := lam) (φ := φ)
  rw [mStepResidualOn_apply_of_mem K hC hmin hx, Measure.sub_add_cancel_of_le (hmin.smul_le hx)]

/-- Pointwise bound `mStepResidualOn K x ≤ K x`. -/
theorem mStepResidualOn_le (x : S) : mStepResidualOn K hC lam φ hmin x ≤ K x := by
  by_cases hx : x ∈ C
  · rw [← mStepResidualOn_add_eq K hC hmin hx]; exact Measure.le_add_right le_rfl
  · rw [mStepResidualOn_apply_of_notMem K hC hmin hx]; exact bot_le

/-- Total mass bound `mStepResidualOn K x univ ≤ ofReal (1 - lam)` when `K x univ ≤ 1`. -/
theorem mStepResidualOn_apply_univ_le (hlam : 0 ≤ lam) (hK1 : ∀ x, K x univ ≤ 1) (x : S) :
    mStepResidualOn K hC lam φ hmin x univ ≤ ENNReal.ofReal (1 - lam) := by
  have := hmin.isProbabilityMeasure; have := isFinite_smul_prob (lam := lam) (φ := φ)
  by_cases hx : x ∈ C
  · rw [mStepResidualOn_apply_of_mem K hC hmin hx, Measure.sub_apply MeasurableSet.univ
      (hmin.smul_le hx), smul_apply, smul_eq_mul, measure_univ (μ := φ), mul_one]
    exact (tsub_le_tsub_right (hK1 x) _).trans_eq
      (by rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hlam])
  · rw [mStepResidualOn_apply_of_notMem K hC hmin hx]; simp

private lemma comp_eq_mStepResidualOn_add {η : Measure S} (hηC : η Cᶜ = 0) :
    K ∘ₘ η = mStepResidualOn K hC lam φ hmin ∘ₘ η + (ENNReal.ofReal lam * η C) • φ := by
  ext B hB; rw [Measure.bind_apply hB K.aemeasurable, add_apply,
    Measure.bind_apply hB (mStepResidualOn K hC lam φ hmin).aemeasurable, smul_apply, smul_eq_mul,
    ← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hηC),
    show ENNReal.ofReal lam * (η.restrict C) C * φ B = ∫⁻ _ in C, ENNReal.ofReal lam * φ B ∂η by
      rw [lintegral_const, Measure.restrict_apply_univ, Measure.restrict_apply hC, inter_self]
      ring,
    ← lintegral_add_right _ measurable_const]
  exact setLIntegral_congr_fun hC fun x hx ↦ by
    simpa only [add_apply, smul_apply, smul_eq_mul] using
      congrArg (fun m' : Measure S ↦ m' B) (mStepResidualOn_add_eq K hC hmin hx).symm

end ResidualAPI

local instance instIsFiniteKernel_mStepResidualOn (K : Kernel S S) [IsFiniteKernel K]
    {C : Set S} (hC : MeasurableSet C) {lam : ℝ} {φ : Measure S}
    (hmin : IsSmallSetDoeblinMinorized K C lam φ) :
    IsFiniteKernel (mStepResidualOn K hC lam φ hmin) :=
  isFiniteKernel_of_le fun x ↦ mStepResidualOn_le K hC hmin x

/-- Monotonicity of `mStepResidualOn` in `K`. -/
theorem mStepResidualOn_mono {K₁ K₂ : Kernel S S} {C : Set S} (hC : MeasurableSet C)
    {lam : ℝ} {φ : Measure S} (hmin₁ : IsSmallSetDoeblinMinorized K₁ C lam φ)
    (hmin₂ : IsSmallSetDoeblinMinorized K₂ C lam φ) (hK : ∀ x, K₁ x ≤ K₂ x) (x : S) :
    mStepResidualOn K₁ hC lam φ hmin₁ x ≤ mStepResidualOn K₂ hC lam φ hmin₂ x := by
  have := hmin₁.isProbabilityMeasure; have := isFinite_smul_prob (lam := lam) (φ := φ)
  by_cases hx : x ∈ C
  · exact Measure.le_iff.mpr fun B hB ↦ by
      rw [mStepResidualOn_apply_of_mem K₁ hC hmin₁ hx, mStepResidualOn_apply_of_mem K₂ hC hmin₂ hx,
        Measure.sub_apply hB (hmin₁.smul_le hx), Measure.sub_apply hB (hmin₂.smul_le hx)]
      exact tsub_le_tsub_right (hK x B) _
  · rw [mStepResidualOn_apply_of_notMem K₁ hC hmin₁ hx]; exact bot_le

/-- Monotone convergence of `mStepResidualOn` along `Kseq n ↑ K`. -/
theorem iSup_mStepResidualOn_apply_eq {Kseq : ℕ → Kernel S S} {K : Kernel S S} {C : Set S}
    (hC : MeasurableSet C) {lam : ℝ} {φ : Measure S}
    (hmin_seq : ∀ n, IsSmallSetDoeblinMinorized (Kseq n) C lam φ)
    (hmin : IsSmallSetDoeblinMinorized K C lam φ)
    (hsup : ∀ x ⦃B : Set S⦄, MeasurableSet B → (⨆ n, Kseq n x B) = K x B)
    (x : S) {B : Set S} (hB : MeasurableSet B) :
    (⨆ n, mStepResidualOn (Kseq n) hC lam φ (hmin_seq n) x B) =
      mStepResidualOn K hC lam φ hmin x B := by
  have := hmin.isProbabilityMeasure; have := isFinite_smul_prob (lam := lam) (φ := φ)
  by_cases hx : x ∈ C
  · simp_rw [mStepResidualOn_apply_of_mem _ hC _ hx, Measure.sub_apply hB ((hmin_seq _).smul_le hx),
      Measure.sub_apply hB (hmin.smul_le hx), smul_apply, smul_eq_mul]
    rw [iSup_sub_const_eq (fun n ↦ Kseq n x B) (fun n ↦ (hmin_seq n).le_apply hx hB)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top φ B)), hsup x hB]
  · simp [mStepResidualOn_apply_of_notMem _ hC _ hx]

/-! ### Step 2: Pre-Hit Occupation and Hitting-$C$ Sub-Markov Kernels -/

/-- **Pre-hit occupation kernel on `A`**: $\sum_{k=0}^\infty (Q_A^k)(x, \cdot)$ on $A \setminus C$
and `0` outside. -/
noncomputable def preHitOn (P : Kernel S S) {C A : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A) : Kernel S S := by
  classical
  exact Kernel.piecewise (hA.inter hC.compl)
    (Kernel.sum fun k : ℕ ↦ ((killedKernel P (hA.inter hC.compl)) ^ k : Kernel S S)) 0

local instance instIsSFiniteKernel_preHitOn (P : Kernel S S) [IsMarkovKernel P] {C A : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A) : IsSFiniteKernel (preHitOn P hC hA) := by
  classical unfold preHitOn; infer_instance

/-- **Hitting-$C$ sub-Markov kernel killed outside `A`**: `dirac x` on `C`,
`(P ∘ₘ preHitOn P hC hA x).restrict C` on `A \ C`, and `0` on `Aᶜ`. -/
noncomputable def hitCOn (P : Kernel S S) {C A : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A) : Kernel S S := by
  classical
  exact Kernel.piecewise hC Kernel.id (Kernel.piecewise hA ((P.restrict hC) ∘ₖ preHitOn P hC hA) 0)

local instance instIsSFiniteKernel_hitCOn (P : Kernel S S) [IsMarkovKernel P] {C A : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A) : IsSFiniteKernel (hitCOn P hC hA) := by
  classical unfold hitCOn; infer_instance

section PreHitEval
variable (P : Kernel S S) {C A : Set S} (hC : MeasurableSet C) (hA : MeasurableSet A)

/-- Evaluation of `preHitOn` for `x ∈ A \ C`. -/
@[simp] theorem preHitOn_apply_of_mem {x : S} (hxA : x ∈ A) (hxC : x ∉ C) :
    preHitOn P hC hA x =
      Measure.sum fun k : ℕ ↦ ((killedKernel P (hA.inter hC.compl)) ^ k : Kernel S S) x := by
  classical simp [preHitOn, Kernel.piecewise_apply, hxA, hxC, Kernel.sum_apply]
/-- Evaluation of `preHitOn` for `x ∈ C`. -/
@[simp] theorem preHitOn_apply_of_mem_C {x : S} (hx : x ∈ C) : preHitOn P hC hA x = 0 := by
  classical simp [preHitOn, Kernel.piecewise_apply, hx]
/-- Evaluation of `preHitOn` for `x ∉ A`. -/
@[simp] theorem preHitOn_apply_of_notMem_A {x : S} (hx : x ∉ A) : preHitOn P hC hA x = 0 := by
  classical simp [preHitOn, Kernel.piecewise_apply, hx]
/-- Evaluation of `hitCOn` on `x ∈ C`. -/
@[simp] theorem hitCOn_apply_of_mem_C {x : S} (hx : x ∈ C) : hitCOn P hC hA x = Measure.dirac x :=
  by classical simp [hitCOn, Kernel.piecewise_apply, Kernel.id_apply, hx]
/-- Evaluation of `hitCOn` on `x ∈ A \ C`. -/
@[simp] theorem hitCOn_apply_of_mem_diff {x : S} (hxA : x ∈ A) (hxC : x ∉ C) :
    hitCOn P hC hA x = (P.restrict hC ∘ₖ preHitOn P hC hA) x := by
  classical simp [hitCOn, Kernel.piecewise_apply, hxA, hxC]
/-- Evaluation of `hitCOn` on `x ∉ A` when `C ⊆ A`. -/
@[simp] theorem hitCOn_apply_of_notMem_A (hCA : C ⊆ A) {x : S} (hx : x ∉ A) :
    hitCOn P hC hA x = 0 := by
  classical simp [hitCOn, Kernel.piecewise_apply, hx, show x ∉ C from fun h ↦ hx (hCA h)]
/-- `hitCOn` places zero mass on `Cᶜ` from every state. -/
@[simp] theorem hitCOn_apply_compl_C (x : S) : hitCOn P hC hA x Cᶜ = 0 := by
  by_cases hxC : x ∈ C
  · rw [hitCOn_apply_of_mem_C P hC hA hxC, Measure.dirac_apply' _ hC.compl]; simp [hxC]
  · by_cases hxA : x ∈ A
    · rw [hitCOn_apply_of_mem_diff P hC hA hxA hxC, Kernel.comp_apply' _ _ _ hC.compl]
      simp [fun y ↦ show P.restrict hC y Cᶜ = 0 by
        rw [Kernel.restrict_apply' P hC y hC.compl, compl_inter_self, measure_empty]]
    · classical simp [hitCOn, Kernel.piecewise_apply, hxC, hxA]

private lemma hitCOn_comp_eq (hCA : C ⊆ A) (ξ : Measure S) :
    hitCOn P hC hA ∘ₘ ξ = ξ.restrict C + P.restrict hC ∘ₘ (preHitOn P hC hA ∘ₘ ξ) := by
  ext B hB; rw [Measure.bind_apply hB (hitCOn P hC hA).aemeasurable, add_apply,
    Measure.restrict_apply hB, Measure.comp_assoc,
    Measure.bind_apply hB (P.restrict hC ∘ₖ preHitOn P hC hA).aemeasurable]
  simp_rw [show ∀ x, hitCOn P hC hA x B =
      C.indicator (fun y ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) y) x +
        (P.restrict hC ∘ₖ preHitOn P hC hA) x B from fun x ↦ by
    by_cases hxC : x ∈ C
    · rw [hitCOn_apply_of_mem_C P hC hA hxC, Measure.dirac_apply' x hB, indicator_of_mem hxC,
        Kernel.comp_apply' _ _ _ hB, preHitOn_apply_of_mem_C P hC hA hxC, lintegral_zero_measure,
        add_zero]; rfl
    · rw [indicator_of_notMem hxC, zero_add]; by_cases hxA : x ∈ A
      · rw [hitCOn_apply_of_mem_diff P hC hA hxA hxC]
      · rw [hitCOn_apply_of_notMem_A P hC hA hCA hxA, Kernel.comp_apply' _ _ _ hB,
          preHitOn_apply_of_notMem_A P hC hA hxA, lintegral_zero_measure]; simp]
  rw [lintegral_add_left ((measurable_const.indicator hB).indicator hC), lintegral_indicator hC,
    lintegral_indicator hB, lintegral_const, one_mul, Measure.restrict_apply_univ,
    Measure.restrict_apply hB]

/-- Representation `preHitOn P hC hA ∘ₘ ξ = Measure.sum fun k ↦ Q_A ^ k ∘ₘ (ξ.restrict (A ∩ Cᶜ))`.
-/
theorem preHitOn_comp_eq_sum (ξ : Measure S) :
    preHitOn P hC hA ∘ₘ ξ = Measure.sum fun k : ℕ ↦
      ((killedKernel P (hA.inter hC.compl)) ^ k : Kernel S S) ∘ₘ (ξ.restrict (A ∩ Cᶜ)) := by
  ext B hB; rw [Measure.bind_apply hB (preHitOn P hC hA).aemeasurable, Measure.sum_apply _ hB]
  have hD : MeasurableSet (A ∩ Cᶜ) := hA.inter hC.compl
  rw [show (fun x : S ↦ preHitOn P hC hA x B) =
      (A ∩ Cᶜ).indicator (fun x ↦ ∑' k : ℕ, ((killedKernel P hD) ^ k : Kernel S S) x B) from
    funext fun x ↦ by
      by_cases hx : x ∈ A ∩ Cᶜ
      · rw [indicator_of_mem hx, preHitOn_apply_of_mem P hC hA hx.1 hx.2, Measure.sum_apply _ hB]
      · rw [indicator_of_notMem hx]; by_cases hxC : x ∈ C
        · simp [preHitOn_apply_of_mem_C P hC hA hxC]
        · simp [preHitOn_apply_of_notMem_A P hC hA (fun h ↦ hx ⟨h, hxC⟩)],
    lintegral_indicator hD,
    lintegral_tsum fun k ↦ (((killedKernel P hD) ^ k : Kernel S S).measurable_coe hB).aemeasurable]
  exact tsum_congr fun k ↦ (Measure.bind_apply hB ((killedKernel P hD) ^ k).aemeasurable).symm

end PreHitEval

/-- Monotonicity of `preHitOn` in `A`. -/
theorem preHitOn_mono (P : Kernel S S) {C A₁ A₂ : Set S} (hC : MeasurableSet C)
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hsub : A₁ ⊆ A₂) (x : S) :
    preHitOn P hC hA₁ x ≤ preHitOn P hC hA₂ x := by
  by_cases hx : x ∈ A₁ ∩ Cᶜ
  · rw [preHitOn_apply_of_mem P hC hA₁ hx.1 hx.2, preHitOn_apply_of_mem P hC hA₂ (hsub hx.1) hx.2]
    exact Measure.le_iff.mpr fun B hB ↦ by
      simp_rw [Measure.sum_apply _ hB]
      exact tsum_le_tsum fun k ↦ kernel_pow_mono (killedKernel_mono P (hA₁.inter hC.compl)
        (hA₂.inter hC.compl) (inter_subset_inter_left Cᶜ hsub)) k x B
  · by_cases hxC : x ∈ C
    · rw [preHitOn_apply_of_mem_C P hC hA₁ hxC]; exact bot_le
    · rw [preHitOn_apply_of_notMem_A P hC hA₁ (fun h ↦ hx ⟨h, hxC⟩)]; exact bot_le

/-- Monotone convergence `preHitOn P hC (hA n) ↑ preHitOn P hC univ`. -/
theorem iSup_preHitOn_apply_eq (P : Kernel S S) {C : Set S} {A : ℕ → Set S}
    (hC : MeasurableSet C) (hA : IsTruncationSeq C A) (x : S) {B : Set S} (hB : MeasurableSet B) :
    (⨆ n, preHitOn P hC (hA.measurableSet n) x B) = preHitOn P hC MeasurableSet.univ x B := by
  have hQm := fun n y ↦ killedKernel_mono P ((hA.measurableSet n).inter hC.compl)
    ((hA.measurableSet (n + 1)).inter hC.compl)
    (inter_subset_inter_left Cᶜ (hA.mono (Nat.le_succ n))) y
  have hQs : ∀ y ⦃E : Set S⦄, MeasurableSet E →
      (⨆ n, killedKernel P ((hA.measurableSet n).inter hC.compl) y E) =
        killedKernel P (MeasurableSet.univ.inter hC.compl) y E := fun y E hE ↦ by
    by_cases hyC : y ∈ C
    · have h0 : ∀ n, killedKernel P ((hA.measurableSet n).inter hC.compl) y E = 0 := fun n ↦ by
        rw [killedKernel_apply_of_notMem P _ (by simp [hyC])]; rfl
      rw [killedKernel_apply_of_notMem P _ (by simp [hyC])]; simp [h0]
    · simp_rw [show ∀ n, killedKernel P ((hA.measurableSet n).inter hC.compl) y E =
          killedKernel P (hA.measurableSet n) y (E ∩ Cᶜ) from fun n ↦ by
        by_cases hyA : y ∈ A n
        · rw [killedKernel_apply_of_mem P _ (show y ∈ A n ∩ Cᶜ from ⟨hyA, hyC⟩),
            killedKernel_apply_of_mem P _ hyA, Measure.restrict_apply hE,
            Measure.restrict_apply (hE.inter hC.compl), inter_assoc, inter_comm Cᶜ (A n)]
        · rw [killedKernel_apply_of_notMem P _ (by simp [hyA]),
            killedKernel_apply_of_notMem P _ hyA]; simp]
      rw [iSup_killedKernel_apply_eq P hA y (hE.inter hC.compl),
        killedKernel_apply_of_mem P _ (show y ∈ univ ∩ Cᶜ from ⟨mem_univ y, hyC⟩),
        Measure.restrict_apply hE, univ_inter]
  by_cases hxC : x ∈ C
  · simp [preHitOn_apply_of_mem_C P hC _ hxC]
  · obtain ⟨N, hN⟩ : ∃ N, x ∈ A N := mem_iUnion.mp (by rw [hA.iUnion_eq_univ]; trivial)
    refine le_antisymm (iSup_le fun n ↦ preHitOn_mono P hC _ _ (subset_univ _) x B) ?_
    rw [preHitOn_apply_of_mem P hC MeasurableSet.univ (mem_univ x) hxC, Measure.sum_apply _ hB]
    simp_rw [fun k ↦ (iSup_kernel_pow_apply_eq hQm hQs k x hB).symm]
    rw [tsum_iSup_mono _ fun k ↦ monotone_nat_of_le_succ fun n ↦ kernel_pow_mono (hQm n) k x B]
    refine iSup_le fun n ↦ (tsum_le_tsum fun k ↦ kernel_pow_mono (killedKernel_mono P _ _
      (inter_subset_inter_left Cᶜ (hA.mono (le_max_right N n)))) k x B).trans <| by
      rw [← Measure.sum_apply _ hB, ← preHitOn_apply_of_mem P hC (hA.measurableSet (max N n))
        (hA.mono (le_max_left N n) hN) hxC]
      exact le_iSup (fun j ↦ preHitOn P hC (hA.measurableSet j) x B) (max N n)

section PreHitBalance
variable (P : Kernel S S) [IsMarkovKernel P] {C A : Set S}
  (hC : MeasurableSet C) (hA : MeasurableSet A)

private lemma preHitOn_telescope (hCA : C ⊆ A) {x : S} (hxA : x ∈ A) (hxC : x ∉ C) (N : ℕ) :
    (∑ k ∈ Finset.range N,
        ∫⁻ y, P y C ∂(((killedKernel P (hA.inter hC.compl)) ^ k : Kernel S S) x)) +
      (∑ k ∈ Finset.range N,
        ∫⁻ y, P y Aᶜ ∂(((killedKernel P (hA.inter hC.compl)) ^ k : Kernel S S) x)) +
      ((killedKernel P (hA.inter hC.compl)) ^ N : Kernel S S) x univ = 1 := by
  have hD : MeasurableSet (A ∩ Cᶜ) := hA.inter hC.compl; set Q := killedKernel P hD
  have hstep : ∀ (μ : Measure S), μ (A ∩ Cᶜ)ᶜ = 0 →
      ∫⁻ y, P y C ∂μ + ∫⁻ y, P y Aᶜ ∂μ + (Q ∘ₘ μ) univ = μ univ := fun μ hμD ↦ by
    rw [Measure.bind_apply MeasurableSet.univ Q.aemeasurable, ← lintegral_add_left
      (P.measurable_coe hC), ← lintegral_add_left (f := fun y ↦ P y C + P y Aᶜ)
      ((P.measurable_coe hC).add (P.measurable_coe hA.compl))]
    refine restrict_lintegral_one hD hμD fun y hy ↦ ?_
    rw [killedKernel_apply_of_mem P hD hy, Measure.restrict_apply_univ]
    have h1 := measure_inter_diff_add_inter_C (P y) hC hCA (B := univ); simp only [univ_inter] at h1
    calc P y C + P y Aᶜ + P y (A ∩ Cᶜ) = (P y (A ∩ Cᶜ) + P y C) + P y Aᶜ := by ring
      _ = 1 := by rw [h1, measure_add_measure_compl hA, measure_univ]
  induction N with
  | zero => simp [pow_zero, Kernel.one_def]
  | succ N ih =>
    have hsupp : ((Q ^ N : Kernel S S) x) (A ∩ Cᶜ)ᶜ = 0 := by
      cases N with
      | zero => rw [pow_zero, Kernel.one_def, Kernel.id_apply, Measure.dirac_apply' _ hD.compl,
          indicator_of_notMem (by simp [hxA, hxC])]
      | succ k => exact killedKernel_pow_compl_eq_zero P hD (Nat.succ_pos k) x
    rw [Finset.sum_range_succ, Finset.sum_range_succ, kernel_pow_succ_eq', Kernel.comp_apply]
    calc _ = (∑ k ∈ Finset.range N, ∫⁻ y, P y C ∂((Q ^ k : Kernel S S) x)) +
          (∑ k ∈ Finset.range N, ∫⁻ y, P y Aᶜ ∂((Q ^ k : Kernel S S) x)) +
          (∫⁻ y, P y C ∂((Q ^ N : Kernel S S) x) + ∫⁻ y, P y Aᶜ ∂((Q ^ N : Kernel S S) x) +
            (Q ∘ₘ (Q ^ N : Kernel S S) x) univ) := by ring
      _ = 1 := by rw [hstep ((Q ^ N : Kernel S S) x) hsupp, ih]

/-- `hitCOn` is a sub-Markov kernel whenever `C ⊆ A`. -/
theorem hitCOn_apply_univ_le_one (hCA : C ⊆ A) (x : S) : hitCOn P hC hA x univ ≤ 1 := by
  by_cases hxC : x ∈ C
  · simp [hitCOn_apply_of_mem_C P hC hA hxC]
  · by_cases hxA : x ∈ A
    · rw [hitCOn_apply_of_mem_diff P hC hA hxA hxC, Kernel.comp_apply' _ _ _ MeasurableSet.univ,
        preHitOn_apply_of_mem P hC hA hxA hxC, lintegral_sum_measure]
      simp_rw [Kernel.restrict_apply' P hC _ MeasurableSet.univ, univ_inter]
      rw [ENNReal.tsum_eq_iSup_nat]
      exact iSup_le fun N ↦ le_self_add.trans (le_self_add.trans
        (preHitOn_telescope P hC hA hCA hxA hxC N).le)
    · simp [hitCOn_apply_of_notMem_A P hC hA hCA hxA]

/-- Under almost-sure hitting of `C`, `hitCOn P hC hA x univ + ∫⁻ y, P y Aᶜ ∂(preHitOn x) = 1`
for every `x ∈ A`. -/
theorem hitCOn_add_exit_eq_one (hCA : C ⊆ A)
    (hhit : ∀ y : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac y) P, firstHitTime C ω < ⊤)
    {x : S} (hxA : x ∈ A) :
    hitCOn P hC hA x univ + ∫⁻ y, P y Aᶜ ∂(preHitOn P hC hA x) = 1 := by
  have hD : MeasurableSet (A ∩ Cᶜ) := hA.inter hC.compl
  by_cases hxC : x ∈ C
  · simp [hitCOn_apply_of_mem_C P hC hA hxC, preHitOn_apply_of_mem_C P hC hA hxC]
  · rw [hitCOn_apply_of_mem_diff P hC hA hxA hxC, Kernel.comp_apply' _ _ _ MeasurableSet.univ,
      preHitOn_apply_of_mem P hC hA hxA hxC, lintegral_sum_measure, lintegral_sum_measure]
    simp_rw [Kernel.restrict_apply' P hC _ MeasurableSet.univ, univ_inter]
    have hsum := ((ENNReal.tendsto_nat_tsum
      (fun k : ℕ ↦ ∫⁻ y, P y C ∂(((killedKernel P hD) ^ k : Kernel S S) x))).add
      (ENNReal.tendsto_nat_tsum
        (fun k : ℕ ↦ ∫⁻ y, P y Aᶜ ∂(((killedKernel P hD) ^ k : Kernel S S) x)))).add
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_killedKernel_compl_pow_univ_zero P hC hhit x) (fun _ ↦ zero_le) fun N ↦
        kernel_pow_mono (killedKernel_mono P hD hC.compl inter_subset_right) N x univ)
    rw [show (fun N : ℕ ↦
        (∑ k ∈ Finset.range N, ∫⁻ y, P y C ∂(((killedKernel P hD) ^ k : Kernel S S) x)) +
        (∑ k ∈ Finset.range N, ∫⁻ y, P y Aᶜ ∂(((killedKernel P hD) ^ k : Kernel S S) x)) +
        ((killedKernel P hD) ^ N : Kernel S S) x univ) = fun _ ↦ (1 : ℝ≥0∞) from
      funext (preHitOn_telescope P hC hA hCA hxA hxC), add_zero] at hsum
    exact tendsto_nhds_unique hsum tendsto_const_nhds

omit [IsMarkovKernel P] in
/-- Exact pre-hit invariance balance for any `ξ` supported on `A`. -/
theorem truncAugKernel_comp_preHitOn_add (hCA : C ⊆ A) (ν : Measure S)
    {ξ : Measure S} (hξ : ξ Aᶜ = 0) :
    truncAugKernel P hA ν ∘ₘ (preHitOn P hC hA ∘ₘ ξ) + ξ =
      preHitOn P hC hA ∘ₘ ξ + hitCOn P hC hA ∘ₘ ξ +
        (∫⁻ y, P y Aᶜ ∂(preHitOn P hC hA ∘ₘ ξ)) • ν := by
  have hD : MeasurableSet (A ∩ Cᶜ) := hA.inter hC.compl
  set Q := killedKernel P hD; set μ := preHitOn P hC hA ∘ₘ ξ
  have hμD : μ (A ∩ Cᶜ)ᶜ = 0 := by
    rw [show μ = preHitOn P hC hA ∘ₘ ξ from rfl, preHitOn_comp_eq_sum, Measure.sum_apply _ hD.compl]
    exact tsum_eq_zero_iff.mpr fun k ↦ killedKernel_pow_comp_compl_eq_zero P hD
      (by rw [Measure.restrict_apply hD.compl, compl_inter_self, measure_empty]) k
  have hPn_μ : truncAugKernel P hA ν ∘ₘ μ =
      Q ∘ₘ μ + P.restrict hC ∘ₘ μ + (∫⁻ y, P y Aᶜ ∂μ) • ν := by
    ext B hB; rw [Measure.bind_apply hB (truncAugKernel P hA ν).aemeasurable, add_apply, add_apply,
      Measure.bind_apply hB Q.aemeasurable, Measure.bind_apply hB (P.restrict hC).aemeasurable,
      smul_apply, smul_eq_mul, ← lintegral_mul_const _ (P.measurable_coe hA.compl),
      ← lintegral_add_left (Q.measurable_coe hB),
      ← lintegral_add_left (f := fun y ↦ Q y B + P.restrict hC y B)
        ((Q.measurable_coe hB).add ((P.restrict hC).measurable_coe hB)),
      ← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμD)]
    exact setLIntegral_congr_fun hD fun y hy ↦ by
      rw [truncAugKernel_apply P hA ν y hB, killedKernel_apply_of_mem P hD hy,
        Measure.restrict_apply hB, Kernel.restrict_apply' P hC y hB,
        measure_inter_diff_add_inter_C (P y) hC hCA]
  have hQ_μ : Q ∘ₘ μ + ξ.restrict (A ∩ Cᶜ) = μ := by
    ext B hB; rw [add_apply, show μ = preHitOn P hC hA ∘ₘ ξ from rfl,
      preHitOn_comp_eq_sum P hC hA ξ, kernel_comp_measure_sum, Measure.sum_apply _ hB,
      Measure.sum_apply _ hB,
      tsum_zero_add (fun k : ℕ ↦ ((Q ^ k : Kernel S S) ∘ₘ (ξ.restrict (A ∩ Cᶜ))) B), add_comm]
    congr 1
    · simp [pow_zero, Kernel.one_def]
    · exact tsum_congr fun k ↦ by rw [kernel_pow_succ_eq', ← Measure.comp_assoc]
  rw [hPn_μ, hitCOn_comp_eq P hC hA hCA ξ]
  conv_lhs => rw [show ξ = ξ.restrict (A ∩ Cᶜ) + ξ.restrict C by
    ext B hB; rw [add_apply, Measure.restrict_apply hB, Measure.restrict_apply hB,
      measure_inter_diff_add_inter_C ξ hC hCA, ← Measure.restrict_apply hB,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hξ)]]
  calc _ = (Q ∘ₘ μ + ξ.restrict (A ∩ Cᶜ)) + (ξ.restrict C + P.restrict hC ∘ₘ μ) +
          (∫⁻ y, P y Aᶜ ∂μ) • ν := by abel
    _ = _ := by rw [hQ_μ]

end PreHitBalance

/-- Monotonicity of `hitCOn` in `A`. -/
theorem hitCOn_mono (P : Kernel S S) {C A₁ A₂ : Set S} (hC : MeasurableSet C)
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hCA₁ : C ⊆ A₁) (hsub : A₁ ⊆ A₂) (x : S) :
    hitCOn P hC hA₁ x ≤ hitCOn P hC hA₂ x := by
  by_cases hxC : x ∈ C
  · rw [hitCOn_apply_of_mem_C P hC hA₁ hxC, hitCOn_apply_of_mem_C P hC hA₂ hxC]
  · by_cases hxA₁ : x ∈ A₁
    · rw [hitCOn_apply_of_mem_diff P hC hA₁ hxA₁ hxC,
        hitCOn_apply_of_mem_diff P hC hA₂ (hsub hxA₁) hxC]
      exact kernel_comp_mono (preHitOn_mono P hC hA₁ hA₂ hsub) (fun _ ↦ le_rfl) x
    · rw [hitCOn_apply_of_notMem_A P hC hA₁ hCA₁ hxA₁]; exact bot_le

/-- Monotone convergence `hitCOn P hC (hA n) ↑ hitCOn P hC univ`. -/
theorem iSup_hitCOn_apply_eq (P : Kernel S S) {C : Set S} {A : ℕ → Set S}
    (hC : MeasurableSet C) (hA : IsTruncationSeq C A) (x : S) {B : Set S} (hB : MeasurableSet B) :
    (⨆ n, hitCOn P hC (hA.measurableSet n) x B) = hitCOn P hC MeasurableSet.univ x B := by
  by_cases hxC : x ∈ C
  · simp [hitCOn_apply_of_mem_C P hC _ hxC]
  · obtain ⟨N, hN⟩ : ∃ N, x ∈ A N := mem_iUnion.mp (by rw [hA.iUnion_eq_univ]; trivial)
    refine le_antisymm (iSup_le fun n ↦ hitCOn_mono P hC _ _ (hA.subset n) (subset_univ _) x B) ?_
    rw [hitCOn_apply_of_mem_diff P hC MeasurableSet.univ (mem_univ x) hxC,
      Kernel.comp_apply' _ _ _ hB, ← iSup_lintegral_kernel_eq
        (fun n y ↦ preHitOn_mono P hC _ _ (hA.mono (Nat.le_succ n)) y)
        (fun y E hE ↦ iSup_preHitOn_apply_eq P hC hA y hE) x ((P.restrict hC).measurable_coe hB)]
    refine iSup_le fun n ↦ (lintegral_mono' (preHitOn_mono P hC _ _ (hA.mono (le_max_right N n)) x)
      le_rfl).trans <| by
      rw [← Kernel.comp_apply' _ _ _ hB, ← hitCOn_apply_of_mem_diff P hC
        (hA.measurableSet (max N n)) (hA.mono (le_max_left N n) hN) hxC]
      exact le_iSup (fun j ↦ hitCOn P hC (hA.measurableSet j) x B) (max N n)

/-! ### Step 3: $m$-Step Block Occupation Kernels -/

/-- **$m$-step block occupation kernel killed outside `A`**:
$\sum_{j=0}^{m-1} (K_A^j)(x, \cdot)$ where $K_A = \mathrm{killedKernel}\,P\,hA$. -/
noncomputable def blockOccOn (P : Kernel S S) {A : Set S} (hA : MeasurableSet A) (m : ℕ) :
    Kernel S S :=
  Kernel.sum fun j : Fin m ↦ ((killedKernel P hA) ^ j.1 : Kernel S S)

local instance instIsSFiniteKernel_blockOccOn (P : Kernel S S) [IsMarkovKernel P] {A : Set S}
    (hA : MeasurableSet A) (m : ℕ) : IsSFiniteKernel (blockOccOn P hA m) := by
  unfold blockOccOn; infer_instance

/-- Evaluation of `blockOccOn` on a measurable set. -/
theorem blockOccOn_apply_set (P : Kernel S S) {A : Set S} (hA : MeasurableSet A) (m : ℕ)
    (x : S) {B : Set S} (hB : MeasurableSet B) :
    blockOccOn P hA m x B = ∑ j : Fin m, ((killedKernel P hA) ^ j.1 : Kernel S S) x B := by
  rw [blockOccOn, Kernel.sum_apply' _ x hB, tsum_fintype]

/-- Monotonicity of `blockOccOn` in `A`. -/
theorem blockOccOn_mono (P : Kernel S S) {A₁ A₂ : Set S}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hsub : A₁ ⊆ A₂) (m : ℕ) (x : S) :
    blockOccOn P hA₁ m x ≤ blockOccOn P hA₂ m x :=
  Measure.le_iff.mpr fun B hB ↦ by
    simp_rw [blockOccOn_apply_set P _ m x hB]
    exact Finset.sum_le_sum fun j _ ↦ kernel_pow_mono (killedKernel_mono P hA₁ hA₂ hsub) j.1 x B

/-- Monotone convergence `blockOccOn P (hA n) m ↑ blockOccOn P univ m`. -/
theorem iSup_blockOccOn_apply_eq (P : Kernel S S) {C : Set S} {A : ℕ → Set S}
    (hA : IsTruncationSeq C A) (m : ℕ) (x : S) {B : Set S} (hB : MeasurableSet B) :
    (⨆ n, blockOccOn P (hA.measurableSet n) m x B) = blockOccOn P MeasurableSet.univ m x B := by
  have hKm := fun n y ↦ killedKernel_mono P (hA.measurableSet n) (hA.measurableSet (n + 1))
    (hA.mono (Nat.le_succ n)) y
  simp_rw [blockOccOn_apply_set P _ m x hB]
  rw [← finset_sum_iSup_mono Finset.univ _ fun j _ ↦
    monotone_nat_of_le_succ fun n ↦ kernel_pow_mono (hKm n) j.1 x B]
  exact Finset.sum_congr rfl fun j _ ↦ iSup_kernel_pow_apply_eq hKm (fun y E hE ↦ by
    rw [killedKernel_univ, iSup_killedKernel_apply_eq P hA y hE]) j.1 x hB

/-- Exact $m$-step block invariance balance for any `η` supported on `C` (with `C ⊆ A`). -/
theorem truncAugKernel_comp_blockOccOn_add (P : Kernel S S) {C A : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A) (hCA : C ⊆ A) {lam : ℝ} {m : ℕ} {φ : Measure S}
    (hmin : IsSmallSetDoeblinMinorized ((killedKernel P hA) ^ m : Kernel S S) C lam φ)
    (ν : Measure S) {η : Measure S} (hηC : η Cᶜ = 0) :
    truncAugKernel P hA ν ∘ₘ (blockOccOn P hA m ∘ₘ η) + η =
      blockOccOn P hA m ∘ₘ η +
        mStepResidualOn ((killedKernel P hA) ^ m : Kernel S S) hC lam φ hmin ∘ₘ η +
        (ENNReal.ofReal lam * η C) • φ + (∫⁻ y, P y Aᶜ ∂(blockOccOn P hA m ∘ₘ η)) • ν := by
  set K := killedKernel P hA; set μ := blockOccOn P hA m ∘ₘ η
  have hμ_sum : μ = Measure.sum fun j : Fin m ↦ (K ^ j.1 : Kernel S S) ∘ₘ η :=
    kernel_sum_comp_measure _ η
  have hμA : μ Aᶜ = 0 := by
    rw [hμ_sum, Measure.sum_apply _ hA.compl]
    exact tsum_eq_zero_iff.mpr fun j ↦ killedKernel_pow_comp_compl_eq_zero P hA
      (measure_mono_null (compl_subset_compl.mpr hCA) hηC) j.1
  have hPn_μ : truncAugKernel P hA ν ∘ₘ μ = K ∘ₘ μ + (∫⁻ y, P y Aᶜ ∂μ) • ν := by
    ext B hB; rw [Measure.bind_apply hB (truncAugKernel P hA ν).aemeasurable, add_apply,
      Measure.bind_apply hB K.aemeasurable, smul_apply, smul_eq_mul,
      ← lintegral_mul_const _ (P.measurable_coe hA.compl),
      ← lintegral_add_left (K.measurable_coe hB),
      ← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμA)]
    exact setLIntegral_congr_fun hA fun y hy ↦ by
      rw [truncAugKernel_apply P hA ν y hB, killedKernel_apply_of_mem P hA hy,
        Measure.restrict_apply hB]
  have hK_μ : K ∘ₘ μ + η = μ + (K ^ m : Kernel S S) ∘ₘ η := by
    ext B hB; rw [add_apply, add_apply,
      show K ∘ₘ μ = Measure.sum fun j : Fin m ↦ (K ^ (j.1 + 1) : Kernel S S) ∘ₘ η by
        rw [hμ_sum, kernel_comp_measure_sum]
        exact congrArg Measure.sum (funext fun j ↦ by
          rw [kernel_pow_succ_eq', ← Measure.comp_assoc]),
      hμ_sum, Measure.sum_apply _ hB, Measure.sum_apply _ hB, tsum_fintype, tsum_fintype,
      Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ((K ^ (j + 1) : Kernel S S) ∘ₘ η) B),
      Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ((K ^ j : Kernel S S) ∘ₘ η) B),
      show η B = ((K ^ 0 : Kernel S S) ∘ₘ η) B by simp [pow_zero, Kernel.one_def],
      ← Finset.sum_range_succ' (fun j : ℕ ↦ ((K ^ j : Kernel S S) ∘ₘ η) B) m, Finset.sum_range_succ]
  rw [hPn_μ]
  calc K ∘ₘ μ + (∫⁻ y, P y Aᶜ ∂μ) • ν + η = (K ∘ₘ μ + η) + (∫⁻ y, P y Aᶜ ∂μ) • ν := by abel
    _ = _ := by rw [hK_μ, comp_eq_mStepResidualOn_add (K ^ m) hC hmin hηC]; abel

/-- Exact mass balance across an $m$-step block starting from `η` supported on `C`. -/
theorem blockOccOn_mass_balance (P : Kernel S S) [IsMarkovKernel P] {C A : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A) (hCA : C ⊆ A) {lam : ℝ} {m : ℕ} {φ : Measure S}
    (hmin : IsSmallSetDoeblinMinorized ((killedKernel P hA) ^ m : Kernel S S) C lam φ)
    {η : Measure S} (hηC : η Cᶜ = 0) :
    (mStepResidualOn ((killedKernel P hA) ^ m : Kernel S S) hC lam φ hmin ∘ₘ η) univ +
      ENNReal.ofReal lam * η C + ∫⁻ y, P y Aᶜ ∂(blockOccOn P hA m ∘ₘ η) = η univ := by
  have := hmin.isProbabilityMeasure; set K := killedKernel P hA
  have hηA : η Aᶜ = 0 := measure_mono_null (compl_subset_compl.mpr hCA) hηC
  have htele : ∀ k : ℕ, ((K ^ k : Kernel S S) ∘ₘ η) univ +
      ∑ j ∈ Finset.range k, ∫⁻ y, P y Aᶜ ∂((K ^ j : Kernel S S) ∘ₘ η) = η univ := fun k ↦ by
    induction k with
    | zero => simp [pow_zero, Kernel.one_def]
    | succ k ih =>
      have hstep : ((K ^ (k + 1) : Kernel S S) ∘ₘ η) univ +
          ∫⁻ y, P y Aᶜ ∂((K ^ k : Kernel S S) ∘ₘ η) = ((K ^ k : Kernel S S) ∘ₘ η) univ := by
        rw [kernel_pow_succ_eq', ← Measure.comp_assoc, Measure.bind_apply MeasurableSet.univ
          K.aemeasurable, ← lintegral_add_left (K.measurable_coe MeasurableSet.univ)]
        exact restrict_lintegral_one hA (killedKernel_pow_comp_compl_eq_zero P hA hηA k) fun y hy ↦
          by rw [killedKernel_apply_of_mem P hA hy, Measure.restrict_apply_univ,
            measure_add_measure_compl hA, measure_univ]
      rw [Finset.sum_range_succ, add_comm (∑ j ∈ Finset.range k, _), ← add_assoc, hstep, ih]
  rw [show (mStepResidualOn (K ^ m : Kernel S S) hC lam φ hmin ∘ₘ η) univ +
        ENNReal.ofReal lam * η C = ((K ^ m : Kernel S S) ∘ₘ η) univ by
      simpa only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one] using
        congrArg (fun m' : Measure S ↦ m' univ)
          (comp_eq_mStepResidualOn_add (K ^ m) hC hmin hηC).symm,
    show ∫⁻ y, P y Aᶜ ∂(blockOccOn P hA m ∘ₘ η) =
        ∑ j ∈ Finset.range m, ∫⁻ y, P y Aᶜ ∂((K ^ j : Kernel S S) ∘ₘ η) by
      rw [blockOccOn, kernel_sum_comp_measure, lintegral_sum_measure, tsum_fintype,
        Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ∫⁻ y, P y Aᶜ ∂((K ^ j : Kernel S S) ∘ₘ η))]]
  exact htele m

/-! ### Step 4: One-Block Cycle Operators and Contraction -/

section CycleDefs
variable (P : Kernel S S) {C A : Set S} (hC : MeasurableSet C) (hA : MeasurableSet A)

/-- **One-block cycle occupation kernel killed outside `A`**:
$\mathrm{preHitOn} + \mathrm{blockOccOn} \circ_k \mathrm{hitCOn}$. -/
noncomputable def cycleOccOn (m : ℕ) : Kernel S S :=
  preHitOn P hC hA + blockOccOn P hA m ∘ₖ hitCOn P hC hA

/-- Definitional unfolding of `cycleOccOn`. -/
theorem cycleOccOn_def (m : ℕ) :
    cycleOccOn P hC hA m = preHitOn P hC hA + blockOccOn P hA m ∘ₖ hitCOn P hC hA := by rfl

/-- **One-block cycle residual kernel killed outside `A`**:
$\mathrm{mStepResidualOn}(K_A^m) \circ_k \mathrm{hitCOn}$. -/
noncomputable def cycleResOn (lam : ℝ) (m : ℕ) (φ : Measure S)
    (hmin : IsSmallSetDoeblinMinorized ((killedKernel P hA) ^ m : Kernel S S) C lam φ) :
    Kernel S S :=
  mStepResidualOn ((killedKernel P hA) ^ m : Kernel S S) hC lam φ hmin ∘ₖ hitCOn P hC hA

/-- Definitional unfolding of `cycleResOn`. -/
theorem cycleResOn_def (lam : ℝ) (m : ℕ) (φ : Measure S)
    (hmin : IsSmallSetDoeblinMinorized ((killedKernel P hA) ^ m : Kernel S S) C lam φ) :
    cycleResOn P hC hA lam m φ hmin =
      mStepResidualOn ((killedKernel P hA) ^ m) hC lam φ hmin ∘ₖ hitCOn P hC hA := by rfl

end CycleDefs

local instance instIsSFiniteKernel_cycleOccOn (P : Kernel S S) [IsMarkovKernel P] {C A : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A) (m : ℕ) :
    IsSFiniteKernel (cycleOccOn P hC hA m) := by rw [cycleOccOn_def]; infer_instance

local instance instIsSFiniteKernel_cycleResOn (P : Kernel S S) [IsMarkovKernel P] {C A : Set S}
    (hC : MeasurableSet C) (hA : MeasurableSet A) (lam : ℝ) (m : ℕ) (φ : Measure S)
    (hmin : IsSmallSetDoeblinMinorized ((killedKernel P hA) ^ m : Kernel S S) C lam φ) :
    IsSFiniteKernel (cycleResOn P hC hA lam m φ hmin) := by rw [cycleResOn_def]; infer_instance

private lemma cycleResOn_pow_comp_compl (P : Kernel S S) {C A : Set S} (hC : MeasurableSet C)
    (hA : MeasurableSet A) {lam : ℝ} {m : ℕ} (hm : 0 < m) {φ : Measure S}
    (hmin : IsSmallSetDoeblinMinorized ((killedKernel P hA) ^ m : Kernel S S) C lam φ)
    {ξ : Measure S} (hξA : ξ Aᶜ = 0) :
    ∀ k : ℕ, (((cycleResOn P hC hA lam m φ hmin) ^ k : Kernel S S) ∘ₘ ξ) Aᶜ = 0
  | 0 => by simpa [pow_zero, Kernel.one_def] using hξA
  | k + 1 => by
    rw [kernel_pow_succ_eq', ← Measure.comp_assoc,
      Measure.bind_apply hA.compl (cycleResOn P hC hA lam m φ hmin).aemeasurable]
    simp [fun x ↦ show cycleResOn P hC hA lam m φ hmin x Aᶜ = 0 by
      rw [cycleResOn_def, Kernel.comp_apply' _ _ _ hA.compl]
      simp [fun y ↦ le_antisymm ((mStepResidualOn_le _ hC hmin y Aᶜ).trans
        (killedKernel_pow_compl_eq_zero P hA hm y).le) zero_le]]

section CycleAPI
variable (P : Kernel S S) [IsMarkovKernel P] {C A : Set S} (hC : MeasurableSet C)
  (hA : MeasurableSet A) {lam : ℝ} {m : ℕ} {φ : Measure S}
  (hmin : IsSmallSetDoeblinMinorized ((killedKernel P hA) ^ m : Kernel S S) C lam φ)

/-- Contraction bound `cycleResOn ... x univ ≤ ofReal (1 - lam)`. -/
theorem cycleResOn_apply_univ_le (hCA : C ⊆ A) (hlam : 0 ≤ lam) (x : S) :
    cycleResOn P hC hA lam m φ hmin x univ ≤ ENNReal.ofReal (1 - lam) := by
  have hKm1 : ∀ y, ((killedKernel P hA) ^ m : Kernel S S) y univ ≤ 1 := fun y ↦
    (kernel_pow_mono (killedKernel_le P hA) m y univ).trans (by simp)
  rw [cycleResOn_def, Kernel.comp_apply' _ _ _ MeasurableSet.univ]
  exact ((lintegral_mono (mStepResidualOn_apply_univ_le _ hC hmin hlam hKm1)).trans (by simp)).trans
    ((mul_le_mul' le_rfl (hitCOn_apply_univ_le_one P hC hA hCA x)).trans (mul_one _).le)

/-- Geometric contraction `(cycleResOn ^ k) x univ ≤ ofReal (1 - lam) ^ k`. -/
theorem cycleResOn_pow_apply_univ_le (hCA : C ⊆ A) (hlam : 0 ≤ lam) (k : ℕ) (x : S) :
    ((cycleResOn P hC hA lam m φ hmin) ^ k : Kernel S S) x univ ≤ ENNReal.ofReal (1 - lam) ^ k := by
  induction k generalizing x with
  | zero => simp [pow_zero, Kernel.one_def]
  | succ k ih =>
    rw [kernel_pow_succ_eq, Kernel.comp_apply' _ _ _ MeasurableSet.univ, pow_succ]
    exact ((lintegral_mono ih).trans (by simp)).trans
      (mul_le_mul' le_rfl (cycleResOn_apply_univ_le P hC hA hmin hCA hlam x))

private lemma cycleResOn_pow_comp_univ_le (hCA : C ⊆ A) (hlam : 0 ≤ lam) (ξ : Measure S) (k : ℕ) :
    (((cycleResOn P hC hA lam m φ hmin) ^ k : Kernel S S) ∘ₘ ξ) univ ≤
      ENNReal.ofReal (1 - lam) ^ k * ξ univ := by
  rw [Measure.bind_apply MeasurableSet.univ ((cycleResOn P hC hA lam m φ hmin) ^ k).aemeasurable]
  exact (lintegral_mono (cycleResOn_pow_apply_univ_le P hC hA hmin hCA hlam k)).trans (by simp)

/-- One-block invariance balance for any finite measure `ξ` supported on `A`. -/
theorem truncAugKernel_comp_cycleOccOn_add (hCA : C ⊆ A) (ν : Measure S)
    {ξ : Measure S} (hξA : ξ Aᶜ = 0) (hξ_fin : ξ univ < ⊤) :
    truncAugKernel P hA ν ∘ₘ (cycleOccOn P hC hA m ∘ₘ ξ) + ξ =
      cycleOccOn P hC hA m ∘ₘ ξ + cycleResOn P hC hA lam m φ hmin ∘ₘ ξ +
        (ENNReal.ofReal lam * (hitCOn P hC hA ∘ₘ ξ) C) • φ +
        (∫⁻ y, P y Aᶜ ∂(cycleOccOn P hC hA m ∘ₘ ξ)) • ν := by
  set η := hitCOn P hC hA ∘ₘ ξ
  have hηC : η Cᶜ = 0 := by
    rw [Measure.bind_apply hC.compl (hitCOn P hC hA).aemeasurable]; simp [hitCOn_apply_compl_C]
  have hη_fin : η univ < ⊤ := by
    rw [Measure.bind_apply MeasurableSet.univ (hitCOn P hC hA).aemeasurable]
    exact lt_of_le_of_lt ((lintegral_mono (hitCOn_apply_univ_le_one P hC hA hCA)).trans (by simp))
      hξ_fin
  ext B hB
  refine (ENNReal.add_left_inj (lt_of_le_of_lt (measure_mono (subset_univ B)) hη_fin).ne).mp ?_
  have hsum := congrArg (fun m' : Measure S ↦ m' B) (congrArg₂ (· + ·)
    (truncAugKernel_comp_preHitOn_add P hC hA hCA ν hξA)
    (truncAugKernel_comp_blockOccOn_add P hC hA hCA hmin ν hηC))
  simp only [add_apply, smul_apply, smul_eq_mul] at hsum ⊢
  rw [cycleOccOn_def, kernel_add_comp_measure, ← Measure.comp_assoc, Measure.comp_add,
    lintegral_add_measure, cycleResOn_def, ← Measure.comp_assoc]; simp only [add_apply]
  calc _ = ((truncAugKernel P hA ν ∘ₘ (preHitOn P hC hA ∘ₘ ξ)) B + ξ B) +
          ((truncAugKernel P hA ν ∘ₘ (blockOccOn P hA m ∘ₘ η)) B + η B) := by ring
    _ = _ := by rw [hsum]; ring

/-- Exact one-block mass balance under almost-sure hitting of `C`, for any `ξ` supported on `A`. -/
theorem cycleOn_mass_balance (hCA : C ⊆ A)
    (hhit : ∀ y : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac y) P, firstHitTime C ω < ⊤)
    {ξ : Measure S} (hξA : ξ Aᶜ = 0) :
    (cycleResOn P hC hA lam m φ hmin ∘ₘ ξ) univ +
      ENNReal.ofReal lam * (hitCOn P hC hA ∘ₘ ξ) C +
      ∫⁻ y, P y Aᶜ ∂(cycleOccOn P hC hA m ∘ₘ ξ) = ξ univ := by
  set η := hitCOn P hC hA ∘ₘ ξ
  have hηC : η Cᶜ = 0 := by
    rw [Measure.bind_apply hC.compl (hitCOn P hC hA).aemeasurable]; simp [hitCOn_apply_compl_C]
  have hpre_mass : η univ + ∫⁻ y, P y Aᶜ ∂(preHitOn P hC hA ∘ₘ ξ) = ξ univ := by
    rw [Measure.bind_apply MeasurableSet.univ (hitCOn P hC hA).aemeasurable,
      Measure.lintegral_bind (preHitOn P hC hA).aemeasurable
        (P.measurable_coe hA.compl).aemeasurable,
      ← lintegral_add_left ((hitCOn P hC hA).measurable_coe MeasurableSet.univ)]
    exact restrict_lintegral_one hA hξA fun x hx ↦ hitCOn_add_exit_eq_one P hC hA hCA hhit hx
  rw [cycleResOn_def, ← Measure.comp_assoc, cycleOccOn_def, kernel_add_comp_measure,
    ← Measure.comp_assoc, lintegral_add_measure, add_comm (∫⁻ y, P y Aᶜ ∂(preHitOn P hC hA ∘ₘ ξ)),
    ← add_assoc, blockOccOn_mass_balance P hC hA hCA hmin hηC, hpre_mass]

end CycleAPI

/-! ### Step 5: Neumann Series, Exact Invariance, and Monotone Convergence -/

section ExcursionDefs
variable (P : Kernel S S) {C A : Set S} (hC : MeasurableSet C) (hA : MeasurableSet A)
  (lam : ℝ) (m : ℕ) (φ : Measure S)
  (hmin : IsSmallSetDoeblinMinorized ((killedKernel P hA) ^ m : Kernel S S) C lam φ) (ξ : Measure S)

/-- **Neumann-series regenerative excursion measure killed outside `A`**:
$\sum_{k=0}^\infty \mathrm{cycleOccOn} \circ_m (\mathrm{cycleResOn}^k \circ_m \xi)$. -/
noncomputable def mStepExcursionOn : Measure S :=
  Measure.sum fun k : ℕ ↦
    cycleOccOn P hC hA m ∘ₘ (((cycleResOn P hC hA lam m φ hmin) ^ k : Kernel S S) ∘ₘ ξ)

/-- Definitional unfolding of `mStepExcursionOn`. -/
theorem mStepExcursionOn_def : mStepExcursionOn P hC hA lam m φ hmin ξ = Measure.sum fun k : ℕ ↦
    cycleOccOn P hC hA m ∘ₘ (((cycleResOn P hC hA lam m φ hmin) ^ k : Kernel S S) ∘ₘ ξ) := by rfl

/-- Total regeneration probability before exiting `A`: $P_\xi(\tau < T_A)$. -/
noncomputable def mStepRegenProbOn : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal lam *
    (hitCOn P hC hA ∘ₘ (((cycleResOn P hC hA lam m φ hmin) ^ k : Kernel S S) ∘ₘ ξ)) C

/-- Definitional unfolding of `mStepRegenProbOn`. -/
theorem mStepRegenProbOn_def : mStepRegenProbOn P hC hA lam m φ hmin ξ =
    ∑' k : ℕ, ENNReal.ofReal lam *
      (hitCOn P hC hA ∘ₘ (((cycleResOn P hC hA lam m φ hmin) ^ k : Kernel S S) ∘ₘ ξ)) C := by rfl

/-- Total exit probability from `A` before regeneration: $P_\xi(T_A < \tau)$. -/
noncomputable def mStepExitProbOn : ℝ≥0∞ :=
  ∫⁻ y, P y Aᶜ ∂(mStepExcursionOn P hC hA lam m φ hmin ξ)

/-- Definitional unfolding of `mStepExitProbOn`. -/
theorem mStepExitProbOn_def : mStepExitProbOn P hC hA lam m φ hmin ξ =
    ∫⁻ y, P y Aᶜ ∂(mStepExcursionOn P hC hA lam m φ hmin ξ) := by rfl

end ExcursionDefs

section ExcursionBalance
variable (P : Kernel S S) [IsMarkovKernel P] {C A : Set S} (hC : MeasurableSet C)
  (hA : MeasurableSet A) {lam : ℝ} {m : ℕ} {φ : Measure S}
  (hmin : IsSmallSetDoeblinMinorized ((killedKernel P hA) ^ m : Kernel S S) C lam φ)

/-- Exact regeneration-plus-exit mass balance `mStepRegenProbOn ξ + mStepExitProbOn ξ = ξ univ`. -/
theorem mStepRegenProbOn_add_exitProbOn (hCA : C ⊆ A) (hlam : 0 < lam) (hm : 0 < m)
    (hhit : ∀ y : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac y) P, firstHitTime C ω < ⊤)
    {ξ : Measure S} (hξA : ξ Aᶜ = 0) (hξ_fin : ξ univ < ⊤) :
    mStepRegenProbOn P hC hA lam m φ hmin ξ + mStepExitProbOn P hC hA lam m φ hmin ξ =
      ξ univ := by
  set R := cycleResOn P hC hA lam m φ hmin
  set ξk : ℕ → Measure S := fun k ↦ ((R ^ k : Kernel S S) ∘ₘ ξ)
  have htele : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, ENNReal.ofReal lam * (hitCOn P hC hA ∘ₘ ξk k) C) +
      (∑ k ∈ Finset.range N, ∫⁻ y, P y Aᶜ ∂(cycleOccOn P hC hA m ∘ₘ ξk k)) +
      (ξk N) univ = ξ univ := fun N ↦ by
    induction N with
    | zero => simp [ξk, pow_zero, Kernel.one_def]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        show ξk (N + 1) = R ∘ₘ ξk N by simp only [ξk, kernel_pow_succ_eq', ← Measure.comp_assoc]]
      calc _ = (∑ k ∈ Finset.range N, ENNReal.ofReal lam * (hitCOn P hC hA ∘ₘ ξk k) C) +
            (∑ k ∈ Finset.range N, ∫⁻ y, P y Aᶜ ∂(cycleOccOn P hC hA m ∘ₘ ξk k)) +
            ((R ∘ₘ ξk N) univ + ENNReal.ofReal lam * (hitCOn P hC hA ∘ₘ ξk N) C +
              ∫⁻ y, P y Aᶜ ∂(cycleOccOn P hC hA m ∘ₘ ξk N)) := by ring
        _ = ξ univ := by
            rw [cycleOn_mass_balance P hC hA hmin hCA hhit
              (cycleResOn_pow_comp_compl P hC hA hm hmin hξA N), ih]
  have ht2 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      ∫⁻ y, P y Aᶜ ∂(cycleOccOn P hC hA m ∘ₘ ξk k)) atTop
      (𝓝 (mStepExitProbOn P hC hA lam m φ hmin ξ)) := by
    rw [mStepExitProbOn_def, mStepExcursionOn_def, lintegral_sum_measure]
    exact ENNReal.tendsto_nat_tsum _
  have hlt1 : ENNReal.ofReal (1 - lam) < 1 :=
    ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by linarith)
  have ht3 : Tendsto (fun N : ℕ ↦ (ξk N) univ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by
        simpa [zero_mul] using ENNReal.Tendsto.mul_const
          (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1) (Or.inr hξ_fin.ne))
      (fun _ ↦ zero_le) fun N ↦ cycleResOn_pow_comp_univ_le P hC hA hmin hCA hlam.le ξ N
  have hsum := ((ENNReal.tendsto_nat_tsum (fun k : ℕ ↦
      ENNReal.ofReal lam * (hitCOn P hC hA ∘ₘ ξk k) C)).add ht2).add ht3
  rw [show (fun N : ℕ ↦ (∑ k ∈ Finset.range N, ENNReal.ofReal lam * (hitCOn P hC hA ∘ₘ ξk k) C) +
      (∑ k ∈ Finset.range N, ∫⁻ y, P y Aᶜ ∂(cycleOccOn P hC hA m ∘ₘ ξk k)) + (ξk N) univ) =
      fun _ ↦ ξ univ from funext htele, add_zero] at hsum
  exact tendsto_nhds_unique hsum tendsto_const_nhds

/-- Exact Neumann-series invariance balance for `mStepExcursionOn`. -/
theorem truncAugKernel_comp_mStepExcursionOn_add (hCA : C ⊆ A) (hlam : 0 < lam) (hm : 0 < m)
    (ν : Measure S) {ξ : Measure S} (hξA : ξ Aᶜ = 0) (hξ_fin : ξ univ < ⊤) :
    truncAugKernel P hA ν ∘ₘ mStepExcursionOn P hC hA lam m φ hmin ξ + ξ =
      mStepExcursionOn P hC hA lam m φ hmin ξ +
        mStepRegenProbOn P hC hA lam m φ hmin ξ • φ +
        mStepExitProbOn P hC hA lam m φ hmin ξ • ν := by
  set R := cycleResOn P hC hA lam m φ hmin
  set ξk : ℕ → Measure S := fun k ↦ ((R ^ k : Kernel S S) ∘ₘ ξ)
  have htail_fin : ∀ B : Set S, (∑' k : ℕ, (ξk (k + 1)) B) ≠ ⊤ := fun B ↦ by
    have hlt1 : ENNReal.ofReal (1 - lam) < 1 :=
      ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by linarith)
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun k ↦ (measure_mono (subset_univ B)).trans
      (cycleResOn_pow_comp_univ_le P hC hA hmin hCA hlam.le ξ (k + 1)))
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top (ne_top_of_le_ne_top ?_
      (tsum_le_tsum (g := fun k : ℕ ↦ ENNReal.ofReal (1 - lam) ^ k) fun k ↦ by
        rw [pow_succ]; exact (mul_le_mul' le_rfl hlt1.le).trans (mul_one _).le)) hξ_fin.ne
    rw [ENNReal.tsum_geometric, ENNReal.inv_ne_top]; exact (tsub_pos_of_lt hlt1).ne'
  ext B hB; refine (ENNReal.add_left_inj (htail_fin B)).mp ?_
  have htsum_eq : (∑' k : ℕ,
      ((truncAugKernel P hA ν ∘ₘ (cycleOccOn P hC hA m ∘ₘ ξk k)) B + (ξk k) B)) =
      ∑' k : ℕ, ((cycleOccOn P hC hA m ∘ₘ ξk k) B + (ξk (k + 1)) B +
        ENNReal.ofReal lam * (hitCOn P hC hA ∘ₘ ξk k) C * φ B +
        (∫⁻ y, P y Aᶜ ∂(cycleOccOn P hC hA m ∘ₘ ξk k)) * ν B) :=
    tsum_congr fun k ↦ by
      have h := congrArg (fun m' : Measure S ↦ m' B) (truncAugKernel_comp_cycleOccOn_add P hC hA
        hmin hCA ν (cycleResOn_pow_comp_compl P hC hA hm hmin hξA k)
        (lt_of_le_of_lt (cycleResOn_pow_comp_univ_le P hC hA hmin hCA hlam.le ξ k)
          (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hξ_fin)))
      have hsucc : cycleResOn P hC hA lam m φ hmin ∘ₘ ξk k = ξk (k + 1) := by
        simp only [ξk, R, kernel_pow_succ_eq', ← Measure.comp_assoc]
      simpa only [ξk, R, add_apply, smul_apply, smul_eq_mul, hsucc] using h
  simp_rw [tsum_add] at htsum_eq
  rw [add_apply, add_apply, add_apply, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
    mStepExcursionOn_def, kernel_comp_measure_sum, Measure.sum_apply _ hB, Measure.sum_apply _ hB,
    mStepRegenProbOn_def, mStepExitProbOn_def, mStepExcursionOn_def, lintegral_sum_measure,
    ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, add_assoc,
    show ξ B + ∑' k : ℕ, (ξk (k + 1)) B = ∑' k : ℕ, (ξk k) B by
      rw [tsum_zero_add (fun k : ℕ ↦ (ξk k) B)]; simp [ξk, pow_zero, Kernel.one_def],
    htsum_eq]; ring

omit [IsMarkovKernel P] in
/-- Lower bound `φ ≤ mStepExcursionOn P hC hA lam m φ hmin φ` whenever `φ Cᶜ = 0` and `m ≥ 1`. -/
theorem le_mStepExcursionOn_of_support_C (hCA : C ⊆ A) (hm : 0 < m) (hφC : φ Cᶜ = 0) :
    φ ≤ mStepExcursionOn P hC hA lam m φ hmin φ := by
  refine Measure.le_iff.mpr fun B hB ↦ ?_
  rw [mStepExcursionOn_def, Measure.sum_apply _ hB]
  refine le_trans ?_ (le_tsum (fun k : ℕ ↦
    (cycleOccOn P hC hA m ∘ₘ (((cycleResOn P hC hA lam m φ hmin) ^ k : Kernel S S) ∘ₘ φ)) B) 0)
  rw [pow_zero, Kernel.one_def, Measure.id_comp, cycleOccOn_def, kernel_add_comp_measure, add_apply]
  refine le_trans ?_ le_add_self
  have hhit_φ : hitCOn P hC hA ∘ₘ φ = φ := by
    rw [hitCOn_comp_eq P hC hA hCA φ, show preHitOn P hC hA ∘ₘ φ = 0 by
      rw [preHitOn_comp_eq_sum]
      simp [Measure.restrict_eq_zero.mpr (measure_mono_null inter_subset_right hφC)],
      Measure.bind_zero_left, add_zero, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hφC)]
  rw [← Measure.comp_assoc, hhit_φ, Measure.bind_apply hB (blockOccOn P hA m).aemeasurable,
    show φ B = ∫⁻ x, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂φ by
      rw [lintegral_indicator hB, lintegral_const, one_mul, Measure.restrict_apply_univ]]
  exact lintegral_mono fun x ↦ by
    rw [blockOccOn_apply_set P hA m x hB]
    exact (show B.indicator (fun _ ↦ (1 : ℝ≥0∞)) x =
        ((killedKernel P hA) ^ (⟨0, hm⟩ : Fin m).1 : Kernel S S) x B by
      rw [pow_zero, Kernel.one_def, Kernel.id_apply, Measure.dirac_apply' x hB]; rfl) ▸
      Finset.single_le_sum (f := fun j : Fin m ↦ ((killedKernel P hA) ^ j.1 : Kernel S S) x B)
        (fun _ _ ↦ zero_le) (Finset.mem_univ _)

end ExcursionBalance

section ExcursionMono
variable (P : Kernel S S) {C A₁ A₂ : Set S} (hC : MeasurableSet C)
  (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) {lam : ℝ} {m : ℕ} {φ : Measure S}
  (hmin₁ : IsSmallSetDoeblinMinorized ((killedKernel P hA₁) ^ m : Kernel S S) C lam φ)
  (hmin₂ : IsSmallSetDoeblinMinorized ((killedKernel P hA₂) ^ m : Kernel S S) C lam φ)

private lemma cycleOccOn_mono (hCA₁ : C ⊆ A₁) (hsub : A₁ ⊆ A₂) (x : S) :
    cycleOccOn P hC hA₁ m x ≤ cycleOccOn P hC hA₂ m x :=
  add_le_add (preHitOn_mono P hC hA₁ hA₂ hsub x)
    (kernel_comp_mono (hitCOn_mono P hC hA₁ hA₂ hCA₁ hsub) (blockOccOn_mono P hA₁ hA₂ hsub m) x)

private lemma cycleResOn_mono (hCA₁ : C ⊆ A₁) (hsub : A₁ ⊆ A₂) (x : S) :
    cycleResOn P hC hA₁ lam m φ hmin₁ x ≤ cycleResOn P hC hA₂ lam m φ hmin₂ x :=
  kernel_comp_mono (hitCOn_mono P hC hA₁ hA₂ hCA₁ hsub)
    (mStepResidualOn_mono hC hmin₁ hmin₂ (kernel_pow_mono (killedKernel_mono P hA₁ hA₂ hsub) m)) x

/-- Monotonicity of `mStepExcursionOn` in `A`. -/
theorem mStepExcursionOn_mono (hCA₁ : C ⊆ A₁) (hsub : A₁ ⊆ A₂) (ξ : Measure S) :
    mStepExcursionOn P hC hA₁ lam m φ hmin₁ ξ ≤ mStepExcursionOn P hC hA₂ lam m φ hmin₂ ξ :=
  Measure.le_iff.mpr fun B hB ↦ by
    simp_rw [mStepExcursionOn_def, Measure.sum_apply _ hB]
    refine tsum_le_tsum fun k ↦ ?_
    simp_rw [Measure.bind_apply hB (cycleOccOn P hC _ m).aemeasurable]
    exact lintegral_mono' (kernel_pow_comp_mono (cycleResOn_mono P hC hA₁ hA₂ hmin₁ hmin₂ hCA₁ hsub)
      le_rfl k) fun x ↦ cycleOccOn_mono P hC hA₁ hA₂ hCA₁ hsub x B

private lemma mStepRegenProbOn_mono (hCA₁ : C ⊆ A₁) (hsub : A₁ ⊆ A₂) (ξ : Measure S) :
    mStepRegenProbOn P hC hA₁ lam m φ hmin₁ ξ ≤ mStepRegenProbOn P hC hA₂ lam m φ hmin₂ ξ :=
  tsum_le_tsum fun k ↦ mul_le_mul' le_rfl <| by
    simp_rw [Measure.comp_assoc, Measure.bind_apply hC (_ ∘ₖ _).aemeasurable]
    exact lintegral_mono fun x ↦ kernel_comp_mono (kernel_pow_mono
      (cycleResOn_mono P hC hA₁ hA₂ hmin₁ hmin₂ hCA₁ hsub) k)
      (hitCOn_mono P hC hA₁ hA₂ hCA₁ hsub) x C

end ExcursionMono

section ExcursionSup
variable (P : Kernel S S) {C : Set S} {A : ℕ → Set S}
  (hC : MeasurableSet C) (hA : IsTruncationSeq C A) {lam : ℝ} {m : ℕ} {φ : Measure S}
  (hmin_seq : ∀ n, IsSmallSetDoeblinMinorized ((killedKernel P (hA.measurableSet n)) ^ m :
    Kernel S S) C lam φ)
  (hmin_univ : IsSmallSetDoeblinMinorized ((killedKernel P MeasurableSet.univ) ^ m :
    Kernel S S) C lam φ)

private lemma iSup_cycleOccOn_apply_eq (x : S) {B : Set S} (hB : MeasurableSet B) :
    (⨆ n, cycleOccOn P hC (hA.measurableSet n) m x B) =
      cycleOccOn P hC MeasurableSet.univ m x B := by
  change (⨆ n, (preHitOn P hC (hA.measurableSet n) x B +
    (blockOccOn P (hA.measurableSet n) m ∘ₖ hitCOn P hC (hA.measurableSet n)) x B)) = _
  rw [iSup_add_mono
      (monotone_nat_of_le_succ fun n ↦ preHitOn_mono P hC _ _ (hA.mono (Nat.le_succ n)) x B)
      (monotone_nat_of_le_succ fun n ↦ kernel_comp_mono
        (hitCOn_mono P hC _ _ (hA.subset n) (hA.mono (Nat.le_succ n)))
        (blockOccOn_mono P _ _ (hA.mono (Nat.le_succ n)) m) x B),
    iSup_preHitOn_apply_eq P hC hA x hB, iSup_kernel_comp_apply_eq
      (fun n y ↦ hitCOn_mono P hC _ _ (hA.subset n) (hA.mono (Nat.le_succ n)) y)
      (fun n y ↦ blockOccOn_mono P _ _ (hA.mono (Nat.le_succ n)) m y)
      (fun y F hF ↦ iSup_hitCOn_apply_eq P hC hA y hF)
      (fun y F hF ↦ iSup_blockOccOn_apply_eq P hA m y hF) x hB]; rfl

private lemma iSup_cycleResOn_apply_eq (x : S) {B : Set S} (hB : MeasurableSet B) :
    (⨆ n, cycleResOn P hC (hA.measurableSet n) lam m φ (hmin_seq n) x B) =
      cycleResOn P hC MeasurableSet.univ lam m φ hmin_univ x B :=
  iSup_kernel_comp_apply_eq
    (fun n y ↦ hitCOn_mono P hC _ _ (hA.subset n) (hA.mono (Nat.le_succ n)) y)
    (fun n y ↦ mStepResidualOn_mono hC (hmin_seq n) (hmin_seq (n + 1))
      (kernel_pow_mono (killedKernel_mono P _ _ (hA.mono (Nat.le_succ n))) m) y)
    (fun y F hF ↦ iSup_hitCOn_apply_eq P hC hA y hF)
    (fun y F hF ↦ iSup_mStepResidualOn_apply_eq hC hmin_seq hmin_univ
      (fun z G hG ↦ iSup_kernel_pow_apply_eq (fun n w ↦ killedKernel_mono P _ _
        (hA.mono (Nat.le_succ n)) w) (fun w E hE ↦ by
        rw [killedKernel_univ, iSup_killedKernel_apply_eq P hA w hE]) m z hG) y hF) x hB

/-- Monotone convergence of `mStepExcursionOn` along a truncation sequence. -/
theorem iSup_mStepExcursionOn_apply_eq (ξ : Measure S) {B : Set S} (hB : MeasurableSet B) :
    (⨆ n, mStepExcursionOn P hC (hA.measurableSet n) lam m φ (hmin_seq n) ξ B) =
      mStepExcursionOn P hC MeasurableSet.univ lam m φ hmin_univ ξ B := by
  have hrm := fun n x ↦ cycleResOn_mono P hC (hA.measurableSet n) (hA.measurableSet (n + 1))
    (hmin_seq n) (hmin_seq (n + 1)) (hA.subset n) (hA.mono (Nat.le_succ n)) x
  have hom := fun n x ↦ cycleOccOn_mono P hC (hA.measurableSet n) (hA.measurableSet (n + 1))
    (m := m) (hA.subset n) (hA.mono (Nat.le_succ n)) x
  simp_rw [mStepExcursionOn_def, Measure.sum_apply _ hB]; rw [← tsum_iSup_mono]
  · exact tsum_congr fun k ↦ iSup_kernel_comp_pow_bind hrm hom
      (fun z F hF ↦ iSup_cycleResOn_apply_eq P hC hA hmin_seq hmin_univ z hF)
      (fun y E hE ↦ iSup_cycleOccOn_apply_eq P hC hA (m := m) y hE) ξ k hB
  · intro k; refine monotone_nat_of_le_succ fun n ↦ ?_
    simp_rw [Measure.comp_assoc, Measure.bind_apply hB (_ ∘ₖ _).aemeasurable]
    exact lintegral_mono fun x ↦ kernel_comp_mono (kernel_pow_mono (hrm n) k) (hom n) x B

/-- Monotone convergence of `mStepRegenProbOn` along a truncation sequence. -/
theorem iSup_mStepRegenProbOn_eq (ξ : Measure S) :
    (⨆ n, mStepRegenProbOn P hC (hA.measurableSet n) lam m φ (hmin_seq n) ξ) =
      mStepRegenProbOn P hC MeasurableSet.univ lam m φ hmin_univ ξ := by
  have hhm := fun n x ↦ hitCOn_mono P hC (hA.measurableSet n) (hA.measurableSet (n + 1))
    (hA.subset n) (hA.mono (Nat.le_succ n)) x
  have hrm := fun n x ↦ cycleResOn_mono P hC (hA.measurableSet n) (hA.measurableSet (n + 1))
    (hmin_seq n) (hmin_seq (n + 1)) (hA.subset n) (hA.mono (Nat.le_succ n)) x
  simp_rw [mStepRegenProbOn_def]; rw [← tsum_iSup_mono]
  · refine tsum_congr fun k ↦ ?_; rw [← ENNReal.mul_iSup]; congr 1
    exact iSup_kernel_comp_pow_bind hrm hhm
      (fun z F hF ↦ iSup_cycleResOn_apply_eq P hC hA hmin_seq hmin_univ z hF)
      (fun y E hE ↦ iSup_hitCOn_apply_eq P hC hA y hE) ξ k hC
  · intro k; refine monotone_nat_of_le_succ fun n ↦ mul_le_mul' le_rfl <| ?_
    simp_rw [Measure.comp_assoc, Measure.bind_apply hC (_ ∘ₖ _).aemeasurable]
    exact lintegral_mono fun x ↦ kernel_comp_mono (kernel_pow_mono (hrm n) k) (hhm n) x C

end ExcursionSup

/-! ### Step 6: $r$-Integrability of the $m$-Step Regenerative Excursion Measure -/

private lemma lintegral_block_drift_le (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} {g r : S → ℝ} {b : ℝ} (hg : Measurable g) (hb : 0 ≤ b)
    (hdrift : ∀ x : S, ∫⁻ y, ENNReal.ofReal (g y) ∂(P x) + ENNReal.ofReal (r x) ≤
      ENNReal.ofReal (g x) + ENNReal.ofReal (b * C.indicator 1 x)) (k : ℕ) (x : S) :
    (∑ j ∈ Finset.range k, ∫⁻ y, ENNReal.ofReal (r y) ∂((P ^ j : Kernel S S) x)) +
      ∫⁻ y, ENNReal.ofReal (g y) ∂((P ^ k : Kernel S S) x) ≤
      ENNReal.ofReal (g x) + k * ENNReal.ofReal b := by
  have hg_m : Measurable (fun z : S ↦ ENNReal.ofReal (g z)) := ENNReal.measurable_ofReal.comp hg
  induction k with
  | zero => simp [pow_zero, Kernel.one_def, Kernel.id_apply, lintegral_dirac' _ hg_m]
  | succ k ih =>
    have hstep : ∫⁻ y, ENNReal.ofReal (r y) ∂((P ^ k : Kernel S S) x) +
        ∫⁻ z, ENNReal.ofReal (g z) ∂((P ^ (k + 1) : Kernel S S) x) ≤
        ∫⁻ y, ENNReal.ofReal (g y) ∂((P ^ k : Kernel S S) x) + ENNReal.ofReal b := by
      rw [kernel_pow_succ_eq', Kernel.comp_apply, Measure.lintegral_bind P.aemeasurable
        hg_m.aemeasurable, add_comm, ← lintegral_add_left hg_m.lintegral_kernel]
      exact (lintegral_mono (g := fun y ↦ ENNReal.ofReal (g y) + ENNReal.ofReal b) fun y ↦
        (hdrift y).trans (by dsimp; gcongr; by_cases hy : y ∈ C <;> simp [hy, hb])).trans (by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one])
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
    exact (add_le_add le_rfl hstep).trans
      (by rw [← add_assoc, ← add_assoc]; exact add_le_add ih le_rfl)

/-- Finite $r$-integral of `mStepExcursionOn` on `A = univ` for any finite $r$-regular `ξ`. -/
theorem lintegral_mStepExcursionOn_univ_lt_top (P : Kernel S S) [IsMarkovKernel P]
    {A₁ C : Set S} {g r : S → ℝ} {lam b : ℝ} {m : ℕ} {φ : Measure S}
    (hA3 : MStepMinorizationLyapunov P A₁ C g r lam b m φ)
    (hmin_univ : IsSmallSetDoeblinMinorized ((killedKernel P MeasurableSet.univ) ^ m :
      Kernel S S) C lam φ)
    {ξ : Measure S} [IsFiniteMeasure ξ] (hreg : IsRRegular P C r ξ) :
    ∫⁻ y, ENNReal.ofReal (r y) ∂(mStepExcursionOn P hA3.measurableSet_C MeasurableSet.univ
      lam m φ hmin_univ ξ) < ⊤ := by
  have hC := hA3.measurableSet_C; have hU : MeasurableSet (univ : Set S) := MeasurableSet.univ
  have hg_m : Measurable (fun z ↦ ENNReal.ofReal (g z)) :=
    ENNReal.measurable_ofReal.comp hA3.measurable_g
  have hr_m : Measurable (fun z ↦ ENNReal.ofReal (r z)) :=
    ENNReal.measurable_ofReal.comp hA3.measurable_r
  obtain ⟨M, hM⟩ := hA3.bdd_g_on_C; set Kconst : ℝ≥0∞ := ENNReal.ofReal (max M 0 + m * b)
  set preU := preHitOn P hC hU; set blkU := blockOccOn P hU m; set hitU := hitCOn P hC hU
  set resU := mStepResidualOn ((killedKernel P hU) ^ m : Kernel S S) hC lam φ hmin_univ
  have hblock_bound : ∀ η : Measure S, η Cᶜ = 0 →
      ∫⁻ y, ENNReal.ofReal (r y) ∂(blkU ∘ₘ η) + ∫⁻ y, ENNReal.ofReal (g y) ∂(resU ∘ₘ η) ≤
        Kconst * η univ := fun η hηC ↦ by
    have hblk_r : ∫⁻ y, ENNReal.ofReal (r y) ∂(blkU ∘ₘ η) =
        ∫⁻ x, (∑ j ∈ Finset.range m, ∫⁻ y, ENNReal.ofReal (r y) ∂((P ^ j : Kernel S S) x)) ∂η := by
      dsimp only [blkU]
      have hsum : ∀ n : ℕ, ∫⁻ x, (∑ j ∈ Finset.range n,
          ∫⁻ y, ENNReal.ofReal (r y) ∂((P ^ j : Kernel S S) x)) ∂η =
          ∑ j ∈ Finset.range n, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (r y) ∂((P ^ j : Kernel S S) x) ∂η :=
        Nat.rec (by simp) fun k ih ↦ by
          simp_rw [Finset.sum_range_succ]; rw [lintegral_add_right _ hr_m.lintegral_kernel, ih]
      rw [blockOccOn, kernel_sum_comp_measure, lintegral_sum_measure, tsum_fintype,
        Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
          ∫⁻ y, ENNReal.ofReal (r y) ∂(((killedKernel P hU) ^ j : Kernel S S) ∘ₘ η)), hsum m]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [killedKernel_univ, Measure.lintegral_bind (P ^ j).aemeasurable hr_m.aemeasurable]
    have hres_g : ∫⁻ y, ENNReal.ofReal (g y) ∂(resU ∘ₘ η) ≤
        ∫⁻ x, (∫⁻ y, ENNReal.ofReal (g y) ∂((P ^ m : Kernel S S) x)) ∂η := by
      rw [Measure.lintegral_bind resU.aemeasurable hg_m.aemeasurable]
      exact lintegral_mono fun x ↦ (lintegral_mono' (mStepResidualOn_le _ hC hmin_univ x)
        le_rfl).trans_eq (by rw [killedKernel_univ])
    have hres_η : η.restrict C = η := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hηC)
    calc _ ≤ ∫⁻ x in C, ((∑ j ∈ Finset.range m,
            ∫⁻ y, ENNReal.ofReal (r y) ∂((P ^ j : Kernel S S) x)) +
            ∫⁻ y, ENNReal.ofReal (g y) ∂((P ^ m : Kernel S S) x)) ∂η := by
          rw [hres_η, lintegral_add_left (Finset.measurable_sum _ fun j _ ↦ hr_m.lintegral_kernel),
            ← hblk_r]; gcongr
      _ ≤ ∫⁻ _ in C, Kconst ∂η := setLIntegral_mono' hC fun x hx ↦
          (lintegral_block_drift_le P hA3.measurable_g hA3.nonneg_b hA3.drift m x).trans <| by
            rw [show (m : ℝ≥0∞) * ENNReal.ofReal b = ENNReal.ofReal ((m : ℝ) * b) by
                rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast],
              ← ENNReal.ofReal_add (hA3.nonneg_g x) (mul_nonneg (Nat.cast_nonneg m) hA3.nonneg_b)]
            exact ENNReal.ofReal_le_ofReal (by linarith [hM x hx, le_max_left M 0])
      _ = Kconst * η univ := by rw [lintegral_const, Measure.restrict_apply_univ,
          ← Measure.restrict_apply_univ (s := C), hres_η]
  have hpre_le_g : ∀ x, ∫⁻ y, ENNReal.ofReal (r y) ∂(preU x) ≤ ENNReal.ofReal (g x) := fun x ↦ by
    have hhit_le := lintegral_rewardSumUntil_firstHitTime_le P hC hA3.measurable_g hA3.measurable_r
      (fun y hy ↦ by simpa [hy] using hA3.drift y) x
    rw [lintegral_rewardSumUntil_firstHitTime_eq_tsum P hC hA3.measurable_r (Measure.dirac x)]
      at hhit_le
    rw [← Measure.dirac_bind preU.measurable x, preHitOn_comp_eq_sum P hC hU (Measure.dirac x),
      lintegral_sum_measure]; simpa only [univ_inter] using hhit_le
  have hpre_ξ_lt : ∫⁻ y, ENNReal.ofReal (r y) ∂(preU ∘ₘ ξ) < ⊤ := by
    rw [isRRegular_iff, lintegral_rewardSumUntil_firstHitTime_eq_tsum P hC hA3.measurable_r ξ]
      at hreg
    rw [preHitOn_comp_eq_sum P hC hU ξ, lintegral_sum_measure]; simpa only [univ_inter] using hreg
  set R := cycleResOn P hC hU lam m φ hmin_univ
  set ξk : ℕ → Measure S := fun k ↦ (R ^ k : Kernel S S) ∘ₘ ξ
  set ηk : ℕ → Measure S := fun k ↦ hitU ∘ₘ ξk k
  have hηkC : ∀ k, (ηk k) Cᶜ = 0 := fun k ↦ by
    rw [Measure.bind_apply hC.compl hitU.aemeasurable]; simp [hitU, hitCOn_apply_compl_C]
  have hηk_univ : ∀ k, (ηk k) univ ≤ ENNReal.ofReal (1 - lam) ^ k * ξ univ := fun k ↦ by
    rw [Measure.bind_apply hU hitU.aemeasurable]
    exact ((lintegral_mono (hitCOn_apply_univ_le_one P hC hU (subset_univ C))).trans
      (by simp : ∫⁻ _, (1 : ℝ≥0∞) ∂(ξk k) ≤ (ξk k) univ)).trans
      (cycleResOn_pow_comp_univ_le P hC hU hmin_univ (subset_univ C) hA3.pos_lam.le ξ k)
  have hgeom_lt : (∑' k : ℕ, Kconst * (ENNReal.ofReal (1 - lam) ^ k * ξ univ)) < ⊤ := by
    rw [show (fun k : ℕ ↦ Kconst * (ENNReal.ofReal (1 - lam) ^ k * ξ univ)) =
        fun k : ℕ ↦ (Kconst * ξ univ) * ENNReal.ofReal (1 - lam) ^ k from funext fun k ↦ by ring,
      ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ξ univ))
      (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_one ▸
        (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by linarith [hA3.pos_lam]))))
  rw [mStepExcursionOn_def, lintegral_sum_measure,
    tsum_congr (fun k : ℕ ↦ show ∫⁻ y, ENNReal.ofReal (r y) ∂(cycleOccOn P hC hU m ∘ₘ ξk k) =
      ∫⁻ y, ENNReal.ofReal (r y) ∂(preU ∘ₘ ξk k) + ∫⁻ y, ENNReal.ofReal (r y) ∂(blkU ∘ₘ ηk k) by
      rw [cycleOccOn_def, kernel_add_comp_measure, ← Measure.comp_assoc, lintegral_add_measure]),
    tsum_add, tsum_zero_add,
    show ξk 0 = ξ by change (R ^ 0 : Kernel S S) ∘ₘ ξ = ξ; simp [pow_zero, Kernel.one_def]]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hpre_ξ_lt, lt_of_le_of_lt (tsum_le_tsum
    fun j ↦ ?_) hgeom_lt⟩, lt_of_le_of_lt (tsum_le_tsum fun k ↦
      (le_self_add.trans (hblock_bound (ηk k) (hηkC k))).trans
        (mul_le_mul' le_rfl (hηk_univ k))) hgeom_lt⟩
  rw [Measure.lintegral_bind preU.aemeasurable hr_m.aemeasurable]
  exact ((lintegral_mono hpre_le_g).trans ((show ξk (j + 1) = resU ∘ₘ ηk j by
    simp only [ξk, ηk, R, resU, hitU, kernel_pow_succ_eq', ← Measure.comp_assoc, cycleResOn_def]) ▸
      le_add_self.trans (hblock_bound (ηk j) (hηkC j)))).trans (mul_le_mul' le_rfl (hηk_univ j))

/-! ### Step 7: Accessibility of $C$ under $P_n$ and Theorem 3 -/

private lemma exists_pow_truncAugKernel_pos (P : Kernel S S) [IsMarkovKernel P]
    {C A : Set S} (hC : MeasurableSet C) (hA : MeasurableSet A) (hCA : C ⊆ A)
    (ν : Measure S) [IsProbabilityMeasure ν]
    (hhit : ∀ y : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac y) P, firstHitTime C ω < ⊤)
    (hν_hit : 0 < (hitCOn P hC hA ∘ₘ ν) C) (x : S) :
    ∃ k : ℕ, 0 < ((truncAugKernel P hA ν) ^ k : Kernel S S) x C := by
  have := isMarkovKernel_truncAugKernel P hA ν; have hD := hA.inter hC.compl
  set Pn := truncAugKernel P hA ν; set Q := killedKernel P hD
  have hQ_le : ∀ y, Q y ≤ Pn y := fun y ↦
    (killedKernel_mono P hD hA inter_subset_left y).trans (killedKernel_le_truncAugKernel P hA ν y)
  have hPC_le : ∀ y, P y C ≤ Pn y C := fun y ↦ by
    rw [truncAugKernel_apply P hA ν y hC, inter_eq_left.mpr hCA]; exact le_self_add
  have hν_reach : ∃ k₂ : ℕ, 0 < ((Pn ^ k₂ : Kernel S S) ∘ₘ ν) C := by
    have hsplit : (hitCOn P hC hA ∘ₘ ν) C =
        ν C + ∑' j : ℕ, ∫⁻ y, P y C ∂((Q ^ j : Kernel S S) ∘ₘ (ν.restrict (A ∩ Cᶜ))) := by
      rw [hitCOn_comp_eq P hC hA hCA ν, add_apply, Measure.restrict_apply hC, inter_self,
        preHitOn_comp_eq_sum P hC hA ν, kernel_comp_measure_sum, Measure.sum_apply _ hC]
      congr 1; exact tsum_congr fun j ↦ by
        rw [Measure.bind_apply hC (P.restrict hC).aemeasurable]
        exact lintegral_congr fun y ↦ by rw [Kernel.restrict_apply' P hC y hC, inter_self]
    rcases add_pos_or (hsplit ▸ hν_hit) with hposC | hposS
    · exact ⟨0, by simpa [pow_zero, Kernel.one_def] using hposC⟩
    · obtain ⟨j, hj⟩ := exists_pos_of_tsum_pos hposS; refine ⟨j + 1, lt_of_lt_of_le hj ?_⟩
      rw [kernel_pow_succ_eq', ← Measure.comp_assoc, Measure.bind_apply hC Pn.aemeasurable]
      exact lintegral_mono' (kernel_pow_comp_mono hQ_le Measure.restrict_le_self j) hPC_le
  obtain ⟨k₂, hk₂⟩ := hν_reach
  have hsmul_pos : ∀ {c : ℝ≥0∞} {μ : Measure S}, 0 < c → c • ν ≤ μ →
      0 < ∫⁻ z, ((Pn ^ k₂ : Kernel S S) z) C ∂μ := fun {c μ} hc hle ↦
    (ENNReal.mul_pos hc.ne' hk₂.ne').trans_le <| by
      rw [← smul_eq_mul, Measure.bind_apply hC (Pn ^ k₂).aemeasurable, ← lintegral_smul_measure]
      exact lintegral_mono' hle le_rfl
  have hreach_A : ∀ y ∈ A, ∃ k : ℕ, 0 < ((Pn ^ k : Kernel S S) y) C := fun y hyA ↦ by
    by_cases hyC : y ∈ C
    · exact ⟨0, by rw [pow_zero, Kernel.one_def, Kernel.id_apply, Measure.dirac_apply' _ hC,
        indicator_of_mem hyC]; exact zero_lt_one⟩
    · rcases add_pos_or ((hitCOn_add_exit_eq_one P hC hA hCA hhit hyA).symm ▸ zero_lt_one) with
        hhit_pos | hexit_pos
      · rw [hitCOn_apply_of_mem_diff P hC hA hyA hyC, Kernel.comp_apply' _ _ _ MeasurableSet.univ,
          preHitOn_apply_of_mem P hC hA hyA hyC, lintegral_sum_measure] at hhit_pos
        simp_rw [Kernel.restrict_apply' P hC _ MeasurableSet.univ, univ_inter] at hhit_pos
        obtain ⟨j, hj⟩ := exists_pos_of_tsum_pos hhit_pos; refine ⟨j + 1, lt_of_lt_of_le hj ?_⟩
        rw [kernel_pow_succ_eq', Kernel.comp_apply' _ _ _ hC]
        exact lintegral_mono' (kernel_pow_mono hQ_le j y) hPC_le
      · rw [preHitOn_apply_of_mem P hC hA hyA hyC, lintegral_sum_measure] at hexit_pos
        obtain ⟨j, hj⟩ := exists_pos_of_tsum_pos hexit_pos; refine ⟨k₂ + (j + 1), ?_⟩
        rw [kernel_pow_add_eq, Kernel.comp_apply' _ _ _ hC, kernel_pow_succ_eq', Kernel.comp_apply]
        exact hsmul_pos hj <| Measure.le_iff.mpr fun E hE ↦ by
          rw [smul_apply, smul_eq_mul, Measure.bind_apply hE Pn.aemeasurable,
            ← lintegral_mul_const _ (P.measurable_coe hA.compl)]
          exact lintegral_mono' (kernel_pow_mono hQ_le j y) fun z ↦ by
            rw [truncAugKernel_apply P hA ν z hE]; exact le_add_self
  by_cases hxA : x ∈ A
  · exact hreach_A x hxA
  · have hpos_sum : 0 < ∑' k : ℕ, ((Pn ^ (k + 1) : Kernel S S) x) C := by
      rcases add_pos_or (by rw [measure_add_measure_compl hA, measure_univ]; exact zero_lt_one :
          0 < P x A + P x Aᶜ) with hPA | hPAc
      · rw [show (∑' k : ℕ, ((Pn ^ (k + 1) : Kernel S S) x) C) =
            ∫⁻ y, (∑' k : ℕ, ((Pn ^ k : Kernel S S) y) C) ∂(Pn x) by
          rw [lintegral_tsum fun k ↦ ((Pn ^ k : Kernel S S).measurable_coe hC).aemeasurable]
          exact tsum_congr fun k ↦ by rw [kernel_pow_succ_eq, Kernel.comp_apply' _ _ _ hC]]
        have hPnA : 0 < Pn x A := by
          rw [truncAugKernel_apply P hA ν x hA, inter_self]; exact lt_of_lt_of_le hPA le_self_add
        refine lt_of_lt_of_le ?_ (setLIntegral_le_lintegral A _)
        by_contra h0; push Not at h0
        have hae := (lintegral_eq_zero_iff (Measurable.tsum fun k ↦
          (Pn ^ k : Kernel S S).measurable_coe hC)).mp (le_antisymm h0 zero_le)
        rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' hA] at hae
        simp only [Pi.zero_apply] at hae
        rw [inter_eq_right.mpr fun y hy ↦ let ⟨k, hk⟩ := hreach_A y hy
          (lt_of_lt_of_le hk (le_tsum (fun j ↦ ((Pn ^ j : Kernel S S) y) C) k)).ne'] at hae
        exact hPnA.ne' hae
      · refine lt_of_lt_of_le ?_ (le_tsum (fun k ↦ ((Pn ^ (k + 1) : Kernel S S) x) C) k₂)
        rw [kernel_pow_succ_eq, Kernel.comp_apply' _ _ _ hC]
        exact hsmul_pos hPAc <| Measure.le_iff.mpr fun E hE ↦ by
          rw [smul_apply, smul_eq_mul, truncAugKernel_apply P hA ν x hE]; exact le_add_self
    obtain ⟨k, hk⟩ := exists_pos_of_tsum_pos hpos_sum; exact ⟨k + 1, hk⟩

/-- **Theorem 3** (`thm::m-step-minorization-convergence`, lines 338--343 of `arXiv:2206.11738`):
Under Assumptions A2 (`IsRRegular P C r ν`) and A3 (`MStepMinorizationLyapunov`), $P$ has a
unique stationary probability distribution $\pi$, and for all sufficiently large $n$, the
truncated-augmented chain $P_n = \mathrm{truncAugKernel}\,P\,(hA_n)\,\nu$ has a unique stationary
probability distribution $\pi_n$ satisfying $\Vert\pi_n - \pi\Vert_r \to 0$ as $n \to \infty$. -/
theorem theorem_3_m_step_minorization_convergence (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} {A : ℕ → Set S} {g r : S → ℝ} {lam b : ℝ} {m : ℕ} {φ ν : Measure S}
    (hA : IsTruncationSeq C A) (hA3 : MStepMinorizationLyapunov P (A 0) C g r lam b m φ)
    [IsProbabilityMeasure ν] (hνA0 : ν (A 0)ᶜ = 0) (hreg : IsRRegular P C r ν) :
    ∃ π : Measure S,
      IsProbabilityMeasure π ∧ P.Invariant π ∧
      (∀ π' : Measure S, IsProbabilityMeasure π' → P.Invariant π' → π' = π) ∧
      ∃ (N : ℕ) (π_n : ℕ → Measure S),
        (∀ n ≥ N,
          IsProbabilityMeasure (π_n n) ∧
          (truncAugKernel P (hA.measurableSet n) ν).Invariant (π_n n) ∧
          (∀ π' : Measure S, IsProbabilityMeasure π' →
            (truncAugKernel P (hA.measurableSet n) ν).Invariant π' → π' = π_n n)) ∧
        Tendsto (fun n ↦ weightedTVDist r (π_n n) π) atTop (𝓝 0) := by
  have hC := hA3.measurableSet_C; have := hA3.prob_φ
  have hU : MeasurableSet (univ : Set S) := MeasurableSet.univ; have hAn := hA.measurableSet
  have hmin_of : ∀ {E : Set S} (hE : MeasurableSet E), A 0 ⊆ E →
      IsSmallSetDoeblinMinorized ((killedKernel P hE) ^ m : Kernel S S) C lam φ := fun hE hsub ↦
    isSmallSetDoeblinMinorized_iff.mpr ⟨hA3.pos_lam.le, hA3.prob_φ, fun x hx B hB ↦
      (hA3.minorization.le_apply hx hB).trans
        (kernel_pow_mono (killedKernel_mono P hA3.measurableSet_A₁ hE hsub) m x B)⟩
  have hmin_seq := fun n ↦ hmin_of (hAn n) (hA.mono (Nat.zero_le n))
  have hmin_univ := hmin_of hU (subset_univ _)
  have hminP : IsSmallSetDoeblinMinorized (P ^ m : Kernel S S) C lam φ := by
    rwa [killedKernel_univ] at hmin_univ
  have hhit : ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P, firstHitTime C ω < ⊤ :=
    firstHitTime_lt_top_ae_of_drift P hC hA3.measurable_g hA3.measurable_r hA3.one_le_r
      fun x hx ↦ by simpa [hx] using hA3.drift x
  have hfin_of_r : ∀ {ξ : Measure S}, ∫⁻ x, ENNReal.ofReal (r x) ∂ξ < ⊤ → ξ univ < ⊤ :=
    fun {ξ} hξ ↦ lt_of_le_of_lt ((by simp : ξ univ = ∫⁻ _, (1 : ℝ≥0∞) ∂ξ) ▸
      lintegral_mono fun x ↦ ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (hA3.one_le_r x)) hξ
  set μ := mStepExcursionOn P hC hU lam m φ hmin_univ φ
  set μ_ν := mStepExcursionOn P hC hU lam m φ hmin_univ ν
  have hμ_r : ∫⁻ x, ENNReal.ofReal (r x) ∂μ < ⊤ :=
    lintegral_mStepExcursionOn_univ_lt_top P hA3 hmin_univ (by
      rw [isRRegular_iff, lintegral_rewardSumUntil_firstHitTime_eq_tsum P hC hA3.measurable_r φ]
      simp [Measure.restrict_eq_zero.mpr hA3.support_φ])
  have hμν_r : ∫⁻ x, ENNReal.ofReal (r x) ∂μ_ν < ⊤ :=
    lintegral_mStepExcursionOn_univ_lt_top P hA3 hmin_univ hreg
  have hμ_pos : 0 < μ univ := lt_of_lt_of_le (zero_lt_one.trans_eq measure_univ.symm)
    (le_mStepExcursionOn_of_support_C P hC hU hmin_univ (subset_univ C) hA3.pos_m
      hA3.support_φ univ)
  have hμ_inv : P.Invariant μ := by
    have hbal := truncAugKernel_comp_mStepExcursionOn_add P hC hU hmin_univ (subset_univ C)
      hA3.pos_lam hA3.pos_m ν (by simp : φ univᶜ = 0) (measure_lt_top φ univ)
    have hmass := mStepRegenProbOn_add_exitProbOn P hC hU hmin_univ (subset_univ C)
      hA3.pos_lam hA3.pos_m hhit (by simp : φ univᶜ = 0) (measure_lt_top φ univ)
    have hexit0 : mStepExitProbOn P hC hU lam m φ hmin_univ φ = 0 := by
      rw [mStepExitProbOn_def]; simp
    rw [hexit0, add_zero, measure_univ] at hmass
    rw [truncAugKernel_univ, hmass, hexit0, one_smul, zero_smul, add_zero] at hbal
    rw [Kernel.Invariant]; ext B hB; refine (ENNReal.add_left_inj (measure_ne_top φ B)).mp ?_
    simpa only [add_apply] using congrArg (fun m' : Measure S ↦ m' B) hbal
  set π : Measure S := (μ univ)⁻¹ • μ
  have hπ_prob : IsProbabilityMeasure π := ⟨by
    simpa only [π, smul_apply, smul_eq_mul] using
      ENNReal.inv_mul_cancel hμ_pos.ne' (hfin_of_r hμ_r).ne⟩
  have hπ_inv : P.Invariant π := by rw [Kernel.Invariant, Measure.comp_smul, hμ_inv.def]
  set μ₁ := fun n ↦ mStepExcursionOn P hC (hAn n) lam m φ (hmin_seq n) φ
  set μν_n := fun n ↦ mStepExcursionOn P hC (hAn n) lam m φ (hmin_seq n) ν
  set p_φ := fun n ↦ mStepRegenProbOn P hC (hAn n) lam m φ (hmin_seq n) φ
  set q_φ := fun n ↦ mStepExitProbOn P hC (hAn n) lam m φ (hmin_seq n) φ
  set p_ν := fun n ↦ mStepRegenProbOn P hC (hAn n) lam m φ (hmin_seq n) ν
  set q_ν := fun n ↦ mStepExitProbOn P hC (hAn n) lam m φ (hmin_seq n) ν
  have hφAn : ∀ n, φ (A n)ᶜ = 0 := fun n ↦
    measure_mono_null (compl_subset_compl.mpr (hA.subset n)) hA3.support_φ
  have hνAn : ∀ n, ν (A n)ᶜ = 0 := fun n ↦
    measure_mono_null (compl_subset_compl.mpr (hA.mono (Nat.zero_le n))) hνA0
  have hpq_φ : ∀ n, p_φ n + q_φ n = 1 := fun n ↦ by
    simpa [measure_univ] using mStepRegenProbOn_add_exitProbOn P hC (hAn n) (hmin_seq n)
      (hA.subset n) hA3.pos_lam hA3.pos_m hhit (hφAn n) (measure_lt_top φ univ)
  have hpq_ν : ∀ n, p_ν n + q_ν n = 1 := fun n ↦ by
    simpa [measure_univ] using mStepRegenProbOn_add_exitProbOn P hC (hAn n) (hmin_seq n)
      (hA.subset n) hA3.pos_lam hA3.pos_m hhit (hνAn n) (measure_lt_top ν univ)
  have hp_tend : ∀ (ξ : Measure S), IsProbabilityMeasure ξ →
      Tendsto (fun n ↦ mStepRegenProbOn P hC (hAn n) lam m φ (hmin_seq n) ξ) atTop (𝓝 1) :=
    fun ξ _ ↦ by
      have hsup : (⨆ n, mStepRegenProbOn P hC (hAn n) lam m φ (hmin_seq n) ξ) = 1 := by
        rw [iSup_mStepRegenProbOn_eq P hC hA hmin_seq hmin_univ ξ]
        have hmass := mStepRegenProbOn_add_exitProbOn P hC hU hmin_univ (subset_univ C)
          hA3.pos_lam hA3.pos_m hhit (by simp) (measure_lt_top ξ univ)
        rw [show mStepExitProbOn P hC hU lam m φ hmin_univ ξ = 0 by
          rw [mStepExitProbOn_def]; simp, add_zero, measure_univ] at hmass; exact hmass
      rw [← hsup]; exact tendsto_atTop_iSup (monotone_nat_of_le_succ fun n ↦
        mStepRegenProbOn_mono P hC _ _ _ _ (hA.subset n) (hA.mono (Nat.le_succ n)) ξ)
  have hp_ν_tend : Tendsto p_ν atTop (𝓝 1) := hp_tend ν inferInstance
  have hq_φ_tend : Tendsto q_φ atTop (𝓝 0) := by
    rw [show q_φ = fun n ↦ 1 - p_φ n from funext fun n ↦ by
      have hp_le : p_φ n ≤ 1 := (hpq_φ n) ▸ le_self_add
      exact (ENNReal.add_right_inj (ne_top_of_le_ne_top ENNReal.one_ne_top hp_le)).mp
        ((hpq_φ n).trans (add_tsub_cancel_of_le hp_le).symm)]
    simpa [tsub_self] using ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞)))
      (hp_tend φ hA3.prob_φ) (Or.inl ENNReal.one_ne_top)
  have hhit_ν_tend : Tendsto (fun n ↦ (hitCOn P hC (hAn n) ∘ₘ ν) C) atTop (𝓝 1) := by
    rw [show (1 : ℝ≥0∞) = ⨆ n, (hitCOn P hC (hAn n) ∘ₘ ν) C by
      simp_rw [Measure.bind_apply hC (hitCOn P hC _).aemeasurable]
      rw [← lintegral_iSup (fun n ↦ (hitCOn P hC (hAn n)).measurable_coe hC)
        (monotone_nat_of_le_succ fun n x ↦
          hitCOn_mono P hC _ _ (hA.subset n) (hA.mono (Nat.le_succ n)) x C)]
      symm; simp [fun x ↦ show (⨆ n, hitCOn P hC (hAn n) x C) = 1 by
        rw [iSup_hitCOn_apply_eq P hC hA x hC]
        have hadd := measure_add_measure_compl (μ := hitCOn P hC hU x) hC
        rw [hitCOn_apply_compl_C P hC hU x, add_zero] at hadd
        have htot := hitCOn_add_exit_eq_one P hC hU (subset_univ C) hhit (mem_univ x)
        rw [compl_univ] at htot; rw [hadd]; simpa using htot]]
    refine tendsto_atTop_iSup (monotone_nat_of_le_succ fun n ↦ ?_)
    simp_rw [Measure.bind_apply hC (hitCOn P hC _).aemeasurable]
    exact lintegral_mono fun x ↦ hitCOn_mono P hC _ _ (hA.subset n) (hA.mono (Nat.le_succ n)) x C
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hhit_ν_tend.eventually (Ioi_mem_nhds zero_lt_one)).and
    (hp_ν_tend.eventually (Ioi_mem_nhds zero_lt_one)))
  set c_n : ℕ → ℝ≥0∞ := fun n ↦ q_φ n / p_ν n
  set μ₂ : ℕ → Measure S := fun n ↦ c_n n • μν_n n
  set π_n : ℕ → Measure S := fun n ↦ ((μ₁ n + μ₂ n) univ)⁻¹ • (μ₁ n + μ₂ n)
  have hμ₁_le : ∀ n, μ₁ n ≤ μ := fun n ↦
    mStepExcursionOn_mono P hC (hAn n) hU (hmin_seq n) hmin_univ (hA.subset n) (subset_univ _) φ
  have hμν_le : ∀ n, μν_n n ≤ μ_ν := fun n ↦
    mStepExcursionOn_mono P hC (hAn n) hU (hmin_seq n) hmin_univ (hA.subset n) (subset_univ _) ν
  have hμ₁_pos : ∀ n, 0 < μ₁ n univ := fun n ↦
    lt_of_lt_of_le (zero_lt_one.trans_eq measure_univ.symm) (le_mStepExcursionOn_of_support_C P hC
      (hAn n) (hmin_seq n) (hA.subset n) hA3.pos_m hA3.support_φ univ)
  have hμ₁_mono : ∀ n, μ₁ n ≤ μ₁ (n + 1) := fun n ↦ mStepExcursionOn_mono P hC _ _
    (hmin_seq n) (hmin_seq (n + 1)) (hA.subset n) (hA.mono (Nat.le_succ n)) φ
  have hμ₁_sup : ∀ ⦃B : Set S⦄, MeasurableSet B → (⨆ n, μ₁ n B) = μ B := fun B hB ↦
    iSup_mStepExcursionOn_apply_eq P hC hA hmin_seq hmin_univ φ hB
  refine ⟨π, hπ_prob, hπ_inv, fun _ _ hπ'_inv ↦ eq_of_invariant_of_mStepMinorized P hC hA3.pos_lam
    hminP (exists_pow_apply_pos_of_hit_ae P hC hhit) hπ'_inv hπ_inv, N, π_n, ?_, ?_⟩
  · intro n hn; obtain ⟨hn_hit, hn_pν⟩ := hN n hn
    have := isMarkovKernel_truncAugKernel P (hAn n) ν; set Pn := truncAugKernel P (hAn n) ν
    have hc_lt_top : c_n n < ⊤ := ENNReal.div_lt_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top ((hpq_φ n) ▸ le_add_self)) hn_pν.ne'
    have hμ_n_pos : 0 < (μ₁ n + μ₂ n) univ := by
      rw [add_apply]; exact lt_of_lt_of_le (hμ₁_pos n) le_self_add
    have hμ_n_fin : (μ₁ n + μ₂ n) univ < ⊤ := by
      rw [add_apply]
      exact ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt (hμ₁_le n univ) (hfin_of_r hμ_r), by
        simpa only [μ₂, smul_apply, smul_eq_mul] using
          ENNReal.mul_lt_top hc_lt_top (lt_of_le_of_lt (hμν_le n univ) (hfin_of_r hμν_r))⟩
    have hπn_prob : IsProbabilityMeasure (π_n n) := ⟨by
      simpa only [π_n, smul_apply, smul_eq_mul] using
        ENNReal.inv_mul_cancel hμ_n_pos.ne' hμ_n_fin.ne⟩
    have hμ_n_inv : Pn.Invariant (μ₁ n + μ₂ n) := by
      have hc_pν : c_n n * p_ν n = q_φ n := ENNReal.div_mul_cancel hn_pν.ne'
        (ne_top_of_le_ne_top ENNReal.one_ne_top ((hpq_ν n) ▸ le_self_add))
      rw [Kernel.Invariant]; ext B hB
      refine (ENNReal.add_left_inj (ENNReal.add_lt_top.mpr ⟨measure_lt_top φ B,
        ENNReal.mul_lt_top hc_lt_top (measure_lt_top ν B)⟩).ne).mp ?_
      have h1 := congrArg (fun m' : Measure S ↦ m' B) (truncAugKernel_comp_mStepExcursionOn_add P
        hC (hAn n) (hmin_seq n) (hA.subset n) hA3.pos_lam hA3.pos_m ν (hφAn n)
        (measure_lt_top φ univ))
      have h2 := congrArg (fun m' : Measure S ↦ m' B) (truncAugKernel_comp_mStepExcursionOn_add P
        hC (hAn n) (hmin_seq n) (hA.subset n) hA3.pos_lam hA3.pos_m ν (hνAn n)
        (measure_lt_top ν univ))
      simp only [add_apply, smul_apply, smul_eq_mul] at h1 h2
      rw [Measure.comp_add, Measure.comp_smul, add_apply, add_apply, smul_apply, smul_eq_mul,
        smul_apply, smul_eq_mul]
      calc (Pn ∘ₘ μ₁ n) B + c_n n * (Pn ∘ₘ μν_n n) B + (φ B + c_n n * ν B)
          = ((Pn ∘ₘ μ₁ n) B + φ B) + c_n n * ((Pn ∘ₘ μν_n n) B + ν B) := by ring
        _ = (μ₁ n B + c_n n * μν_n n B) +
            ((p_φ n + c_n n * p_ν n) * φ B + (q_φ n + c_n n * q_ν n) * ν B) := by rw [h1, h2]; ring
        _ = (μ₁ n B + c_n n * μν_n n B) + (φ B + c_n n * ν B) := by
            rw [show p_φ n + c_n n * p_ν n = 1 by rw [hc_pν, hpq_φ n],
              show q_φ n + c_n n * q_ν n = c_n n by rw [← hc_pν, ← mul_add, hpq_ν n, mul_one],
              one_mul]
    have hπn_inv : Pn.Invariant (π_n n) := by rw [Kernel.Invariant, Measure.comp_smul, hμ_n_inv.def]
    have hmin_Pn : IsSmallSetDoeblinMinorized (Pn ^ m : Kernel S S) C lam φ :=
      isSmallSetDoeblinMinorized_iff.mpr ⟨hA3.pos_lam.le, hA3.prob_φ, fun x hx B hB ↦
        ((hmin_seq n).le_apply hx hB).trans
          (kernel_pow_mono (killedKernel_le_truncAugKernel P (hAn n) ν) m x B)⟩
    exact ⟨hπn_prob, hπn_inv, fun _ _ hπ'_inv ↦ eq_of_invariant_of_mStepMinorized Pn hC hA3.pos_lam
      hmin_Pn (exists_pow_truncAugKernel_pos P hC (hAn n) (hA.subset n) ν hhit hn_hit)
      hπ'_inv hπn_inv⟩
  · refine tendsto_weightedTVDist_ratio_add hA3.measurable_r hA3.one_le_r hμ₁_le
      (Eventually.of_forall hμ₁_pos) hμ_r ?_ ?_ ?_
    · obtain ⟨x₀, _⟩ := hA3.nonempty_C
      have hsup : (⨆ n, ∫⁻ x, ENNReal.ofReal (r x) ∂(μ₁ n)) = ∫⁻ x, ENNReal.ofReal (r x) ∂μ :=
        iSup_lintegral_kernel_eq (Kseq := fun n ↦ Kernel.const S (μ₁ n)) (K := Kernel.const S μ)
          (fun n _ ↦ hμ₁_mono n) (fun _ B hB ↦ hμ₁_sup hB) x₀
          (ENNReal.measurable_ofReal.comp hA3.measurable_r)
      rw [← hsup]
      exact tendsto_atTop_iSup (monotone_nat_of_le_succ fun n ↦ lintegral_mono' (hμ₁_mono n) le_rfl)
    · rw [← hμ₁_sup hU]
      exact tendsto_atTop_iSup (monotone_nat_of_le_succ fun n ↦ hμ₁_mono n univ)
    · have hc_tend : Tendsto c_n atTop (𝓝 0) := by
        simpa [zero_div] using ENNReal.Tendsto.div hq_φ_tend (Or.inr one_ne_zero)
          hp_ν_tend (Or.inl ENNReal.one_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [zero_mul] using ENNReal.Tendsto.mul_const hc_tend (Or.inr hμν_r.ne))
        (fun _ ↦ zero_le) fun n ↦ by
          simpa only [μ₂, lintegral_smul_measure, smul_eq_mul] using
            mul_le_mul' le_rfl (lintegral_mono' (hμν_le n) le_rfl)

end Papers.arxiv_2206_11738
