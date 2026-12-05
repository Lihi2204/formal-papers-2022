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

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Papers.arxiv_2206_11738.Defs

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Kernel Power Monotonicity, Path-Space Bridge, and Lyapunov Hitting-Time Bounds

Core discrete-time operator monotonicity, path-space hitting-time bridge, Lyapunov drift
bounds (eqs. (2.1a)--(2.1b)), and Remarks 2--4 for `arXiv:2206.11738`.

## Main declarations

- `Papers.arxiv_2206_11738.kernel_pow_mono`,
  `Papers.arxiv_2206_11738.iSup_kernel_pow_apply_eq`: Monotonicity and monotone convergence
  of sub-Markov kernel powers.
- `Papers.arxiv_2206_11738.killedKernel_pow_apply_eq_markovChainLaw`: Exact path-space identity
  $(P_A^k)(x, B) = P_x(X_k \in B, T_A > k)$ for $x \in A$.
- `Papers.arxiv_2206_11738.lintegral_rewardSumUntil_firstHitTime_le`: Eq. (2.1a),
  $E_x \sum_{j=0}^{T(C)-1} r(X_j) \le g(x)$ (valid for any non-negative measurable $r$).
- `Papers.arxiv_2206_11738.lintegral_rewardSumUntil_firstReturnTime_le`: Eq. (2.1b),
  $E_x \sum_{j=0}^{S(C)-1} r(X_j) \le b + M$ for $x \in C$.
- `Papers.arxiv_2206_11738.remark_2_minorization_iff_rnDeriv`,
  `Papers.arxiv_2206_11738.remark_2_minorization_iff_exists_density`,
  `Papers.arxiv_2206_11738.remark_2_minorization_of_density`: Remark 2 (Lebesgue decomposition
  and transition-density lower-bound characterization of strong minorization).
- `Papers.arxiv_2206_11738.isRRegular_dirac`,
  `Papers.arxiv_2206_11738.isRRegular_of_lintegral_g_lt_top`: Remarks 3 and 4.
- `Papers.arxiv_2206_11738.firstHitTime_lt_top_ae_of_drift`,
  `Papers.arxiv_2206_11738.tendsto_killedKernel_compl_pow_univ_zero`,
  `Papers.arxiv_2206_11738.exists_pow_apply_pos_of_hit_ae`: Almost-sure hitting and
  accessibility of $C$.
-/

public section

namespace Papers.arxiv_2206_11738

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

universe u

variable {S : Type u} [MeasurableSpace S]

/-! ### Monotonicity and Monotone Convergence for Kernel Powers -/

/-- Helper rewriting `K ^ (k + 1)` as `(K ^ k) ∘ₖ K`. -/
theorem kernel_pow_succ_eq (K : Kernel S S) (k : ℕ) :
    (K ^ (k + 1) : Kernel S S) = (K ^ k : Kernel S S) ∘ₖ K := by rfl

/-- Helper rewriting `K ^ (k + 1)` as `K ∘ₖ (K ^ k)`. -/
theorem kernel_pow_succ_eq' (K : Kernel S S) (k : ℕ) :
    (K ^ (k + 1) : Kernel S S) = K ∘ₖ (K ^ k : Kernel S S) := pow_succ' K k

/-- Helper rewriting `K ^ (m + n)` as `(K ^ m) ∘ₖ (K ^ n)`. -/
theorem kernel_pow_add_eq (K : Kernel S S) (m n : ℕ) :
    (K ^ (m + n) : Kernel S S) = (K ^ m : Kernel S S) ∘ₖ (K ^ n : Kernel S S) := pow_add K m n

/-- Monotonicity of kernel composition in both arguments. -/
theorem kernel_comp_mono {K₁ K₂ L₁ L₂ : Kernel S S}
    (hK : ∀ x, K₁ x ≤ K₂ x) (hL : ∀ x, L₁ x ≤ L₂ x) (x : S) :
    (L₁ ∘ₖ K₁) x ≤ (L₂ ∘ₖ K₂) x := by
  refine Measure.le_iff.mpr fun B hB ↦ ?_
  rw [Kernel.comp_apply' _ _ _ hB, Kernel.comp_apply' _ _ _ hB]
  exact lintegral_mono' (hK x) fun y ↦ hL y B

/-- Monotonicity of kernel powers `K₁ ^ k ≤ K₂ ^ k`. -/
theorem kernel_pow_mono {K₁ K₂ : Kernel S S}
    (hK : ∀ x, K₁ x ≤ K₂ x) (k : ℕ) (x : S) :
    (K₁ ^ k : Kernel S S) x ≤ (K₂ ^ k : Kernel S S) x := by
  induction k generalizing x with
  | zero => simp [pow_zero]
  | succ k ih =>
    rw [kernel_pow_succ_eq, kernel_pow_succ_eq]
    exact kernel_comp_mono hK ih x

/-- Monotonicity of measure-kernel composition `(K₁ ^ k) ∘ₘ μ₁ ≤ (K₂ ^ k) ∘ₘ μ₂`. -/
theorem kernel_pow_comp_mono {K₁ K₂ : Kernel S S}
    (hK : ∀ x, K₁ x ≤ K₂ x) {μ₁ μ₂ : Measure S} (hμ : μ₁ ≤ μ₂) (k : ℕ) :
    (K₁ ^ k : Kernel S S) ∘ₘ μ₁ ≤ (K₂ ^ k : Kernel S S) ∘ₘ μ₂ := by
  refine Measure.le_iff.mpr fun B hB ↦ ?_
  rw [Measure.bind_apply hB (K₁ ^ k).aemeasurable, Measure.bind_apply hB (K₂ ^ k).aemeasurable]
  exact lintegral_mono' hμ fun x ↦ kernel_pow_mono hK k x B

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

/-- Pointwise supremum convergence of `lintegral` along a monotone sequence of kernels
whose set evaluations converge monotonically to `K`. -/
theorem iSup_lintegral_kernel_eq {Kseq : ℕ → Kernel S S} {K : Kernel S S}
    (hmono : ∀ n x, Kseq n x ≤ Kseq (n + 1) x)
    (hsup : ∀ x ⦃B : Set S⦄, MeasurableSet B → (⨆ n, Kseq n x B) = K x B)
    (x : S) {f : S → ℝ≥0∞} (hf : Measurable f) :
    (⨆ n, ∫⁻ y, f y ∂(Kseq n x)) = ∫⁻ y, f y ∂(K x) := by
  have hmono_fn : Monotone fun n ↦ Kseq n x := monotone_nat_of_le_succ fun n ↦ hmono n x
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ lintegral_mono' (Measure.le_iff.mpr fun B hB ↦ ?_) le_rfl
    rw [← hsup x hB]; exact le_iSup (fun m ↦ Kseq m x B) n
  · have h_simple : ∀ (s : SimpleFunc S ℝ≥0∞),
        ∫⁻ y, s y ∂(K x) ≤ ⨆ n, ∫⁻ y, s y ∂(Kseq n x) := by
      intro s
      rw [SimpleFunc.lintegral_eq_lintegral]
      simp_rw [SimpleFunc.lintegral_eq_lintegral]
      change ∑ c ∈ s.range, c * K x (s ⁻¹' {c}) ≤
        ⨆ n, ∑ c ∈ s.range, c * Kseq n x (s ⁻¹' {c})
      have heq1 : ∑ c ∈ s.range, c * K x (s ⁻¹' {c}) =
          ∑ c ∈ s.range, ⨆ n, c * Kseq n x (s ⁻¹' {c}) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← hsup x (s.measurableSet_fiber c), ENNReal.mul_iSup]
      rw [heq1, finset_sum_iSup_of_monotone]
      intro c _ m n hmn
      dsimp only
      gcongr
      exact hmono_fn hmn
    have heapprox : (fun y ↦ ⨆ m, SimpleFunc.eapprox f m y) = f := by
      funext y; exact SimpleFunc.iSup_eapprox_apply hf y
    conv_lhs => rw [← heapprox]
    rw [lintegral_iSup (fun m ↦ (SimpleFunc.eapprox f m).measurable)
      (SimpleFunc.monotone_eapprox f)]
    refine iSup_le fun m ↦ (h_simple (SimpleFunc.eapprox f m)).trans ?_
    refine iSup_mono fun n ↦ lintegral_mono fun y ↦ ?_
    rw [← SimpleFunc.iSup_eapprox_apply hf y]
    exact le_iSup (fun j ↦ SimpleFunc.eapprox f j y) m

/-- Monotone convergence of kernel powers `(Kseq n) ^ k → K ^ k` when `Kseq n ↑ K`. -/
theorem iSup_kernel_pow_apply_eq {Kseq : ℕ → Kernel S S} {K : Kernel S S}
    (hmono : ∀ n x, Kseq n x ≤ Kseq (n + 1) x)
    (hsup : ∀ x ⦃B : Set S⦄, MeasurableSet B → (⨆ n, Kseq n x B) = K x B)
    (k : ℕ) (x : S) {B : Set S} (hB : MeasurableSet B) :
    (⨆ n, ((Kseq n) ^ k : Kernel S S) x B) = (K ^ k : Kernel S S) x B := by
  induction k generalizing x B with
  | zero => simp [pow_zero]
  | succ k ih =>
    have hK_le : ∀ n y, Kseq n y ≤ K y := fun n y ↦
      Measure.le_iff.mpr fun C hC ↦ by
        rw [← hsup y hC]; exact le_iSup (fun m ↦ Kseq m y C) n
    have hmono_pow : ∀ n y, ((Kseq n) ^ k : Kernel S S) y ≤ ((Kseq (n + 1)) ^ k : Kernel S S) y :=
      fun n y ↦ kernel_pow_mono (hmono n) k y
    refine le_antisymm ?_ ?_
    · refine iSup_le fun n ↦ kernel_pow_mono (hK_le n) (k + 1) x B
    · rw [kernel_pow_succ_eq', Kernel.comp_apply' _ _ _ hB]
      rw [← iSup_lintegral_kernel_eq hmono_pow (fun y C hC ↦ ih y hC) x (K.measurable_coe hB)]
      refine iSup_le fun m ↦ ?_
      have hmeas_n : ∀ n, Measurable fun y ↦ Kseq n y B := fun n ↦ (Kseq n).measurable_coe hB
      have hmono_n : Monotone fun n y ↦ Kseq n y B :=
        monotone_nat_of_le_succ fun n y ↦ hmono n y B
      have hpoint : (fun y ↦ K y B) = fun y ↦ ⨆ n, Kseq n y B := by
        funext y; exact (hsup y hB).symm
      rw [hpoint, lintegral_iSup hmeas_n hmono_n]
      refine iSup_le fun n ↦ ?_
      set N := max m n
      calc ∫⁻ y, Kseq n y B ∂((Kseq m) ^ k : Kernel S S) x
          ≤ ∫⁻ y, Kseq N y B ∂((Kseq N) ^ k : Kernel S S) x := by
            refine lintegral_mono'
              (monotone_nat_of_le_succ (fun j ↦ hmono_pow j x) (le_max_left m n))
              fun y ↦ monotone_nat_of_le_succ (fun j ↦ hmono j y) (le_max_right m n) B
        _ = ((Kseq N) ^ (k + 1) : Kernel S S) x B := by
            rw [kernel_pow_succ_eq', Kernel.comp_apply' _ _ _ hB]
        _ ≤ ⨆ j, ((Kseq j) ^ (k + 1) : Kernel S S) x B :=
            le_iSup (fun j ↦ ((Kseq j) ^ (k + 1) : Kernel S S) x B) N

/-- For a truncation sequence `A n ↑ univ`, `killedKernel P (hA n)` converges monotonically to
`P`. -/
theorem iSup_killedKernel_apply_eq (P : Kernel S S) {C : Set S} {A : ℕ → Set S}
    (hA : IsTruncationSeq C A) (x : S) {B : Set S} (hB : MeasurableSet B) :
    (⨆ n, killedKernel P (hA.measurableSet n) x B) = P x B := by
  have hx_mem : ∃ N, x ∈ A N := by
    have : x ∈ ⋃ n, A n := by rw [hA.iUnion_eq_univ]; trivial
    exact mem_iUnion.mp this
  obtain ⟨N, hN⟩ := hx_mem
  have hmono_set : Monotone fun n ↦ B ∩ A n :=
    fun m n hmn ↦ inter_subset_inter_right B (hA.mono hmn)
  have hunion : (⋃ n, B ∩ A n) = B := by rw [← inter_iUnion, hA.iUnion_eq_univ, inter_univ]
  have htend : Tendsto (fun n ↦ P x (B ∩ A n)) atTop (𝓝 (P x B)) := by
    have h := tendsto_measure_iUnion_atTop (μ := P x) hmono_set
    simpa only [Function.comp_def, hunion] using h
  have hsup_inter : (⨆ n, P x (B ∩ A n)) = P x B :=
    tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ measure_mono (hmono_set hmn)) htend
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ killedKernel_le P (hA.measurableSet n) x B
  · rw [← hsup_inter]
    refine iSup_le fun n ↦ ?_
    set M := max N n
    calc P x (B ∩ A n) ≤ P x (B ∩ A M) :=
          measure_mono (inter_subset_inter_right B (hA.mono (le_max_right N n)))
      _ = killedKernel P (hA.measurableSet M) x B := by
          rw [killedKernel_apply_of_mem P (hA.measurableSet M) (hA.mono (le_max_left N n) hN),
            Measure.restrict_apply hB]
      _ ≤ ⨆ j, killedKernel P (hA.measurableSet j) x B :=
          le_iSup (fun j ↦ killedKernel P (hA.measurableSet j) x B) M

/-- For a truncation sequence `A n ↑ univ`, `truncSplitSubKernel P hC (hA n)` converges
monotonically to `splitSubKernel P hC`. -/
theorem iSup_truncSplitSubKernel_apply_eq (P : Kernel S S) {C : Set S} {A : ℕ → Set S}
    (hC : MeasurableSet C) (hA : IsTruncationSeq C A) {lam : ℝ} {φ : Measure S}
    (hmin : IsSmallSetDoeblinMinorized P C lam φ) (x : S) {B : Set S} (hB : MeasurableSet B) :
    (⨆ n, truncSplitSubKernel P hC (hA.measurableSet n) lam φ hmin x B) =
      splitSubKernel P hC lam φ hmin x B := by
  simp_rw [truncSplitSubKernel_def]
  exact iSup_killedKernel_apply_eq (splitSubKernel P hC lam φ hmin) hA x hB

/-! ### Path-Space Bridge for `killedKernel` and Hitting Times -/

private lemma dirac_restrict_of_mem {A : Set S} (hA : MeasurableSet A) {x : S} (hx : x ∈ A) :
    (Measure.dirac x).restrict A = Measure.dirac x := by
  ext B hB
  rw [Measure.restrict_apply hB, Measure.dirac_apply' _ (hB.inter hA), Measure.dirac_apply' _ hB]
  by_cases hxB : x ∈ B <;> simp [hx, hxB]

private lemma dirac_restrict_of_notMem {A : Set S} (hA : MeasurableSet A) {x : S} (hx : x ∉ A) :
    (Measure.dirac x).restrict A = 0 := by
  ext B hB
  rw [Measure.restrict_apply hB, Measure.dirac_apply' _ (hB.inter hA)]
  simp [hx]

/-- Exact path-space law of the `k`-step killed kernel `killedKernel P hA`:
`((killedKernel P hA) ^ k) ∘ₘ (ν.restrict A)` equals the law of `ω k` restricted to
`{ω | k < exitTime A ω}`. -/
theorem killedKernel_pow_comp_apply_eq_markovChainLaw (P : Kernel S S) [IsMarkovKernel P]
    {A : Set S} (hA : MeasurableSet A) (ν : Measure S) [SFinite ν] (k : ℕ)
    {B : Set S} (hB : MeasurableSet B) :
    (((killedKernel P hA) ^ k : Kernel S S) ∘ₘ (ν.restrict A)) B =
      markovChainLaw ν P {ω : ℕ → S | ω k ∈ B ∧ (k : WithTop ℕ) < exitTime A ω} := by
  have := isSFiniteKernel_killedKernel P hA
  induction k generalizing B with
  | zero =>
    rw [pow_zero, Kernel.one_def, Measure.id_comp, Measure.restrict_apply hB]
    have hset : {ω : ℕ → S | ω 0 ∈ B ∧ ((0 : ℕ) : WithTop ℕ) < exitTime A ω} =
        (fun ω : ℕ → S ↦ ω 0) ⁻¹' (B ∩ A) := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff, coe_lt_exitTime_iff, Nat.le_zero,
        forall_eq]
    rw [hset, ← Measure.map_apply (measurable_pi_apply 0) (hB.inter hA),
      markovChainLaw_map_eval_zero]
  | succ k ih =>
    rw [kernel_pow_succ_eq', ← Measure.comp_assoc]
    have hkill_bind : ∀ (μ : Measure S),
        (killedKernel P hA ∘ₘ μ) B = ∫⁻ y in A, P y (B ∩ A) ∂μ := by
      intro μ
      rw [Measure.bind_apply hB (killedKernel P hA).aemeasurable, ← lintegral_indicator hA]
      refine lintegral_congr fun y ↦ ?_
      rw [killedKernel_apply_set P hA y hB]
    rw [hkill_bind]
    have hpref : markovChainLaw ν P
        {ω : ℕ → S | ω (k + 1) ∈ B ∧ ((k + 1 : ℕ) : WithTop ℕ) < exitTime A ω} =
        ∫⁻ ω in {ω : ℕ → S | (k : WithTop ℕ) < exitTime A ω}, P (ω k) (B ∩ A)
          ∂markovChainLaw ν P := by
      set E_k : Set (Fin (k + 1) → S) := {w | ∀ i : Fin (k + 1), w i ∈ A}
      have hE_k : MeasurableSet E_k := by
        have hEq : E_k = ⋂ i : Fin (k + 1), (fun w : Fin (k + 1) → S ↦ w i) ⁻¹' A := by
          ext w; simp [E_k]
        rw [hEq]
        exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) hA
      have hpre : {ω : ℕ → S | ω (k + 1) ∈ B ∧ ((k + 1 : ℕ) : WithTop ℕ) < exitTime A ω} =
          (fun ω : ℕ → S ↦ ((fun i : Fin (k + 1) ↦ ω i.1), ω (k + 1))) ⁻¹' (E_k ×ˢ (B ∩ A)) := by
        ext ω
        simp only [mem_ofPred_eq, mem_preimage, mem_prod, E_k, mem_inter_iff, coe_lt_exitTime_iff]
        constructor
        · rintro ⟨hB', hall⟩
          exact ⟨fun i ↦ hall i.1 (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.2)),
            hB', hall (k + 1) le_rfl⟩
        · rintro ⟨hall, hB', hAk1⟩
          refine ⟨hB', fun i hi ↦ ?_⟩
          rcases lt_or_eq_of_le hi with hlt | rfl
          · exact hall ⟨i, hlt⟩
          · exact hAk1
      have hmeas_pref : Measurable (fun ω : ℕ → S ↦ fun i : Fin (k + 1) ↦ ω i.1) :=
        Measurable.of_eval fun i ↦ measurable_pi_apply i.1
      have hmeas_pair : Measurable (fun ω : ℕ → S ↦
          ((fun i : Fin (k + 1) ↦ ω i.1), ω (k + 1))) :=
        hmeas_pref.prodMk (measurable_pi_apply _)
      rw [hpre, ← Measure.map_apply hmeas_pair (hE_k.prod (hB.inter hA)),
        markovChainLaw_map_prefix_succ_eq_compProd ν P k,
        Measure.compProd_apply (hE_k.prod (hB.inter hA))]
      have hsec : ∀ w : Fin (k + 1) → S,
          (P.comap (fun w' : Fin (k + 1) → S ↦ w' (Fin.last k)) (measurable_pi_apply _) w)
            (Prod.mk w ⁻¹' (E_k ×ˢ (B ∩ A))) =
          E_k.indicator (fun w' ↦ P (w' (Fin.last k)) (B ∩ A)) w := by
        intro w
        by_cases hw : w ∈ E_k
        · simp [hw, Kernel.comap_apply]
        · simp [hw]
      simp_rw [hsec]
      rw [lintegral_map (f := E_k.indicator fun w' ↦ P (w' (Fin.last k)) (B ∩ A))
        (Measurable.indicator ((P.measurable_coe (hB.inter hA)).comp
          (measurable_pi_apply (Fin.last k))) hE_k) hmeas_pref,
        ← lintegral_indicator (measurableSet_coe_lt_exitTime hA k)]
      refine lintegral_congr fun ω ↦ ?_
      have hiff : (fun i : Fin (k + 1) ↦ ω i.1) ∈ E_k ↔ (k : WithTop ℕ) < exitTime A ω := by
        simp only [E_k, mem_ofPred_eq, coe_lt_exitTime_iff]
        exact ⟨fun h i hi ↦ h ⟨i, Nat.lt_succ_of_le hi⟩, fun h i ↦ h i.1 (Nat.le_of_lt_succ i.2)⟩
      by_cases hω : (k : WithTop ℕ) < exitTime A ω
      · simp [hω, hiff.mpr hω]
      · simp [hω, mt hiff.mp hω]
    rw [hpref]
    set μk := ((killedKernel P hA) ^ k : Kernel S S) ∘ₘ (ν.restrict A)
    set ρk := ((markovChainLaw ν P).restrict {ω : ℕ → S | (k : WithTop ℕ) < exitTime A ω}).map
      (fun ω : ℕ → S ↦ ω k)
    have hμk_eq : μk = ρk := by
      ext D hD
      rw [ih hD, Measure.map_apply (measurable_pi_apply k) hD,
        Measure.restrict_apply ((measurable_pi_apply k) hD)]
      rfl
    have hρk_compl : ρk Aᶜ = 0 := by
      rw [Measure.map_apply (measurable_pi_apply k) hA.compl,
        Measure.restrict_apply ((measurable_pi_apply k) hA.compl)]
      have hempty : (fun ω : ℕ → S ↦ ω k) ⁻¹' Aᶜ ∩
          {ω | (k : WithTop ℕ) < exitTime A ω} = ∅ := by
        ext ω; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_ofPred_eq,
          coe_lt_exitTime_iff, mem_empty_iff_false, iff_false, not_and]
        exact fun hnot hall ↦ hnot (hall k le_rfl)
      rw [hempty, measure_empty]
    have hres_eq : μk.restrict A = ρk := by
      rw [hμk_eq]; exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hρk_compl)
    rw [hres_eq, lintegral_map (P.measurable_coe (hB.inter hA)) (measurable_pi_apply k)]

/-- Pointwise path-space law of `killedKernel P hA ^ k` starting from `x ∈ A`. -/
theorem killedKernel_pow_apply_eq_markovChainLaw (P : Kernel S S) [IsMarkovKernel P]
    {A : Set S} (hA : MeasurableSet A) {x : S} (hx : x ∈ A) (k : ℕ)
    {B : Set S} (hB : MeasurableSet B) :
    ((killedKernel P hA) ^ k : Kernel S S) x B =
      markovChainLaw (Measure.dirac x) P
        {ω : ℕ → S | ω k ∈ B ∧ (k : WithTop ℕ) < exitTime A ω} := by
  have h := killedKernel_pow_comp_apply_eq_markovChainLaw P hA (Measure.dirac x) k hB
  rw [dirac_restrict_of_mem hA hx, Measure.dirac_bind ((killedKernel P hA) ^ k).measurable] at h
  exact h

/-- Operator formula for $E_\nu \sum_{j=0}^{T(C)-1} r(X_j)$ via `killedKernel P hC.compl`. -/
theorem lintegral_rewardSumUntil_firstHitTime_eq_tsum (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} (hC : MeasurableSet C) {r : S → ℝ} (hr : Measurable r)
    (ν : Measure S) [SFinite ν] :
    ∫⁻ ω, rewardSumUntil r (firstHitTime C) ω ∂markovChainLaw ν P =
      ∑' k : ℕ, ∫⁻ y, ENNReal.ofReal (r y)
        ∂(((killedKernel P hC.compl) ^ k : Kernel S S) ∘ₘ (ν.restrict Cᶜ)) := by
  have := isSFiniteKernel_killedKernel P hC.compl
  simp_rw [rewardSumUntil_def]
  have hmeas_j : ∀ j : ℕ, AEMeasurable (fun ω : ℕ → S ↦
      {ω' : ℕ → S | (j : WithTop ℕ) < firstHitTime C ω'}.indicator
        (fun ω' ↦ ENNReal.ofReal (r (ω' j))) ω) (markovChainLaw ν P) := fun j ↦
    (Measurable.indicator (ENNReal.measurable_ofReal.comp (hr.comp (measurable_pi_apply j)))
      (measurableSet_coe_lt_firstHitTime hC j)).aemeasurable
  rw [lintegral_tsum hmeas_j]
  refine tsum_congr fun k ↦ ?_
  have hset_eq : {ω : ℕ → S | (k : WithTop ℕ) < firstHitTime C ω} =
      {ω : ℕ → S | (k : WithTop ℕ) < exitTime Cᶜ ω} := by
    ext ω; simp [coe_lt_firstHitTime_iff, coe_lt_exitTime_iff]
  have hmeas_eq : ((killedKernel P hC.compl) ^ k : Kernel S S) ∘ₘ (ν.restrict Cᶜ) =
      ((markovChainLaw ν P).restrict {ω : ℕ → S | (k : WithTop ℕ) < firstHitTime C ω}).map
        (fun ω : ℕ → S ↦ ω k) := by
    ext B hB
    rw [killedKernel_pow_comp_apply_eq_markovChainLaw P hC.compl ν k hB,
      Measure.map_apply (measurable_pi_apply k) hB,
      Measure.restrict_apply ((measurable_pi_apply k) hB), hset_eq]
    rfl
  rw [hmeas_eq,
    lintegral_map (f := fun y ↦ ENNReal.ofReal (r y)) (ENNReal.measurable_ofReal.comp hr)
      (measurable_pi_apply k),
    lintegral_indicator (measurableSet_coe_lt_firstHitTime hC k)]

/-- The one-step shift of `markovChainLaw (Measure.dirac x) P` equals `markovChainLaw (P x) P`. -/
theorem markovChainLaw_map_shift_eq (P : Kernel S S) [IsMarkovKernel P] (x : S) :
    (markovChainLaw (Measure.dirac x) P).map (fun ω : ℕ → S ↦ fun n ↦ ω (n + 1)) =
      markovChainLaw (P x) P := by
  have hmeas_shift : Measurable (fun ω : ℕ → S ↦ fun k ↦ ω (k + 1)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1)
  refine Measure.eq_markovChainLaw (ν := P x) (κ := P) ?_ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hmeas_shift]
    have h0 := markovChainLaw_map_eval_succ (Measure.dirac x) P 0
    rw [markovChainLaw_map_eval_zero, Measure.dirac_bind P.measurable] at h0
    exact h0
  · intro n
    have hmeas_pref_only : Measurable (fun ω : ℕ → S ↦ fun i : Fin (n + 1) ↦ ω i.1) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.1
    have hmeas_pref : Measurable (fun ω : ℕ → S ↦
        ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1))) :=
      hmeas_pref_only.prodMk (measurable_pi_apply _)
    have hmeas_pref2 : Measurable (fun ω : ℕ → S ↦ fun i : Fin (n + 2) ↦ ω i.1) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.1
    rw [Measure.map_map hmeas_pref hmeas_shift, Measure.map_map hmeas_pref_only hmeas_shift]
    have hdrop : ((fun ω : ℕ → S ↦ ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1))) ∘
        (fun ω : ℕ → S ↦ fun k ↦ ω (k + 1))) =
        (Prod.map (fun w : Fin (n + 2) → S ↦ fun i : Fin (n + 1) ↦ w i.succ) id) ∘
          (fun ω : ℕ → S ↦ ((fun i : Fin (n + 2) ↦ ω i.1), ω (n + 2))) := rfl
    have hf_tail : Measurable (fun w : Fin (n + 2) → S ↦ fun i : Fin (n + 1) ↦ w i.succ) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.succ
    rw [hdrop, ← Measure.map_map (hf_tail.prodMap measurable_id)
      (hmeas_pref2.prodMk (measurable_pi_apply _)),
      markovChainLaw_map_prefix_succ_eq_compProd (Measure.dirac x) P (n + 1)]
    have hcomm :
        P.comap (fun w : Fin (n + 2) → S ↦ w (Fin.last (n + 1))) (measurable_pi_apply _) =
        (P.comap (fun w : Fin (n + 1) → S ↦ w (Fin.last n)) (measurable_pi_apply _)).comap
          (fun w : Fin (n + 2) → S ↦ fun i : Fin (n + 1) ↦ w i.succ) hf_tail := by
      ext w B hB; rfl
    rw [hcomm]
    ext E hE
    rw [Measure.map_apply (hf_tail.prodMap measurable_id) hE,
      Measure.compProd_apply ((hf_tail.prodMap measurable_id) hE),
      Measure.compProd_apply hE,
      show ((fun ω : ℕ → S ↦ fun i : Fin (n + 1) ↦ ω i.1) ∘
        (fun ω : ℕ → S ↦ fun k ↦ ω (k + 1))) =
        (fun w : Fin (n + 2) → S ↦ fun i : Fin (n + 1) ↦ w i.succ) ∘
          (fun ω : ℕ → S ↦ fun i : Fin (n + 2) ↦ ω i.1) from rfl,
      ← Measure.map_map hf_tail hmeas_pref2,
      lintegral_map
        ((P.comap (fun w : Fin (n + 1) → S ↦ w (Fin.last n))
          (measurable_pi_apply _)).measurable_kernel_prodMk_left hE) hf_tail]
    rfl

/-- One-step decomposition of $E_x \sum_{j=0}^{S(C)-1} r(X_j)$ for $x \in S$. -/
theorem lintegral_rewardSumUntil_firstReturnTime_eq (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} (hC : MeasurableSet C) {r : S → ℝ} (hr : Measurable r) (x : S) :
    ∫⁻ ω, rewardSumUntil r (firstReturnTime C) ω ∂markovChainLaw (Measure.dirac x) P =
      ENNReal.ofReal (r x) +
        ∫⁻ y, (∫⁻ ω, rewardSumUntil r (firstHitTime C) ω
          ∂markovChainLaw (Measure.dirac y) P) ∂(P x) := by
  have htsum_zero_add : ∀ f : ℕ → ℝ≥0∞, (∑' j : ℕ, f j) = f 0 + ∑' j : ℕ, f (j + 1) := by
    intro f
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
    refine le_antisymm (iSup_le fun N ↦ ?_) (iSup_le fun N ↦ ?_)
    · cases N with
      | zero => simp
      | succ N =>
        rw [Finset.sum_range_succ', add_comm]
        exact le_iSup (fun m ↦ f 0 + ∑ i ∈ Finset.range m, f (i + 1)) N
    · rw [add_comm, ← Finset.sum_range_succ' f N]
      exact le_iSup (fun m ↦ ∑ i ∈ Finset.range m, f i) (N + 1)
  have hpt : ∀ ω : ℕ → S, rewardSumUntil r (firstReturnTime C) ω =
      ENNReal.ofReal (r (ω 0)) + rewardSumUntil r (firstHitTime C) (fun n ↦ ω (n + 1)) := by
    intro ω
    rw [rewardSumUntil_def, htsum_zero_add]
    have h0 : ((0 : ℕ) : WithTop ℕ) < firstReturnTime C ω := by
      rw [coe_lt_firstReturnTime_iff]; intro i hi1 hi0; omega
    rw [indicator_of_mem h0, rewardSumUntil_def]
    congr 1
    refine tsum_congr fun j ↦ ?_
    have hiff : ((j + 1 : ℕ) : WithTop ℕ) < firstReturnTime C ω ↔
        (j : WithTop ℕ) < firstHitTime C (fun n ↦ ω (n + 1)) := by
      simp only [coe_lt_firstReturnTime_iff, coe_lt_firstHitTime_iff]
      constructor
      · intro h i hi; exact h (i + 1) (by omega) (by omega)
      · intro h i hi1 hij
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        exact h m (by omega)
    by_cases hj : ((j + 1 : ℕ) : WithTop ℕ) < firstReturnTime C ω
    · rw [indicator_of_mem hj, indicator_of_mem (hiff.mp hj)]
    · rw [indicator_of_notMem hj, indicator_of_notMem (mt hiff.mpr hj)]
  simp_rw [hpt]
  have hmeas0 : Measurable fun ω : ℕ → S ↦ ENNReal.ofReal (r (ω 0)) :=
    ENNReal.measurable_ofReal.comp (hr.comp (measurable_pi_apply 0))
  have hmeas_shift : Measurable (fun ω : ℕ → S ↦ fun n ↦ ω (n + 1)) :=
    Measurable.of_eval fun n ↦ measurable_pi_apply (n + 1)
  have hmeas_hit : Measurable (rewardSumUntil r (firstHitTime C)) :=
    measurable_rewardSumUntil_firstHitTime hC hr
  rw [lintegral_add_left hmeas0]
  congr 1
  · rw [← lintegral_map (f := fun y ↦ ENNReal.ofReal (r y)) (ENNReal.measurable_ofReal.comp hr)
        (measurable_pi_apply 0),
      markovChainLaw_map_eval_zero,
      lintegral_dirac' (f := fun y ↦ ENNReal.ofReal (r y)) _ (ENNReal.measurable_ofReal.comp hr)]
  · rw [← lintegral_map hmeas_hit hmeas_shift, markovChainLaw_map_shift_eq P x,
      Measure.markovChainLaw_eq_comp,
      Measure.lintegral_bind P.markovChainKernel.aemeasurable hmeas_hit.aemeasurable]
    simp_rw [Kernel.markovChainKernel_apply]

/-! ### Lyapunov Drift Hitting-Time Bounds (Eqs. (2.1a), (2.1b)) and Remarks 3--4 -/

/-- **Equation (2.1a)**: if $(Pg)(x) + r(x) \le g(x)$ for all $x \notin C$ (with $g, r \ge 0$
measurable), then $E_x \sum_{j=0}^{T(C)-1} r(X_j) \le g(x)$ for every $x \in S$.
Valid for any non-negative measurable $r$, including $\tilde r = r/\beta$ in Section 4. -/
theorem lintegral_rewardSumUntil_firstHitTime_le (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} (hC : MeasurableSet C) {g r : S → ℝ}
    (hg : Measurable g) (hr : Measurable r)
    (hdrift : ∀ x, x ∉ C →
      ∫⁻ y, ENNReal.ofReal (g y) ∂(P x) + ENNReal.ofReal (r x) ≤ ENNReal.ofReal (g x))
    (x : S) :
    ∫⁻ ω, rewardSumUntil r (firstHitTime C) ω ∂markovChainLaw (Measure.dirac x) P ≤
      ENNReal.ofReal (g x) := by
  have := isSFiniteKernel_killedKernel P hC.compl
  rw [lintegral_rewardSumUntil_firstHitTime_eq_tsum P hC hr (Measure.dirac x)]
  set K := killedKernel P hC.compl
  have hg_meas : Measurable fun z : S ↦ ENNReal.ofReal (g z) := ENNReal.measurable_ofReal.comp hg
  have hr_meas : Measurable fun z : S ↦ ENNReal.ofReal (r z) := ENNReal.measurable_ofReal.comp hr
  have hrc_meas : Measurable (Cᶜ.indicator fun z : S ↦ ENNReal.ofReal (r z)) :=
    hr_meas.indicator hC.compl
  have hfin : ∀ (N : ℕ) (y : S),
      (∑ k ∈ Finset.range N, ∫⁻ z, Cᶜ.indicator (fun w ↦ ENNReal.ofReal (r w)) z
        ∂((K ^ k : Kernel S S) y)) +
        ∫⁻ z, ENNReal.ofReal (g z) ∂((K ^ N : Kernel S S) y) ≤
      ENNReal.ofReal (g y) := by
    intro N
    induction N with
    | zero =>
      intro y
      rw [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, Kernel.one_def,
        Kernel.id_apply, lintegral_dirac' _ hg_meas]
    | succ N ih =>
      intro y
      have hstep_sum : ∀ k : ℕ,
          ∫⁻ z, Cᶜ.indicator (fun u ↦ ENNReal.ofReal (r u)) z ∂((K ^ (k + 1) : Kernel S S) y) =
            ∫⁻ w, (∫⁻ z, Cᶜ.indicator (fun u ↦ ENNReal.ofReal (r u)) z
              ∂((K ^ k : Kernel S S) w)) ∂(K y) := by
        intro k
        rw [kernel_pow_succ_eq, Kernel.comp_apply,
          Measure.lintegral_bind (K ^ k).aemeasurable hrc_meas.aemeasurable]
      have hstep_g : ∫⁻ z, ENNReal.ofReal (g z) ∂((K ^ (N + 1) : Kernel S S) y) =
          ∫⁻ w, (∫⁻ z, ENNReal.ofReal (g z) ∂((K ^ N : Kernel S S) w)) ∂(K y) := by
        rw [kernel_pow_succ_eq, Kernel.comp_apply,
          Measure.lintegral_bind (K ^ N).aemeasurable hg_meas.aemeasurable]
      rw [Finset.sum_range_succ', pow_zero, Kernel.one_def, Kernel.id_apply,
        lintegral_dirac' _ hrc_meas]
      simp_rw [hstep_sum, hstep_g]
      have hsum_int : ∀ s : Finset ℕ,
          ∑ k ∈ s, ∫⁻ w, (∫⁻ z, Cᶜ.indicator (fun u ↦ ENNReal.ofReal (r u)) z
              ∂((K ^ k : Kernel S S) w)) ∂(K y) =
          ∫⁻ w, ∑ k ∈ s, ∫⁻ z, Cᶜ.indicator (fun u ↦ ENNReal.ofReal (r u)) z
              ∂((K ^ k : Kernel S S) w) ∂(K y) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ihs =>
          simp_rw [Finset.sum_cons]
          rw [ihs, lintegral_add_left (hrc_meas.lintegral_kernel)]
      rw [hsum_int, add_assoc, add_comm (Cᶜ.indicator _ y), ← add_assoc,
        ← lintegral_add_left (Finset.measurable_sum _ fun k _ ↦ hrc_meas.lintegral_kernel)]
      by_cases hy : y ∈ C
      · have hKy : K y = 0 := killedKernel_apply_of_notMem P hC.compl (by simpa using hy)
        simp [hKy, hy]
      · have hKy : K y = (P y).restrict Cᶜ :=
          killedKernel_apply_of_mem P hC.compl (by simpa using hy)
        have hle : ∫⁻ w, ((∑ k ∈ Finset.range N,
            ∫⁻ z, Cᶜ.indicator (fun u ↦ ENNReal.ofReal (r u)) z ∂((K ^ k : Kernel S S) w)) +
            ∫⁻ z, ENNReal.ofReal (g z) ∂((K ^ N : Kernel S S) w)) ∂(K y) ≤
            ∫⁻ w, ENNReal.ofReal (g w) ∂(P y) := by
          calc _ ≤ ∫⁻ w, ENNReal.ofReal (g w) ∂(K y) := lintegral_mono ih
            _ ≤ ∫⁻ w, ENNReal.ofReal (g w) ∂(P y) := by
                rw [hKy]; exact lintegral_mono' Measure.restrict_le_self le_rfl
        calc _ ≤ ∫⁻ w, ENNReal.ofReal (g w) ∂(P y) + ENNReal.ofReal (r y) := by
              rw [indicator_of_mem (by simpa using hy : y ∈ Cᶜ)]
              gcongr
          _ ≤ ENNReal.ofReal (g y) := hdrift y hy
  by_cases hx : x ∈ C
  · rw [dirac_restrict_of_notMem hC.compl (by simpa using hx)]
    simp
  · rw [dirac_restrict_of_mem hC.compl (by simpa using hx)]
    simp_rw [Measure.dirac_bind (K ^ _).measurable]
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ ?_
    have hterm : ∀ k : ℕ, ∫⁻ z, ENNReal.ofReal (r z) ∂((K ^ k : Kernel S S) x) =
        ∫⁻ z, Cᶜ.indicator (fun u ↦ ENNReal.ofReal (r u)) z ∂((K ^ k : Kernel S S) x) := by
      intro k
      cases k with
      | zero =>
        rw [pow_zero, Kernel.one_def, Kernel.id_apply,
          lintegral_dirac' _ hr_meas, lintegral_dirac' _ hrc_meas,
          indicator_of_mem (by simpa using hx : x ∈ Cᶜ)]
      | succ k =>
        rw [lintegral_indicator hC.compl]
        have hsupp : ((K ^ (k + 1) : Kernel S S) x) C = 0 := by
          rw [kernel_pow_succ_eq', Kernel.comp_apply' _ _ _ hC]
          have hzero : ∀ y, K y C = 0 := fun y ↦ by
            simp [K, killedKernel_apply_set P hC.compl y hC]
          simp [hzero]
        have hresK : ((K ^ (k + 1) : Kernel S S) x).restrict Cᶜ = (K ^ (k + 1) : Kernel S S) x :=
          Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simpa using hsupp))
        rw [hresK]
    simp_rw [hterm]
    exact le_trans le_self_add (hfin N x)

/-- **Equation (2.1b)**: uniform bound on $E_x \sum_{j=0}^{S(C)-1} r(X_j)$ for $x \in C$. -/
theorem lintegral_rewardSumUntil_firstReturnTime_le (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} (hC : MeasurableSet C) {g r : S → ℝ} {b M : ℝ}
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hr : Measurable r)
    (hb : 0 ≤ b) (hM : ∀ x ∈ C, g x ≤ M)
    (hdrift : ∀ x : S,
      ∫⁻ y, ENNReal.ofReal (g y) ∂(P x) + ENNReal.ofReal (r x) ≤
        ENNReal.ofReal (g x) + ENNReal.ofReal (b * C.indicator 1 x))
    {x : S} (hx : x ∈ C) :
    ∫⁻ ω, rewardSumUntil r (firstReturnTime C) ω ∂markovChainLaw (Measure.dirac x) P ≤
      ENNReal.ofReal (b + M) := by
  have hdrift_compl : ∀ y, y ∉ C →
      ∫⁻ z, ENNReal.ofReal (g z) ∂(P y) + ENNReal.ofReal (r y) ≤ ENNReal.ofReal (g y) := by
    intro y hy; simpa [hy] using hdrift y
  rw [lintegral_rewardSumUntil_firstReturnTime_eq P hC hr x]
  calc ENNReal.ofReal (r x) +
        ∫⁻ y, (∫⁻ ω, rewardSumUntil r (firstHitTime C) ω
          ∂markovChainLaw (Measure.dirac y) P) ∂(P x)
      ≤ ENNReal.ofReal (r x) + ∫⁻ y, ENNReal.ofReal (g y) ∂(P x) := by
        gcongr with y
        exact lintegral_rewardSumUntil_firstHitTime_le P hC hg hr hdrift_compl y
    _ = ∫⁻ y, ENNReal.ofReal (g y) ∂(P x) + ENNReal.ofReal (r x) := add_comm _ _
    _ ≤ ENNReal.ofReal (g x) + ENNReal.ofReal (b * C.indicator 1 x) := hdrift x
    _ = ENNReal.ofReal (b + g x) := by
        rw [indicator_of_mem hx, Pi.one_apply, mul_one, add_comm,
          ENNReal.ofReal_add hb (hg0 x)]
    _ ≤ ENNReal.ofReal (b + M) := ENNReal.ofReal_le_ofReal (by linarith [hM x hx])

/-- **Remark 3**: Every point mass $\delta_x$ is $r$-regular under Lyapunov drift. -/
theorem isRRegular_dirac (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} (hC : MeasurableSet C) {g r : S → ℝ}
    (hg : Measurable g) (hr : Measurable r)
    (hdrift : ∀ x, x ∉ C →
      ∫⁻ y, ENNReal.ofReal (g y) ∂(P x) + ENNReal.ofReal (r x) ≤ ENNReal.ofReal (g x))
    (x : S) : IsRRegular P C r (Measure.dirac x) := by
  rw [isRRegular_iff]
  exact lt_of_le_of_lt (lintegral_rewardSumUntil_firstHitTime_le P hC hg hr hdrift x)
    ENNReal.ofReal_lt_top

/-- **Remark 4**: Any distribution $\nu$ with $\int g \, d\nu < \infty$ is $r$-regular. -/
theorem isRRegular_of_lintegral_g_lt_top (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} (hC : MeasurableSet C) {g r : S → ℝ}
    (hg : Measurable g) (hr : Measurable r)
    (hdrift : ∀ x, x ∉ C →
      ∫⁻ y, ENNReal.ofReal (g y) ∂(P x) + ENNReal.ofReal (r x) ≤ ENNReal.ofReal (g x))
    {ν : Measure S} (hνg : ∫⁻ x, ENNReal.ofReal (g x) ∂ν < ⊤) :
    IsRRegular P C r ν := by
  rw [isRRegular_iff, Measure.markovChainLaw_eq_comp,
    Measure.lintegral_bind P.markovChainKernel.aemeasurable
      (measurable_rewardSumUntil_firstHitTime hC hr).aemeasurable]
  calc ∫⁻ x, (∫⁻ ω, rewardSumUntil r (firstHitTime C) ω ∂P.markovChainKernel x) ∂ν
      ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂ν := by
        refine lintegral_mono fun x ↦ ?_
        rw [Kernel.markovChainKernel_apply]
        exact lintegral_rewardSumUntil_firstHitTime_le P hC hg hr hdrift x
    _ < ⊤ := hνg

/-- Under Lyapunov drift with `r ≥ 1`, `firstHitTime C < ⊤` almost surely from every state `x`. -/
theorem firstHitTime_lt_top_ae_of_drift (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} (hC : MeasurableSet C) {g r : S → ℝ}
    (hg : Measurable g) (hr : Measurable r) (hr1 : ∀ x, 1 ≤ r x)
    (hdrift : ∀ x, x ∉ C →
      ∫⁻ y, ENNReal.ofReal (g y) ∂(P x) + ENNReal.ofReal (r x) ≤ ENNReal.ofReal (g x))
    (x : S) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P, firstHitTime C ω < ⊤ := by
  have hfin : ∫⁻ ω, rewardSumUntil r (firstHitTime C) ω ∂markovChainLaw (Measure.dirac x) P < ⊤ :=
    lt_of_le_of_lt (lintegral_rewardSumUntil_firstHitTime_le P hC hg hr hdrift x)
      ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (measurable_rewardSumUntil_firstHitTime hC hr) hfin.ne] with ω hω
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  have hinf : rewardSumUntil r (firstHitTime C) ω = ⊤ := by
    rw [rewardSumUntil_def, eq_top_iff]
    calc (⊤ : ℝ≥0∞) = ∑' (_ : ℕ), (1 : ℝ≥0∞) := by
          rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
      _ ≤ ∑' j : ℕ, ({ω' : ℕ → S | (j : WithTop ℕ) < firstHitTime C ω'}.indicator
            (fun ω' ↦ ENNReal.ofReal (r (ω' j)))) ω := by
          refine tsum_le_tsum fun j ↦ ?_
          have hmem : ω ∈ {ω' : ℕ → S | (j : WithTop ℕ) < firstHitTime C ω'} := by
            simp [htop]
          rw [indicator_of_mem hmem, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hr1 (ω j))
  exact hω.ne hinf

/-- Almost-sure hitting of `C` implies `(killedKernel P hC.compl ^ N) x univ → 0`. -/
theorem tendsto_killedKernel_compl_pow_univ_zero (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} (hC : MeasurableSet C)
    (hhit : ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P, firstHitTime C ω < ⊤)
    (x : S) :
    Tendsto (fun N : ℕ ↦ ((killedKernel P hC.compl) ^ N : Kernel S S) x univ) atTop (𝓝 0) := by
  have := isSFiniteKernel_killedKernel P hC.compl
  by_cases hx : x ∈ C
  · have hzero : ∀ N ≥ 1, ((killedKernel P hC.compl) ^ N : Kernel S S) x univ = 0 := by
      intro N hN
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      rw [kernel_pow_succ_eq, Kernel.comp_apply,
        killedKernel_apply_of_notMem P hC.compl (by simpa using hx), Measure.bind_zero_left]
      rfl
    exact tendsto_atTop_of_eventually_const (i₀ := 1) hzero
  · have heq : ∀ N : ℕ, ((killedKernel P hC.compl) ^ N : Kernel S S) x univ =
        markovChainLaw (Measure.dirac x) P {ω : ℕ → S | (N : WithTop ℕ) < firstHitTime C ω} := by
      intro N
      rw [killedKernel_pow_apply_eq_markovChainLaw P hC.compl (by simpa using hx : x ∈ Cᶜ) N
        MeasurableSet.univ]
      congr 1; ext ω; simp [coe_lt_firstHitTime_iff, coe_lt_exitTime_iff]
    simp_rw [heq]
    have hanti : Antitone fun N : ℕ ↦ {ω : ℕ → S | (N : WithTop ℕ) < firstHitTime C ω} :=
      fun m n hmn ω hω ↦ lt_of_le_of_lt (WithTop.coe_le_coe.mpr hmn) hω
    have hinter : (⋂ N : ℕ, {ω : ℕ → S | (N : WithTop ℕ) < firstHitTime C ω}) =
        {ω : ℕ → S | firstHitTime C ω = ⊤} := by
      ext ω; simp only [mem_iInter, mem_ofPred_eq]
      constructor
      · intro h
        cases hT : firstHitTime C ω with
        | top => rfl
        | coe m => exact absurd (h m) (by rw [hT]; exact lt_irrefl _)
      · intro h N; rw [h]; exact WithTop.coe_lt_top N
    have hnull : markovChainLaw (Measure.dirac x) P {ω : ℕ → S | firstHitTime C ω = ⊤} = 0 := by
      have := hhit x
      rw [ae_iff] at this
      simpa only [not_lt, top_le_iff] using this
    rw [← hnull, ← hinter]
    exact tendsto_measure_iInter_atTop
      (fun N ↦ (measurableSet_coe_lt_firstHitTime hC N).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩

/-- Almost-sure hitting of `C` implies `∃ k, 0 < (P ^ k) x C` for every `x`. -/
theorem exists_pow_apply_pos_of_hit_ae (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} (hC : MeasurableSet C)
    (hhit : ∀ x : S, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) P, firstHitTime C ω < ⊤)
    (x : S) : ∃ k : ℕ, 0 < (P ^ k : Kernel S S) x C := by
  have h1 : markovChainLaw (Measure.dirac x) P {ω : ℕ → S | ∃ k : ℕ, ω k ∈ C} = 1 := by
    have hsub : {ω : ℕ → S | firstHitTime C ω < ⊤} ⊆ {ω : ℕ → S | ∃ k : ℕ, ω k ∈ C} := by
      intro ω (hω : firstHitTime C ω < ⊤)
      cases hT : firstHitTime C ω with
      | top => rw [hT] at hω; exact absurd hω (lt_irrefl _)
      | coe k =>
        have hnot : ¬((k : WithTop ℕ) < firstHitTime C ω) := by rw [hT]; exact lt_irrefl _
        rw [coe_lt_firstHitTime_iff] at hnot
        push Not at hnot
        obtain ⟨j, _, hj⟩ := hnot
        exact ⟨j, hj⟩
    have hnull : markovChainLaw (Measure.dirac x) P {ω : ℕ → S | firstHitTime C ω < ⊤}ᶜ = 0 := by
      have := hhit x; rw [ae_iff] at this; exact this
    have hcompl : markovChainLaw (Measure.dirac x) P {ω : ℕ → S | ∃ k : ℕ, ω k ∈ C}ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hsub) hnull
    have hmeas_union : MeasurableSet {ω : ℕ → S | ∃ k : ℕ, ω k ∈ C} := by
      rw [show {ω : ℕ → S | ∃ k : ℕ, ω k ∈ C} = ⋃ k : ℕ, {ω : ℕ → S | ω k ∈ C} by ext; simp]
      exact MeasurableSet.iUnion fun k ↦ (measurable_pi_apply k) hC
    have hadd := measure_add_measure_compl (μ := markovChainLaw (Measure.dirac x) P) hmeas_union
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  by_contra hall
  push Not at hall
  have hzero : ∀ k : ℕ, markovChainLaw (Measure.dirac x) P {ω : ℕ → S | ω k ∈ C} = 0 := by
    intro k
    have hmap : markovChainLaw (Measure.dirac x) P {ω : ℕ → S | ω k ∈ C} =
        (P ^ k : Kernel S S) x C := by
      rw [show {ω : ℕ → S | ω k ∈ C} = (fun ω : ℕ → S ↦ ω k) ⁻¹' C from rfl,
        ← Measure.map_apply (measurable_pi_apply k) hC,
        Measure.markovChainLaw_map_eval, Measure.dirac_bind (P ^ k).measurable]
    rw [hmap]
    exact le_antisymm (hall k) zero_le
  have hunion : markovChainLaw (Measure.dirac x) P {ω : ℕ → S | ∃ k : ℕ, ω k ∈ C} = 0 := by
    rw [show {ω : ℕ → S | ∃ k : ℕ, ω k ∈ C} = ⋃ k : ℕ, {ω : ℕ → S | ω k ∈ C} by ext; simp]
    exact measure_iUnion_null hzero
  rw [hunion] at h1
  exact zero_ne_one h1

/-! ### Remark 2: Transition Density and Lebesgue Decomposition -/

/-- **Remark 2 (`FixedStateConvergence-input.tex:40-49`)**, Radon--Nikodym characterization:
under the Lebesgue decomposition $P(x, dy) = p(x, y)\,\phi(dy) + P_S(x, dy)$ with
$p(x, \cdot) = \frac{dP(x, \cdot)}{d\phi}$ and $P_S(x, \cdot) \perp \phi$, the strong minorization
condition A1(iii) (`IsSmallSetDoeblinMinorized P C lam φ`) holds if and only if
$\frac{dP(x, \cdot)}{d\phi} \ge \lambda$ $\phi$-a.e. for every $x \in C$. -/
theorem remark_2_minorization_iff_rnDeriv (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} {lam : ℝ} (hlam : 0 ≤ lam) {φ : Measure S} [IsProbabilityMeasure φ] :
    IsSmallSetDoeblinMinorized P C lam φ ↔
      ∀ x ∈ C, ∀ᵐ y ∂φ, ENNReal.ofReal lam ≤ (P x).rnDeriv φ y := by
  rw [isSmallSetDoeblinMinorized_iff]
  constructor
  · rintro ⟨_, _, hmin⟩ x hx
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun B hB _ ↦ ?_
    obtain ⟨E, hE, hEs, hEφ⟩ := Measure.mutuallySingular_singularPart (P x) φ
    have hEφ' : φ (B \ E) = 0 := measure_mono_null (fun _ h ↦ h.2) hEφ
    have hEs' : (P x).singularPart φ (B ∩ E) = 0 := measure_mono_null inter_subset_right hEs
    have hφ_eq : φ (B ∩ E) = φ B := by
      have hsplit := measure_inter_add_sdiff (μ := φ) B hE
      rw [hEφ', add_zero] at hsplit
      exact hsplit
    calc ∫⁻ _ in B, ENNReal.ofReal lam ∂φ
        = ENNReal.ofReal lam * φ B := by rw [setLIntegral_const]
      _ = ENNReal.ofReal lam * φ (B ∩ E) := by rw [hφ_eq]
      _ ≤ P x (B ∩ E) := hmin x hx (hB.inter hE)
      _ = (P x).singularPart φ (B ∩ E) + φ.withDensity ((P x).rnDeriv φ) (B ∩ E) := by
          conv_lhs => rw [Measure.haveLebesgueDecomposition_add (P x) φ]
          rfl
      _ = ∫⁻ y in B ∩ E, (P x).rnDeriv φ y ∂φ := by
          rw [hEs', zero_add, withDensity_apply _ (hB.inter hE)]
      _ ≤ ∫⁻ y in B, (P x).rnDeriv φ y ∂φ := lintegral_mono_set inter_subset_left
  · intro h
    refine ⟨hlam, inferInstance, fun x hx B _ ↦ ?_⟩
    have hle : φ.withDensity (fun _ ↦ ENNReal.ofReal lam) ≤ φ.withDensity ((P x).rnDeriv φ) :=
      withDensity_mono (h x hx)
    calc ENNReal.ofReal lam * φ B
        = φ.withDensity (fun _ ↦ ENNReal.ofReal lam) B := by
          rw [withDensity_const, smul_apply, smul_eq_mul]
      _ ≤ φ.withDensity ((P x).rnDeriv φ) B := hle B
      _ ≤ (P x).singularPart φ B + φ.withDensity ((P x).rnDeriv φ) B := le_add_self
      _ = P x B := by
          conv_rhs => rw [Measure.haveLebesgueDecomposition_add (P x) φ]
          rfl

/-- **Remark 2 (`FixedStateConvergence-input.tex:40-49`)**, chosen-density equivalence:
when $\phi$ is concentrated on $C$ ($\phi(C^c) = 0$), strong minorization A1(iii) holds if and
only if there exist measurable densities $p(x, \cdot)$ and $\phi$-singular measures $P_S(x, \cdot)$
such that $P(x, dy) = P_S(x, dy) + p(x, y)\,\phi(dy)$ and $p(x, y) \ge \lambda$ for all
$x, y \in C$. -/
theorem remark_2_minorization_iff_exists_density (P : Kernel S S) [IsMarkovKernel P]
    {C : Set S} {lam : ℝ} (hlam : 0 ≤ lam) {φ : Measure S} [IsProbabilityMeasure φ]
    (hφC : φ Cᶜ = 0) :
    IsSmallSetDoeblinMinorized P C lam φ ↔
      ∃ (p : S → S → ℝ≥0∞) (P_S : S → Measure S),
        ∀ x ∈ C, Measurable (p x) ∧ P_S x ⟂ₘ φ ∧
          P x = P_S x + φ.withDensity (p x) ∧
          ∀ y ∈ C, ENNReal.ofReal lam ≤ p x y := by
  constructor
  · intro hmin
    have hrn := (remark_2_minorization_iff_rnDeriv P hlam).mp hmin
    refine ⟨fun x y ↦ max (ENNReal.ofReal lam) ((P x).rnDeriv φ y),
      fun x ↦ (P x).singularPart φ, fun x hx ↦ ?_⟩
    refine ⟨measurable_const.max (Measure.measurable_rnDeriv (P x) φ),
      Measure.mutuallySingular_singularPart (P x) φ, ?_, fun _ _ ↦ le_max_left _ _⟩
    have hae : (fun y ↦ max (ENNReal.ofReal lam) ((P x).rnDeriv φ y)) =ᵐ[φ] (P x).rnDeriv φ := by
      filter_upwards [hrn x hx] with y hy
      exact max_eq_right hy
    rw [withDensity_congr_ae hae]
    exact Measure.haveLebesgueDecomposition_add (P x) φ
  · rintro ⟨p, P_S, hp⟩
    rw [isSmallSetDoeblinMinorized_iff]
    refine ⟨hlam, inferInstance, fun x hx B _ ↦ ?_⟩
    obtain ⟨_, _, hdecomp, hlb⟩ := hp x hx
    have hae : (fun _ ↦ ENNReal.ofReal lam) ≤ᵐ[φ] p x := by
      have hmem : ∀ᵐ y ∂φ, y ∈ C := ae_iff.mpr hφC
      filter_upwards [hmem] with y hy
      exact hlb y hy
    calc ENNReal.ofReal lam * φ B
        = φ.withDensity (fun _ ↦ ENNReal.ofReal lam) B := by
          rw [withDensity_const, smul_apply, smul_eq_mul]
      _ ≤ φ.withDensity (p x) B := withDensity_mono hae B
      _ ≤ (P_S x + φ.withDensity (p x)) B := le_add_self
      _ = P x B := by rw [← hdecomp]

/-- **Remark 2 (`FixedStateConvergence-input.tex:40-49`)**, sufficient condition:
if $\phi(C^c) = 0$ and $P$ admits a transition density $p(x, \cdot)$ with respect to $\phi$
satisfying $p(x, y) \ge \lambda$ for all $x, y \in C$, then strong minorization A1(iii) holds. -/
theorem remark_2_minorization_of_density (P : Kernel S S)
    {C : Set S} {lam : ℝ} (hlam : 0 ≤ lam) {φ : Measure S} [IsProbabilityMeasure φ]
    (hφC : φ Cᶜ = 0) {p : S → S → ℝ≥0∞}
    (hle : ∀ x ∈ C, φ.withDensity (p x) ≤ P x)
    (hlb : ∀ x ∈ C, ∀ y ∈ C, ENNReal.ofReal lam ≤ p x y) :
    IsSmallSetDoeblinMinorized P C lam φ := by
  rw [isSmallSetDoeblinMinorized_iff]
  refine ⟨hlam, inferInstance, fun x hx B _ ↦ ?_⟩
  have hae : (fun _ ↦ ENNReal.ofReal lam) ≤ᵐ[φ] p x := by
    have hmem : ∀ᵐ y ∂φ, y ∈ C := ae_iff.mpr hφC
    filter_upwards [hmem] with y hy
    exact hlb x hx y hy
  calc ENNReal.ofReal lam * φ B
      = φ.withDensity (fun _ ↦ ENNReal.ofReal lam) B := by
        rw [withDensity_const, smul_apply, smul_eq_mul]
    _ ≤ φ.withDensity (p x) B := withDensity_mono hae B
    _ ≤ P x B := hle x hx B

end Papers.arxiv_2206_11738
