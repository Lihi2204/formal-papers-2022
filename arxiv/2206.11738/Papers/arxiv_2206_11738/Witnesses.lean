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

public import Papers.arxiv_2206_11738.MarkovJumpProcess
public import Papers.arxiv_2206_11738.MStepMinorization
public import Papers.arxiv_2206_11738.StrongMinorization

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Non-Vacuity Witnesses for Theorems 1--4

Joint non-vacuity witnesses demonstrating that every assumption package in `arXiv:2206.11738`
(Assumptions A1, A2, A3 with genuine $m = 2$ minorization where 1-step minorization fails, and
repaired Assumption A4 with unbounded jump rate $\beta(x) = 1 + |x|$) is simultaneously satisfied
on genuine infinite-state / continuous-state Markov chains and jump processes with unbounded
weights $r$.

## Main declarations

- `Papers.arxiv_2206_11738.witness_theorems_1_and_2`: Infinite-state Markov chain on `ℕ` with
  unbounded weight $r(k) = k + 1$ and re-entry $\nu = \delta_1 \neq \phi = \delta_0$ jointly
  satisfying Assumptions A1 and A2 and instantiating Theorems 1 and 2.
- `Papers.arxiv_2206_11738.witness_theorem_3`: Continuous-state Markov chain on `ℝ` with
  unbounded weight $r(x) = 1 + |x|$, re-entry $\nu \neq \phi$, genuine $2$-step minorization
  (`m = 2`) where $1$-step minorization fails, jointly satisfying Assumptions A2 and A3 and
  instantiating Theorem 3.
- `Papers.arxiv_2206_11738.witness_theorem_4`: Continuous-state non-explosive Markov jump
  process on `ℝ` with unbounded jump rate $\beta(x) = 1 + |x|$, unbounded weight
  $r(x) = 1 + |x|$, atomless embedded kernel $R(x, \{x\}) = 0$, and re-entry $\nu \neq \phi$
  jointly satisfying repaired Assumption A4 and instantiating repaired Theorem 4.
-/

public section

namespace Papers.arxiv_2206_11738

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Private Helpers on `ℝ` -/

private lemma half_geom_sum_one :
    (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) = 1 := by
  have h1 : (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) =
      (2 : ℝ≥0∞)⁻¹ * (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k) := by
    rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun k ↦ by rw [pow_succ']
  rw [h1, ENNReal.tsum_geometric]
  have hsub : (1 - (2 : ℝ≥0∞)⁻¹) = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_one, show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_sub 1 (by norm_num)]
    norm_num
  rw [hsub]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

private lemma half_geom_weighted_sum_le :
    (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1) * ENNReal.ofReal ((k : ℝ) + 5)) ≤ ENNReal.ofReal 7 := by
  have hterm : ∀ k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1) * ENNReal.ofReal ((k : ℝ) + 5) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1) * ((k : ℝ) + 5)) := by
    intro k
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  simp_rw [hterm]
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) * ((k : ℝ) + 5)) =
        6 - (1 / 2 : ℝ) ^ n * ((n : ℝ) + 6) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [hsum N]
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ N * ((N : ℝ) + 6) := by positivity
  linarith

/-! ### Witness 1: Theorems 1 and 2 on `ℕ` -/

/-- Joint non-vacuity witness for **Theorems 1 and 2** on the infinite state space `ℕ`:
the chain $P(k, \cdot) = \frac{2}{3}\delta_0 + \frac{1}{3}\delta_{k+1}$ with small set $C = \{0\}$,
truncation sets $A_n = \{0, \dots, n + 1\}$, unbounded weight $r(k) = k + 1$, Lyapunov function
$g(k) = 6k$, minorization $\lambda = 2/3, \phi = \delta_0$, and re-entry $\nu = \delta_1 \neq \phi$
jointly satisfies Assumptions A1 and A2 and instantiates both Theorems 1 and 2. -/
theorem witness_theorems_1_and_2 :
    ∃ (P : Kernel ℕ ℕ) (hP : IsMarkovKernel P) (C : Set ℕ) (A : ℕ → Set ℕ)
      (g r : ℕ → ℝ) (lam b : ℝ) (φ ν : Measure ℕ)
      (hA1 : StrongMinorizationLyapunov P C g r lam b φ) (hA : IsTruncationSeq C A),
      IsProbabilityMeasure ν ∧
      ν (A 0)ᶜ = 0 ∧
      @IsRRegular ℕ _ P hP C r ν ∧
      ν ≠ φ ∧
      (∀ M : ℝ, ∃ k : ℕ, M < r k) ∧
      (∀ n : ℕ, 0 < P (n + 1) (A n)ᶜ) ∧
      (∃ π : Measure ℕ,
        IsProbabilityMeasure π ∧ P.Invariant π ∧
        @Kernel.IsHarrisRecurrent ℕ _ P hP π ∧
        (∃ π_n_phi : ℕ → Measure ℕ,
          (∀ n : ℕ,
            let P_n := truncAugKernel P (hA.measurableSet n) φ
            IsProbabilityMeasure (π_n_phi n) ∧ P_n.Invariant (π_n_phi n) ∧
            @Kernel.IsHarrisRecurrent ℕ _ P_n
              (@isMarkovKernel_truncAugKernel ℕ _ P hP _ (hA.measurableSet n) φ hA1.prob_φ)
              (π_n_phi n)) ∧
          Tendsto (fun n ↦ weightedTVDist r (π_n_phi n) π) atTop (𝓝 0)) ∧
        (∃ π_n : ℕ → Measure ℕ,
          Tendsto (fun n ↦ weightedTVDist r (π_n n) π) atTop (𝓝 0))) := by
  let P : Kernel ℕ ℕ :=
    { toFun := fun k ↦
        ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac (0 : ℕ) +
        ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac (k + 1)
      measurable' := measurable_of_countable _ }
  have hP_apply : ∀ k : ℕ, P k =
      ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac (0 : ℕ) +
      ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac (k + 1) := fun _ ↦ rfl
  have hP : IsMarkovKernel P := by
    refine ⟨fun k ↦ ⟨?_⟩⟩
    rw [hP_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      measure_univ, measure_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let C : Set ℕ := {0}
  let A : ℕ → Set ℕ := fun n ↦ {k : ℕ | k ≤ n + 1}
  let g : ℕ → ℝ := fun k ↦ 6 * (k : ℝ)
  let r : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let φ : Measure ℕ := Measure.dirac 0
  let ν : Measure ℕ := Measure.dirac 1
  have hA1 : StrongMinorizationLyapunov P C g r (2 / 3 : ℝ) 3 φ := by
    refine ⟨⟨0, rfl⟩, measurableSet_singleton 0, measurable_of_countable _,
      fun k ↦ by positivity, measurable_of_countable _,
      fun k ↦ by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) k],
      by norm_num, by norm_num, inferInstance, ?_, ⟨0, fun k hk ↦ by simp [C] at hk; simp [g, hk]⟩,
      ?_, ?_⟩
    · simp [φ, C]
    · intro k
      rw [hP_apply, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        smul_eq_mul, smul_eq_mul, lintegral_dirac, lintegral_dirac]
      simp only [g, r, Nat.cast_zero, mul_zero, ENNReal.ofReal_zero, mul_zero, zero_add]
      rw [← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by
          by_cases hk : k ∈ C <;> simp [hk])]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hk : k = 0
      · subst hk; simp [C]; norm_num
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
        have hkC : k ∉ C := by simpa [C] using hk
        simp only [indicator_of_notMem hkC, mul_zero, add_zero]
        push_cast
        linarith
    · rw [isSmallSetDoeblinMinorized_iff]
      refine ⟨by norm_num, inferInstance, fun k _ B _ ↦ ?_⟩
      rw [hP_apply, add_apply, smul_apply, smul_eq_mul]
      exact le_self_add
  have hA : IsTruncationSeq C A := by
    rw [isTruncationSeq_iff]
    refine ⟨fun _ ↦ MeasurableSet.of_discrete, fun k hk ↦ ?_, fun m n hmn k hk ↦ ?_, ?_⟩
    · simp only [C, mem_singleton_iff] at hk; simp [A, hk]
    · exact le_trans hk (Nat.add_le_add_right hmn 1)
    · ext k; simp only [mem_iUnion, mem_univ, iff_true, A, mem_ofPred_eq]
      exact ⟨k, by omega⟩
  have hνA0 : ν (A 0)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
    have h1 : (1 : ℕ) ∉ (A 0)ᶜ := by simp [A]
    simp [h1]
  have hreg : @IsRRegular ℕ _ P hP C r ν := by
    have hdrift_compl : ∀ x, x ∉ C →
        ∫⁻ y, ENNReal.ofReal (g y) ∂(P x) + ENNReal.ofReal (r x) ≤ ENNReal.ofReal (g x) := by
      intro x hx; simpa [hx] using hA1.drift x
    exact isRRegular_dirac P hA1.measurableSet_C hA1.measurable_g hA1.measurable_r hdrift_compl 1
  have hν_ne : ν ≠ φ := by
    intro h
    have h1 := congrArg (fun μ : Measure ℕ ↦ μ {1}) h
    simp [ν, φ] at h1
  have hr_unbdd : ∀ M : ℝ, ∃ k : ℕ, M < r k := fun M ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt M
    exact ⟨k, by dsimp [r]; linarith⟩
  have hexit : ∀ n : ℕ, 0 < P (n + 1) (A n)ᶜ := by
    intro n
    rw [hP_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    have hmem : n + 2 ∈ (A n)ᶜ := by simp [A]
    have hdir : Measure.dirac (n + 2) (A n)ᶜ = 1 := by
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, indicator_of_mem hmem]; rfl
    rw [hdir, mul_one]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) le_add_self
  obtain ⟨π, hπ_prob, hπ_inv, hπ_harris, hπ_uniq, _, π_n, _, hconv⟩ :=
    theorem_2_generalized_fixed_distribution_convergence P hA1 hA hνA0 hreg
  obtain ⟨π₁, hπ₁_prob, hπ₁_inv, _, _, π_n_phi, hπ_n_phi, hconv_phi⟩ :=
    theorem_1_strong_minorization_phi_truncation P hA1 hA
  have hπ₁_eq : π₁ = π := hπ_uniq π₁ hπ₁_prob hπ₁_inv
  rw [hπ₁_eq] at hconv_phi
  exact ⟨P, hP, C, A, g, r, 2 / 3, 3, φ, ν, hA1, hA, inferInstance, hνA0, hreg,
    hν_ne, hr_unbdd, hexit, ⟨π, hπ_prob, hπ_inv, hπ_harris,
      ⟨π_n_phi, fun n ↦ ⟨(hπ_n_phi n).1, (hπ_n_phi n).2.1, (hπ_n_phi n).2.2.1⟩, hconv_phi⟩,
      ⟨π_n, hconv⟩⟩⟩

/-! ### Witness 2: Theorem 3 on `ℝ` with Genuine 2-Step Minorization -/

/-- Joint non-vacuity witness for **Theorem 3** on `ℝ`:
a continuous-state Markov chain with $C = (0, 1)$, $A_n = (-(n+3), n+3)$, unbounded weight
$r(x) = 1 + |x|$, re-entry $\nu = \mathrm{Unif}(1, 2) \neq \phi = \mathrm{Unif}(0, 1)$, where
$P(x, C) = 0$ for all $x \in C$ (so $1$-step minorization fails), yet the $2$-step kernel killed
on exiting $A_1 = (-3, 3)$ satisfies $(P_{A_1}^2)(x, \cdot) \ge \frac{1}{2}\phi$ for $x \in C$.
Jointly satisfies Assumptions A2 and A3 and instantiates Theorem 3. -/
theorem witness_theorem_3 :
    ∃ (P : Kernel ℝ ℝ) (hP : IsMarkovKernel P) (C : Set ℝ) (A : ℕ → Set ℝ)
      (g r : ℝ → ℝ) (lam b : ℝ) (φ ν : Measure ℝ),
      IsTruncationSeq C A ∧
      MStepMinorizationLyapunov P (A 0) C g r lam b 2 φ ∧
      IsProbabilityMeasure ν ∧
      ν (A 0)ᶜ = 0 ∧
      @IsRRegular ℝ _ P hP C r ν ∧
      (∀ x ∈ C, P x C = 0) ∧
      (∀ M : ℝ, ∃ x : ℝ, M < r x) ∧
      (∃ π : Measure ℝ,
        IsProbabilityMeasure π ∧ P.Invariant π ∧
        ∃ π_n : ℕ → Measure ℝ,
          Tendsto (fun n ↦ weightedTVDist r (π_n n) π) atTop (𝓝 0)) := by
  let C : Set ℝ := Ioo (0 : ℝ) 1
  let D : Set ℝ := Ioo (1 : ℝ) 2
  let A : ℕ → Set ℝ := fun n ↦ Ioo (-((n : ℝ) + 3)) ((n : ℝ) + 3)
  have hC : MeasurableSet C := measurableSet_Ioo
  have hD : MeasurableSet D := measurableSet_Ioo
  have hAn : ∀ n, MeasurableSet (A n) := fun _ ↦ measurableSet_Ioo
  let φ : Measure ℝ := volume.restrict C
  let ν : Measure ℝ := volume.restrict D
  let μtail : Measure ℝ := Measure.sum fun k : ℕ ↦
    ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • volume.restrict (Ioo ((k : ℝ) + 3) ((k : ℝ) + 4))
  have hφ_univ : φ univ = 1 := by simp [φ, C, Real.volume_Ioo]
  have hν_univ : ν univ = 1 := by simp [ν, D, Real.volume_Ioo]; norm_num
  have hφ_prob : IsProbabilityMeasure φ := ⟨hφ_univ⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hμtail_univ : μtail univ = 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm : ∀ k : ℕ, (((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) •
        volume.restrict (Ioo ((k : ℝ) + 3) ((k : ℝ) + 4))) univ = (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
      intro k
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioo]
      norm_num
    simp_rw [hterm]
    exact half_geom_sum_one
  have hμtail_prob : IsProbabilityMeasure μtail := ⟨hμtail_univ⟩
  let P : Kernel ℝ ℝ :=
    { toFun := fun x ↦ by
        classical
        exact if x ∈ C then ν
          else if x ∈ D then (2 : ℝ≥0∞)⁻¹ • φ + (2 : ℝ≥0∞)⁻¹ • μtail
          else φ
      measurable' := by
        classical
        refine Measure.measurable_of_measurable_coe _ fun B _ ↦ ?_
        have heq : (fun x : ℝ ↦ (if x ∈ C then ν
            else if x ∈ D then (2 : ℝ≥0∞)⁻¹ • φ + (2 : ℝ≥0∞)⁻¹ • μtail
            else φ) B) = fun x : ℝ ↦
              if x ∈ C then ν B
              else if x ∈ D then ((2 : ℝ≥0∞)⁻¹ • φ + (2 : ℝ≥0∞)⁻¹ • μtail) B
              else φ B := by
          funext x; split_ifs <;> rfl
        rw [heq]
        exact Measurable.ite hC measurable_const
          (Measurable.ite hD measurable_const measurable_const) }
  have hP_C : ∀ {x}, x ∈ C → P x = ν := fun hx ↦ by classical simp [P, hx]
  have hP_D : ∀ {x}, x ∈ D → P x = (2 : ℝ≥0∞)⁻¹ • φ + (2 : ℝ≥0∞)⁻¹ • μtail := fun {x} hx ↦ by
    have hxC : x ∉ C := fun h ↦ by linarith [h.2, hx.1]
    classical simp [P, hxC, hx]
  have hP_else : ∀ {x}, x ∉ C → x ∉ D → P x = φ := fun hC' hD' ↦ by
    classical simp [P, hC', hD']
  have hP : IsMarkovKernel P := by
    refine ⟨fun x ↦ ⟨?_⟩⟩
    by_cases hxC : x ∈ C
    · rw [hP_C hxC, hν_univ]
    · by_cases hxD : x ∈ D
      · rw [hP_D hxD, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          hφ_univ, hμtail_univ, mul_one, ← two_mul,
          ENNReal.mul_inv_cancel (by simp) (by simp)]
      · rw [hP_else hxC hxD, hφ_univ]
  have hA : IsTruncationSeq C A := by
    rw [isTruncationSeq_iff]
    refine ⟨hAn, fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      fun m n hmn x hx ↦ ?_, ?_⟩
    · have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · ext x; simp only [mem_iUnion, mem_univ, iff_true, A, mem_Ioo]
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      refine ⟨n, ?_, ?_⟩
      · linarith [neg_abs_le x]
      · linarith [le_abs_self x]
  have hφC : φ Cᶜ = 0 := by rw [Measure.restrict_apply hC.compl, compl_inter_self, measure_empty]
  have hνA0 : ν (A 0)ᶜ = 0 := by
    rw [Measure.restrict_apply (hAn 0).compl]
    have hempty : (A 0)ᶜ ∩ D = ∅ := by
      ext x; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
      intro hnot hx; exact hnot ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hempty, measure_empty]
  have hν_res_A0 : ν.restrict (A 0) = ν :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hνA0)
  have hφ_res_A0 : φ.restrict (A 0) = φ :=
    Measure.restrict_eq_self_of_ae_mem
      (ae_iff.mpr (measure_mono_null (compl_subset_compl.mpr (hA.subset 0)) hφC))
  have hmin2 : IsSmallSetDoeblinMinorized ((killedKernel P (hAn 0)) ^ 2) C (1 / 2 : ℝ) φ := by
    rw [isSmallSetDoeblinMinorized_iff]
    refine ⟨by norm_num, hφ_prob, fun x hx B hB ↦ ?_⟩
    have := isSFiniteKernel_killedKernel P (hAn 0)
    rw [show (2 : ℕ) = 1 + 1 from rfl, kernel_pow_succ_eq, pow_one,
      Kernel.comp_apply' _ _ _ hB, killedKernel_apply_of_mem P (hAn 0) (hA.subset 0 hx),
      hP_C hx, hν_res_A0]
    have hstep : ∀ y ∈ D, ENNReal.ofReal (1 / 2 : ℝ) * φ B ≤ killedKernel P (hAn 0) y B := by
      intro y hy
      have hyA0 : y ∈ A 0 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [killedKernel_apply_of_mem P (hAn 0) hyA0, hP_D hy, Measure.restrict_add,
        Measure.restrict_smul, hφ_res_A0, add_apply, smul_apply, smul_eq_mul,
        show ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ by
          rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
      exact le_self_add
    have hνD : ν D = 1 := by
      rw [Measure.restrict_apply hD, inter_self]; simp [D, Real.volume_Ioo]; norm_num
    calc ENNReal.ofReal (1 / 2 : ℝ) * φ B
        = ∫⁻ _ in D, ENNReal.ofReal (1 / 2 : ℝ) * φ B ∂ν := by
          rw [lintegral_const, Measure.restrict_apply_univ, hνD, mul_one]
      _ ≤ ∫⁻ y in D, killedKernel P (hAn 0) y B ∂ν := setLIntegral_mono' hD hstep
      _ ≤ ∫⁻ y, killedKernel P (hAn 0) y B ∂ν := setLIntegral_le_lintegral _ _
  let r : ℝ → ℝ := fun x ↦ 1 + |x|
  let g : ℝ → ℝ := fun x ↦ by
    classical exact if x ∈ C then 0 else if x ∈ D then 10 else 1 + |x|
  have hr_meas : Measurable r := measurable_const.add continuous_abs.measurable
  have hg_meas : Measurable g := by
    classical
    exact Measurable.ite hC measurable_const
      (Measurable.ite hD measurable_const (measurable_const.add continuous_abs.measurable))
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ by
    classical dsimp [g]; split_ifs <;> positivity
  have hint_g_φ : ∫⁻ y, ENNReal.ofReal (g y) ∂φ = 0 := by
    rw [lintegral_eq_zero_iff (f := fun y ↦ ENNReal.ofReal (g y))
      (ENNReal.measurable_ofReal.comp hg_meas)]
    filter_upwards [ae_iff.mpr hφC] with y hy
    have hyC : y ∈ C := by simpa using hy
    classical simp [g, hyC]
  have hint_g_ν : ∫⁻ y, ENNReal.ofReal (g y) ∂ν = ENNReal.ofReal 10 := by
    have hae : ∀ᵐ y ∂ν, ENNReal.ofReal (g y) = ENNReal.ofReal 10 := by
      have hνDc : ν Dᶜ = 0 := by
        rw [Measure.restrict_apply hD.compl, compl_inter_self, measure_empty]
      filter_upwards [ae_iff.mpr hνDc] with y hy
      have hyD : y ∈ D := by simpa using hy
      have hyC : y ∉ C := fun h ↦ by linarith [h.2, hyD.1]
      classical simp [g, hyC, hyD]
    rw [lintegral_congr_ae hae, lintegral_const, hν_univ, mul_one]
  have hint_g_tail : ∫⁻ y, ENNReal.ofReal (g y) ∂μtail ≤ ENNReal.ofReal 7 := by
    rw [lintegral_sum_measure]
    refine (tsum_le_tsum fun k ↦ ?_).trans half_geom_weighted_sum_le
    rw [lintegral_smul_measure, smul_eq_mul]
    gcongr
    set Ik : Set ℝ := Ioo ((k : ℝ) + 3) ((k : ℝ) + 4)
    have hIk_vol : volume Ik = 1 := by simp [Ik, Real.volume_Ioo]; norm_num
    calc ∫⁻ y, ENNReal.ofReal (g y) ∂(volume.restrict Ik)
        ≤ ∫⁻ _, ENNReal.ofReal ((k : ℝ) + 5) ∂(volume.restrict Ik) := by
          refine setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
          have hyC : y ∉ C := fun h ↦ by linarith [h.2, hy.1, Nat.cast_nonneg (α := ℝ) k]
          have hyD : y ∉ D := fun h ↦ by linarith [h.2, hy.1, Nat.cast_nonneg (α := ℝ) k]
          have hypos : 0 ≤ y := by linarith [hy.1, Nat.cast_nonneg (α := ℝ) k]
          classical simp only [g, ite_eq_right hyC, ite_eq_right hyD, abs_of_nonneg hypos]
          linarith [hy.2]
      _ = ENNReal.ofReal ((k : ℝ) + 5) := by
          rw [lintegral_const, Measure.restrict_apply_univ, hIk_vol, mul_one]
  have hA3 : MStepMinorizationLyapunov P (A 0) C g r (1 / 2 : ℝ) 12 2 φ := by
    refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, hC, hAn 0, hA.subset 0, by norm_num,
      hg_meas, hg0, hr_meas, fun x ↦ by dsimp [r]; linarith [abs_nonneg x],
      by norm_num, by norm_num, hφ_prob, hφC,
      ⟨0, fun x hx ↦ by classical simp [g, hx]⟩, ?_, hmin2⟩
    intro x
    by_cases hxC : x ∈ C
    · rw [hP_C hxC, hint_g_ν]
      have hgx : g x = 0 := by classical simp [g, hxC]
      have hrx : r x ≤ 2 := by
        dsimp [r]; rw [abs_of_pos hxC.1]; linarith [hxC.2]
      rw [hgx, ENNReal.ofReal_zero, zero_add, indicator_of_mem hxC, Pi.one_apply, mul_one,
        ← ENNReal.ofReal_add (by norm_num) (by dsimp [r]; positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · simp only [indicator_of_notMem hxC, mul_zero, ENNReal.ofReal_zero, add_zero]
      by_cases hxD : x ∈ D
      · rw [hP_D hxD, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
          smul_eq_mul, smul_eq_mul, hint_g_φ, mul_zero, zero_add]
        have hgx : g x = 10 := by classical simp [g, hxC, hxD]
        have hrx : r x ≤ 3 := by
          dsimp [r]; rw [abs_of_pos (by linarith [hxD.1])]; linarith [hxD.2]
        rw [hgx]
        calc (2 : ℝ≥0∞)⁻¹ * ∫⁻ y, ENNReal.ofReal (g y) ∂μtail + ENNReal.ofReal (r x)
            ≤ ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal 7 + ENNReal.ofReal 3 := by
              rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) by
                rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
              gcongr
          _ ≤ ENNReal.ofReal 10 := by
              rw [← ENNReal.ofReal_mul (by norm_num),
                ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
              exact ENNReal.ofReal_le_ofReal (by norm_num)
      · rw [hP_else hxC hxD, hint_g_φ, zero_add]
        have hgx : g x = r x := by classical simp [g, r, hxC, hxD]
        rw [hgx]
  have hreg : @IsRRegular ℝ _ P hP C r ν := by
    have hdrift_compl : ∀ x, x ∉ C →
        ∫⁻ y, ENNReal.ofReal (g y) ∂(P x) + ENNReal.ofReal (r x) ≤ ENNReal.ofReal (g x) := by
      intro x hx; simpa [hx] using hA3.drift x
    exact isRRegular_of_lintegral_g_lt_top P hC hg_meas hr_meas hdrift_compl (ν := ν)
      (by rw [hint_g_ν]; exact ENNReal.ofReal_lt_top)
  have hno_1step : ∀ x ∈ C, P x C = 0 := by
    intro x hx
    rw [hP_C hx, Measure.restrict_apply hC]
    have hempty : C ∩ D = ∅ := by
      ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; linarith [h1.2, h2.1]
    rw [hempty, measure_empty]
  have hr_unbdd : ∀ M : ℝ, ∃ x : ℝ, M < r x := fun M ↦
    ⟨|M| + 1, by dsimp [r]; linarith [le_abs_self M, le_abs_self (|M| + 1)]⟩
  obtain ⟨π, hπ_prob, hπ_inv, _, _, π_n, _, hconv⟩ :=
    theorem_3_m_step_minorization_convergence P hA hA3 hνA0 hreg
  exact ⟨P, hP, C, A, g, r, 1 / 2, 12, φ, ν, hA, hA3, hν_prob, hνA0, hreg,
    hno_1step, hr_unbdd, ⟨π, hπ_prob, hπ_inv, π_n, hconv⟩⟩

/-! ### Witness 3: Repaired Theorem 4 on `ℝ` with Unbounded Jump Rate $\beta(x) = 1 + |x|$ -/

/-- Joint non-vacuity witness for **Repaired Theorem 4** on `ℝ`:
a non-explosive continuous-time Markov jump process with unbounded jump rate $\beta(x) = 1 + |x|$,
unbounded weight $r(x) = 1 + |x|$ (bounded by $2$ on $C = (0, 1)$), atomless embedded jump kernel
$R(x, \{x\}) = 0$, and re-entry $\nu = \mathrm{Unif}(1, 2) \neq \phi = \mathrm{Unif}(0, 1)$
jointly satisfying repaired Assumption A4 (`JumpProcessLyapunov`) and instantiating repaired
Theorem 4. -/
theorem witness_theorem_4 :
    ∃ (β : ℝ → ℝ) (R : Kernel ℝ ℝ) (hR : IsMarkovKernel R) (A : ℕ → Set ℝ) (C : Set ℝ)
      (g r : ℝ → ℝ) (lam : ℝ) (φ ν : Measure ℝ),
      IsTruncationSeq C A ∧
      JumpProcessLyapunov β R (A 0) C g r lam φ ∧
      @IsNonExplosiveJump ℝ _ β R hR ∧
      IsProbabilityMeasure ν ∧
      ν (A 0)ᶜ = 0 ∧
      ∫⁻ x, ENNReal.ofReal (g x) ∂ν < ⊤ ∧
      (∀ M : ℝ, ∃ x : ℝ, M < β x) ∧
      (∀ x : ℝ, R x {x} = 0) ∧
      ν ≠ φ ∧
      (∃ π : Measure ℝ,
        IsJumpProcessStationary β R π ∧
        ∃ π_n : ℕ → Measure ℝ,
          Tendsto (fun n ↦ weightedTVDist r (π_n n) π) atTop (𝓝 0)) := by
  let C : Set ℝ := Ioo (0 : ℝ) 1
  let D : Set ℝ := Ioo (1 : ℝ) 2
  let A : ℕ → Set ℝ := fun n ↦ Ioo (-((n : ℝ) + 2)) ((n : ℝ) + 2)
  have hC : MeasurableSet C := measurableSet_Ioo
  have hD : MeasurableSet D := measurableSet_Ioo
  have hAn : ∀ n, MeasurableSet (A n) := fun _ ↦ measurableSet_Ioo
  let β : ℝ → ℝ := fun x ↦ 1 + |x|
  let r : ℝ → ℝ := fun x ↦ 1 + |x|
  let g : ℝ → ℝ := Cᶜ.indicator (1 : ℝ → ℝ)
  let φ : Measure ℝ := volume.restrict C
  let ν : Measure ℝ := volume.restrict D
  let ψ : Measure ℝ := Measure.sum fun k : ℕ ↦
    ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • volume.restrict (Ioo ((k : ℝ) + 2) ((k : ℝ) + 3))
  have hφ_univ : φ univ = 1 := by simp [φ, C, Real.volume_Ioo]
  have hν_univ : ν univ = 1 := by simp [ν, D, Real.volume_Ioo]; norm_num
  have hφ_prob : IsProbabilityMeasure φ := ⟨hφ_univ⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hψ_univ : ψ univ = 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm : ∀ k : ℕ, (((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) •
        volume.restrict (Ioo ((k : ℝ) + 2) ((k : ℝ) + 3))) univ = (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
      intro k
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioo]
      norm_num
    simp_rw [hterm]
    exact half_geom_sum_one
  have hφC : φ Cᶜ = 0 := by rw [Measure.restrict_apply hC.compl, compl_inter_self, measure_empty]
  have hψC : ψ C = 0 := by
    rw [Measure.sum_apply _ hC]
    refine tsum_eq_zero_iff.mpr fun k ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply hC]
    have hempty : C ∩ Ioo ((k : ℝ) + 2) ((k : ℝ) + 3) = ∅ := by
      ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; linarith [h1.2, h2.1, Nat.cast_nonneg (α := ℝ) k]
    rw [hempty, measure_empty, mul_zero]
  let R : Kernel ℝ ℝ :=
    { toFun := fun x ↦ by
        classical exact if x ∈ C then (2 : ℝ≥0∞)⁻¹ • φ + (2 : ℝ≥0∞)⁻¹ • ψ else φ
      measurable' := by
        classical
        refine Measure.measurable_of_measurable_coe _ fun B _ ↦ ?_
        have heq : (fun x : ℝ ↦
            (if x ∈ C then (2 : ℝ≥0∞)⁻¹ • φ + (2 : ℝ≥0∞)⁻¹ • ψ else φ) B) =
            fun x : ℝ ↦ if x ∈ C then ((2 : ℝ≥0∞)⁻¹ • φ + (2 : ℝ≥0∞)⁻¹ • ψ) B else φ B := by
          funext x; split_ifs <;> rfl
        rw [heq]
        exact Measurable.ite hC measurable_const measurable_const }
  have hR_C : ∀ {x}, x ∈ C → R x = (2 : ℝ≥0∞)⁻¹ • φ + (2 : ℝ≥0∞)⁻¹ • ψ := fun hx ↦ by
    classical simp [R, hx]
  have hR_Cc : ∀ {x}, x ∉ C → R x = φ := fun hx ↦ by classical simp [R, hx]
  have hR : IsMarkovKernel R := by
    refine ⟨fun x ↦ ⟨?_⟩⟩
    by_cases hx : x ∈ C
    · rw [hR_C hx, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        hφ_univ, hψ_univ, mul_one, ← two_mul,
        ENNReal.mul_inv_cancel (by simp) (by simp)]
    · rw [hR_Cc hx, hφ_univ]
  have hA : IsTruncationSeq C A := by
    rw [isTruncationSeq_iff]
    refine ⟨hAn, fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      fun m n hmn x hx ↦ ?_, ?_⟩
    · have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · ext x; simp only [mem_iUnion, mem_univ, iff_true, A, mem_Ioo]
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      refine ⟨n, ?_, ?_⟩
      · linarith [neg_abs_le x]
      · linarith [le_abs_self x]
  have hg_meas : Measurable g := measurable_const.indicator hC.compl
  have hint_g_φ : ∫⁻ y, ENNReal.ofReal (g y) ∂φ = 0 := by
    rw [lintegral_eq_zero_iff (f := fun y ↦ ENNReal.ofReal (g y))
      (ENNReal.measurable_ofReal.comp hg_meas)]
    filter_upwards [ae_iff.mpr hφC] with y hy
    have hyC : y ∈ C := by simpa using hy
    simp [g, hyC]
  have hint_g_ψ : ∫⁻ y, ENNReal.ofReal (g y) ∂ψ = 1 := by
    have hae : ∀ᵐ y ∂ψ, ENNReal.ofReal (g y) = 1 := by
      filter_upwards [ae_iff.mpr (by simpa using hψC : ψ {y | ¬y ∉ C} = 0)] with y hy
      simp [g, hy]
    rw [lintegral_congr_ae hae, lintegral_const, hψ_univ, one_mul]
  have hA4 : JumpProcessLyapunov β R (A 0) C g r (1 / 2 : ℝ) φ := by
    refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, hC, hAn 0, hA.subset 0,
      measurable_const.add continuous_abs.measurable, fun x ↦ by dsimp [β]; linarith [abs_nonneg x],
      hg_meas, fun x ↦ by by_cases hx : x ∈ C <;> simp [g, hx],
      measurable_const.add continuous_abs.measurable, fun x ↦ by dsimp [r]; linarith [abs_nonneg x],
      by norm_num, hφ_prob, hφC, ⟨2, fun x hx ↦ ?_⟩, ⟨2, fun x hx ↦ ?_⟩, ?_, ?_⟩
    · have hβ_le : β x ≤ 2 := by dsimp [β]; rw [abs_of_pos hx.1]; linarith [hx.2]
      have hβ_ge : 1 ≤ β x := by dsimp [β]; linarith [abs_nonneg x]
      have hgx : g x = 0 := by simp [g, hx]
      rw [hgx, mul_zero, zero_add, add_zero, hR_C hx, lintegral_add_measure,
        lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul,
        hint_g_φ, hint_g_ψ, mul_zero, zero_add, mul_one,
        show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) by
          rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_mul (by linarith),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hinv : (β x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hβ_ge
      linarith
    · dsimp [r]; rw [abs_of_pos hx.1]; linarith [hx.2]
    · intro x hx
      rw [hR_Cc hx, hint_g_φ, mul_zero, zero_add]
      have hgx : g x = 1 := by simp [g, hx]
      rw [hgx, mul_one]
    · rw [isSmallSetDoeblinMinorized_iff]
      refine ⟨by norm_num, hφ_prob, fun x hx B _ ↦ ?_⟩
      rw [hR_C hx, add_apply, smul_apply, smul_eq_mul,
        show ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ by
          rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
      exact le_self_add
  have hnonexp : @IsNonExplosiveJump ℝ _ β R hR := by
    rw [isNonExplosiveJump_iff]
    intro x
    have hstep_ae : ∀ j : ℕ, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) R,
        ω j ∉ C → ω (j + 1) ∈ C := by
      intro j
      rw [ae_iff]
      have hset : {ω : ℕ → ℝ | ¬(ω j ∉ C → ω (j + 1) ∈ C)} =
          (fun ω : ℕ → ℝ ↦ (ω j, ω (j + 1))) ⁻¹' (Cᶜ ×ˢ Cᶜ) := by
        ext ω; simp
      rw [hset, ← Measure.map_apply ((measurable_pi_apply j).prodMk (measurable_pi_apply (j + 1)))
        (hC.compl.prod hC.compl),
        TauCeti.Probability.markovChainLaw_map_pair_succ (Measure.dirac x) R j,
        Measure.compProd_apply (hC.compl.prod hC.compl)]
      refine (lintegral_eq_zero_iff'
        (R.measurable_kernel_prodMk_left (hC.compl.prod hC.compl)).aemeasurable).mpr ?_
      refine ae_of_all _ fun y ↦ ?_
      dsimp only [Pi.zero_apply]
      by_cases hy : y ∈ C
      · have : Prod.mk y ⁻¹' (Cᶜ ×ˢ Cᶜ) = ∅ := by ext z; simp [hy]
        rw [this, measure_empty]
      · have : Prod.mk y ⁻¹' (Cᶜ ×ˢ Cᶜ) = Cᶜ := by ext z; simp [hy]
        rw [this, hR_Cc hy, hφC]
    filter_upwards [ae_all_iff.mpr hstep_ae] with ω hω
    refine eq_top_iff.mpr ?_
    rw [ENNReal.tsum_eq_iSup_nat]
    refine le_of_forall_lt fun c hc ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * c.toReal)
    have hc_ne : c ≠ ⊤ := hc.ne
    have hpair : ∀ k : ℕ, (2 : ℝ≥0∞)⁻¹ ≤
        ENNReal.ofReal (β (ω (2 * k)))⁻¹ + ENNReal.ofReal (β (ω (2 * k + 1)))⁻¹ := by
      intro k
      have hbound : ∀ y ∈ C, (2 : ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal (β y)⁻¹ := fun y hy ↦ by
        rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 : ℝ)⁻¹ by
          rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
        refine ENNReal.ofReal_le_ofReal (inv_anti₀ (by dsimp [β]; linarith [abs_nonneg y]) ?_)
        dsimp [β]; rw [abs_of_pos hy.1]; linarith [hy.2]
      by_cases h1 : ω (2 * k) ∈ C
      · exact (hbound _ h1).trans le_self_add
      · exact (hbound _ (hω (2 * k) h1)).trans le_add_self
    have hsum_ge : (N : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ≤
        ∑ j ∈ Finset.range (2 * N), ENNReal.ofReal (β (ω j))⁻¹ := by
      have hsplit : ∀ M : ℕ, (∑ j ∈ Finset.range (2 * M), ENNReal.ofReal (β (ω j))⁻¹) =
          ∑ k ∈ Finset.range M,
            (ENNReal.ofReal (β (ω (2 * k)))⁻¹ + ENNReal.ofReal (β (ω (2 * k + 1)))⁻¹) := by
        intro M
        induction M with
        | zero => simp
        | succ m ihm =>
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, ihm, Finset.sum_range_succ, add_assoc]
      rw [hsplit N]
      calc (N : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹
          = ∑ _ ∈ Finset.range N, (2 : ℝ≥0∞)⁻¹ := by simp
        _ ≤ ∑ k ∈ Finset.range N,
              (ENNReal.ofReal (β (ω (2 * k)))⁻¹ + ENNReal.ofReal (β (ω (2 * k + 1)))⁻¹) :=
            Finset.sum_le_sum fun k _ ↦ hpair k
    have hc_lt : c < (N : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.ofReal_toReal hc_ne,
        show (N : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((N : ℝ) / 2) by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg N),
            ENNReal.ofReal_natCast, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := c)])).mpr
        (by linarith)
    exact lt_of_lt_of_le (lt_of_lt_of_le hc_lt hsum_ge)
      (le_iSup (fun n : ℕ ↦ ∑ j ∈ Finset.range n, ENNReal.ofReal (β (ω j))⁻¹) (2 * N))
  have hνA0 : ν (A 0)ᶜ = 0 := by
    rw [Measure.restrict_apply (hAn 0).compl]
    have hempty : (A 0)ᶜ ∩ D = ∅ := by
      ext x; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
      intro hnot hx; exact hnot ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hempty, measure_empty]
  have hνg : ∫⁻ x, ENNReal.ofReal (g x) ∂ν < ⊤ := by
    calc ∫⁻ x, ENNReal.ofReal (g x) ∂ν
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂ν := lintegral_mono fun x ↦ by
          by_cases hx : x ∈ C <;> simp [g, hx]
      _ = 1 := by simp [hν_univ]
      _ < ⊤ := ENNReal.one_lt_top
  have hβ_unbdd : ∀ M : ℝ, ∃ x : ℝ, M < β x := fun M ↦
    ⟨|M| + 1, by dsimp [β]; linarith [le_abs_self M, le_abs_self (|M| + 1)]⟩
  have hno_self : ∀ x : ℝ, R x {x} = 0 := by
    intro x
    have hφ_sing : φ {x} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton x)]
      exact measure_mono_null inter_subset_left (by simp)
    have hψ_sing : ψ {x} = 0 := by
      rw [Measure.sum_apply _ (measurableSet_singleton x)]
      refine tsum_eq_zero_iff.mpr fun k ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton x)]
      rw [measure_mono_null inter_subset_left (by simp), mul_zero]
    by_cases hx : x ∈ C
    · rw [hR_C hx, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        hφ_sing, hψ_sing, mul_zero, add_zero]
    · rw [hR_Cc hx, hφ_sing]
  have hν_ne : ν ≠ φ := by
    intro h
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ C) h
    have hνC : ν C = 0 := by
      rw [Measure.restrict_apply hC]
      have hempty : C ∩ D = ∅ := by
        ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; linarith [h1.2, h2.1]
      rw [hempty, measure_empty]
    have hφC1 : φ C = 1 := by rw [Measure.restrict_apply hC, inter_self]; simp [C, Real.volume_Ioo]
    rw [hνC, hφC1] at h1
    exact zero_ne_one h1
  obtain ⟨π, hπ_stat, _, _, π_n, _, hconv⟩ :=
    theorem_4_markov_jump_process_convergence hA hA4 hnonexp hνA0 hνg
  exact ⟨β, R, hR, A, C, g, r, 1 / 2, φ, ν, hA, hA4, hnonexp, hν_prob, hνA0, hνg,
    hβ_unbdd, hno_self, hν_ne, ⟨π, hπ_stat, π_n, hconv⟩⟩

end Papers.arxiv_2206_11738
