module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikram Das, Atanu Manna, "On the
   improvements of Hardy and Copson inequalities", arXiv:2209.02612,
   https://arxiv.org/abs/2209.02612, DOI: https://doi.org/10.1007/s13398-023-01426-6. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.WeightedHardy
public import PaperLib.Analysis.SequenceSpace.FKPHardy

/-!
# Generalized Improved Discrete Hardy Inequalities

This module formalizes Section 2 of Bikram Das and Atanu Manna,
*On the improvements of Hardy and Copson inequalities* (`arXiv:2209.02612`,
`main.tex`, lines 242–420), built on
`PaperLib.Analysis.SequenceSpace.WeightedHardy` and
`PaperLib.Analysis.SequenceSpace.FKPHardy`:

* **Generalized weighted discrete Hardy identity, inequality, and optimality**: finite-horizon
  and finitely supported remainder identities, the generalized weighted discrete Hardy inequality
  for `A ∈ C_c(ℕ₀)` with `A 0 = 0`, and the pointwise cutoff optimality criterion (without
  requiring monotonicity of the cutoff sequence `γ^N`).
* **Krejčířík et al. specialization (`λ_n = 1`)**: unweighted Hardy potential `krejcirikWeight g`
  and its corresponding inequality and cutoff optimality criterion.
* **Gupta specialization (`λ_n = n^{-α}`, `g_n = n^β`)**: power-weighted Hardy potential
  `guptaWeight α β`, its closed-form formulas at `n = 1` and `n ≥ 2` (and unified closed form for
  `β > 0`), and the power-weighted discrete Hardy inequality.
* **Power weights (`g_n = n^β`) and Keller–Pinchover–Pogorzelski specialization (`β = 1/2`)**:
  strict quadratic lower bounds for `0 < β < 1` and non-decreasing `λ_n > 0`, the `β = 1/2`
  weight identity and `1/(8n^2)` lower bound, identification of `kppWeight` with
  `fkpHardyWeight 2`, optimality for `0 < β ≤ 1/2` and `λ_n ≥ 1`, and a non-degenerate witness
  with `λ_n = n`, `β = 1/3`, and `A = Finsupp.single 1 1`.

## Main declarations

* `Papers.arxiv_2209_02612.weighted_hardy_remainder_identity_finset`,
  `Papers.arxiv_2209_02612.weighted_hardy_remainder_identity_finsupp`,
  `Papers.arxiv_2209_02612.weighted_hardy_inequality_finsupp`,
  `Papers.arxiv_2209_02612.weighted_hardy_optimal`.
* `Papers.arxiv_2209_02612.krejcirikWeight`, `Papers.arxiv_2209_02612.krejcirikWeight_def`,
  `Papers.arxiv_2209_02612.krejcirikWeight_zero`, `Papers.arxiv_2209_02612.krejcirikWeight_one`,
  `Papers.arxiv_2209_02612.krejcirikWeight_apply_of_two_le`,
  `Papers.arxiv_2209_02612.krejcirik_hardy_inequality_finsupp`,
  `Papers.arxiv_2209_02612.krejcirik_hardy_optimal`.
* `Papers.arxiv_2209_02612.guptaWeight`, `Papers.arxiv_2209_02612.guptaWeight_def`,
  `Papers.arxiv_2209_02612.guptaWeight_zero`, `Papers.arxiv_2209_02612.guptaWeight_one`,
  `Papers.arxiv_2209_02612.guptaWeight_apply_of_two_le`,
  `Papers.arxiv_2209_02612.guptaWeight_apply_of_pos_exp`,
  `Papers.arxiv_2209_02612.gupta_hardy_inequality_finsupp`.
* `Papers.arxiv_2209_02612.weighted_hardy_power_pointwise_gt`,
  `Papers.arxiv_2209_02612.weighted_hardy_power_strict_chain`.
* `Papers.arxiv_2209_02612.weighted_hardy_half_weight_eq`,
  `Papers.arxiv_2209_02612.weighted_hardy_half_pointwise_gt`.
* `Papers.arxiv_2209_02612.kppWeight`, `Papers.arxiv_2209_02612.kppWeight_def`,
  `Papers.arxiv_2209_02612.kppWeight_zero`, `Papers.arxiv_2209_02612.kppWeight_eq`,
  `Papers.arxiv_2209_02612.kppWeight_eq_fkpHardyWeight`,
  `Papers.arxiv_2209_02612.kpp_hardy_strict_chain`.
* `Papers.arxiv_2209_02612.weighted_hardy_power_strict_ineq`,
  `Papers.arxiv_2209_02612.weighted_hardy_power_optimal`.
* `Papers.arxiv_2209_02612.weighted_hardy_witness_linear`.

## Source correspondence

* `main.tex`, Section 2 (lines 242–420):
  - Theorem 2.1 (`\label{THMIDHI}`, `(\ref{GIMHI})`, `(\ref{LIMCOND})`, `(\ref{THM1IDN})`):
    `weighted_hardy_remainder_identity_finset`, `weighted_hardy_remainder_identity_finsupp`,
    `weighted_hardy_inequality_finsupp`, `weighted_hardy_optimal`.
  - Corollary 2.2 (Theorem 10 of `[DKALFS]`):
    `krejcirikWeight`, `krejcirik_hardy_inequality_finsupp`, `krejcirik_hardy_optimal`.
  - Corollary 2.3 (Gupta `[SGA]`):
    `guptaWeight`, `gupta_hardy_inequality_finsupp`.
  - Remark 2.4 & `(\ref{RBETA})`:
    `weighted_hardy_power_pointwise_gt`, `weighted_hardy_power_strict_chain`.
  - Remark 2.5:
    `weighted_hardy_half_weight_eq`, `weighted_hardy_half_pointwise_gt`.
  - Corollary 2.6 (Keller–Pinchover–Pogorzelski `[MKR]`):
    `kppWeight`, `kppWeight_eq_fkpHardyWeight`, `kpp_hardy_strict_chain`.
  - Theorem 2.7:
    `weighted_hardy_power_strict_ineq`, `weighted_hardy_power_optimal`.

## Formalization Notes

* Proof discrepancy in Theorem 2.7 (`\label{THMOPTI}`, `main.tex` lines 389–413): the proof
  defines cutoffs `γ_n^N = (2 log N - √λ_n log n) / log N` for `N ≤ n ≤ N^2`, omits the
  boundary transition terms at `n = N` and `n = N^2 + 1` (which do not vanish whenever `λ_n > 1`,
  even for constant `λ_n = 2`), and reverses the inequality when `λ_{n-1} < λ_n` at line 404.
  The theorem statement itself holds unconditionally as stated (without monotonicity of `λ`) via
  the unweighted logarithmic cutoff in `SequenceSpace.hardyPotentialWeight_power_optimal`.
* Routine formalization notes: non-nullness `A ≠ 0` is made explicit for the strict lower bounds
  in `(\ref{RBETA})` and Theorem 2.7 (both sides vanish at `A = 0`); positivity `λ_n > 0` is made
  explicit in Remarks 2.4–2.5; and at `n = 1` the `g_0 = 0` convention yields
  `guptaWeight α β 1 = 1 + 2^α - 2^(α + β)` for all `α, β ∈ ℝ`, matching the general formula
  `(n : ℝ)^α * (1 + (1 + 1/n)^α - (1 - 1/n)^β - (1 + 1/n)^(α + β))` whenever `β > 0`.
-/

public section

open Filter Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2209_02612

open SequenceSpace

private lemma sum_Icc_one_eq_sum_range_paper {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.range N, f (n + 1) :=
  (Finset.sum_bij (fun n _ ↦ n + 1)
    (fun _ hn ↦ by rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun n hn ↦ ⟨n - 1, by rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega,
      by rw [Finset.mem_Icc] at hn; omega⟩)
    (fun _ _ ↦ rfl)).symm

private lemma sum_Icc_two_eq_sum_range_paper {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, f n = ∑ n ∈ Finset.range (N - 1), f (n + 2) :=
  (Finset.sum_bij (fun n _ ↦ n + 2)
    (fun _ hn ↦ by rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun n hn ↦ ⟨n - 2, by rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega,
      by rw [Finset.mem_Icc] at hn; omega⟩)
    (fun _ _ ↦ rfl)).symm

private lemma finsupp_eq_zero_of_sup_lt_paper {𝕜 : Type*} [Zero 𝕜] (φ : ℕ →₀ 𝕜) {n : ℕ}
    (hn : φ.support.sup id < n) : φ n = 0 := by
  by_contra hne
  have hle : n ≤ φ.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hne)
  omega

/-! ### Generalized weighted Hardy remainder identity, inequality, and optimality -/

section WeightedHardyMain

/-- Finite-horizon weighted discrete Hardy remainder identity: for strictly positive sequences
`lam n > 0` and `g n > 0` (`n ≥ 1`) and any `A : ℕ → 𝕜` with `A 0 = 0`, the quadratic remainder
sum plus the weighted potential sum and boundary term equals the weighted discrete gradient energy
on `Finset.Icc 1 N`. -/
theorem weighted_hardy_remainder_identity_finset {𝕜 : Type*} [RCLike 𝕜] {lam g : ℕ → ℝ}
    (hlam : ∀ n ≥ 1, 0 < lam n) (hg : ∀ n ≥ 1, 0 < g n) {A : ℕ → 𝕜} (hA0 : A 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N,
        ‖(Real.sqrt (g (n - 1) / g n) : 𝕜) * A n -
            (Real.sqrt (g n / g (n - 1)) : 𝕜) * A (n - 1)‖ ^ 2 / lam n +
      ∑ n ∈ Finset.Icc 1 N, hardyPotentialWeight lam g n * ‖A n‖ ^ 2 +
      (if N = 0 then 0 else (g (N + 1) - g N) / (lam (N + 1) * g N) * ‖A N‖ ^ 2) =
      ∑ n ∈ Finset.Icc 1 N, ‖A n - A (n - 1)‖ ^ 2 / lam n := by
  linarith [discrete_weighted_hardy_eq hlam hg hA0 N]

/-- Infinite-series weighted discrete Hardy remainder identity for finitely supported `A : ℕ →₀ 𝕜`
with `A 0 = 0`: the boundary term vanishes beyond the support of `A`, leaving the exact sum of the
nonnegative remainder series and the `hardyPotentialWeight lam g` series equal to the weighted
discrete gradient energy. -/
theorem weighted_hardy_remainder_identity_finsupp {𝕜 : Type*} [RCLike 𝕜] {lam g : ℕ → ℝ}
    (hlam : ∀ n ≥ 1, 0 < lam n) (hg : ∀ n ≥ 1, 0 < g n) {A : ℕ →₀ 𝕜} (hA0 : A 0 = 0) :
    ∑' n : ℕ,
        ‖(Real.sqrt (g (n + 1) / g (n + 2)) : 𝕜) * A (n + 2) -
            (Real.sqrt (g (n + 2) / g (n + 1)) : 𝕜) * A (n + 1)‖ ^ 2 / lam (n + 2) +
      ∑' n : ℕ, hardyPotentialWeight lam g (n + 1) * ‖A (n + 1)‖ ^ 2 =
      ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ 2 / lam (n + 1) := by
  let N : ℕ := A.support.sup id + 1
  have hzero_rem : ∀ n ∉ Finset.range (N - 1),
      ‖(Real.sqrt (g (n + 1) / g (n + 2)) : 𝕜) * A (n + 2) -
          (Real.sqrt (g (n + 2) / g (n + 1)) : 𝕜) * A (n + 1)‖ ^ 2 / lam (n + 2) = 0 :=
    fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      simp [finsupp_eq_zero_of_sup_lt_paper A (by omega : A.support.sup id < n + 2),
        finsupp_eq_zero_of_sup_lt_paper A (by omega : A.support.sup id < n + 1)]
  have hzero_pot : ∀ n ∉ Finset.range N,
      hardyPotentialWeight lam g (n + 1) * ‖A (n + 1)‖ ^ 2 = 0 := fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    simp [finsupp_eq_zero_of_sup_lt_paper A (by omega : A.support.sup id < n + 1)]
  have hzero_rhs : ∀ n ∉ Finset.range N, ‖A (n + 1) - A n‖ ^ 2 / lam (n + 1) = 0 :=
    fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      simp [finsupp_eq_zero_of_sup_lt_paper A (by omega : A.support.sup id < n + 1),
        finsupp_eq_zero_of_sup_lt_paper A (by omega : A.support.sup id < n)]
  have hrem_icc :
      ∑ n ∈ Finset.range (N - 1),
          ‖(Real.sqrt (g (n + 1) / g (n + 2)) : 𝕜) * A (n + 2) -
              (Real.sqrt (g (n + 2) / g (n + 1)) : 𝕜) * A (n + 1)‖ ^ 2 / lam (n + 2) =
        ∑ k ∈ Finset.Icc 2 N,
          ‖(Real.sqrt (g (k - 1) / g k) : 𝕜) * A k -
              (Real.sqrt (g k / g (k - 1)) : 𝕜) * A (k - 1)‖ ^ 2 / lam k := by
    rw [sum_Icc_two_eq_sum_range_paper
      (fun k ↦ ‖(Real.sqrt (g (k - 1) / g k) : 𝕜) * A k -
        (Real.sqrt (g k / g (k - 1)) : 𝕜) * A (k - 1)‖ ^ 2 / lam k) N]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [show n + 2 - 1 = n + 1 by omega]
  have hpot_icc : ∑ n ∈ Finset.range N, hardyPotentialWeight lam g (n + 1) * ‖A (n + 1)‖ ^ 2 =
      ∑ k ∈ Finset.Icc 1 N, hardyPotentialWeight lam g k * ‖A k‖ ^ 2 :=
    (sum_Icc_one_eq_sum_range_paper (fun k ↦ hardyPotentialWeight lam g k * ‖A k‖ ^ 2) N).symm
  have hrhs_icc : ∑ n ∈ Finset.range N, ‖A (n + 1) - A n‖ ^ 2 / lam (n + 1) =
      ∑ k ∈ Finset.Icc 1 N, ‖A k - A (k - 1)‖ ^ 2 / lam k := by
    rw [sum_Icc_one_eq_sum_range_paper (fun k ↦ ‖A k - A (k - 1)‖ ^ 2 / lam k) N]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Nat.add_sub_cancel]
  have hfin := weighted_hardy_remainder_identity_finset hlam hg hA0 N
  have hAN : A N = 0 := finsupp_eq_zero_of_sup_lt_paper A (by omega : A.support.sup id < N)
  simp only [show N ≠ 0 by omega, ↓reduceIte, hAN, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero] at hfin
  rw [tsum_eq_sum hzero_rem, tsum_eq_sum hzero_pot, tsum_eq_sum hzero_rhs, hrem_icc, hpot_icc,
    hrhs_icc]
  exact hfin

/-- Generalized weighted discrete Hardy inequality for finitely supported `A : ℕ →₀ 𝕜` with
`A 0 = 0`, assuming `lam n > 0` and `g n > 0` for all `n ≥ 1`. -/
theorem weighted_hardy_inequality_finsupp {𝕜 : Type*} [RCLike 𝕜] {lam g : ℕ → ℝ}
    (hlam : ∀ n ≥ 1, 0 < lam n) (hg : ∀ n ≥ 1, 0 < g n) {A : ℕ →₀ 𝕜} (hA0 : A 0 = 0) :
    ∑' n : ℕ, hardyPotentialWeight lam g (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ 2 / lam (n + 1) :=
  discrete_weighted_hardy_le_finsupp hlam hg hA0

/-- Cutoff optimality criterion for `hardyPotentialWeight lam g`: if `wtilde n ≥ w_n(λ, g)` for
all `n ≥ 1` satisfies the weighted discrete Hardy inequality on all `A : ℕ →₀ 𝕜` with `A 0 = 0`,
and `γ : ℕ → ℕ →₀ ℝ` tends pointwise to `1` on `n ≥ 1` with vanishing weighted gradient energy
`∑' n, (g (n + 2) * g (n + 1) / lam (n + 2)) * (γ N (n + 2) - γ N (n + 1)) ^ 2 → 0`, then
`wtilde n = hardyPotentialWeight lam g n` for every `n ≥ 1`. Note that pointwise monotonicity
`γ N ≤ γ (N + 1)` is not required, generalizing the classical monotone-convergence argument. -/
theorem weighted_hardy_optimal {𝕜 : Type*} [RCLike 𝕜] {lam g wtilde : ℕ → ℝ}
    (hlam : ∀ n ≥ 1, 0 < lam n) (hg : ∀ n ≥ 1, 0 < g n)
    (hw_le : ∀ n ≥ 1, hardyPotentialWeight lam g n ≤ wtilde n)
    (hineq : ∀ A : ℕ →₀ 𝕜, A 0 = 0 →
      ∑' n : ℕ, wtilde (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
        ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ 2 / lam (n + 1))
    (γ : ℕ → ℕ →₀ ℝ) (hγ_tendsto : ∀ n ≥ 1, Tendsto (fun N ↦ γ N n) atTop (𝓝 1))
    (hγ_energy : Tendsto (fun N ↦ ∑' n : ℕ,
      (g (n + 2) * g (n + 1) / lam (n + 2)) * (γ N (n + 2) - γ N (n + 1)) ^ 2) atTop (𝓝 0)) :
    ∀ n ≥ 1, wtilde n = hardyPotentialWeight lam g n :=
  discrete_weighted_hardy_optimal hlam hg hw_le hineq γ hγ_tendsto hγ_energy

end WeightedHardyMain

/-! ### Unweighted specialization (`λ_n = 1`) -/

section KrejcirikSpecialization

/-- Unweighted discrete Hardy potential `w_n(g) = hardyPotentialWeight (fun _ ↦ 1) g n`, equal
to `2 - g (n - 1) / g n - g (n + 1) / g n` for `n ≥ 1` under the convention `g 0 = 0`. -/
noncomputable def krejcirikWeight (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  hardyPotentialWeight (fun _ ↦ 1) g n

/-- Definitional unfolding of `krejcirikWeight`. -/
theorem krejcirikWeight_def (g : ℕ → ℝ) (n : ℕ) :
    krejcirikWeight g n = hardyPotentialWeight (fun _ ↦ 1) g n := (rfl)

/-- `krejcirikWeight g 0 = 0`. -/
@[simp]
theorem krejcirikWeight_zero (g : ℕ → ℝ) : krejcirikWeight g 0 = 0 :=
  hardyPotentialWeight_zero (fun _ ↦ 1) g

/-- At `n = 1`, `krejcirikWeight g 1 = 2 - g 2 / g 1`. -/
@[simp]
theorem krejcirikWeight_one (g : ℕ → ℝ) : krejcirikWeight g 1 = 2 - g 2 / g 1 := by
  rw [krejcirikWeight_def, hardyPotentialWeight_one]
  norm_num

/-- Closed form of `krejcirikWeight g n` for `n ≥ 2`: `2 - g (n - 1) / g n - g (n + 1) / g n`. -/
theorem krejcirikWeight_apply_of_two_le (g : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    krejcirikWeight g n = 2 - g (n - 1) / g n - g (n + 1) / g n := by
  rw [krejcirikWeight_def, hardyPotentialWeight_apply_of_two_le (fun _ ↦ 1) g hn]
  norm_num

/-- Unweighted discrete Hardy inequality for `krejcirikWeight g`: when `g n > 0` for all `n ≥ 1`
and `A : ℕ →₀ 𝕜` satisfies `A 0 = 0`, `∑' n, krejcirikWeight g (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
∑' n, ‖A (n + 1) - A n‖ ^ 2`. -/
theorem krejcirik_hardy_inequality_finsupp {𝕜 : Type*} [RCLike 𝕜] {g : ℕ → ℝ}
    (hg : ∀ n ≥ 1, 0 < g n) {A : ℕ →₀ 𝕜} (hA0 : A 0 = 0) :
    ∑' n : ℕ, krejcirikWeight g (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ 2 := by
  simpa only [krejcirikWeight_def, div_one] using
    weighted_hardy_inequality_finsupp (lam := fun _ ↦ 1) (fun _ _ ↦ zero_lt_one) hg hA0

/-- Cutoff optimality criterion for `krejcirikWeight g`: if `wtilde ≥ krejcirikWeight g` on `n ≥ 1`
satisfies the unweighted discrete Hardy inequality on all `A : ℕ →₀ 𝕜` with `A 0 = 0`, and
`γ : ℕ → ℕ →₀ ℝ` tends pointwise to `1` on `n ≥ 1` with
`∑' n, (g (n + 2) * g (n + 1)) * (γ N (n + 2) - γ N (n + 1)) ^ 2 → 0`, then
`wtilde n = krejcirikWeight g n` for every `n ≥ 1`. -/
theorem krejcirik_hardy_optimal {𝕜 : Type*} [RCLike 𝕜] {g wtilde : ℕ → ℝ}
    (hg : ∀ n ≥ 1, 0 < g n) (hw_le : ∀ n ≥ 1, krejcirikWeight g n ≤ wtilde n)
    (hineq : ∀ A : ℕ →₀ 𝕜, A 0 = 0 →
      ∑' n : ℕ, wtilde (n + 1) * ‖A (n + 1)‖ ^ 2 ≤ ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ 2)
    (γ : ℕ → ℕ →₀ ℝ) (hγ_tendsto : ∀ n ≥ 1, Tendsto (fun N ↦ γ N n) atTop (𝓝 1))
    (hγ_energy : Tendsto (fun N ↦ ∑' n : ℕ,
      (g (n + 2) * g (n + 1)) * (γ N (n + 2) - γ N (n + 1)) ^ 2) atTop (𝓝 0)) :
    ∀ n ≥ 1, wtilde n = krejcirikWeight g n := by
  refine weighted_hardy_optimal (𝕜 := 𝕜) (lam := fun _ ↦ 1) (fun _ _ ↦ zero_lt_one) hg hw_le ?_
    γ hγ_tendsto ?_
  · intro A hA0
    simpa only [div_one] using hineq A hA0
  · simpa only [div_one] using hγ_energy

end KrejcirikSpecialization

/-! ### Power-weight specialization (`λ_n = n^{-α}`, `g_n = n^β`) -/

section GuptaSpecialization

/-- Power-weighted discrete Hardy potential `w_n(α, β) = hardyPotentialWeight (fun k ↦ k ^ (-α))
(fun k ↦ k ^ β) n` for exponents `α, β : ℝ`. -/
noncomputable def guptaWeight (α β : ℝ) (n : ℕ) : ℝ :=
  hardyPotentialWeight (fun k ↦ (k : ℝ) ^ (-α)) (fun k ↦ (k : ℝ) ^ β) n

/-- Definitional unfolding of `guptaWeight`. -/
theorem guptaWeight_def (α β : ℝ) (n : ℕ) :
    guptaWeight α β n = hardyPotentialWeight (fun k ↦ (k : ℝ) ^ (-α)) (fun k ↦ (k : ℝ) ^ β) n :=
  (rfl)

/-- `guptaWeight α β 0 = 0`. -/
@[simp]
theorem guptaWeight_zero (α β : ℝ) : guptaWeight α β 0 = 0 :=
  hardyPotentialWeight_zero _ _

/-- At `n = 1`, `guptaWeight α β 1 = 1 + 2 ^ α - 2 ^ (α + β)` for all `α, β : ℝ`. -/
@[simp]
theorem guptaWeight_one (α β : ℝ) :
    guptaWeight α β 1 = 1 + (2 : ℝ) ^ α - (2 : ℝ) ^ (α + β) := by
  rw [guptaWeight_def, hardyPotentialWeight_one]
  simp only [Nat.cast_one, Real.one_rpow, Nat.cast_ofNat, div_one, mul_one, one_div]
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  rw [Real.rpow_neg h2_pos.le, inv_inv, div_eq_mul_inv, inv_inv,
    ← Real.rpow_add h2_pos, add_comm β α]

/-- Closed form of `guptaWeight α β n` for `n ≥ 2` and all `α, β : ℝ`. -/
theorem guptaWeight_apply_of_two_le (α β : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    guptaWeight α β n =
      (n : ℝ) ^ α * (1 + (1 + 1 / (n : ℝ)) ^ α - (1 - 1 / (n : ℝ)) ^ β -
        (1 + 1 / (n : ℝ)) ^ (α + β)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hn_sub : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hn_add : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hsub_eq : ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp [hn_pos.ne']
  have hadd_eq : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
    push_cast
    field_simp [hn_pos.ne']
  have hterm1 : 1 / (n : ℝ) ^ (-α) = (n : ℝ) ^ α := by
    rw [Real.rpow_neg hn_pos.le, one_div, inv_inv]
  have hterm2 : 1 / ((n + 1 : ℕ) : ℝ) ^ (-α) = (n : ℝ) ^ α * (1 + 1 / (n : ℝ)) ^ α := by
    rw [Real.rpow_neg hn_add.le, one_div, inv_inv, ← hadd_eq,
      Real.div_rpow hn_add.le hn_pos.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hn_pos α).ne']
  have hterm3 : ((n - 1 : ℕ) : ℝ) ^ β / ((n : ℝ) ^ (-α) * (n : ℝ) ^ β) =
      (n : ℝ) ^ α * (1 - 1 / (n : ℝ)) ^ β := by
    rw [Real.rpow_neg hn_pos.le, ← hsub_eq, Real.div_rpow hn_sub.le hn_pos.le]
    have hna : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn_pos α).ne'
    have hnb : (n : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos hn_pos β).ne'
    field_simp [hna, hnb]
  have hterm4 : ((n + 1 : ℕ) : ℝ) ^ β / (((n + 1 : ℕ) : ℝ) ^ (-α) * (n : ℝ) ^ β) =
      (n : ℝ) ^ α * (1 + 1 / (n : ℝ)) ^ (α + β) := by
    rw [Real.rpow_neg hn_add.le, ← hadd_eq, Real.div_rpow hn_add.le hn_pos.le,
      Real.rpow_add hn_add, Real.rpow_add hn_pos]
    have hna : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn_pos α).ne'
    have hnb : (n : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos hn_pos β).ne'
    have hma : ((n + 1 : ℕ) : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn_add α).ne'
    field_simp [hna, hnb, hma]
  rw [guptaWeight_def, hardyPotentialWeight_apply_of_two_le _ _ hn,
    hterm1, hterm2, hterm3, hterm4]
  ring

/-- Unified closed form of `guptaWeight α β n` for all `n ≥ 1` whenever `0 < β`. -/
theorem guptaWeight_apply_of_pos_exp {α β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) :
    guptaWeight α β n =
      (n : ℝ) ^ α * (1 + (1 + 1 / (n : ℝ)) ^ α - (1 - 1 / (n : ℝ)) ^ β -
        (1 + 1 / (n : ℝ)) ^ (α + β)) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [guptaWeight_one]
    simp only [Nat.cast_one, Real.one_rpow, div_one, sub_self, Real.zero_rpow hβ.ne', sub_zero,
      one_mul]
    norm_num
  · exact guptaWeight_apply_of_two_le α β hn2

/-- Power-weighted discrete Hardy inequality for `guptaWeight α β`: for all `α, β : ℝ` and
finitely supported `A : ℕ →₀ 𝕜` with `A 0 = 0`, `∑' n, guptaWeight α β (n + 1) * ‖A (n + 1)‖ ^ 2
≤ ∑' n, ‖A (n + 1) - A n‖ ^ 2 * ((n + 1 : ℕ) : ℝ) ^ α`. -/
theorem gupta_hardy_inequality_finsupp {𝕜 : Type*} [RCLike 𝕜] (α β : ℝ) {A : ℕ →₀ 𝕜}
    (hA0 : A 0 = 0) :
    ∑' n : ℕ, guptaWeight α β (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ 2 * ((n + 1 : ℕ) : ℝ) ^ α := by
  have hlam : ∀ n : ℕ, 1 ≤ n → 0 < (n : ℝ) ^ (-α) := fun n hn ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) (-α)
  have hg : ∀ n : ℕ, 1 ≤ n → 0 < (n : ℝ) ^ β := fun n hn ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) β
  have hineq := weighted_hardy_inequality_finsupp hlam hg hA0
  refine hineq.trans_eq (tsum_congr fun n ↦ ?_)
  rw [Real.rpow_neg (Nat.cast_nonneg _), div_inv_eq_mul]

end GuptaSpecialization

/-! ### Power-weight lower bounds and the `β = 1 / 2` specialization -/

section PowerAndHalfWeights

/-- Pointwise strict lower bound for power weights `g_n = n ^ β` with `0 < β < 1` and
non-decreasing strictly positive `lam`: `(β * (1 - β) / (2 * n ^ 2)) * (1 / lam n + 1 / lam (n + 1))
< hardyPotentialWeight lam (fun k ↦ k ^ β) n` for all `n ≥ 1`. -/
theorem weighted_hardy_power_pointwise_gt {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {lam : ℕ → ℝ}
    (hlam_pos : ∀ n ≥ 1, 0 < lam n) (hlam_mono : ∀ n ≥ 1, lam n ≤ lam (n + 1))
    {n : ℕ} (hn : 1 ≤ n) :
    (β * (1 - β) / (2 * (n : ℝ) ^ 2)) * (1 / lam n + 1 / lam (n + 1)) <
      hardyPotentialWeight lam (fun k ↦ (k : ℝ) ^ β) n :=
  hardyPotentialWeight_power_gt hβ0 hβ1 hlam_pos hlam_mono hn

/-- Strict inequality chain for power weights `g_n = n ^ β` (`0 < β < 1`, non-decreasing
`lam n > 0`) on every nonzero finitely supported `A : ℕ →₀ 𝕜` vanishing at `0`. -/
theorem weighted_hardy_power_strict_chain {𝕜 : Type*} [RCLike 𝕜] {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) {lam : ℕ → ℝ} (hlam_pos : ∀ n ≥ 1, 0 < lam n)
    (hlam_mono : ∀ n ≥ 1, lam n ≤ lam (n + 1)) {A : ℕ →₀ 𝕜} (hA0 : A 0 = 0) (hA_ne : A ≠ 0) :
    ∑' n : ℕ, (1 / lam (n + 1) + 1 / lam (n + 2)) * (β * (1 - β) /
          (2 * ((n + 1 : ℕ) : ℝ) ^ 2)) * ‖A (n + 1)‖ ^ 2 <
        ∑' n : ℕ, hardyPotentialWeight lam (fun k ↦ (k : ℝ) ^ β) (n + 1) * ‖A (n + 1)‖ ^ 2 ∧
      ∑' n : ℕ, hardyPotentialWeight lam (fun k ↦ (k : ℝ) ^ β) (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
        ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ 2 / lam (n + 1) :=
  discrete_weighted_hardy_power_lt hβ0 hβ1 hlam_pos hlam_mono hA0 hA_ne

/-- Closed-form expression for `hardyPotentialWeight lam (fun k ↦ k ^ (1 / 2)) n` at every
`n ≥ 1`: `1 / lam n + 1 / lam (n + 1) - (1 / lam n) * √(1 - 1 / n) -
(1 / lam (n + 1)) * √(1 + 1 / n)`. -/
theorem weighted_hardy_half_weight_eq (lam : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    hardyPotentialWeight lam (fun k ↦ (k : ℝ) ^ (1 / 2 : ℝ)) n =
      1 / lam n + 1 / lam (n + 1) - (1 / lam n) * Real.sqrt (1 - 1 / (n : ℝ)) -
        (1 / lam (n + 1)) * Real.sqrt (1 + 1 / (n : ℝ)) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [hardyPotentialWeight_one]
    simp only [Nat.cast_one, Real.one_rpow, mul_one, div_one, sub_self, Nat.cast_ofNat,
      one_add_one_eq_two, Real.sqrt_eq_rpow]
    norm_num
    ring
  · rw [hardyPotentialWeight_apply_of_two_le lam _ hn2]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    have hsub_eq : 1 - 1 / (n : ℝ) = ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      field_simp [hn_pos.ne']
    have hadd_eq : 1 + 1 / (n : ℝ) = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
      push_cast
      field_simp [hn_pos.ne']
    rw [hsub_eq, hadd_eq, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.div_rpow (Nat.cast_nonneg _) hn_pos.le, Real.div_rpow (Nat.cast_nonneg _) hn_pos.le]
    ring

/-- Pointwise strict lower bound `(1 / (8 * n ^ 2)) * (1 / lam n + 1 / lam (n + 1)) <
hardyPotentialWeight lam (fun k ↦ k ^ (1 / 2)) n` for `n ≥ 1` whenever `lam` is positive and
non-decreasing on `n ≥ 1`. -/
theorem weighted_hardy_half_pointwise_gt {lam : ℕ → ℝ} (hlam_pos : ∀ n ≥ 1, 0 < lam n)
    (hlam_mono : ∀ n ≥ 1, lam n ≤ lam (n + 1)) {n : ℕ} (hn : 1 ≤ n) :
    (1 / (8 * (n : ℝ) ^ 2)) * (1 / lam n + 1 / lam (n + 1)) <
      hardyPotentialWeight lam (fun k ↦ (k : ℝ) ^ (1 / 2 : ℝ)) n := by
  have hgt := weighted_hardy_power_pointwise_gt (β := 1 / 2) (by norm_num) (by norm_num)
    hlam_pos hlam_mono hn
  refine hgt.trans_eq' ?_
  ring

end PowerAndHalfWeights

/-! ### Keller–Pinchover–Pogorzelski specialization (`λ_n = 1`, `β = 1 / 2`) -/

section KPPSpecialization

/-- Keller–Pinchover–Pogorzelski improved unweighted discrete Hardy potential
`hardyPotentialWeight (fun _ ↦ 1) (fun k ↦ k ^ (1 / 2)) n`. -/
noncomputable def kppWeight (n : ℕ) : ℝ :=
  hardyPotentialWeight (fun _ ↦ 1) (fun k ↦ (k : ℝ) ^ (1 / 2 : ℝ)) n

/-- Definitional unfolding of `kppWeight`. -/
theorem kppWeight_def (n : ℕ) :
    kppWeight n = hardyPotentialWeight (fun _ ↦ 1) (fun k ↦ (k : ℝ) ^ (1 / 2 : ℝ)) n := (rfl)

/-- `kppWeight 0 = 0`. -/
@[simp]
theorem kppWeight_zero : kppWeight 0 = 0 :=
  hardyPotentialWeight_zero _ _

/-- Closed form `kppWeight n = 2 - √(1 - 1 / n) - √(1 + 1 / n)` for all `n ≥ 1`. -/
theorem kppWeight_eq {n : ℕ} (hn : 1 ≤ n) :
    kppWeight n = 2 - Real.sqrt (1 - 1 / (n : ℝ)) - Real.sqrt (1 + 1 / (n : ℝ)) := by
  rw [kppWeight_def, weighted_hardy_half_weight_eq _ hn]
  norm_num

/-- Identification of `kppWeight n` with the quadratic (`p = 2`) Fischer–Keller–Pogorzelski
weight `fkpHardyWeight 2 n` for every `n : ℕ`. -/
theorem kppWeight_eq_fkpHardyWeight (n : ℕ) : kppWeight n = fkpHardyWeight 2 n := by
  cases n with
  | zero => rw [kppWeight_zero, fkpHardyWeight_zero]
  | succ m => rw [kppWeight_eq (Nat.succ_pos m), fkpHardyWeight_two (Nat.succ_pos m)]

/-- Strict Keller–Pinchover–Pogorzelski inequality chain for every nonzero `A : ℕ →₀ 𝕜` with
`A 0 = 0`: `∑' n, (1 / (4 * (n + 1) ^ 2)) * ‖A (n + 1)‖ ^ 2 < ∑' n, kppWeight (n + 1) *
‖A (n + 1)‖ ^ 2 ≤ ∑' n, ‖A (n + 1) - A n‖ ^ 2`. -/
theorem kpp_hardy_strict_chain {𝕜 : Type*} [RCLike 𝕜] {A : ℕ →₀ 𝕜} (hA0 : A 0 = 0)
    (hA_ne : A ≠ 0) :
    ∑' n : ℕ, (1 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2)) * ‖A (n + 1)‖ ^ 2 <
        ∑' n : ℕ, kppWeight (n + 1) * ‖A (n + 1)‖ ^ 2 ∧
      ∑' n : ℕ, kppWeight (n + 1) * ‖A (n + 1)‖ ^ 2 ≤ ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ 2 := by
  have hchain := weighted_hardy_power_strict_chain (β := 1 / 2) (by norm_num) (by norm_num)
    (lam := fun _ ↦ 1) (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ le_rfl) hA0 hA_ne
  have hlhs :
      (∑' n : ℕ, (1 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2)) * ‖A (n + 1)‖ ^ 2) =
        ∑' n : ℕ, (1 / (1 : ℝ) + 1 / (1 : ℝ)) *
          ((1 / 2 : ℝ) * (1 - 1 / 2) / (2 * ((n + 1 : ℕ) : ℝ) ^ 2)) * ‖A (n + 1)‖ ^ 2 := by
    refine tsum_congr fun n ↦ ?_
    ring
  simpa only [hlhs, kppWeight_def, div_one] using hchain

end KPPSpecialization

/-! ### Optimality for power weights (`0 < β ≤ 1 / 2`, `1 ≤ λ_n`) -/

section PowerOptimality

/-- Strict weighted discrete Hardy inequality chain for power weights `g_n = n ^ β` with
`0 < β < 1`, positive non-decreasing `lam`, and nonzero `A : ℕ →₀ 𝕜` vanishing at `0`. -/
theorem weighted_hardy_power_strict_ineq {𝕜 : Type*} [RCLike 𝕜] {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) {lam : ℕ → ℝ} (hlam_pos : ∀ n ≥ 1, 0 < lam n)
    (hlam_mono : ∀ n ≥ 1, lam n ≤ lam (n + 1)) {A : ℕ →₀ 𝕜} (hA0 : A 0 = 0) (hA_ne : A ≠ 0) :
    ∑' n : ℕ, (1 / lam (n + 1) + 1 / lam (n + 2)) * (β * (1 - β) /
          (2 * ((n + 1 : ℕ) : ℝ) ^ 2)) * ‖A (n + 1)‖ ^ 2 <
        ∑' n : ℕ, hardyPotentialWeight lam (fun k ↦ (k : ℝ) ^ β) (n + 1) * ‖A (n + 1)‖ ^ 2 ∧
      ∑' n : ℕ, hardyPotentialWeight lam (fun k ↦ (k : ℝ) ^ β) (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
        ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ 2 / lam (n + 1) :=
  weighted_hardy_power_strict_chain hβ0 hβ1 hlam_pos hlam_mono hA0 hA_ne

/-- Optimality of the power-weight Hardy potential `hardyPotentialWeight lam (fun k ↦ k ^ β)` for
`0 < β ≤ 1 / 2` and `1 ≤ lam n` (`n ≥ 1`): any `wtilde ≥ w(λ, n ^ β)` satisfying the weighted
discrete Hardy inequality on all `A : ℕ →₀ 𝕜` with `A 0 = 0` coincides with
`hardyPotentialWeight lam (fun k ↦ k ^ β)` on `n ≥ 1`. Note that monotonicity of `lam` is not
required. -/
theorem weighted_hardy_power_optimal {𝕜 : Type*} [RCLike 𝕜] {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 2) {lam wtilde : ℕ → ℝ} (hlam1 : ∀ n ≥ 1, 1 ≤ lam n)
    (hw_le : ∀ n ≥ 1, hardyPotentialWeight lam (fun k ↦ (k : ℝ) ^ β) n ≤ wtilde n)
    (hineq : ∀ A : ℕ →₀ 𝕜, A 0 = 0 →
      ∑' n : ℕ, wtilde (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
        ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ 2 / lam (n + 1)) :
    ∀ n ≥ 1, wtilde n = hardyPotentialWeight lam (fun k ↦ (k : ℝ) ^ β) n :=
  hardyPotentialWeight_power_optimal hβ0 hβ1 hlam1 hw_le hineq

end PowerOptimality

/-! ### Non-degenerate intended-domain witness -/

section Witness

/-- Concrete non-degenerate witness exercising both the generalized remainder identity/inequality
and the power-weight strict chain and optimality theorem on `lam n = n` (`≥ 1` and non-decreasing),
`β = 1 / 3` (`0 < β ≤ 1 / 2`), and `A = Finsupp.single 1 (1 : ℝ)`: the three series evaluate
explicitly to `1 / 6 < 3 / 2 - 2 ^ (1 / 3) / 2 < 3 / 2` (so `1 / 3 < w_1(id, n^(1/3)) ≤ 2`), the
remainder series evaluates to `2 ^ (1 / 3) / 2`, and `hardyPotentialWeight (fun k ↦ k)
(fun k ↦ k ^ (1 / 3))` is optimal. -/
theorem weighted_hardy_witness_linear :
    let lam : ℕ → ℝ := fun k ↦ (k : ℝ)
    let g : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (1 / 3 : ℝ)
    let A : ℕ →₀ ℝ := Finsupp.single 1 1
    A 0 = 0 ∧ A ≠ 0 ∧ (∀ n ≥ 1, 1 ≤ lam n ∧ lam n ≤ lam (n + 1)) ∧
      ∑' n : ℕ, (1 / lam (n + 1) + 1 / lam (n + 2)) *
          ((1 / 3 : ℝ) * (1 - 1 / 3) / (2 * ((n + 1 : ℕ) : ℝ) ^ 2)) * ‖A (n + 1)‖ ^ 2 = 1 / 6 ∧
      ∑' n : ℕ, hardyPotentialWeight lam g (n + 1) * ‖A (n + 1)‖ ^ 2 =
        hardyPotentialWeight lam g 1 ∧
      hardyPotentialWeight lam g 1 = 3 / 2 - (2 : ℝ) ^ (1 / 3 : ℝ) / 2 ∧
      ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ 2 / lam (n + 1) = 3 / 2 ∧
      ∑' n : ℕ,
          ‖(Real.sqrt (g (n + 1) / g (n + 2)) : ℝ) * A (n + 2) -
              (Real.sqrt (g (n + 2) / g (n + 1)) : ℝ) * A (n + 1)‖ ^ 2 / lam (n + 2) =
        (2 : ℝ) ^ (1 / 3 : ℝ) / 2 ∧
      (1 / 6 : ℝ) < hardyPotentialWeight lam g 1 ∧
      (1 / 3 : ℝ) < hardyPotentialWeight lam g 1 ∧
      hardyPotentialWeight lam g 1 ≤ 2 ∧
      (∀ wtilde : ℕ → ℝ, (∀ n ≥ 1, hardyPotentialWeight lam g n ≤ wtilde n) →
        (∀ B : ℕ →₀ ℝ, B 0 = 0 →
          ∑' n : ℕ, wtilde (n + 1) * ‖B (n + 1)‖ ^ 2 ≤
            ∑' n : ℕ, ‖B (n + 1) - B n‖ ^ 2 / lam (n + 1)) →
        ∀ n ≥ 1, wtilde n = hardyPotentialWeight lam g n) := by
  intro lam g A
  have hA0 : A 0 = 0 := Finsupp.single_eq_of_ne (by decide)
  have hA_ne : A ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have hA1 : A 1 = 1 := Finsupp.single_eq_same
  have hAge2 : ∀ n ≥ 2, A n = 0 := fun n hn ↦ Finsupp.single_eq_of_ne (by omega)
  have hlam1 : ∀ n ≥ 1, 1 ≤ lam n := fun n hn ↦ by
    dsimp [lam]; exact_mod_cast hn
  have hlam_pos : ∀ n ≥ 1, 0 < lam n := fun n hn ↦ lt_of_lt_of_le zero_lt_one (hlam1 n hn)
  have hlam_mono : ∀ n ≥ 1, lam n ≤ lam (n + 1) := fun n _ ↦ by
    dsimp [lam]; exact_mod_cast Nat.le_succ n
  have hg_pos : ∀ n ≥ 1, 0 < g n := fun n hn ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) (1 / 3 : ℝ)
  have hw1 : hardyPotentialWeight lam g 1 = 3 / 2 - (2 : ℝ) ^ (1 / 3 : ℝ) / 2 := by
    rw [hardyPotentialWeight_one]
    simp only [lam, g, Nat.cast_one, Real.one_rpow, mul_one, Nat.cast_ofNat]
    norm_num
  have hsum_lo :
      ∑' n : ℕ, (1 / lam (n + 1) + 1 / lam (n + 2)) *
          ((1 / 3 : ℝ) * (1 - 1 / 3) / (2 * ((n + 1 : ℕ) : ℝ) ^ 2)) * ‖A (n + 1)‖ ^ 2 =
        1 / 6 := by
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [hAge2 (n + 1) (by omega)])]
    simp only [zero_add, hA1, norm_one, one_pow, mul_one, lam]
    norm_num
  have hsum_mid :
      ∑' n : ℕ, hardyPotentialWeight lam g (n + 1) * ‖A (n + 1)‖ ^ 2 =
        hardyPotentialWeight lam g 1 := by
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [hAge2 (n + 1) (by omega)])]
    simp [hA1]
  have hsum_hi : ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ 2 / lam (n + 1) = 3 / 2 := by
    rw [tsum_eq_sum (s := Finset.range 2) fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      simp [hAge2 (n + 1) (by omega), hAge2 n hn]]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [hA0, hA1, hAge2 2 le_rfl, sub_zero, zero_sub, norm_neg, norm_one, lam]
    norm_num
  have hid := weighted_hardy_remainder_identity_finsupp hlam_pos hg_pos hA0
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hid
  have hsum_rem :
      ∑' n : ℕ,
          ‖(Real.sqrt (g (n + 1) / g (n + 2)) : ℝ) * A (n + 2) -
              (Real.sqrt (g (n + 2) / g (n + 1)) : ℝ) * A (n + 1)‖ ^ 2 / lam (n + 2) =
        (2 : ℝ) ^ (1 / 3 : ℝ) / 2 := by
    linarith [hid, hsum_mid, hw1, hsum_hi]
  have hchain := weighted_hardy_power_strict_ineq (β := 1 / 3) (by norm_num) (by norm_num)
    hlam_pos hlam_mono hA0 hA_ne
  have hsixth : (1 / 6 : ℝ) < hardyPotentialWeight lam g 1 := by
    linarith [hchain.1, hsum_lo, hsum_mid]
  have h2_lt : (2 : ℝ) ^ (1 / 3 : ℝ) < 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 / 3 : ℝ) < 1)
  have hlo_gt : (1 / 3 : ℝ) < hardyPotentialWeight lam g 1 := by linarith
  have hhi_le : hardyPotentialWeight lam g 1 ≤ 2 := by
    linarith [hchain.2, hsum_mid, hsum_hi]
  have hopt : ∀ wtilde : ℕ → ℝ, (∀ n ≥ 1, hardyPotentialWeight lam g n ≤ wtilde n) →
      (∀ B : ℕ →₀ ℝ, B 0 = 0 →
        ∑' n : ℕ, wtilde (n + 1) * ‖B (n + 1)‖ ^ 2 ≤
          ∑' n : ℕ, ‖B (n + 1) - B n‖ ^ 2 / lam (n + 1)) →
      ∀ n ≥ 1, wtilde n = hardyPotentialWeight lam g n :=
    fun wtilde hw hineq ↦
      weighted_hardy_power_optimal (β := 1 / 3) (by norm_num) (by norm_num) hlam1 hw hineq
  exact ⟨hA0, hA_ne, fun n hn ↦ ⟨hlam1 n hn, hlam_mono n hn⟩, hsum_lo, hsum_mid, hw1, hsum_hi,
    hsum_rem, hsixth, hlo_gt, hhi_le, hopt⟩

end Witness

end Papers.arxiv_2209_02612
