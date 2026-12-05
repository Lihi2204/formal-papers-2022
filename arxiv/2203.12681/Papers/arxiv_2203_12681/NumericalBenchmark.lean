module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natasa Krejic, Natasa Krklec Jerinkic,
   Tijana Ostojic, "Spectral Projected Subgradient Method for Nonsmooth Convex Optimization
   Problems", arXiv:2203.12681, https://arxiv.org/abs/2203.12681. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12681.LineSearch

/-!
# Numerical Benchmark: $L_2$-Regularized Hinge Loss SVM, VSS Schedule, and Performance Profiles

Formalization of Section 4 ("Numerical results") of Krejic, Krklec Jerinkic, and Ostojic,
*Spectral Projected Subgradient Method for Nonsmooth Convex Optimization Problems*
(`arXiv:2203.12681v2`, August 8, 2022):

1. **$L_2$-regularized Hinge Loss SVM problem**:
   - Objective `svmObjective` (`f(x) = 10 ‖x‖² + N⁻¹ ∑ᵢ max 0 (1 - zᵢ ⟪x, wᵢ⟫)`) and Euclidean
     feasible ball `svmBall` (`‖x‖² ≤ 1 / 10`).
   - Equivalence with `Metric.closedBall 0 √(1 / 10)`, compactness, closedness, convexity,
     nonemptiness, global convexity and continuity of `svmObjective`, existence of optimal
     solutions `solSet_svmObjective_nonempty`, and strict positivity `optVal_svmObjective_pos`
     for `0 < N`.
2. **Closed-form orthogonal projection and explicit subgradient calculus**:
   - Explicit Euclidean ball projection `svmBallProj` and proof of equality with
     `Optimization.metricProj (svmBall n)` (`metricProj_svmBall`).
   - Explicit active-hinge subgradient formula `svmSubgrad`, subdifferential membership
     `mem_hilbertSubdiff_svmObjective`, and uniform norm bounds on `svmBall`
     (`norm_svmSubgrad_le_on_svmBall`).
3. **Variable Sample Size (VSS) schedule and SVM convergence**:
   - Sample size schedule `vssSchedule N N₀ k` given by `N_{k+1} = ⌈min {1.1 N_k, N}⌉`.
   - Upper bound `vssSchedule_le`, positivity `vssSchedule_pos`, monotonicity `vssSchedule_mono`,
     strict increase while `< N` (`vssSchedule_strict_mono_while_lt`), and finite-time
     stabilization at `N` (`vssSchedule_eventually_eq`), yielding finite-time full-sample
     convergence `svmObjective_vss_sps_tendsto_solSet` and `svmObjective_vss_lsSps_tendsto_solSet`.
4. **LS-PS specialization, relative optimization error, and Dolan–Moré performance profiles**:
   - Specialization of `IsSPSTraj` to `zetaUnder = zetaBar = 1` (`sps_zeta_eq_one_of_unit_bounds`).
   - Relative optimization error `relOptError`, winning probability `winningProb` (`π = t / T`), and
     performance profile `perfProfile` (`π_PP(q) = t_PP(q) / T`), with range bounds, monotonicity,
     and saturation properties.
5. **Non-degenerate 2D SVM benchmark witnesses**:
   - Concrete instantiations of the SVM objective, ball projection, active-hinge subgradients,
     LS-PS and VSS LS-SPS trajectories, convergence to `solSet`, and performance profile values.

## Main declarations

- `Papers.arxiv_2203_12681.svmObjective`, `Papers.arxiv_2203_12681.svmBall`,
  `Papers.arxiv_2203_12681.svmBall_eq_closedBall`, `Papers.arxiv_2203_12681.isCompact_svmBall`,
  `Papers.arxiv_2203_12681.convexOn_svmObjective`,
  `Papers.arxiv_2203_12681.continuous_svmObjective`,
  `Papers.arxiv_2203_12681.solSet_svmObjective_nonempty`,
  `Papers.arxiv_2203_12681.optVal_svmObjective_pos`.
- `Papers.arxiv_2203_12681.svmBallProj`, `Papers.arxiv_2203_12681.svmBallProj_mem`,
  `Papers.arxiv_2203_12681.metricProj_svmBall`, `Papers.arxiv_2203_12681.svmSubgrad`,
  `Papers.arxiv_2203_12681.mem_hilbertSubdiff_svmObjective`,
  `Papers.arxiv_2203_12681.norm_svmSubgrad_le_on_svmBall`.
- `Papers.arxiv_2203_12681.vssSchedule`, `Papers.arxiv_2203_12681.vssSchedule_le`,
  `Papers.arxiv_2203_12681.vssSchedule_pos`,
  `Papers.arxiv_2203_12681.vssSchedule_strict_mono_while_lt`,
  `Papers.arxiv_2203_12681.vssSchedule_eventually_eq`,
  `Papers.arxiv_2203_12681.svmObjective_vss_sps_tendsto_solSet`,
  `Papers.arxiv_2203_12681.svmObjective_vss_lsSps_tendsto_solSet`.
- `Papers.arxiv_2203_12681.sps_zeta_eq_one_of_unit_bounds`,
  `Papers.arxiv_2203_12681.relOptError`, `Papers.arxiv_2203_12681.minRunCost`,
  `Papers.arxiv_2203_12681.winningCount`, `Papers.arxiv_2203_12681.winningProb`,
  `Papers.arxiv_2203_12681.perfProfileCount`, `Papers.arxiv_2203_12681.perfProfile`,
  `Papers.arxiv_2203_12681.perfProfile_mono`,
  `Papers.arxiv_2203_12681.winningProb_le_perfProfile_one`,
  `Papers.arxiv_2203_12681.perfProfile_eq_one_of_le`,
  `Papers.arxiv_2203_12681.exists_convergent_vss_svm_benchmark`.

## Source correspondence

- Section 4 ($L_2$-regularized Hinge Loss SVM and ball constraint): `svmObjective`, `svmBall`,
  `svmBall_eq_closedBall`, `isCompact_svmBall`, `convexOn_svmObjective`,
  `continuous_svmObjective`, `solSet_svmObjective_nonempty`, `optVal_svmObjective_pos`.
- Section 4 (projection and subgradient subroutine): `svmBallProj`, `metricProj_svmBall`,
  `svmSubgrad`, `mem_hilbertSubdiff_svmObjective`, `norm_svmSubgrad_le_on_svmBall`.
- Section 4 (VSS schedule `N_{k+1} = ⌈min {1.1 N_k, N}⌉` and finite-sum convergence):
  `vssSchedule`, `vssSchedule_le`, `vssSchedule_pos`, `vssSchedule_strict_mono_while_lt`,
  `vssSchedule_eventually_eq`, `svmObjective_vss_sps_tendsto_solSet`,
  `svmObjective_vss_lsSps_tendsto_solSet`.
- Section 4 (LS-PS `ζUnder = ζBar = 1`, relative error `r^m_k`, and performance profiles `π`,
  `π_PP(q)`): `sps_zeta_eq_one_of_unit_bounds`, `relOptError`, `minRunCost`, `winningCount`,
  `winningProb`, `perfProfileCount`, `perfProfile`, `perfProfile_mono`,
  `winningProb_le_perfProfile_one`, `perfProfile_eq_one_of_le`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace Topology
open Filter

namespace Papers.arxiv_2203_12681

/-! ### $L_2$-Regularized Hinge Loss SVM Objective and Feasible Ball -/

section SVMProblem

/-- $L_2$-regularized Hinge Loss Support Vector Machine (SVM) objective:
`f(x) = 10 ‖x‖^2 + (N : ℝ)⁻¹ * ∑ i : Fin N, max 0 (1 - z i * ⟪x, w i⟫_ℝ)`. -/
def svmObjective {n N : ℕ} (w : Fin N → Euc n) (z : Fin N → ℝ) (x : Euc n) : ℝ :=
  10 * ‖x‖ ^ 2 + ((N : ℝ)⁻¹) * ∑ i : Fin N, max 0 (1 - z i * ⟪x, w i⟫_ℝ)

/-- Definitional unfolding of `svmObjective`. -/
theorem svmObjective_def {n N : ℕ} (w : Fin N → Euc n) (z : Fin N → ℝ) (x : Euc n) :
    svmObjective w z x =
      10 * ‖x‖ ^ 2 + ((N : ℝ)⁻¹) * ∑ i : Fin N, max 0 (1 - z i * ⟪x, w i⟫_ℝ) := rfl

/-- Per-sample $L_2$-regularized hinge loss `10 ‖x‖^2 + max 0 (1 - z ⟪x, w⟫_ℝ)` indexed by
augmented sample vector `(w, z) : Euc (n + 1)`. -/
def svmSampleLoss {n : ℕ} (x : Euc n) (ξ : Euc (n + 1)) : ℝ :=
  10 * ‖x‖ ^ 2 +
    max 0 (1 - ξ ⟨n, Nat.lt_succ_self n⟩ *
      ⟪x, (WithLp.equiv 2 (Fin n → ℝ)).symm (fun j : Fin n ↦ ξ j.castSucc)⟫_ℝ)

/-- Definitional unfolding of `svmSampleLoss`. -/
theorem svmSampleLoss_def {n : ℕ} (x : Euc n) (ξ : Euc (n + 1)) :
    svmSampleLoss x ξ =
      10 * ‖x‖ ^ 2 +
        max 0 (1 - ξ ⟨n, Nat.lt_succ_self n⟩ *
          ⟪x, (WithLp.equiv 2 (Fin n → ℝ)).symm
            (fun j : Fin n ↦ ξ j.castSucc)⟫_ℝ) := rfl

/-- Sample sequence `ℕ → Euc (n + 1)` packing `(w i, z i)` for `i < N` and `0` otherwise. -/
def svmSampleVec {n N : ℕ} (w : Fin N → Euc n) (z : Fin N → ℝ) (i : ℕ) : Euc (n + 1) :=
  if hi : i < N then
    (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm
      (Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin n ↦ w ⟨i, hi⟩ j) (z ⟨i, hi⟩))
  else 0

/-- Definitional unfolding of `svmSampleVec`. -/
theorem svmSampleVec_def {n N : ℕ} (w : Fin N → Euc n) (z : Fin N → ℝ) (i : ℕ) :
    svmSampleVec w z i =
      if hi : i < N then
        (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm
          (Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin n ↦ w ⟨i, hi⟩ j) (z ⟨i, hi⟩))
      else 0 := rfl

/-- For any positive prefix size `M ≤ N`, `finsetSaaObj svmSampleLoss` on
`Finset.range M` and `svmSampleVec w z` equals `svmObjective` on the first `M` samples. -/
theorem finsetSaaObj_range_svmSampleVec {n M N : ℕ} (hM : 0 < M) (hMN : M ≤ N)
    (w : Fin N → Euc n) (z : Fin N → ℝ) :
    finsetSaaObj svmSampleLoss (Finset.range M) (svmSampleVec w z) =
      svmObjective
        (fun i : Fin M ↦ w ⟨i.1, lt_of_lt_of_le i.2 hMN⟩)
        (fun i : Fin M ↦ z ⟨i.1, lt_of_lt_of_le i.2 hMN⟩) := by
  ext x
  rw [finsetSaaObj_def, svmObjective_def]
  have hsum :
      (∑ i ∈ Finset.range M, svmSampleLoss x (svmSampleVec w z i)) =
        (M : ℝ) * (10 * ‖x‖ ^ 2) +
          ∑ i : Fin M, max 0 (1 - z ⟨i.1, lt_of_lt_of_le i.2 hMN⟩ *
            ⟪x, w ⟨i.1, lt_of_lt_of_le i.2 hMN⟩⟫_ℝ) := by
    simp only [svmSampleLoss_def]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    congr 1
    rw [← Finset.sum_coe_sort (Finset.range M)]
    refine Finset.sum_bij (fun i _ ↦ (⟨i.1, Finset.mem_range.mp i.2⟩ : Fin M))
      (fun _ _ ↦ Finset.mem_univ _) (fun a b _ _ h ↦ Subtype.ext (Fin.mk.inj h))
      (fun i _ ↦ ⟨⟨i.1, Finset.mem_range.mpr i.2⟩, Finset.mem_univ _, rfl⟩) (fun i _ ↦ ?_)
    have hiM : (i : ℕ) < M := Finset.mem_range.mp i.2
    have hiN : (i : ℕ) < N := lt_of_lt_of_le hiM hMN
    rw [svmSampleVec_def, dite_eq_left hiN]
    have hlast :
        ((WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm
          (Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin n ↦ w ⟨i.1, hiN⟩ j) (z ⟨i.1, hiN⟩)))
          ⟨n, Nat.lt_succ_self n⟩ = z ⟨i.1, hiN⟩ := by
      change Fin.snoc (α := fun _ ↦ ℝ)
        (fun j : Fin n ↦ w ⟨i.1, hiN⟩ j) (z ⟨i.1, hiN⟩) ⟨n, Nat.lt_succ_self n⟩ = _
      exact Fin.snoc_last _ _
    have hinit :
        (WithLp.equiv 2 (Fin n → ℝ)).symm
          (fun j : Fin n ↦
            ((WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm
              (Fin.snoc (α := fun _ ↦ ℝ)
                (fun k : Fin n ↦ w ⟨i.1, hiN⟩ k) (z ⟨i.1, hiN⟩))) j.castSucc) =
          w ⟨i.1, hiN⟩ := by
      ext j
      change Fin.snoc (α := fun _ ↦ ℝ)
        (fun k : Fin n ↦ w ⟨i.1, hiN⟩ k) (z ⟨i.1, hiN⟩) j.castSucc = _
      exact Fin.snoc_castSucc _ _ j
    rw [hlast, hinit]
  rw [Finset.card_range, hsum, mul_add, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'), one_mul]

/-- When `0 < N`, `svmObjective w z` coincides with the prefix SAA objective `saaObj` of the
per-sample regularized hinge losses. -/
theorem svmObjective_eq_saaObj {n N : ℕ} (hN : 0 < N) (w : Fin N → Euc n) (z : Fin N → ℝ) :
    svmObjective w z =
      saaObj
        (fun x (ξ : Euc (n + 1)) ↦
          10 * ‖x‖ ^ 2 +
            max 0 (1 - ξ ⟨n, Nat.lt_succ_self n⟩ *
              ⟪x, (WithLp.equiv 2 (Fin n → ℝ)).symm
                (fun j : Fin n ↦ ξ j.castSucc)⟫_ℝ))
        N
        (fun i ↦
          if hi : i < N then
            (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm
              (Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin n ↦ w ⟨i, hi⟩ j) (z ⟨i, hi⟩))
          else 0) := by
  refine Eq.trans ?_ (finsetSaaObj_range_svmSampleVec hN le_rfl w z).symm
  congr 1

/-- When `0 < N`, `svmObjective w z` equals `saaObj svmSampleLoss N (svmSampleVec w z)`. -/
theorem svmObjective_eq_saaObj_vec {n N : ℕ} (hN : 0 < N) (w : Fin N → Euc n) (z : Fin N → ℝ) :
    svmObjective w z = saaObj svmSampleLoss N (svmSampleVec w z) :=
  svmObjective_eq_saaObj hN w z

/-- Feasible Euclidean ball constraint `Ω = {x ∈ ℝ^n | ‖x‖^2 ≤ 1 / 10}` for the SVM problem. -/
def svmBall (n : ℕ) : Set (Euc n) :=
  {x : Euc n | ‖x‖ ^ 2 ≤ (1 / 10 : ℝ)}

/-- Definitional unfolding of `svmBall`. -/
theorem svmBall_def (n : ℕ) :
    svmBall n = {x : Euc n | ‖x‖ ^ 2 ≤ (1 / 10 : ℝ)} := rfl

/-- Membership characterization for `svmBall`. -/
@[simp, grind =]
theorem mem_svmBall_iff {n : ℕ} {x : Euc n} :
    x ∈ svmBall n ↔ ‖x‖ ^ 2 ≤ (1 / 10 : ℝ) := Iff.rfl

/-- The origin `0` belongs to `svmBall n`. -/
theorem zero_mem_svmBall (n : ℕ) : (0 : Euc n) ∈ svmBall n := by
  simp [mem_svmBall_iff]

/-- Characterization of `svmBall n` as a closed Euclidean ball of radius `√(1 / 10 : ℝ)`. -/
theorem svmBall_eq_closedBall (n : ℕ) :
    svmBall n = Metric.closedBall (0 : Euc n) (√(1 / 10 : ℝ)) := by
  ext x
  rw [mem_svmBall_iff, Metric.mem_closedBall, dist_zero_right]
  refine ⟨Real.le_sqrt_of_sq_le, fun hx ↦ ?_⟩
  calc
    ‖x‖ ^ 2 ≤ (√(1 / 10 : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
    _ = 1 / 10 := Real.sq_sqrt (by norm_num)

/-- The feasible set `svmBall n` is compact. -/
theorem isCompact_svmBall (n : ℕ) : IsCompact (svmBall n) := by
  rw [svmBall_eq_closedBall]
  exact isCompact_closedBall 0 _

/-- The feasible set `svmBall n` is closed. -/
theorem isClosed_svmBall (n : ℕ) : IsClosed (svmBall n) := by
  rw [svmBall_eq_closedBall]
  exact Metric.isClosed_closedBall

/-- The feasible set `svmBall n` is convex. -/
theorem convex_svmBall (n : ℕ) : Convex ℝ (svmBall n) := by
  rw [svmBall_eq_closedBall]
  exact convex_closedBall 0 _

/-- The feasible set `svmBall n` is nonempty. -/
theorem nonempty_svmBall (n : ℕ) : (svmBall n).Nonempty :=
  ⟨0, zero_mem_svmBall n⟩

/-- Global nonnegativity of `svmObjective w z`. -/
theorem svmObjective_nonneg {n N : ℕ} (w : Fin N → Euc n) (z : Fin N → ℝ) (x : Euc n) :
    0 ≤ svmObjective w z x := by
  rw [svmObjective_def]
  have h1 : 0 ≤ 10 * ‖x‖ ^ 2 := by positivity
  have h2 : 0 ≤ ((N : ℝ)⁻¹) * ∑ i : Fin N, max 0 (1 - z i * ⟪x, w i⟫_ℝ) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
  linarith

/-- Strict positivity of `svmObjective w z` everywhere when `0 < N`. -/
theorem svmObjective_pos {n N : ℕ} (hN : 0 < N) (w : Fin N → Euc n) (z : Fin N → ℝ)
    (x : Euc n) :
    0 < svmObjective w z x := by
  by_cases hx : x = 0
  · rw [hx, svmObjective_def, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
    simp only [inner_zero_left, mul_zero, sub_zero, max_eq_right zero_le_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')]
    exact zero_lt_one
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h1 : 0 < 10 * ‖x‖ ^ 2 := by positivity
    have h2 : 0 ≤ ((N : ℝ)⁻¹) * ∑ i : Fin N, max 0 (1 - z i * ⟪x, w i⟫_ℝ) :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
        (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
    rw [svmObjective_def]
    linarith

private lemma convexOn_norm_sq (n : ℕ) :
    ConvexOn ℝ Set.univ (fun x : Euc n ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hdiff : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hid :
      a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
    calc
      a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2
          = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 := by
        rw [hab, one_mul]
      _ = a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
  linarith

private lemma convexOn_hinge_term {n : ℕ} (w : Euc n) (z : ℝ) :
    ConvexOn ℝ Set.univ (fun x : Euc n ↦ max 0 (1 - z * ⟪x, w⟫_ℝ)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set u : ℝ := 1 - z * ⟪x, w⟫_ℝ
  set v : ℝ := 1 - z * ⟪y, w⟫_ℝ
  have haff : 1 - z * ⟪a • x + b • y, w⟫_ℝ = a * u + b * v := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc
      1 - z * (a * ⟪x, w⟫_ℝ + b * ⟪y, w⟫_ℝ)
          = (a + b) - z * (a * ⟪x, w⟫_ℝ + b * ⟪y, w⟫_ℝ) := by rw [hab]
      _ = a * (1 - z * ⟪x, w⟫_ℝ) + b * (1 - z * ⟪y, w⟫_ℝ) := by ring
  rw [haff]
  refine max_le
    (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))) ?_
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)

/-- Global convexity of `svmObjective w z` on `Euc n`. -/
theorem convexOn_svmObjective {n N : ℕ} (w : Fin N → Euc n) (z : Fin N → ℝ) :
    ConvexOn ℝ Set.univ (svmObjective w z) := by
  have hquad : ConvexOn ℝ Set.univ (fun x : Euc n ↦ 10 * ‖x‖ ^ 2) :=
    (convexOn_norm_sq n).smul (by norm_num : (0 : ℝ) ≤ 10)
  have hsum : ConvexOn ℝ Set.univ (fun x : Euc n ↦ ∑ i : Fin N, max 0 (1 - z i * ⟪x, w i⟫_ℝ)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [smul_eq_mul] using
      (convexOn_hinge_term (w i) (z i)).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hhinge :
      ConvexOn ℝ Set.univ
        (fun x : Euc n ↦ ((N : ℝ)⁻¹) * ∑ i : Fin N, max 0 (1 - z i * ⟪x, w i⟫_ℝ)) :=
    hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg N))
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 := hquad.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have h2 := hhinge.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [svmObjective_def, smul_eq_mul] at h1 h2 ⊢
  linarith

/-- Convexity of `svmObjective w z` on any convex subset `s ⊆ Euc n`. -/
theorem convexOn_svmObjective_on {n N : ℕ} {s : Set (Euc n)} (hs : Convex ℝ s)
    (w : Fin N → Euc n) (z : Fin N → ℝ) :
    ConvexOn ℝ s (svmObjective w z) :=
  (convexOn_svmObjective w z).subset (Set.subset_univ s) hs

/-- Global continuity of `svmObjective w z` on `Euc n`. -/
theorem continuous_svmObjective {n N : ℕ} (w : Fin N → Euc n) (z : Fin N → ℝ) :
    Continuous (svmObjective w z) := by
  change Continuous (fun x : Euc n ↦
    10 * ‖x‖ ^ 2 + ((N : ℝ)⁻¹) * ∑ i : Fin N, max 0 (1 - z i * ⟪x, w i⟫_ℝ))
  fun_prop

/-- Continuity of `svmObjective w z` on any subset `s ⊆ Euc n`. -/
theorem continuousOn_svmObjective {n N : ℕ} (s : Set (Euc n))
    (w : Fin N → Euc n) (z : Fin N → ℝ) :
    ContinuousOn (svmObjective w z) s :=
  (continuous_svmObjective w z).continuousOn

/-- The optimal solution set `solSet (svmBall n) (svmObjective w z)` is nonempty for all
`n, N, w, z`. -/
theorem solSet_svmObjective_nonempty {n N : ℕ} (w : Fin N → Euc n) (z : Fin N → ℝ) :
    (solSet (svmBall n) (svmObjective w z)).Nonempty :=
  solSet_nonempty_of_compact (nonempty_svmBall n) (isCompact_svmBall n)
    (continuousOn_svmObjective (svmBall n) w z)

/-- When `0 < N`, the optimal value `optVal (svmBall n) (svmObjective w z)` is strictly
positive, ensuring division by `f*` in relative optimization error is never division by zero. -/
theorem optVal_svmObjective_pos {n N : ℕ} (hN : 0 < N) (w : Fin N → Euc n) (z : Fin N → ℝ) :
    0 < optVal (svmBall n) (svmObjective w z) := by
  rcases solSet_svmObjective_nonempty w z with ⟨xStar, hxStar⟩
  rw [mem_solSet_iff] at hxStar
  rw [← hxStar.2]
  exact svmObjective_pos hN w z xStar

end SVMProblem

/-! ### Closed-Form Orthogonal Projection and Explicit Subgradient Calculus -/

section ProjectionAndSubgradient

/-- Closed-form Euclidean orthogonal projection onto `svmBall n`:
`P_Ω(y) = y` if `‖y‖^2 ≤ 1 / 10`, and `(√(1 / 10) / ‖y‖) • y` otherwise. -/
def svmBallProj {n : ℕ} (y : Euc n) : Euc n :=
  if ‖y‖ ^ 2 ≤ (1 / 10 : ℝ) then y else (√(1 / 10 : ℝ) / ‖y‖) • y

/-- Definitional unfolding of `svmBallProj`. -/
theorem svmBallProj_def {n : ℕ} (y : Euc n) :
    svmBallProj y =
      if ‖y‖ ^ 2 ≤ (1 / 10 : ℝ) then y else (√(1 / 10 : ℝ) / ‖y‖) • y := rfl

/-- On `svmBall n`, `svmBallProj` acts as the identity. -/
@[simp]
theorem svmBallProj_of_mem {n : ℕ} {y : Euc n} (hy : y ∈ svmBall n) :
    svmBallProj y = y := by
  rw [svmBallProj_def]
  exact ite_eq_left (mem_svmBall_iff.mp hy)

/-- Outside `svmBall n`, `svmBallProj` radially scales `y` onto the sphere of radius `√(1 / 10)`. -/
theorem svmBallProj_of_notMem {n : ℕ} {y : Euc n} (hy : y ∉ svmBall n) :
    svmBallProj y = (√(1 / 10 : ℝ) / ‖y‖) • y := by
  rw [svmBallProj_def]
  exact ite_eq_right (fun h ↦ hy (mem_svmBall_iff.mpr h))

/-- Outside `svmBall n`, the projected point `svmBallProj y` has norm `√(1 / 10 : ℝ)`. -/
theorem norm_svmBallProj_of_notMem {n : ℕ} {y : Euc n} (hy : y ∉ svmBall n) :
    ‖svmBallProj y‖ = √(1 / 10 : ℝ) := by
  rw [svmBallProj_of_notMem hy]
  have hy_lt : (1 / 10 : ℝ) < ‖y‖ ^ 2 := by
    have h := mem_svmBall_iff.not.mp hy
    push Not at h
    exact h
  have hy_pos : 0 < ‖y‖ := by
    by_contra hle
    push Not at hle
    have hy0 : ‖y‖ = 0 := le_antisymm hle (norm_nonneg y)
    rw [hy0] at hy_lt
    norm_num at hy_lt
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy_pos.ne']

/-- Every projected point `svmBallProj y` lies in `svmBall n`. -/
theorem svmBallProj_mem {n : ℕ} (y : Euc n) :
    svmBallProj y ∈ svmBall n := by
  by_cases hy : y ∈ svmBall n
  · rwa [svmBallProj_of_mem hy]
  · rw [mem_svmBall_iff, norm_svmBallProj_of_notMem hy, Real.sq_sqrt (by norm_num)]

/-- Equality between the abstract Hilbert metric projection `Optimization.metricProj (svmBall n) y`
and the closed-form radial projection `svmBallProj y`. -/
theorem metricProj_svmBall {n : ℕ} (y : Euc n) :
    Optimization.metricProj (svmBall n) y = svmBallProj y := by
  symm
  rw [Optimization.eq_metricProj_iff (nonempty_svmBall n) (isClosed_svmBall n) (convex_svmBall n)]
  refine ⟨svmBallProj_mem y, fun z hz ↦ ?_⟩
  by_cases hy : y ∈ svmBall n
  · rw [svmBallProj_of_mem hy, sub_self, inner_zero_left]
  · rw [svmBallProj_of_notMem hy]
    have hy_lt : (1 / 10 : ℝ) < ‖y‖ ^ 2 := by
      have h := mem_svmBall_iff.not.mp hy
      push Not at h
      exact h
    set r : ℝ := √(1 / 10 : ℝ)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
    have hr_sq : r ^ 2 = 1 / 10 := Real.sq_sqrt (by norm_num)
    have hy_pos : 0 < ‖y‖ := by
      by_contra hle
      push Not at hle
      have hy0 : ‖y‖ = 0 := le_antisymm hle (norm_nonneg y)
      rw [hy0] at hy_lt
      norm_num at hy_lt
    have hr_lt : r < ‖y‖ := by
      by_contra hle
      push Not at hle
      have hsq := pow_le_pow_left₀ (norm_nonneg y) hle 2
      linarith
    set p : Euc n := (r / ‖y‖) • y
    have hp_norm : ‖p‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy_pos.ne']
    have hy_eq : y = (‖y‖ / r) • p := by
      dsimp only [p]
      rw [smul_smul]
      have hmul : (‖y‖ / r) * (r / ‖y‖) = 1 := by field_simp [hr_pos.ne', hy_pos.ne']
      rw [hmul, one_smul]
    have hyp : y - p = (‖y‖ / r - 1) • p := by
      conv_lhs => rw [hy_eq]
      rw [sub_smul, one_smul]
    have hcoeff : 0 ≤ ‖y‖ / r - 1 := by
      rw [sub_nonneg, one_le_div hr_pos]
      exact hr_lt.le
    have hz_norm : ‖z‖ ≤ r := Real.le_sqrt_of_sq_le (mem_svmBall_iff.mp hz)
    have hinner : ⟪p, z - p⟫_ℝ ≤ 0 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hp_norm, sub_nonpos]
      calc
        ⟪p, z⟫_ℝ ≤ ‖p‖ * ‖z‖ := real_inner_le_norm p z
        _ = r * ‖z‖ := by rw [hp_norm]
        _ ≤ r * r := mul_le_mul_of_nonneg_left hz_norm hr_pos.le
        _ = r ^ 2 := by ring
    change ⟪y - p, z - p⟫_ℝ ≤ 0
    rw [hyp, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hcoeff hinner

/-- Explicit active-hinge subgradient formula for `svmObjective w z` at `x`:
`g(x) = 20 • x - (N : ℝ)⁻¹ • ∑ i : Fin N, (θ i * z i) • w i`. -/
def svmSubgrad {n N : ℕ} (w : Fin N → Euc n) (z θ : Fin N → ℝ) (x : Euc n) : Euc n :=
  (20 : ℝ) • x - ((N : ℝ)⁻¹) • ∑ i : Fin N, (θ i * z i) • w i

/-- Definitional unfolding of `svmSubgrad`. -/
theorem svmSubgrad_def {n N : ℕ} (w : Fin N → Euc n) (z θ : Fin N → ℝ) (x : Euc n) :
    svmSubgrad w z θ x =
      (20 : ℝ) • x - ((N : ℝ)⁻¹) • ∑ i : Fin N, (θ i * z i) • w i := rfl

/-- Equivalence between the active-hinge multiplier conditions and `θ * u = max 0 u` for
`θ ∈ Set.Icc 0 1`. -/
theorem activeHinge_iff_mul_eq_max {θ u : ℝ} :
    (θ ∈ Set.Icc 0 1 ∧ (0 < u → θ = 1) ∧ (u < 0 → θ = 0)) ↔
      (θ ∈ Set.Icc 0 1 ∧ θ * u = max 0 u) := by
  refine ⟨fun ⟨hmem, hpos, hneg⟩ ↦ ⟨hmem, ?_⟩, fun ⟨hmem, hmul⟩ ↦ ⟨hmem, ?_, ?_⟩⟩
  · rcases lt_trichotomy u 0 with hu | hu | hu
    · rw [hneg hu, zero_mul, max_eq_left hu.le]
    · rw [hu, mul_zero, max_self]
    · rw [hpos hu, one_mul, max_eq_right hu.le]
  · intro hu
    rw [max_eq_right hu.le] at hmul
    exact mul_right_cancel₀ hu.ne' (hmul.trans (one_mul u).symm)
  · intro hu
    rw [max_eq_left hu.le] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hu.ne

/-- Subdifferential membership
`svmSubgrad w z θ x ∈ Optimization.hilbertSubdiff (svmObjective w z) x` for any active-hinge
multiplier vector `θ` satisfying `θ i ∈ [0, 1]`, `θ i = 1` when `0 < 1 - z i * ⟪x, w i⟫_ℝ`,
and `θ i = 0` when `1 - z i * ⟪x, w i⟫_ℝ < 0`. -/
theorem mem_hilbertSubdiff_svmObjective {n N : ℕ} (w : Fin N → Euc n) (z θ : Fin N → ℝ)
    (x : Euc n) (hθ : ∀ i, θ i ∈ Set.Icc 0 1)
    (hθ_pos : ∀ i, 0 < 1 - z i * ⟪x, w i⟫_ℝ → θ i = 1)
    (hθ_neg : ∀ i, 1 - z i * ⟪x, w i⟫_ℝ < 0 → θ i = 0) :
    svmSubgrad w z θ x ∈ Optimization.hilbertSubdiff (svmObjective w z) x := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y
  have hquad : 10 * ‖x‖ ^ 2 + ⟪(20 : ℝ) • x, y - x⟫_ℝ ≤ 10 * ‖y‖ ^ 2 := by
    have hnorm : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
      have h := norm_add_sq_real x (y - x)
      rwa [add_sub_cancel] at h
    rw [real_inner_smul_left, hnorm]
    linarith [sq_nonneg ‖y - x‖]
  have hhinge_term : ∀ i : Fin N,
      max 0 (1 - z i * ⟪x, w i⟫_ℝ) - θ i * z i * ⟪w i, y - x⟫_ℝ ≤
        max 0 (1 - z i * ⟪y, w i⟫_ℝ) := by
    intro i
    set u : ℝ := 1 - z i * ⟪x, w i⟫_ℝ
    set v : ℝ := 1 - z i * ⟪y, w i⟫_ℝ
    have huv : -z i * ⟪w i, y - x⟫_ℝ = v - u := by
      rw [real_inner_comm, inner_sub_left]
      dsimp only [u, v]
      ring
    have hlin : max 0 u + θ i * (v - u) ≤ max 0 v := by
      rcases lt_trichotomy u 0 with hu_neg | hu_zero | hu_pos
      · rw [hθ_neg i hu_neg, max_eq_left hu_neg.le, zero_mul, add_zero]
        exact le_max_left _ _
      · rw [hu_zero, max_self, zero_add, sub_zero]
        rcases le_total 0 v with hv | hv
        · calc
            θ i * v ≤ 1 * v := mul_le_mul_of_nonneg_right (hθ i).2 hv
            _ = v := one_mul v
            _ ≤ max 0 v := le_max_right _ _
        · exact (mul_nonpos_of_nonneg_of_nonpos (hθ i).1 hv).trans (le_max_left _ _)
      · rw [hθ_pos i hu_pos, max_eq_right hu_pos.le, one_mul, add_sub_cancel]
        exact le_max_right _ _
    calc
      max 0 u - θ i * z i * ⟪w i, y - x⟫_ℝ
          = max 0 u + θ i * (-z i * ⟪w i, y - x⟫_ℝ) := by ring
      _ = max 0 u + θ i * (v - u) := by rw [huv]
      _ ≤ max 0 v := hlin
  have hinner_sub : ⟪svmSubgrad w z θ x, y - x⟫_ℝ =
      ⟪(20 : ℝ) • x, y - x⟫_ℝ - ((N : ℝ)⁻¹) * ∑ i : Fin N, θ i * z i * ⟪w i, y - x⟫_ℝ := by
    rw [svmSubgrad_def, inner_sub_left, real_inner_smul_left, real_inner_smul_left, sum_inner]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, mul_assoc]
  have hsum_le :
      ∑ i : Fin N, (max 0 (1 - z i * ⟪x, w i⟫_ℝ) - θ i * z i * ⟪w i, y - x⟫_ℝ) ≤
        ∑ i : Fin N, max 0 (1 - z i * ⟪y, w i⟫_ℝ) :=
    Finset.sum_le_sum fun i _ ↦ hhinge_term i
  rw [Finset.sum_sub_distrib] at hsum_le
  have hinv_le :
      ((N : ℝ)⁻¹) * ∑ i : Fin N, max 0 (1 - z i * ⟪x, w i⟫_ℝ) -
        ((N : ℝ)⁻¹) * ∑ i : Fin N, θ i * z i * ⟪w i, y - x⟫_ℝ ≤
        ((N : ℝ)⁻¹) * ∑ i : Fin N, max 0 (1 - z i * ⟪y, w i⟫_ℝ) := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg N))
  rw [svmObjective_def, svmObjective_def, hinner_sub]
  linarith

/-- Canonical indicator-choice subgradient membership for `svmObjective w z` at `x`. -/
theorem mem_hilbertSubdiff_svmObjective_ite {n N : ℕ} (w : Fin N → Euc n) (z : Fin N → ℝ)
    (x : Euc n) :
    svmSubgrad w z (fun i ↦ if 0 < 1 - z i * ⟪x, w i⟫_ℝ then 1 else 0) x ∈
      Optimization.hilbertSubdiff (svmObjective w z) x := by
  refine mem_hilbertSubdiff_svmObjective w z _ x (fun i ↦ ?_) (fun i hi ↦ ite_eq_left hi)
    (fun i hi ↦ ite_eq_right (not_lt.mpr hi.le))
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Algebraic simplification `(20 : ℝ) * √(1 / 10 : ℝ) = √40`. -/
theorem twenty_mul_sqrt_one_div_ten :
    (20 : ℝ) * √(1 / 10 : ℝ) = √40 := by
  calc
    (20 : ℝ) * √(1 / 10 : ℝ) = √(20 ^ 2) * √(1 / 10 : ℝ) := by
      rw [Real.sqrt_sq (by norm_num)]
    _ = √(20 ^ 2 * (1 / 10 : ℝ)) := by
      rw [← Real.sqrt_mul (by norm_num)]
    _ = √40 := by norm_num

/-- Uniform norm bound for active-hinge subgradients `svmSubgrad w z θ x` over `x ∈ svmBall n`. -/
theorem norm_svmSubgrad_le_on_svmBall {n N : ℕ} (w : Fin N → Euc n) (z θ : Fin N → ℝ)
    {x : Euc n} (hx : x ∈ svmBall n) (hθ : ∀ i, θ i ∈ Set.Icc 0 1) :
    ‖svmSubgrad w z θ x‖ ≤
      20 * √(1 / 10 : ℝ) + ((N : ℝ)⁻¹) * ∑ i : Fin N, |z i| * ‖w i‖ := by
  rw [svmSubgrad_def]
  have hx_norm : ‖x‖ ≤ √(1 / 10 : ℝ) := Real.le_sqrt_of_sq_le (mem_svmBall_iff.mp hx)
  have h1 : ‖(20 : ℝ) • x‖ ≤ 20 * √(1 / 10 : ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left hx_norm (by norm_num)
  have h2 :
      ‖((N : ℝ)⁻¹) • ∑ i : Fin N, (θ i * z i) • w i‖ ≤
        ((N : ℝ)⁻¹) * ∑ i : Fin N, |z i| * ‖w i‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hθ i).1]
    calc
      θ i * |z i| * ‖w i‖ ≤ 1 * |z i| * ‖w i‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hθ i).2 (abs_nonneg _)) (norm_nonneg _)
      _ = |z i| * ‖w i‖ := by ring
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-- Uniform norm bound for active-hinge subgradients over `x ∈ svmBall n` when labels satisfy
`z i ∈ {1, -1}` and feature norms are bounded by `W ≥ 0`. -/
theorem norm_svmSubgrad_le_on_svmBall_of_unit_labels {n N : ℕ} (w : Fin N → Euc n)
    (z θ : Fin N → ℝ) {x : Euc n} (hx : x ∈ svmBall n) (hθ : ∀ i, θ i ∈ Set.Icc 0 1)
    (hz : ∀ i, z i = 1 ∨ z i = -1) {W : ℝ} (hW : 0 ≤ W) (hw : ∀ i, ‖w i‖ ≤ W) :
    ‖svmSubgrad w z θ x‖ ≤ 20 * √(1 / 10 : ℝ) + W := by
  have hbase := norm_svmSubgrad_le_on_svmBall w z θ hx hθ
  have hsum : ∑ i : Fin N, |z i| * ‖w i‖ ≤ (N : ℝ) * W := by
    calc
      ∑ i : Fin N, |z i| * ‖w i‖ ≤ ∑ _i : Fin N, W := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hzi : |z i| = 1 := by
          rcases hz i with h | h <;> simp [h]
        rw [hzi, one_mul]
        exact hw i
      _ = (N : ℝ) * W := by simp
  have hinv : ((N : ℝ)⁻¹) * ∑ i : Fin N, |z i| * ‖w i‖ ≤ W := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simpa using hW
    · calc
        ((N : ℝ)⁻¹) * ∑ i : Fin N, |z i| * ‖w i‖ ≤ ((N : ℝ)⁻¹) * ((N : ℝ) * W) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))
        _ = W := by
          rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]
  linarith

end ProjectionAndSubgradient

/-! ### Variable Sample Size (VSS) Schedule -/

section VSSSchedule

/-- Variable Sample Size (VSS) schedule `N_{k+1} = ⌈min {1.1 N_k, N}⌉` starting from `N₀`. -/
def vssSchedule (N N₀ : ℕ) : ℕ → ℕ
  | 0 => N₀
  | k + 1 => Nat.ceil (min ((11 / 10 : ℝ) * (vssSchedule N N₀ k : ℝ)) (N : ℝ))

/-- Initial value of `vssSchedule N N₀` at `k = 0`. -/
@[simp]
theorem vssSchedule_zero (N N₀ : ℕ) : vssSchedule N N₀ 0 = N₀ := rfl

/-- Recurrence relation for `vssSchedule N N₀ (k + 1)`. -/
theorem vssSchedule_succ (N N₀ k : ℕ) :
    vssSchedule N N₀ (k + 1) =
      Nat.ceil (min ((11 / 10 : ℝ) * (vssSchedule N N₀ k : ℝ)) (N : ℝ)) := rfl

/-- When `N₀ ≤ N`, the VSS sample size never exceeds the full sample size `N`. -/
theorem vssSchedule_le {N N₀ : ℕ} (hle : N₀ ≤ N) (k : ℕ) :
    vssSchedule N N₀ k ≤ N := by
  cases k with
  | zero => exact hle
  | succ k =>
    rw [vssSchedule_succ]
    exact Nat.ceil_le.mpr (min_le_right _ _)

/-- When `0 < N₀` and `0 < N`, the VSS sample size remains strictly positive at every step. -/
theorem vssSchedule_pos {N N₀ : ℕ} (hN₀ : 0 < N₀) (hN : 0 < N) (k : ℕ) :
    0 < vssSchedule N N₀ k := by
  induction k with
  | zero => exact hN₀
  | succ k ih =>
    rw [vssSchedule_succ, Nat.ceil_pos]
    have hk_pos : (0 : ℝ) < (vssSchedule N N₀ k : ℝ) := Nat.cast_pos.mpr ih
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    exact lt_min (by positivity) hN_pos

/-- When `N₀ ≤ N`, the VSS schedule is monotonically nondecreasing. -/
theorem vssSchedule_mono {N N₀ : ℕ} (hle : N₀ ≤ N) :
    Monotone (vssSchedule N N₀) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [vssSchedule_succ, ← Nat.cast_le (α := ℝ)]
  refine le_trans ?_ (Nat.le_ceil _)
  refine le_min ?_ (Nat.cast_le.mpr (vssSchedule_le hle k))
  have hk_nonneg : (0 : ℝ) ≤ (vssSchedule N N₀ k : ℝ) := Nat.cast_nonneg _
  linarith

/-- Whenever `0 < N₀ ≤ N` and `vssSchedule N N₀ k < N`, the sample size strictly increases at step
`k + 1`. -/
theorem vssSchedule_strict_mono_while_lt {N N₀ : ℕ} (hN₀ : 0 < N₀) (hle : N₀ ≤ N)
    (k : ℕ) (hk : vssSchedule N N₀ k < N) :
    vssSchedule N N₀ k < vssSchedule N N₀ (k + 1) := by
  have hN : 0 < N := lt_of_lt_of_le hN₀ hle
  have hk_pos : (0 : ℝ) < (vssSchedule N N₀ k : ℝ) :=
    Nat.cast_pos.mpr (vssSchedule_pos hN₀ hN k)
  have hlt1 : (vssSchedule N N₀ k : ℝ) < (11 / 10 : ℝ) * (vssSchedule N N₀ k : ℝ) := by
    linarith
  have hlt2 : (vssSchedule N N₀ k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hk
  rw [vssSchedule_succ]
  by_contra hle_ceil
  push Not at hle_ceil
  exact not_lt_of_ge (Nat.ceil_le.mp hle_ceil) (lt_min hlt1 hlt2)

/-- Strict monotonicity of `vssSchedule N N₀` on pairs `j < k` provided `vssSchedule N N₀ j < N`. -/
theorem vssSchedule_lt_of_lt {N N₀ : ℕ} (hN₀ : 0 < N₀) (hle : N₀ ≤ N)
    {j k : ℕ} (hjk : j < k) (hj : vssSchedule N N₀ j < N) :
    vssSchedule N N₀ j < vssSchedule N N₀ k :=
  lt_of_lt_of_le (vssSchedule_strict_mono_while_lt hN₀ hle j hj)
    (vssSchedule_mono hle (Nat.succ_le_of_lt hjk))

/-- Explicit stabilization bound: for all `k ≥ N - N₀`, `vssSchedule N N₀ k = N`. -/
theorem vssSchedule_eq_of_sub_le {N N₀ : ℕ} (hN₀ : 0 < N₀) (hle : N₀ ≤ N)
    {k : ℕ} (hk : N - N₀ ≤ k) :
    vssSchedule N N₀ k = N := by
  have hinv : ∀ m : ℕ, vssSchedule N N₀ m = N ∨ N₀ + m ≤ vssSchedule N N₀ m := by
    intro m
    induction m with
    | zero => exact Or.inr le_rfl
    | succ m ih =>
      rcases ih with hm | hm
      · refine Or.inl (le_antisymm (vssSchedule_le hle (m + 1)) ?_)
        calc
          N = vssSchedule N N₀ m := hm.symm
          _ ≤ vssSchedule N N₀ (m + 1) := vssSchedule_mono hle (Nat.le_succ m)
      · rcases Nat.eq_or_lt_of_le (vssSchedule_le hle m) with h_eq | h_lt
        · refine Or.inl (le_antisymm (vssSchedule_le hle (m + 1)) ?_)
          calc
            N = vssSchedule N N₀ m := h_eq.symm
            _ ≤ vssSchedule N N₀ (m + 1) := vssSchedule_mono hle (Nat.le_succ m)
        · right
          have hsucc := vssSchedule_strict_mono_while_lt hN₀ hle m h_lt
          omega
  rcases hinv k with h_eq | h_ge
  · exact h_eq
  · exact le_antisymm (vssSchedule_le hle k) (by omega)

/-- Finite-time stabilization of the VSS schedule: when `0 < N₀ ≤ N`, `vssSchedule N N₀ k = N`
for all sufficiently large `k`. -/
theorem vssSchedule_eventually_eq {N N₀ : ℕ} (hN₀ : 0 < N₀) (hle : N₀ ≤ N) :
    ∃ k₀, ∀ k ≥ k₀, vssSchedule N N₀ k = N :=
  ⟨N - N₀, fun _ hk ↦ vssSchedule_eq_of_sub_le hN₀ hle hk⟩

end VSSSchedule

/-! ### LS-PS Specialization, Relative Error, and Dolan–Moré Performance Profiles -/

section LSPSAndPerformanceProfiles

/-- When the spectral safeguard interval collapses to a singleton `zetaUnder = zetaBar`, every
spectral coefficient `zeta k` in `IsSPSTraj` equals `zetaUnder`. -/
theorem sps_zeta_eq_of_eq {n m : ℕ} {Ω : Set (Euc n)} {F : Euc n → Euc m → ℝ}
    {ξ : ℕ → Euc m} {C₁ C₂ zetaUnder zetaBar : ℝ} (hEq : zetaUnder = zetaBar)
    {x : ℕ → Euc n} {alpha zeta : ℕ → ℝ} {gBar gNext : ℕ → Euc n} {I : ℕ → Finset ℕ}
    (htraj : IsSPSTraj Ω F ξ C₁ C₂ zetaUnder zetaBar x alpha zeta gBar gNext I) (k : ℕ) :
    zeta k = zetaUnder := by
  have hmem := htraj.zeta_mem k
  rw [← hEq] at hmem
  exact le_antisymm hmem.2 hmem.1

/-- LS-PS specialization: when `zetaUnder = 1` and `zetaBar = 1` in `IsSPSTraj`, every spectral
coefficient `zeta k` equals `1`. -/
theorem sps_zeta_eq_one_of_unit_bounds {n m : ℕ} {Ω : Set (Euc n)} {F : Euc n → Euc m → ℝ}
    {ξ : ℕ → Euc m} {C₁ C₂ : ℝ} {x : ℕ → Euc n} {alpha zeta : ℕ → ℝ}
    {gBar gNext : ℕ → Euc n} {I : ℕ → Finset ℕ}
    (htraj : IsSPSTraj Ω F ξ C₁ C₂ 1 1 x alpha zeta gBar gNext I) (k : ℕ) :
    zeta k = 1 :=
  sps_zeta_eq_of_eq rfl htraj k

/-- When `zetaUnder = 1` and `zetaBar = 1`, the `IsSPSTraj` update reduces to the standard
projected subgradient step `x (k + 1) = Optimization.metricProj Ω (x k - alpha k • gBar k)`. -/
theorem sps_x_succ_of_unit_bounds {n m : ℕ} {Ω : Set (Euc n)} {F : Euc n → Euc m → ℝ}
    {ξ : ℕ → Euc m} {C₁ C₂ : ℝ} {x : ℕ → Euc n} {alpha zeta : ℕ → ℝ}
    {gBar gNext : ℕ → Euc n} {I : ℕ → Finset ℕ}
    (htraj : IsSPSTraj Ω F ξ C₁ C₂ 1 1 x alpha zeta gBar gNext I) (k : ℕ) :
    x (k + 1) = Optimization.metricProj Ω (x k - alpha k • gBar k) := by
  rw [htraj.x_succ, sps_zeta_eq_one_of_unit_bounds htraj k, mul_one]

/-- Relative optimization error `r^m_k = (f(x^m_k) - f*) / f*`. -/
def relOptError (fStar fx : ℝ) : ℝ :=
  (fx - fStar) / fStar

/-- Definitional unfolding of `relOptError`. -/
theorem relOptError_def (fStar fx : ℝ) :
    relOptError fStar fx = (fx - fStar) / fStar := rfl

/-- Nonnegativity of `relOptError fStar fx` whenever `0 < fStar` and `fStar ≤ fx`. -/
theorem relOptError_nonneg {fStar fx : ℝ} (hpos : 0 < fStar) (hle : fStar ≤ fx) :
    0 ≤ relOptError fStar fx := by
  rw [relOptError_def]
  exact div_nonneg (sub_nonneg.mpr hle) hpos.le

/-- Equivalence `relOptError fStar fx ≤ τ ↔ fx ≤ (1 + τ) * fStar` when `0 < fStar`. -/
theorem relOptError_le_iff {fStar fx τ : ℝ} (hpos : 0 < fStar) :
    relOptError fStar fx ≤ τ ↔ fx ≤ (1 + τ) * fStar := by
  rw [relOptError_def, div_le_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- Nonnegativity of `relOptError` for `svmObjective w z` at any feasible point `x ∈ svmBall n`
when `0 < N`. -/
theorem relOptError_svmObjective_nonneg {n N : ℕ} (hN : 0 < N) (w : Fin N → Euc n)
    (z : Fin N → ℝ) {x : Euc n} (hx : x ∈ svmBall n) :
    0 ≤ relOptError (optVal (svmBall n) (svmObjective w z)) (svmObjective w z x) := by
  refine relOptError_nonneg (optVal_svmObjective_pos hN w z) ?_
  rcases solSet_svmObjective_nonempty w z with ⟨xStar, hxStar⟩
  have hmin := le_of_mem_solSet_of_compact (isCompact_svmBall n)
    (continuousOn_svmObjective (svmBall n) w z) hxStar hx
  rwa [(mem_solSet_iff.mp hxStar).2] at hmin

/-- Minimum computational cost `min_{j ∈ MSet} FEV^j_{k(j, l)}` achieved on run `l : Fin T`
across a finite method set `MSet : Finset M` (defaulting to `0` if `MSet` is empty). -/
def minRunCost {M : Type*} {T : ℕ} (MSet : Finset M) (cost : M → Fin T → ℕ) (l : Fin T) : ℕ :=
  if h : MSet.Nonempty then MSet.inf' h (fun j ↦ cost j l) else 0

/-- Definitional unfolding of `minRunCost`. -/
theorem minRunCost_def {M : Type*} {T : ℕ} (MSet : Finset M) (cost : M → Fin T → ℕ)
    (l : Fin T) :
    minRunCost MSet cost l =
      if h : MSet.Nonempty then MSet.inf' h (fun j ↦ cost j l) else 0 := rfl

/-- When `MSet` is nonempty, `minRunCost MSet cost l` equals `MSet.inf' h (fun j ↦ cost j l)`. -/
theorem minRunCost_eq_inf' {M : Type*} {T : ℕ} {MSet : Finset M} (h : MSet.Nonempty)
    (cost : M → Fin T → ℕ) (l : Fin T) :
    minRunCost MSet cost l = MSet.inf' h (fun j ↦ cost j l) :=
  dite_eq_left h

/-- For every method `j ∈ MSet`, `minRunCost MSet cost l ≤ cost j l`. -/
theorem minRunCost_le {M : Type*} {T : ℕ} {MSet : Finset M} {j : M} (hj : j ∈ MSet)
    (cost : M → Fin T → ℕ) (l : Fin T) :
    minRunCost MSet cost l ≤ cost j l := by
  rw [minRunCost_eq_inf' ⟨j, hj⟩]
  exact Finset.inf'_le (fun i ↦ cost i l) hj

/-- When `MSet` is nonempty, at least one method `j ∈ MSet` attains `minRunCost MSet cost l`. -/
theorem exists_mem_eq_minRunCost {M : Type*} {T : ℕ} {MSet : Finset M} (h : MSet.Nonempty)
    (cost : M → Fin T → ℕ) (l : Fin T) :
    ∃ j ∈ MSet, cost j l = minRunCost MSet cost l := by
  rw [minRunCost_eq_inf' h]
  rcases Finset.exists_mem_eq_inf' h (fun i ↦ cost i l) with ⟨j, hj, heq⟩
  exact ⟨j, hj, heq.symm⟩

/-- Number of runs `t` in `Fin T` in which method `m` achieves the minimum run cost
`cost m l = minRunCost MSet cost l`. -/
def winningCount {M : Type*} {T : ℕ} (MSet : Finset M) (cost : M → Fin T → ℕ) (m : M) : ℕ :=
  (Finset.univ.filter (fun l : Fin T ↦ cost m l = minRunCost MSet cost l)).card

/-- Definitional unfolding of `winningCount`. -/
theorem winningCount_def {M : Type*} {T : ℕ} (MSet : Finset M) (cost : M → Fin T → ℕ)
    (m : M) :
    winningCount MSet cost m =
      (Finset.univ.filter (fun l : Fin T ↦ cost m l = minRunCost MSet cost l)).card := rfl

/-- Empirical winning probability `π = t / T` for method `m` across `T` runs. -/
def winningProb {M : Type*} {T : ℕ} (MSet : Finset M) (cost : M → Fin T → ℕ) (m : M) : ℝ :=
  (winningCount MSet cost m : ℝ) / (T : ℝ)

/-- Definitional unfolding of `winningProb`. -/
theorem winningProb_def {M : Type*} {T : ℕ} (MSet : Finset M) (cost : M → Fin T → ℕ) (m : M) :
    winningProb MSet cost m = (winningCount MSet cost m : ℝ) / (T : ℝ) := rfl

/-- Number of runs `t_PP(q)` in `Fin T` in which method `m` is within factor `q` of the best
method: `cost m l ≤ q * minRunCost MSet cost l`. -/
def perfProfileCount {M : Type*} {T : ℕ} (MSet : Finset M) (cost : M → Fin T → ℕ)
    (m : M) (q : ℝ) : ℕ :=
  (Finset.univ.filter (fun l : Fin T ↦ (cost m l : ℝ) ≤ q * (minRunCost MSet cost l : ℝ))).card

/-- Definitional unfolding of `perfProfileCount`. -/
theorem perfProfileCount_def {M : Type*} {T : ℕ} (MSet : Finset M) (cost : M → Fin T → ℕ)
    (m : M) (q : ℝ) :
    perfProfileCount MSet cost m q =
      (Finset.univ.filter
        (fun l : Fin T ↦ (cost m l : ℝ) ≤ q * (minRunCost MSet cost l : ℝ))).card := rfl

/-- Dolan–Moré performance profile `π_PP(q) = t_PP(q) / T` for method `m` at factor `q`. -/
def perfProfile {M : Type*} {T : ℕ} (MSet : Finset M) (cost : M → Fin T → ℕ)
    (m : M) (q : ℝ) : ℝ :=
  (perfProfileCount MSet cost m q : ℝ) / (T : ℝ)

/-- Definitional unfolding of `perfProfile`. -/
theorem perfProfile_def {M : Type*} {T : ℕ} (MSet : Finset M) (cost : M → Fin T → ℕ)
    (m : M) (q : ℝ) :
    perfProfile MSet cost m q = (perfProfileCount MSet cost m q : ℝ) / (T : ℝ) := rfl

/-- Nonnegativity of `winningProb`: `0 ≤ π`. -/
theorem winningProb_nonneg {M : Type*} {T : ℕ} (MSet : Finset M) (cost : M → Fin T → ℕ)
    (m : M) :
    0 ≤ winningProb MSet cost m := by
  rw [winningProb_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound `π ≤ 1` for `winningProb`. -/
theorem winningProb_le_one {M : Type*} {T : ℕ} (MSet : Finset M) (cost : M → Fin T → ℕ)
    (m : M) :
    winningProb MSet cost m ≤ 1 := by
  rw [winningProb_def]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · have hle : winningCount MSet cost m ≤ T := by
      rw [winningCount_def]
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin T)
    exact div_le_one_of_le₀ (Nat.cast_le.mpr hle) (Nat.cast_nonneg T)

/-- Nonnegativity of `perfProfile`: `0 ≤ π_PP(q)`. -/
theorem perfProfile_nonneg {M : Type*} {T : ℕ} (MSet : Finset M) (cost : M → Fin T → ℕ)
    (m : M) (q : ℝ) :
    0 ≤ perfProfile MSet cost m q := by
  rw [perfProfile_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound `π_PP(q) ≤ 1` for `perfProfile`. -/
theorem perfProfile_le_one {M : Type*} {T : ℕ} (MSet : Finset M) (cost : M → Fin T → ℕ)
    (m : M) (q : ℝ) :
    perfProfile MSet cost m q ≤ 1 := by
  rw [perfProfile_def]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · have hle : perfProfileCount MSet cost m q ≤ T := by
      rw [perfProfileCount_def]
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin T)
    exact div_le_one_of_le₀ (Nat.cast_le.mpr hle) (Nat.cast_nonneg T)

/-- Monotonicity of `perfProfile`: `q₁ ≤ q₂ → π_PP(q₁) ≤ π_PP(q₂)`. -/
theorem perfProfile_mono {M : Type*} {T : ℕ} (MSet : Finset M) (cost : M → Fin T → ℕ)
    (m : M) {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) :
    perfProfile MSet cost m q₁ ≤ perfProfile MSet cost m q₂ := by
  rw [perfProfile_def, perfProfile_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg T)
  rw [perfProfileCount_def, perfProfileCount_def]
  refine Finset.card_le_card fun l hl ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  exact hl.trans (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _))

/-- Comparison between `winningProb` and `perfProfile` at `q = 1`: `π ≤ π_PP(1)`. -/
theorem winningProb_le_perfProfile_one {M : Type*} {T : ℕ} (MSet : Finset M)
    (cost : M → Fin T → ℕ) (m : M) :
    winningProb MSet cost m ≤ perfProfile MSet cost m 1 := by
  rw [winningProb_def, perfProfile_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg T)
  rw [winningCount_def, perfProfileCount_def]
  refine Finset.card_le_card fun l hl ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  rw [hl, one_mul]

/-- For every method `m ∈ MSet`, `winningProb MSet cost m` equals `perfProfile MSet cost m 1`. -/
theorem winningProb_eq_perfProfile_one {M : Type*} {T : ℕ} {MSet : Finset M} {m : M}
    (hm : m ∈ MSet) (cost : M → Fin T → ℕ) :
    winningProb MSet cost m = perfProfile MSet cost m 1 := by
  rw [winningProb_def, perfProfile_def, winningCount_def, perfProfileCount_def]
  have hfilt :
      Finset.univ.filter (fun l : Fin T ↦ cost m l = minRunCost MSet cost l) =
        Finset.univ.filter
          (fun l : Fin T ↦ (cost m l : ℝ) ≤ 1 * (minRunCost MSet cost l : ℝ)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_mul, Nat.cast_le]
    exact ⟨fun heq ↦ heq.le, fun hle ↦ le_antisymm hle (minRunCost_le hm cost l)⟩
  rw [hfilt]

/-- Saturation of `perfProfile` at `1`: when `0 < T` and every run `l : Fin T` satisfies
`cost m l ≤ q * minRunCost MSet cost l`, `perfProfile MSet cost m q = 1`. -/
theorem perfProfile_eq_one_of_le {M : Type*} {T : ℕ} (MSet : Finset M)
    (cost : M → Fin T → ℕ) (m : M) {q : ℝ} (hT : 0 < T)
    (hle : ∀ l : Fin T, (cost m l : ℝ) ≤ q * (minRunCost MSet cost l : ℝ)) :
    perfProfile MSet cost m q = 1 := by
  rw [perfProfile_def, perfProfileCount_def,
    Finset.filter_eq_self.mpr (fun l _ ↦ hle l), Finset.card_fin]
  exact div_self (Nat.cast_ne_zero.mpr hT.ne')

/-- Monotone preservation of saturation `perfProfile MSet cost m q = 1`. -/
theorem perfProfile_eq_one_of_mono {M : Type*} {T : ℕ} (MSet : Finset M)
    (cost : M → Fin T → ℕ) (m : M) {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂)
    (h1 : perfProfile MSet cost m q₁ = 1) :
    perfProfile MSet cost m q₂ = 1 :=
  le_antisymm (perfProfile_le_one MSet cost m q₂) (h1 ▸ perfProfile_mono MSet cost m hq)

/-- Because runs with tied minimum costs award a point to every tied method in `MSet`, the sum
of `winningProb` over a nonempty method set `MSet` is at least `1` whenever `0 < T`. -/
theorem one_le_sum_winningProb {M : Type*} {T : ℕ} {MSet : Finset M} (hMSet : MSet.Nonempty)
    (cost : M → Fin T → ℕ) (hT : 0 < T) :
    1 ≤ ∑ m ∈ MSet, winningProb MSet cost m := by
  simp only [winningProb_def, ← Finset.sum_div]
  rw [one_le_div (Nat.cast_pos.mpr hT), ← Nat.cast_sum, Nat.cast_le]
  calc
    T = (Finset.univ : Finset (Fin T)).card := (Finset.card_fin T).symm
    _ = ∑ _l : Fin T, 1 := by simp
    _ ≤ ∑ l : Fin T, (MSet.filter (fun m ↦ cost m l = minRunCost MSet cost l)).card := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      rcases exists_mem_eq_minRunCost hMSet cost l with ⟨m, hm, heq⟩
      exact Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, heq⟩⟩
    _ = ∑ m ∈ MSet, winningCount MSet cost m := by
      simp only [winningCount_def, Finset.card_filter]
      exact Finset.sum_comm

end LSPSAndPerformanceProfiles

/-! ### Non-Degenerate 2D SVM Benchmark Witness -/

section BenchmarkWitness

private def benchW : Fin 2 → Euc 2
  | ⟨0, _⟩ => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  | ⟨1, _⟩ => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]

private def benchZ : Fin 2 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -1

private def benchLoss (x : Euc 2) (ξ : Euc 2) : ℝ :=
  10 * ‖x‖ ^ 2 + max 0 (1 - ⟪x, ξ⟫_ℝ)

private def benchSample : ℕ → Euc 2
  | 0 => benchW 0
  | _ => -benchW 1

private def benchSubgrad (x : Euc 2) : Euc 2 :=
  svmSubgrad benchW benchZ (fun i ↦ if 0 < 1 - benchZ i * ⟪x, benchW i⟫_ℝ then 1 else 0) x

private noncomputable def lspsState : ℕ → Euc 2
  | 0 => 0
  | k + 1 =>
    let xk := lspsState k
    let gk := benchSubgrad xk
    svmBallProj (xk - (1 / ((k + 1 : ℕ) : ℝ)) • gk)

private lemma bench_finsetSaaObj_eq :
    finsetSaaObj benchLoss ({0, 1} : Finset ℕ) benchSample = svmObjective benchW benchZ := by
  ext x
  rw [finsetSaaObj_def, svmObjective_def]
  have hcard : ({0, 1} : Finset ℕ).card = 2 := by decide
  have h01 : (0 : ℕ) ∉ ({1} : Finset ℕ) := by decide
  rw [hcard, Finset.sum_insert h01, Finset.sum_singleton, Fin.sum_univ_two]
  simp only [benchLoss, benchSample, benchZ, one_mul, neg_mul, inner_neg_right, sub_neg_eq_add]
  ring

/-- Non-degenerate 2D SVM witness verifying joint satisfiability of `IsSPSTraj` in the LS-PS
specialization (`zetaUnder = zetaBar = 1`) on `svmBall 2`, together with the VSS schedule and
Dolan–Moré performance profile comparison. -/
theorem exists_nondegenerate_lsps_svm_benchmark :
    (∃ (w : Fin 2 → Euc 2) (z : Fin 2 → ℝ) (F : Euc 2 → Euc 2 → ℝ) (ξ : ℕ → Euc 2)
      (x : ℕ → Euc 2) (alpha zeta : ℕ → ℝ) (gBar gNext : ℕ → Euc 2) (I : ℕ → Finset ℕ),
      (∀ i, z i = 1 ∨ z i = -1) ∧
      (∀ u, finsetSaaObj F (I 0) ξ u = svmObjective w z u) ∧
      IsSPSTraj (svmBall 2) F ξ (1 / 100) 100 1 1 x alpha zeta gBar gNext I ∧
      (∀ k, zeta k = 1) ∧
      (∀ k, x k ∈ svmBall 2) ∧
      0 < optVal (svmBall 2) (svmObjective w z)) ∧
    (∀ k ≥ 9, vssSchedule 10 1 k = 10) ∧
    (let MSet : Finset (Fin 2) := {0, 1}
     let cost : Fin 2 → Fin 2 → ℕ := fun m l ↦
       if m = 0 then (if l = 0 then 12 else 15) else (if l = 0 then 24 else 15)
     winningProb MSet cost 0 = 1 ∧
     winningProb MSet cost 1 = 1 / 2 ∧
     perfProfile MSet cost 1 1 = 1 / 2 ∧
     perfProfile MSet cost 1 2 = 1) := by
  refine ⟨⟨benchW, benchZ, benchLoss, benchSample, lspsState,
    fun k ↦ 1 / ((k + 1 : ℕ) : ℝ), fun _ ↦ 1,
    fun k ↦ benchSubgrad (lspsState k), fun k ↦ benchSubgrad (lspsState (k + 1)),
    fun _ ↦ {0, 1}, ?_⟩, ?_, ?_⟩
  · have htraj :
        IsSPSTraj (svmBall 2) benchLoss benchSample (1 / 100) 100 1 1
          lspsState (fun k ↦ 1 / ((k + 1 : ℕ) : ℝ)) (fun _ ↦ 1)
          (fun k ↦ benchSubgrad (lspsState k)) (fun k ↦ benchSubgrad (lspsState (k + 1)))
          (fun _ ↦ {0, 1}) := by
      refine ⟨nonempty_svmBall 2, isClosed_svmBall 2, convex_svmBall 2, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num, fun _ ↦ ⟨0, by decide⟩, zero_mem_svmBall 2,
        ⟨le_rfl, le_rfl⟩, ?_, by norm_num, ?_, ?_, ?_, fun _ ↦ ?_⟩
      · exact fun k ↦ by
          rw [bench_finsetSaaObj_eq]
          exact mem_hilbertSubdiff_svmObjective_ite benchW benchZ (lspsState k)
      · intro k hk
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        push_cast
        exact ⟨(div_le_div_iff₀ hk_pos hk1_pos).mpr (by nlinarith),
          (div_le_div_iff₀ hk1_pos hk_pos).mpr (by nlinarith)⟩
      · exact fun k ↦ by rw [metricProj_svmBall, mul_one]; rfl
      · exact fun k ↦ by
          rw [bench_finsetSaaObj_eq]
          exact mem_hilbertSubdiff_svmObjective_ite benchW benchZ (lspsState (k + 1))
      · rw [spectralCoeff_def]; norm_num
    exact ⟨fun i ↦ by fin_cases i <;> simp [benchZ],
      fun u ↦ congrFun bench_finsetSaaObj_eq u, htraj,
      sps_zeta_eq_one_of_unit_bounds htraj, htraj.x_mem,
      optVal_svmObjective_pos (by decide : 0 < 2) benchW benchZ⟩
  · exact fun k hk ↦ vssSchedule_eq_of_sub_le (by decide : 0 < 1) (by decide : 1 ≤ 10) hk
  · dsimp only
    set MSet : Finset (Fin 2) := {0, 1}
    set cost : Fin 2 → Fin 2 → ℕ := fun m l ↦
      if m = 0 then (if l = 0 then 12 else 15) else (if l = 0 then 24 else 15)
    have hMSet : MSet.Nonempty := ⟨0, by decide⟩
    have hmin0 : minRunCost MSet cost 0 = 12 := by
      refine le_antisymm
        ((minRunCost_le (by decide : (0 : Fin 2) ∈ MSet) cost 0).trans (by decide)) ?_
      rw [minRunCost_eq_inf' hMSet]
      exact (Finset.le_inf'_iff hMSet _).mpr fun j _ ↦ by fin_cases j <;> decide
    have hmin1 : minRunCost MSet cost 1 = 15 := by
      refine le_antisymm
        ((minRunCost_le (by decide : (0 : Fin 2) ∈ MSet) cost 1).trans (by decide)) ?_
      rw [minRunCost_eq_inf' hMSet]
      exact (Finset.le_inf'_iff hMSet _).mpr fun j _ ↦ by fin_cases j <;> decide
    have hw0 : winningCount MSet cost 0 = 2 := by
      rw [winningCount_def, Finset.filter_eq_self.mpr (fun l _ ↦ by
        fin_cases l <;> simp [cost, hmin0, hmin1]), Finset.card_fin]
    have hw1 : winningCount MSet cost 1 = 1 := by
      have hfilt :
          Finset.univ.filter (fun l : Fin 2 ↦ cost 1 l = minRunCost MSet cost l) = {1} := by
        ext l; fin_cases l <;> simp [cost, hmin0, hmin1]
      rw [winningCount_def, hfilt, Finset.card_singleton]
    have hp1 : perfProfileCount MSet cost 1 1 = 1 := by
      have hfilt : Finset.univ.filter
          (fun l : Fin 2 ↦ (cost 1 l : ℝ) ≤ 1 * (minRunCost MSet cost l : ℝ)) = {1} := by
        ext l; fin_cases l <;> simp [cost, hmin0, hmin1]; norm_num
      rw [perfProfileCount_def, hfilt, Finset.card_singleton]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [winningProb_def, hw0]; norm_num
    · rw [winningProb_def, hw1]; norm_num
    · rw [perfProfile_def, hp1]; norm_num
    · refine perfProfile_eq_one_of_le MSet cost 1 (by decide : 0 < 2) fun l ↦ ?_
      fin_cases l <;> simp [cost, hmin0, hmin1]; norm_num

/-! ### Section 4 SVM Subdifferential Descent Direction and VSS Convergence -/

section VSSConvergence

/-- Continuity of the per-sample regularized hinge loss `svmSampleLoss · ξ` on `Euc n`. -/
theorem continuous_svmSampleLoss {n : ℕ} (ξ : Euc (n + 1)) :
    Continuous (fun x : Euc n ↦ svmSampleLoss x ξ) := by
  change Continuous (fun x : Euc n ↦
    10 * ‖x‖ ^ 2 +
      max 0 (1 - ξ ⟨n, Nat.lt_succ_self n⟩ *
        ⟪x, (WithLp.equiv 2 (Fin n → ℝ)).symm (fun j : Fin n ↦ ξ j.castSucc)⟫_ℝ))
  fun_prop

/-- Global convexity of the per-sample regularized hinge loss `svmSampleLoss · ξ` on `Euc n`. -/
theorem convexOn_svmSampleLoss {n : ℕ} (ξ : Euc (n + 1)) :
    ConvexOn ℝ Set.univ (fun x : Euc n ↦ svmSampleLoss x ξ) := by
  have hquad : ConvexOn ℝ Set.univ (fun x : Euc n ↦ 10 * ‖x‖ ^ 2) :=
    (convexOn_norm_sq n).smul (by norm_num : (0 : ℝ) ≤ 10)
  have hhinge := convexOn_hinge_term
    ((WithLp.equiv 2 (Fin n → ℝ)).symm (fun j : Fin n ↦ ξ j.castSucc))
    (ξ ⟨n, Nat.lt_succ_self n⟩)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 := hquad.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have h2 := hhinge.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [svmSampleLoss_def, smul_eq_mul] at h1 h2 ⊢
  linarith

/-- On `svmBall n`, when all labels satisfy `z i ∈ {1, -1}` and all feature vectors satisfy
`‖w i‖ ≤ 1`, the Hilbert subdifferential of `svmObjective w z` at `x` is the singleton
`{svmSubgrad w z (fun _ ↦ 1) x}`. -/
theorem hilbertSubdiff_svmObjective_eq_singleton_on_svmBall {n N : ℕ}
    (w : Fin N → Euc n) (z : Fin N → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1)
    (hw : ∀ i, ‖w i‖ ≤ 1) {x : Euc n} (hx : x ∈ svmBall n) :
    Optimization.hilbertSubdiff (svmObjective w z) x = {svmSubgrad w z (fun _ ↦ 1) x} := by
  set g₀ : Euc n := svmSubgrad w z (fun _ ↦ 1) x
  have hpos_hinge : ∀ u : Euc n, ‖u‖ < 1 → ∀ i : Fin N, 0 < 1 - z i * ⟪u, w i⟫_ℝ := by
    intro u hu i
    have hzi : |z i| = 1 := by rcases hz i with h | h <;> simp [h]
    have habs : |z i * ⟪u, w i⟫_ℝ| < 1 := by
      rw [abs_mul, hzi, one_mul]
      calc
        |⟪u, w i⟫_ℝ| ≤ ‖u‖ * ‖w i‖ := abs_real_inner_le_norm u (w i)
        _ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left (hw i) (norm_nonneg u)
        _ = ‖u‖ := mul_one ‖u‖
        _ < 1 := hu
    linarith [(abs_lt.mp habs).2]
  have hx_sq : ‖x‖ ^ 2 ≤ 1 / 10 := mem_svmBall_iff.mp hx
  have hx_half : ‖x‖ < 1 / 2 := by
    by_contra hle
    push Not at hle
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hle 2
    linarith
  have hx_lt : ‖x‖ < 1 := lt_trans hx_half (by norm_num)
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨?_, fun g hg ↦ ?_⟩
  · exact mem_hilbertSubdiff_svmObjective w z (fun _ ↦ 1) x
      (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ _ ↦ rfl)
      (fun i hi ↦ absurd (hpos_hinge x hx_lt i) (not_lt.mpr hi.le))
  · have hquad : ∀ y : Euc n, ‖y‖ < 1 →
        svmObjective w z y = svmObjective w z x + ⟪g₀, y - x⟫_ℝ + 10 * ‖y - x‖ ^ 2 := by
      intro y hy
      have hnorm : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
        have h := norm_add_sq_real x (y - x)
        rwa [add_sub_cancel] at h
      have hsum_hinge :
          ∑ i : Fin N, max 0 (1 - z i * ⟪y, w i⟫_ℝ) -
            ∑ i : Fin N, max 0 (1 - z i * ⟪x, w i⟫_ℝ) =
            -⟪∑ i : Fin N, ((1 : ℝ) * z i) • w i, y - x⟫_ℝ := by
        rw [← Finset.sum_sub_distrib, sum_inner, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [max_eq_right (hpos_hinge y hy i).le, max_eq_right (hpos_hinge x hx_lt i).le,
          real_inner_smul_left, inner_sub_right, real_inner_comm (w i) y, real_inner_comm (w i) x]
        ring
      have hinner_g₀ : ⟪g₀, y - x⟫_ℝ =
          20 * ⟪x, y - x⟫_ℝ -
            ((N : ℝ)⁻¹) * ⟪∑ i : Fin N, ((1 : ℝ) * z i) • w i, y - x⟫_ℝ := by
        dsimp only [g₀]
        rw [svmSubgrad_def, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
      rw [svmObjective_def, svmObjective_def, hnorm, hinner_g₀]
      have hsum_eq :
          ∑ i : Fin N, max 0 (1 - z i * ⟪y, w i⟫_ℝ) =
            ∑ i : Fin N, max 0 (1 - z i * ⟪x, w i⟫_ℝ) -
              ⟪∑ i : Fin N, ((1 : ℝ) * z i) • w i, y - x⟫_ℝ := by
        linarith
      rw [hsum_eq]
      ring
    set d : Euc n := g - g₀
    have hd_zero : d = 0 := by
      by_contra hd_ne
      have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
      set t : ℝ := min (1 / (4 * ‖d‖)) (1 / 20)
      have ht_pos : 0 < t := lt_min (by positivity) (by norm_num)
      have htd_le : t * ‖d‖ ≤ 1 / 4 := by
        calc
          t * ‖d‖ ≤ (1 / (4 * ‖d‖)) * ‖d‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg d)
          _ = 1 / 4 := by field_simp [hd_pos.ne']
      have hy_lt : ‖x + t • d‖ < 1 := by
        have hstep : ‖t • d‖ = t * ‖d‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        calc
          ‖x + t • d‖ ≤ ‖x‖ + ‖t • d‖ := norm_add_le x (t • d)
          _ = ‖x‖ + t * ‖d‖ := by rw [hstep]
          _ < 1 / 2 + 1 / 4 := by linarith
          _ < 1 := by norm_num
      have hq := hquad (x + t • d) hy_lt
      have hsub := Optimization.mem_hilbertSubdiff_iff.mp hg (x + t • d)
      rw [add_sub_cancel_left] at hq hsub
      have hinner_diff : ⟪g, t • d⟫_ℝ - ⟪g₀, t • d⟫_ℝ = t * ‖d‖ ^ 2 := by
        rw [← inner_sub_left]
        change ⟪d, t • d⟫_ℝ = t * ‖d‖ ^ 2
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hnorm_td : 10 * ‖t • d‖ ^ 2 = 10 * t ^ 2 * ‖d‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le]; ring
      have ht_half : 10 * t ≤ 1 / 2 := by
        linarith [min_le_right (1 / (4 * ‖d‖)) (1 / 20 : ℝ)]
      have hle_half : 10 * t ^ 2 * ‖d‖ ^ 2 ≤ (1 / 2) * (t * ‖d‖ ^ 2) := by
        calc
          10 * t ^ 2 * ‖d‖ ^ 2 = (10 * t) * (t * ‖d‖ ^ 2) := by ring
          _ ≤ (1 / 2) * (t * ‖d‖ ^ 2) := mul_le_mul_of_nonneg_right ht_half (by positivity)
      have htd_pos : 0 < t * ‖d‖ ^ 2 := by positivity
      linarith
    exact sub_eq_zero.mp hd_zero

/-- On `svmBall n`, when `z i ∈ {1, -1}` and `‖w i‖ ≤ 1`, the negative scaled subgradient
`-(ζ • svmSubgrad w z (fun _ ↦ 1) x)` satisfies the subgradient descent direction condition
`IsSubgradDescentDir (svmObjective w z) x` whenever `0 < ζ ≤ zetaBar`. -/
theorem isSubgradDescentDir_svmSubgrad_on_svmBall {n N : ℕ}
    (w : Fin N → Euc n) (z : Fin N → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1)
    (hw : ∀ i, ‖w i‖ ≤ 1) {x : Euc n} (hx : x ∈ svmBall n)
    {ζ zetaBar : ℝ} (hζ_pos : 0 < ζ) (hζ_le : ζ ≤ zetaBar) :
    IsSubgradDescentDir (svmObjective w z) x (-(ζ • svmSubgrad w z (fun _ ↦ 1) x)) := by
  set g₀ := svmSubgrad w z (fun _ ↦ 1) x
  have hsub : Optimization.hilbertSubdiff (svmObjective w z) x = {g₀} :=
    hilbertSubdiff_svmObjective_eq_singleton_on_svmBall w z hz hw hx
  have hzetaBar : 0 < zetaBar := lt_of_lt_of_le hζ_pos hζ_le
  refine ⟨1 / zetaBar, div_pos zero_lt_one hzetaBar, ?_, ?_⟩
  · rw [hsub]; exact ⟨g₀, Set.mem_singleton g₀⟩
  · rw [subgradDirectionalSup_def, hsub, Set.image_singleton, csSup_singleton]
    have hinner : ⟪g₀, -(ζ • g₀)⟫_ℝ = -ζ * ‖g₀‖ ^ 2 := by
      rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
    have hnorm : ‖-(ζ • g₀)‖ ^ 2 = ζ ^ 2 * ‖g₀‖ ^ 2 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hζ_pos.le, mul_pow]
    rw [hinner, hnorm]
    have hcoeff : (1 / zetaBar / 2) * ζ ^ 2 ≤ ζ := by
      have h1 : ζ ^ 2 ≤ zetaBar * ζ := by nlinarith
      calc
        (1 / zetaBar / 2) * ζ ^ 2 ≤ (1 / zetaBar / 2) * (zetaBar * ζ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ζ / 2 := by field_simp [hzetaBar.ne']
        _ ≤ ζ := by linarith
    nlinarith [sq_nonneg ‖g₀‖]

/-- Convergence of Algorithm SPS with the Variable Sample Size (VSS) schedule `vssSchedule N N₀`
on the $L_2$-regularized Hinge Loss SVM problem over `svmBall n`. -/
theorem svmObjective_vss_sps_tendsto_solSet {n N N₀ : ℕ} (hN₀ : 0 < N₀) (hle : N₀ ≤ N)
    (w : Fin N → Euc n) (z : Fin N → ℝ)
    {C₁ C₂ zetaUnder zetaBar : ℝ} {x : ℕ → Euc n} {alpha zeta : ℕ → ℝ}
    {gBar gNext : ℕ → Euc n} {I : ℕ → Finset ℕ}
    (htraj : IsSPSTraj (svmBall n) svmSampleLoss (svmSampleVec w z) C₁ C₂ zetaUnder zetaBar
      x alpha zeta gBar gNext I)
    (hI : ∀ k, I k = Finset.range (vssSchedule N N₀ k)) :
    ∃ xStar ∈ solSet (svmBall n) (svmObjective w z), Tendsto x atTop (𝓝 xStar) := by
  have hN : 0 < N := lt_of_lt_of_le hN₀ hle
  rw [svmObjective_eq_saaObj_vec hN]
  rcases vssSchedule_eventually_eq hN₀ hle with ⟨k₀, hk₀⟩
  exact sps_convergence_finiteSum (isCompact_svmBall n)
    (fun i _ ↦ continuous_svmSampleLoss _) (fun i _ ↦ convexOn_svmSampleLoss _)
    htraj ⟨k₀, fun k hk ↦ (hI k).trans (congrArg Finset.range (hk₀ k hk))⟩

/-- Convergence of Algorithm LS-SPS with the Variable Sample Size (VSS) schedule `vssSchedule N N₀`
on the $L_2$-regularized Hinge Loss SVM problem over `svmBall n`. -/
theorem svmObjective_vss_lsSps_tendsto_solSet {n N N₀ : ℕ} (hN₀ : 0 < N₀) (hle : N₀ ≤ N)
    (w : Fin N → Euc n) (z : Fin N → ℝ)
    {C₁ C₂ zetaUnder zetaBar η : ℝ} {c : ℕ} {x : ℕ → Euc n} {alpha zeta : ℕ → ℝ}
    {gBar gNext : ℕ → Euc n} {I : ℕ → Finset ℕ}
    (htraj : IsLSSPSTraj (svmBall n) svmSampleLoss (svmSampleVec w z) C₁ C₂ zetaUnder zetaBar
      η c x alpha zeta gBar gNext I)
    (hI : ∀ k, I k = Finset.range (vssSchedule N N₀ k)) :
    ∃ xStar ∈ solSet (svmBall n) (svmObjective w z), Tendsto x atTop (𝓝 xStar) :=
  svmObjective_vss_sps_tendsto_solSet hN₀ hle w z htraj.isSPSTraj hI

private def vssBenchW : Fin 10 → Euc 2 :=
  fun i ↦ if Even i.1 then benchW 0 else benchW 1

private def vssBenchZ : Fin 10 → ℝ :=
  fun i ↦ if Even i.1 then 1 else -1

private lemma norm_vssBenchW (i : Fin 10) : ‖vssBenchW i‖ ≤ 1 := by
  have h : ∀ j : Fin 2, ‖benchW j‖ ≤ 1 := fun j ↦ by
    have hsq : ‖benchW j‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      fin_cases j <;>
        simp only [benchW, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] <;>
        norm_num
    nlinarith
  dsimp only [vssBenchW]
  split_ifs
  · exact h 0
  · exact h 1

private lemma vssBenchZ_mem (i : Fin 10) : vssBenchZ i = 1 ∨ vssBenchZ i = -1 := by
  dsimp only [vssBenchZ]; split_ifs <;> simp

private def vssPrefixSubgrad (M : ℕ) (hM : M ≤ 10) (x : Euc 2) : Euc 2 :=
  svmSubgrad
    (fun i : Fin M ↦ vssBenchW ⟨i.1, lt_of_lt_of_le i.2 hM⟩)
    (fun i : Fin M ↦ vssBenchZ ⟨i.1, lt_of_lt_of_le i.2 hM⟩)
    (fun _ ↦ 1) x

private noncomputable def vssBenchState : ℕ → Euc 2 × ℝ
  | 0 => (0, 1)
  | k + 1 =>
    let xk := (vssBenchState k).1
    let zk := (vssBenchState k).2
    let Mk := vssSchedule 10 1 k
    let hMk : Mk ≤ 10 := vssSchedule_le (by decide : 1 ≤ 10) k
    let gk := vssPrefixSubgrad Mk hMk xk
    let fN : ℕ → Euc 2 → ℝ := fun i ↦
      finsetSaaObj svmSampleLoss (Finset.range (vssSchedule 10 1 i))
        (svmSampleVec vssBenchW vssBenchZ)
    let xSeq : ℕ → Euc 2 := fun i ↦ if i ≤ k then (vssBenchState i).1 else 0
    let pSeq : ℕ → Euc 2 := fun i ↦
      if hi : i ≤ k then
        -((vssBenchState i).2 •
          vssPrefixSubgrad (vssSchedule 10 1 i) (vssSchedule_le (by decide : 1 ≤ 10) i)
            (vssBenchState i).1)
      else 0
    let ak := selectLSStepSize fN xSeq pSeq 100 (1 / 10000) 5 k
    let xnext := svmBallProj (xk - (ak * zk) • gk)
    let gnext := vssPrefixSubgrad Mk hMk xnext
    (xnext, spectralCoeff (1 / 10000) 10000 (xnext - xk) (gnext - gk))
termination_by k => k
decreasing_by all_goals omega

private lemma vssBenchState_mem (k : ℕ) : (vssBenchState k).1 ∈ svmBall 2 := by
  cases k with
  | zero => simp [vssBenchState]
  | succ k => rw [vssBenchState]; exact svmBallProj_mem _

private lemma vssBenchState_zeta_mem (k : ℕ) :
    (vssBenchState k).2 ∈ Set.Icc (1 / 10000 : ℝ) 10000 := by
  cases k with
  | zero => rw [vssBenchState]; exact ⟨by norm_num, by norm_num⟩
  | succ k => rw [vssBenchState]; exact spectralCoeff_mem_Icc (by norm_num) _ _

/-- Non-degenerate 2D SVM benchmark witness with nontrivial Variable Sample Size (VSS) schedule
`vssSchedule 10 1` (`N₀ = 1 = 0.1 N`, ramping up to `N = 10`), proving both `IsLSSPSTraj` with
Armijo line search and subgradient descent directions and iterate convergence to `solSet`. -/
theorem exists_convergent_vss_svm_benchmark :
    ∃ (w : Fin 10 → Euc 2) (z : Fin 10 → ℝ)
      (C₁ C₂ zetaUnder zetaBar η : ℝ) (c : ℕ) (x : ℕ → Euc 2) (alpha zeta : ℕ → ℝ)
      (gBar gNext : ℕ → Euc 2) (I : ℕ → Finset ℕ),
      (∀ i, z i = 1 ∨ z i = -1) ∧
      (∀ k, I k = Finset.range (vssSchedule 10 1 k)) ∧
      vssSchedule 10 1 0 = 1 ∧
      (∀ k ≥ 9, vssSchedule 10 1 k = 10) ∧
      IsLSSPSTraj (svmBall 2) svmSampleLoss (svmSampleVec w z)
        C₁ C₂ zetaUnder zetaBar η c x alpha zeta gBar gNext I ∧
      0 < optVal (svmBall 2) (svmObjective w z) ∧
      (∃ xStar ∈ solSet (svmBall 2) (svmObjective w z), Tendsto x atTop (𝓝 xStar)) := by
  let x : ℕ → Euc 2 := fun k ↦ (vssBenchState k).1
  let zeta : ℕ → ℝ := fun k ↦ (vssBenchState k).2
  let I : ℕ → Finset ℕ := fun k ↦ Finset.range (vssSchedule 10 1 k)
  let gBar : ℕ → Euc 2 := fun k ↦
    vssPrefixSubgrad (vssSchedule 10 1 k) (vssSchedule_le (by decide : 1 ≤ 10) k) (x k)
  let gNext : ℕ → Euc 2 := fun k ↦
    vssPrefixSubgrad (vssSchedule 10 1 k) (vssSchedule_le (by decide : 1 ≤ 10) k) (x (k + 1))
  let fN : ℕ → Euc 2 → ℝ := fun i ↦
    finsetSaaObj svmSampleLoss (I i) (svmSampleVec vssBenchW vssBenchZ)
  let alpha : ℕ → ℝ := fun k ↦ selectLSStepSize fN x (spsDir zeta gBar) 100 (1 / 10000) 5 k
  have halpha : ∀ k,
      alpha k = selectLSStepSize fN
        (fun i ↦ if i ≤ k then (vssBenchState i).1 else 0)
        (fun i ↦ if hi : i ≤ k then
          -((vssBenchState i).2 •
            vssPrefixSubgrad (vssSchedule 10 1 i) (vssSchedule_le (by decide : 1 ≤ 10) i)
              (vssBenchState i).1)
          else 0)
        100 (1 / 10000) 5 k := fun k ↦ by
    dsimp only [alpha]
    refine @selectLSStepSize_congr (Euc 2) _ _ fN x _ (spsDir zeta gBar) _ 100 (1 / 10000) 5 k
      (fun i (hi : i ≤ k) ↦ (ite_eq_left hi).symm) ?_
    rw [spsDir_def]
    symm
    exact dite_eq_left le_rfl
  have hx_succ : ∀ k,
      x (k + 1) = Optimization.metricProj (svmBall 2) (x k - (alpha k * zeta k) • gBar k) :=
    fun k ↦ by
      rw [metricProj_svmBall]
      change (vssBenchState (k + 1)).1 = svmBallProj (x k - (alpha k * zeta k) • gBar k)
      rw [vssBenchState, halpha k]
  have htraj :
      IsLSSPSTraj (svmBall 2) svmSampleLoss (svmSampleVec vssBenchW vssBenchZ)
        (1 / 100) 100 (1 / 10000) 10000 (1 / 10000) 5 x alpha zeta gBar gNext I := by
    refine ⟨nonempty_svmBall 2, isClosed_svmBall 2, convex_svmBall 2, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
      fun k ↦ ⟨0, Finset.mem_range.mpr (vssSchedule_pos (by decide) (by decide) k)⟩,
      vssBenchState_mem 0, vssBenchState_zeta_mem 0, ?_, ?_, fun _ ↦ rfl, hx_succ, ?_, ?_⟩
    · intro k
      dsimp only [I, gBar, vssPrefixSubgrad]
      rw [finsetSaaObj_range_svmSampleVec (vssSchedule_pos (by decide) (by decide) k)
        (vssSchedule_le (by decide : 1 ≤ 10) k),
        hilbertSubdiff_svmObjective_eq_singleton_on_svmBall _ _
          (fun _ ↦ vssBenchZ_mem _) (fun _ ↦ norm_vssBenchW _) (vssBenchState_mem k)]
      exact Set.mem_singleton _
    · intro k _
      dsimp only [I]
      rw [finsetSaaObj_range_svmSampleVec (vssSchedule_pos (by decide) (by decide) k)
        (vssSchedule_le (by decide : 1 ≤ 10) k), spsDir_def]
      have hz := vssBenchState_zeta_mem k
      exact isSubgradDescentDir_svmSubgrad_on_svmBall _ _
        (fun _ ↦ vssBenchZ_mem _) (fun _ ↦ norm_vssBenchW _) (vssBenchState_mem k)
        (by linarith [hz.1]) hz.2
    · intro k
      dsimp only [I, gNext, vssPrefixSubgrad]
      rw [finsetSaaObj_range_svmSampleVec (vssSchedule_pos (by decide) (by decide) k)
        (vssSchedule_le (by decide : 1 ≤ 10) k),
        hilbertSubdiff_svmObjective_eq_singleton_on_svmBall _ _
          (fun _ ↦ vssBenchZ_mem _) (fun _ ↦ norm_vssBenchW _) (vssBenchState_mem (k + 1))]
      exact Set.mem_singleton _
    · intro k
      have hx1 : x (k + 1) = svmBallProj (x k - (alpha k * zeta k) • gBar k) := by
        simpa [metricProj_svmBall] using hx_succ k
      change (vssBenchState (k + 1)).2 =
        spectralCoeff (1 / 10000) 10000 (x (k + 1) - x k)
          (vssPrefixSubgrad (vssSchedule 10 1 k) (vssSchedule_le (by decide : 1 ≤ 10) k)
            (x (k + 1)) - gBar k)
      rw [hx1, vssBenchState, halpha k]
  exact ⟨vssBenchW, vssBenchZ, 1 / 100, 100, 1 / 10000, 10000, 1 / 10000, 5,
    x, alpha, zeta, gBar, gNext, I, vssBenchZ_mem, fun _ ↦ rfl, rfl,
    fun k hk ↦ vssSchedule_eq_of_sub_le (by decide : 0 < 1) (by decide : 1 ≤ 10) hk,
    htraj, optVal_svmObjective_pos (by decide : 0 < 10) vssBenchW vssBenchZ,
    svmObjective_vss_lsSps_tendsto_solSet (by decide : 0 < 1) (by decide : 1 ≤ 10)
      vssBenchW vssBenchZ htraj (fun _ ↦ rfl)⟩

end VSSConvergence

end BenchmarkWitness

end Papers.arxiv_2203_12681
