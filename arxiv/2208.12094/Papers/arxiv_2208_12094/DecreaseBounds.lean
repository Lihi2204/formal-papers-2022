module

/- Source paper attribution (adapted work):
Manuel Berkemeier, Sebastian Peitz, "Multi-Objective Trust-Region Filter Method for Nonlinear
Constraints using Inexact Gradients", arXiv:2208.12094 (v2, 2023-04-19),
https://arxiv.org/abs/2208.12094. Copyright © 2022 Manuel Berkemeier, Sebastian Peitz.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. -/

public import Papers.arxiv_2208_12094.AccuracyBounds

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Sufficient Decrease, Ratio-Test Success, Switching, Filter Acceptance, and Non-Restoration

Formalization of surrogate normal-step decrease, sufficient decrease under bounded criticality,
ratio-test success, model-decrease test success, filter acceptance under small radius and
infeasibility, non-restoration guarantee, and shared subsequence/limit utilities from Manuel
Berkemeier and Sebastian Peitz, *Multi-Objective Trust-Region Filter Method for Nonlinear
Constraints using Inexact Gradients* (`arXiv:2208.12094v2`).

- `normal_step_decrease_ub`.
- `deltaM`, `deltaM_pos`, `sufficient_decrease_when_crit_bounded`, and
  `deltaM_exponent_counterexample`.
- `deltaRho`, `deltaRho_pos`, `deltaRho_le_deltaM`, `success_when_crit_bounded`.
- `deltaF`, `deltaF_pos`, `deltaF_le_deltaM`, `deltaF_le_one`, `model_dec_test_succeeds`.
- `deltaTheta`, `deltaTheta_pos`, `small_radius_small_constraint_ensure_filter_acceptance`.
- `infeasibility_gt_of_not_acceptable_insert`, `deltaRestore`, `deltaRestore_pos`,
  `deltaRestore_le_mul_deltaRho`, `non_restore_iteration`.
- Shared compatibility monotonicity and `liminf = 0` subsequence utilities:
  `compatible_bound_mono`, `liminf_eq_zero_iff_frequently_lt`,
  `exists_strictMono_tendsto_zero_of_frequently_lt_on`.

## Formalization Notes

1. **Surrogate Hessian domain (Assumption 7, `.tex:1252-1264` vs. Lemma 9, `.tex:2366-2393`)**:
   the source restricts the Hessian bound to `L̂_k(x^k) ∩ B_k`, whereas the normal-step Taylor bound
   integrates along `[x^k, x_n^k]`, which leaves `L̂_k(x^k)` whenever `x^k` is infeasible;
   `normal_step_decrease_ub` uses `AssHessNormBounded` over the full trust-region ball `B_k`.
2. **Threshold `δ_m` (Lemma 10, `.tex:2486-2543`)**: the source omits the norm-equivalence
   constant `c` when bounding `‖n^k‖₂ ≤ c ‖n^k‖_{tr,k}` and writes exponent `1 / (1 + μ)` instead
   of `1 / μ` on the third term of `δ_m`. We use the repaired threshold `deltaM` and exhibit
   `deltaM_exponent_counterexample` refuting the literal `1 / (1 + μ)` exponent even for `c = 1`.
3. **Non-restoration predecessor bound (Lemma 14, `.tex:2845-2891`)**: applying the ratio
   and filter-acceptance lemmas to an unsuccessful predecessor `m = k - 1` requires the criticality
   lower bound `(LB)` at `m` (`m ∉ acceptIndices → ε < χ_{2,m}`) because surrogate models may
   change across rejected steps.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2208_12094

private lemma rpow_le_of_le_rpow_inv {x a p : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hp : 0 < p)
    (h : x ≤ a ^ (1 / p)) : x ^ p ≤ a := by
  calc x ^ p ≤ (a ^ (1 / p)) ^ p := Real.rpow_le_rpow hx h hp.le
    _ = a ^ ((1 / p) * p) := (Real.rpow_mul ha (1 / p) p).symm
    _ = a := by rw [one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma hasGradientAt_inner_add_const {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (r : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪u, w⟫_ℝ + r) u z := by
  have h1 := ((hasFDerivAt_const u z).inner ℝ (hasFDerivAt_id z)).add (hasFDerivAt_const r z)
  rw [hasGradientAt_iff_hasFDerivAt]
  exact h1.congr_fderiv (by
    ext w; simp [fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply])

section SharedDecreaseHelpers

/-- Monotonicity of the normal-step compatibility upper bound
`cDelta * r * min 1 (cMu * r ^ μ)` with respect to the trust-region radius `r ≥ 0`. -/
theorem compatible_bound_mono {cDelta cMu μ a b : ℝ}
    (hcDelta : 0 ≤ cDelta) (hcMu : 0 ≤ cMu) (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hab : a ≤ b) :
    cDelta * a * min 1 (cMu * a ^ μ) ≤ cDelta * b * min 1 (cMu * b ^ μ) :=
  mul_le_mul (mul_le_mul_of_nonneg_left hab hcDelta)
    (min_le_min le_rfl (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab hμ) hcMu))
    (le_min zero_le_one (mul_nonneg hcMu (Real.rpow_nonneg ha μ)))
    (mul_nonneg hcDelta (ha.trans hab))

/-- Characterization of `Filter.liminf u atTop = 0` for an eventually bounded nonnegative sequence
in terms of hitting arbitrarily small positive thresholds infinitely often. -/
theorem liminf_eq_zero_iff_frequently_lt {u : ℕ → ℝ}
    (h0 : ∀ᶠ k in atTop, 0 ≤ u k) (hB : ∃ B, ∀ᶠ k in atTop, u k ≤ B) :
    Filter.liminf u atTop = 0 ↔ ∀ δ > 0, ∀ N : ℕ, ∃ k ≥ N, u k < δ := by
  obtain ⟨B, hB⟩ := hB
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop u := ⟨B, eventually_map.mpr hB⟩
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop u := ⟨0, eventually_map.mpr h0⟩
  have hcof : IsCoboundedUnder (fun x1 x2 ↦ x2 ≤ x1) atTop u := hbdd_le.isCoboundedUnder_ge
  have hge0 : 0 ≤ Filter.liminf u atTop := le_liminf_of_le hcof h0
  constructor
  · intro hlim δ hδ N
    by_contra hnone; push Not at hnone
    have hge : δ ≤ Filter.liminf u atTop :=
      le_liminf_of_le hcof (eventually_atTop.mpr ⟨N, hnone⟩)
    linarith
  · intro hfreq
    refine le_antisymm ?_ hge0
    by_contra hpos; push Not at hpos
    have hev := eventually_lt_of_lt_liminf (half_lt_self hpos) hbdd_ge
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    obtain ⟨k, hkN, hklt⟩ := hfreq (Filter.liminf u atTop / 2) (half_pos hpos) N
    linarith [hN k hkN]

/-- Extraction of a strictly increasing subsequence satisfying predicate `P` along which a
nonnegative sequence `u` converges to `0`, given arbitrarily late entries below any `δ > 0`. -/
theorem exists_strictMono_tendsto_zero_of_frequently_lt_on {P : ℕ → Prop} {u : ℕ → ℝ}
    (h0 : ∀ k, P k → 0 ≤ u k) (hfreq : ∀ δ > 0, ∀ N : ℕ, ∃ k ≥ N, P k ∧ u k < δ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ r, P (φ r)) ∧ Tendsto (fun r ↦ u (φ r)) atTop (𝓝 0) := by
  have hstep : ∀ N r : ℕ, ∃ k, N < k ∧ P k ∧ u k < 1 / ((r : ℝ) + 1) := fun N r ↦ by
    obtain ⟨k, hkN, hkP, hlt⟩ := hfreq (1 / ((r : ℝ) + 1)) (by positivity) (N + 1)
    exact ⟨k, by omega, hkP, hlt⟩
  choose next hnext_gt hnext_P hnext_lt using hstep
  let φ : ℕ → ℕ := Nat.rec (hfreq 1 zero_lt_one 0).choose fun r prev ↦ next prev (r + 1)
  have hmono : StrictMono φ := strictMono_nat_of_lt_succ fun r ↦ hnext_gt (φ r) (r + 1)
  have hP : ∀ r, P (φ r) := fun r ↦ by
    cases r with
    | zero => exact (hfreq 1 zero_lt_one 0).choose_spec.2.1
    | succ r => exact hnext_P (φ r) (r + 1)
  refine ⟨φ, hmono, hP, squeeze_zero (fun r ↦ h0 (φ r) (hP r)) (fun r ↦ ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat⟩
  cases r with
  | zero =>
    simpa [φ] using (hfreq 1 zero_lt_one 0).choose_spec.2.2.le
  | succ r =>
    simpa [φ, Nat.cast_succ] using (hnext_lt (φ r) (r + 1)).le

end SharedDecreaseHelpers

/-! ### 1. Normal-Step Surrogate Objective Change -/

section NormalStepDecreaseUB

variable {n K M P : ℕ}

/-- **Normal-step surrogate objective change**: on a non-restoration iteration `k ∉
run.restoreIndices`, under
bounded surrogate Hessians `H` on the trust-region ball and surrogate gradient norms at most `cUbj`,
the surrogate scalarization change across the normal step satisfies
`|Φ^k(x^k) - Φ^k(x_n^k)| ≤ cUbj * ‖n^k‖ + (1 / 2) * H * ‖n^k‖ ^ 2`. -/
theorem normal_step_decrease_ub [NeZero K] {prob : MultiobjectiveProblem n K M P}
    {C : AlgorithmConstants} (run : TrustRegionFilterRun n K M P prob C)
    {H cUbj : ℝ} {k : ℕ}
    (hhess : AssHessNormBounded run.mf run.xSeq run.ΔSeq run.νTr H)
    (hgrad : ∀ l : Fin K, ‖gradient (run.mf k l) (run.xSeq k)‖ ≤ cUbj)
    (hkR : k ∉ run.restoreIndices) :
    |run.ΦModel k (run.xSeq k) - run.ΦModel k (run.xN k)| ≤
      cUbj * ‖run.nSeq k‖ + (1 / 2) * H * ‖run.nSeq k‖ ^ 2 := by
  obtain ⟨hH_pos, hhess_all⟩ := (assHessNormBounded_iff ..).mp hhess
  have hconv := convex_trustRegionBall (run.νTr k) (run.xSeq k) (run.ΔSeq k)
  have hxB : run.xSeq k ∈ trustRegionBall (run.νTr k) (run.xSeq k) (run.ΔSeq k) :=
    self_mem_trustRegionBall (run.νTr k) (run.xSeq k) (run.hΔ_pos k).le
  have hxN_sub : run.xN k - run.xSeq k = run.nSeq k := by rw [run.xN_def, add_sub_cancel_left]
  have hxNB : run.xN k ∈ trustRegionBall (run.νTr k) (run.xSeq k) (run.ΔSeq k) := by
    rw [mem_trustRegionBall_iff, hxN_sub]
    exact (run.normalStep_compatible_Δ hkR).le_radius C.hcDelta_pos.le C.hcDelta_lt_one.le
      (run.hΔ_pos k).le
  have hcomp : ∀ l : Fin K,
      |run.mf k l (run.xSeq k) - run.mf k l (run.xN k)| ≤
        cUbj * ‖run.nSeq k‖ + (1 / 2) * H * ‖run.nSeq k‖ ^ 2 := fun l ↦ by
    have htay := abs_sub_sub_inner_gradient_le hconv hH_pos.le (hhess_all k l).1 (hhess_all k l).2
      hxB hxNB
    rw [hxN_sub] at htay
    calc |run.mf k l (run.xSeq k) - run.mf k l (run.xN k)|
        = |(run.mf k l (run.xN k) - run.mf k l (run.xSeq k) -
              ⟪gradient (run.mf k l) (run.xSeq k), run.nSeq k⟫_ℝ) +
            ⟪gradient (run.mf k l) (run.xSeq k), run.nSeq k⟫_ℝ| := by
          rw [abs_sub_comm]; ring_nf
      _ ≤ |run.mf k l (run.xN k) - run.mf k l (run.xSeq k) -
              ⟪gradient (run.mf k l) (run.xSeq k), run.nSeq k⟫_ℝ| +
            |⟪gradient (run.mf k l) (run.xSeq k), run.nSeq k⟫_ℝ| := abs_add_le _ _
      _ ≤ (H / 2) * ‖run.nSeq k‖ ^ 2 + ‖gradient (run.mf k l) (run.xSeq k)‖ * ‖run.nSeq k‖ :=
          add_le_add htay (abs_real_inner_le_norm _ _)
      _ ≤ (H / 2) * ‖run.nSeq k‖ ^ 2 + cUbj * ‖run.nSeq k‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (hgrad l) (norm_nonneg _))
      _ = cUbj * ‖run.nSeq k‖ + (1 / 2) * H * ‖run.nSeq k‖ ^ 2 := by ring
  rw [run.ΦModel_def, run.ΦModel_def]
  have hmax := abs_maxScalar_sub_maxScalar_le (n := n)
    (f := fun l _ ↦ run.mf k l (run.xSeq k)) (m := fun l _ ↦ run.mf k l (run.xN k))
    (ξ := (0 : EuclideanSpace ℝ (Fin n))) hcomp
  simpa only [maxScalar_def] using hmax

end NormalStepDecreaseUB

/-! ### 2. Sufficient Decrease When Criticality Bounded -/

section SufficientDecreaseWhenCritBounded

variable {n K M P : ℕ}

/-- Radius threshold `δ_m` (Lemma 10, `.tex:2486-2543`, repaired Eq. `(4.15)`, `.tex:2507`).
The source equation omits the norm-equivalence constant `c` when bounding `‖n^k‖₂ ≤ c ‖n^k‖_{tr,k}`
and writes exponent `1 / (1 + μ)` instead of `1 / μ` on the third term; see
`deltaM_exponent_counterexample` for a refutation of the literal `1 / (1 + μ)` exponent even when
`c = 1`. -/
noncomputable def deltaM (C : AlgorithmConstants) (c cUbj H ε : ℝ) : ℝ :=
  min (ε / C.W)
    (min ((2 * cUbj / (H * c * C.cDelta * C.cMu)) ^ (1 / (1 + C.μ)))
      ((C.cSd * ε / (4 * cUbj * c * C.cDelta * C.cMu)) ^ (1 / C.μ)))

/-- Definitional unfolding of `deltaM`. -/
lemma deltaM_def (C : AlgorithmConstants) (c cUbj H ε : ℝ) :
    deltaM C c cUbj H ε =
      min (ε / C.W)
        (min ((2 * cUbj / (H * c * C.cDelta * C.cMu)) ^ (1 / (1 + C.μ)))
          ((C.cSd * ε / (4 * cUbj * c * C.cDelta * C.cMu)) ^ (1 / C.μ))) := by rfl

/-- Evaluation rule for `deltaM`. -/
@[simp, grind =] lemma deltaM_apply (C : AlgorithmConstants) (c cUbj H ε : ℝ) :
    deltaM C c cUbj H ε =
      min (ε / C.W)
        (min ((2 * cUbj / (H * c * C.cDelta * C.cMu)) ^ (1 / (1 + C.μ)))
          ((C.cSd * ε / (4 * cUbj * c * C.cDelta * C.cMu)) ^ (1 / C.μ))) := by rfl

/-- Positivity of `deltaM` for positive parameters `c, cUbj, H, ε`. -/
theorem deltaM_pos {C : AlgorithmConstants} {c cUbj H ε : ℝ}
    (hc : 0 < c) (hcUbj : 0 < cUbj) (hH : 0 < H) (hε : 0 < ε) :
    0 < deltaM C c cUbj H ε := by
  rw [deltaM_apply]
  exact lt_min (div_pos hε C.hW_pos) (lt_min
    (Real.rpow_pos_of_pos (div_pos (by positivity)
      (by positivity [hH, hc, C.hcDelta_pos, C.hcMu_pos])) _)
    (Real.rpow_pos_of_pos (div_pos (mul_pos C.hcSd_pos hε)
      (by positivity [hcUbj, hc, C.hcDelta_pos, C.hcMu_pos])) _))

/-- **Sufficient decrease when criticality bounded**: on a
non-restoration iteration `k ∉ run.restoreIndices` with `ε < χ_{2,k}` and
`Δ_k ≤ deltaM C c cUbj H ε`, the total surrogate decrease across the composite step satisfies
`(1 / 2) * C.cSd * ε * Δ_k ≤ Φ^k(x^k) - Φ^k(x_+^k)`. -/
theorem sufficient_decrease_when_crit_bounded [NeZero K] {prob : MultiobjectiveProblem n K M P}
    {C : AlgorithmConstants} (run : TrustRegionFilterRun n K M P prob C)
    {c H cUbj ε : ℝ} {k : ℕ}
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hhess : AssHessNormBounded run.mf run.xSeq run.ΔSeq run.νTr H)
    (hsd : AssSufficientDecrease run.mf run.mg run.mh run.xSeq run.nSeq run.dSeq
      run.σSeq run.ΔSeq run.restoreIndices C.cSd C.W)
    (hgrad : ∀ l : Fin K, ‖gradient (run.mf k l) (run.xSeq k)‖ ≤ cUbj)
    (hcUbj : 0 < cUbj) (hε : 0 < ε) (hkR : k ∉ run.restoreIndices)
    (hLB : ε < run.χTwo k) (hΔ : run.ΔSeq k ≤ deltaM C c cUbj H ε) :
    (1 / 2) * C.cSd * ε * run.ΔSeq k ≤
      run.ΦModel k (run.xSeq k) - run.ΦModel k (run.xTrial k) := by
  set Δ := run.ΔSeq k
  set A := c * C.cDelta * C.cMu
  have hΔ_pos : 0 < Δ := run.hΔ_pos k
  have hc_pos : 0 < c := (hnorms.tr k).pos
  have hH_pos : 0 < H := ((assHessNormBounded_iff ..).mp hhess).1
  have hA_pos : 0 < A := by positivity [hc_pos, C.hcDelta_pos, C.hcMu_pos]
  have h1μ_pos : 0 < 1 + C.μ := by linarith [C.hμ_pos]
  rw [deltaM_apply] at hΔ
  have hΔ1 : Δ ≤ ε / C.W := hΔ.trans (min_le_left _ _)
  have hΔ2 : Δ ≤ (2 * cUbj / (H * A)) ^ (1 / (1 + C.μ)) := by
    have h := hΔ.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [show H * c * C.cDelta * C.cMu = H * A by simp only [A]; ring] at h
  have hΔ3 : Δ ≤ (C.cSd * ε / (4 * cUbj * A)) ^ (1 / C.μ) := by
    have h := hΔ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [show 4 * cUbj * c * C.cDelta * C.cMu = 4 * cUbj * A by simp only [A]; ring] at h
  have htang_raw := hsd.modCrit_bound C.hW_ge_one C.hcSd_pos.le hkR
    (run.hnonrestore_normal k hkR).1.mem hΔ_pos.le
  dsimp only at htang_raw
  rw [← run.xN_def, run.xN_add_smul_dSeq, ← run.linFeas_def, ← run.ωTwo_def, ← run.χTwo_def,
    ← run.ΦModel_def, ← run.ΦModel_def,
    min_eq_right (hΔ1.trans (div_le_div_of_nonneg_right hLB.le C.hW_pos.le))] at htang_raw
  have htang : C.cSd * ε * Δ ≤ run.ΦModel k (run.xN k) - run.ΦModel k (run.xTrial k) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLB.le C.hcSd_pos.le)
      hΔ_pos.le).trans htang_raw
  have hΔ_pow : Δ * Δ ^ C.μ = Δ ^ (1 + C.μ) := by rw [Real.rpow_add hΔ_pos, Real.rpow_one]
  have hn_norm : ‖run.nSeq k‖ ≤ A * Δ ^ (1 + C.μ) := by
    have hcomp := ((isCompatibleNormalStep_iff ..).mp (run.normalStep_compatible_Δ hkR)).trans
      (mul_le_mul_of_nonneg_left (min_le_right 1 _) (mul_nonneg C.hcDelta_pos.le hΔ_pos.le))
    calc ‖run.nSeq k‖ ≤ c * run.νTr k (run.nSeq k) := (hnorms.tr k).norm_le_mul (run.nSeq k)
      _ ≤ c * (C.cDelta * Δ * (C.cMu * Δ ^ C.μ)) := mul_le_mul_of_nonneg_left hcomp hc_pos.le
      _ = A * Δ ^ (1 + C.μ) := by rw [← hΔ_pow]; simp only [A]; ring
  have hHA : H * A * Δ ^ (1 + C.μ) ≤ 2 * cUbj :=
    (le_div_iff₀ (mul_pos hH_pos hA_pos)).mp
      (rpow_le_of_le_rpow_inv hΔ_pos.le (by positivity) h1μ_pos hΔ2) |> fun h ↦ by linarith
  have h4 : 4 * cUbj * A * Δ ^ C.μ ≤ C.cSd * ε :=
    (le_div_iff₀ (by positivity)).mp
      (rpow_le_of_le_rpow_inv hΔ_pos.le (by positivity [C.hcSd_pos]) C.hμ_pos hΔ3) |>
        fun h ↦ by linarith
  have hquad : (1 / 2) * H * (A * Δ ^ (1 + C.μ)) ^ 2 ≤ cUbj * (A * Δ ^ (1 + C.μ)) := by
    have hnn : 0 ≤ A * Δ ^ (1 + C.μ) := mul_nonneg hA_pos.le (Real.rpow_nonneg hΔ_pos.le _)
    calc (1 / 2) * H * (A * Δ ^ (1 + C.μ)) ^ 2
        = ((1 / 2) * H * A * Δ ^ (1 + C.μ)) * (A * Δ ^ (1 + C.μ)) := by ring
      _ ≤ cUbj * (A * Δ ^ (1 + C.μ)) := mul_le_mul_of_nonneg_right (by linarith) hnn
  have hlin : 2 * cUbj * A * Δ ^ (1 + C.μ) ≤ (1 / 2) * C.cSd * ε * Δ := by
    calc 2 * cUbj * A * Δ ^ (1 + C.μ) = (2 * cUbj * A * Δ ^ C.μ) * Δ := by rw [← hΔ_pow]; ring
      _ ≤ ((1 / 2) * C.cSd * ε) * Δ := mul_le_mul_of_nonneg_right (by linarith) hΔ_pos.le
      _ = (1 / 2) * C.cSd * ε * Δ := by ring
  have hnorm_abs : |run.ΦModel k (run.xSeq k) - run.ΦModel k (run.xN k)| ≤
      (1 / 2) * C.cSd * ε * Δ := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn_norm 2
    calc |run.ΦModel k (run.xSeq k) - run.ΦModel k (run.xN k)|
        ≤ cUbj * ‖run.nSeq k‖ + (1 / 2) * H * ‖run.nSeq k‖ ^ 2 :=
          normal_step_decrease_ub run hhess hgrad hkR
      _ ≤ cUbj * (A * Δ ^ (1 + C.μ)) + (1 / 2) * H * (A * Δ ^ (1 + C.μ)) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hn_norm hcUbj.le)
            (mul_le_mul_of_nonneg_left hsq (by positivity))
      _ ≤ 2 * cUbj * A * Δ ^ (1 + C.μ) := by linarith
      _ ≤ (1 / 2) * C.cSd * ε * Δ := hlin
  linarith [(abs_le.mp hnorm_abs).1]

/-- Concrete counterexample on `ℝ²` (`K = 1, M = 0, P = 1`, exact affine models, Euclidean norm
`c = 1`, `cUbj = 1`, `H = 1`, `cDelta = 1/2`, `cMu = 1`, `μ = 1/2`, `cSd = 1/2`, `W = 1`,
`ε = 1/2`, `Δ = 1/4`) refuting the literal exponent `1 / (1 + μ)` on the third term of
Eq. `(4.15)` (`.tex:2507`): every hypothesis holds (normal-step optimality and compatibility,
tangential minimality, `ε < χ₂`, feasibility and trust-region membership of `x + s`, and exact
sufficient decrease), yet
`Φ(x) - Φ(x + s) = 1 / 40 < 1 / 32 = (1 / 2) * cSd * ε * Δ`. -/
theorem deltaM_exponent_counterexample :
    ∃ (prob : MultiobjectiveProblem 2 1 0 1) (x nStep d : EuclideanSpace ℝ (Fin 2)),
      let s := nStep + (1 / 8 : ℝ) • d
      let L := approxLinearizedFeasibleSet prob.eqCon prob.ineqCon x
      let ω₂ := critVal prob.obj (x + nStep) L (normTwoSeminorm 2)
      IsEquivNorm 1 (normTwoSeminorm 2) ∧
      (∀ l z, DifferentiableAt ℝ (prob.obj l) z ∧ ‖gradient (prob.obj l) z‖ ≤ 1) ∧
      (∀ l, LipschitzWith (Real.toNNReal 1) (gradient (prob.obj l))) ∧
      IsNormalStep prob.eqCon prob.ineqCon x nStep ∧
      IsCompatibleNormalStep (1 / 2) 1 (1 / 2) (normTwoSeminorm 2) (1 / 4) nStep ∧
      IsTangentialMinimizer prob.obj (x + nStep) L (normTwoSeminorm 2) d ∧
      x + s ∈ L ∩ trustRegionBall (normTwoSeminorm 2) x (1 / 4) ∧
      (1 / 2 : ℝ) < modCrit ω₂ ∧
      (1 / 2 : ℝ) * ω₂ * min (ω₂ / 1) (min (1 / 4 : ℝ) 1) ≤
        prob.maxScalar (x + nStep) - prob.maxScalar (x + s) ∧
      (1 / 2 : ℝ) * (1 / 2 : ℝ) * (1 / 4 : ℝ) ≤
        prob.maxScalar (x + nStep) - prob.maxScalar (x + s) ∧
      (1 / 4 : ℝ) ≤ min ((1 / 2 : ℝ) / 1)
        (min ((2 * 1 / (1 * (1 / 2 : ℝ) * 1)) ^ (1 / (1 + 1 / 2 : ℝ)))
          (((1 / 2 : ℝ) * (1 / 2 : ℝ) / (4 * 1 * (1 / 2 : ℝ) * 1)) ^
            (1 / (1 + 1 / 2 : ℝ)))) ∧
      prob.maxScalar x - prob.maxScalar (x + s) <
        (1 / 2 : ℝ) * (1 / 2 : ℝ) * (1 / 2 : ℝ) * (1 / 4 : ℝ) := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 3 / 5]
  let e0neg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let prob : MultiobjectiveProblem 2 1 0 1 :=
    { obj := ![fun w ↦ ⟪u, w⟫_ℝ + 0]
      eqCon := Fin.elim0
      ineqCon := ![fun w ↦ ⟪e0neg, w⟫_ℝ + 1 / 16] }
  let x : EuclideanSpace ℝ (Fin 2) := 0
  let nStep : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 16, 0]
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
  have hnorm_eq : ∀ (a b r : ℝ), 0 ≤ r → a ^ 2 + b ^ 2 = r ^ 2 →
      ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = r := fun a b r hr hab ↦ by
    have hsq : ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; exact hab
    exact le_antisymm (le_of_sq_le_sq hsq.le hr) (le_of_sq_le_sq hsq.ge (norm_nonneg _))
  have hinner_u : ∀ w : EuclideanSpace ℝ (Fin 2),
      ⟪u, w⟫_ℝ = (4 / 5 : ℝ) * w 0 + (3 / 5 : ℝ) * w 1 := fun w ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]; ring
  have hinner_e0neg : ∀ w : EuclideanSpace ℝ (Fin 2), ⟪e0neg, w⟫_ℝ = -w 0 := fun w ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [e0neg, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    ring
  have hgrad_f : ∀ z, gradient (prob.obj 0) z = u := fun z ↦
    (hasGradientAt_inner_add_const u 0 z).gradient
  have hgrad_g : ∀ z, gradient (prob.ineqCon 0) z = e0neg := fun z ↦
    (hasGradientAt_inner_add_const e0neg (1 / 16) z).gradient
  have hu_norm : ‖u‖ = 1 := hnorm_eq (4 / 5) (3 / 5) 1 zero_le_one (by norm_num)
  have hn_norm : ‖nStep‖ = 1 / 16 := hnorm_eq (1 / 16) 0 (1 / 16) (by norm_num) (by norm_num)
  have hd_norm : ‖d‖ = 1 := hnorm_eq 0 (-1) 1 zero_le_one (by norm_num)
  have hL_iff : ∀ y : EuclideanSpace ℝ (Fin 2),
      y ∈ approxLinearizedFeasibleSet prob.eqCon prob.ineqCon x ↔ (1 / 16 : ℝ) ≤ y 0 := fun y ↦ by
    rw [mem_approxLinearizedFeasibleSet_iff]
    have hg0 : prob.ineqCon 0 x + ⟪gradient (prob.ineqCon 0) x, y - x⟫_ℝ = 1 / 16 - y 0 := by
      rw [hgrad_g, sub_zero, hinner_e0neg]
      change ⟪e0neg, (0 : EuclideanSpace ℝ (Fin 2))⟫_ℝ + 1 / 16 + -y 0 = 1 / 16 - y 0
      rw [hinner_e0neg]; simp; ring
    exact ⟨fun h ↦ by linarith [hg0 ▸ h.2 0], fun hy ↦ ⟨fun i ↦ Fin.elim0 i, fun j ↦ by
      rw [Subsingleton.elim j 0, hg0]; linarith⟩⟩
  have hnormStep : IsNormalStep prob.eqCon prob.ineqCon x nStep := by
    rw [isNormalStep_iff]
    refine ⟨(hL_iff _).mpr (by simp [x, nStep]), fun v hv ↦ ?_⟩
    have hv0 : (1 / 16 : ℝ) ≤ v 0 := by simpa [x] using (hL_iff (x + v)).mp hv
    rw [hn_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (v 1)]
  have hcomp : IsCompatibleNormalStep (1 / 2) 1 (1 / 2) (normTwoSeminorm 2) (1 / 4) nStep := by
    rw [isCompatibleNormalStep_iff, normTwoSeminorm_apply, hn_norm,
      show (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num]
    norm_num
  have hfin : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  have hcrit : critVal prob.obj (x + nStep)
      (approxLinearizedFeasibleSet prob.eqCon prob.ineqCon x) (normTwoSeminorm 2) = 3 / 5 := by
    rw [critVal_def, critRadiusVal_def]
    set S : Set ℝ := {val : ℝ | ∃ v, (x + nStep) + v ∈
        approxLinearizedFeasibleSet prob.eqCon prob.ineqCon x ∧ normTwoSeminorm 2 v ≤ 1 ∧
      val = Finset.univ.sup' Finset.univ_nonempty
        fun l : Fin 1 ↦ ⟪gradient (prob.obj l) (x + nStep), v⟫_ℝ}
    have hsup1 : ∀ v : EuclideanSpace ℝ (Fin 2),
        (Finset.univ.sup' Finset.univ_nonempty
          fun l : Fin 1 ↦ ⟪gradient (prob.obj l) (x + nStep), v⟫_ℝ) =
          (4 / 5 : ℝ) * v 0 + (3 / 5 : ℝ) * v 1 := fun v ↦ by
      simp only [hfin, Finset.sup'_singleton, hgrad_f, hinner_u]
    have hmem : (-3 / 5 : ℝ) ∈ S :=
      ⟨d, (hL_iff _).mpr (by simp [x, nStep, d]), by rw [normTwoSeminorm_apply, hd_norm], by
        rw [hsup1 d]; simp [d]; norm_num⟩
    have hlb : ∀ val ∈ S, (-3 / 5 : ℝ) ≤ val := by
      rintro val ⟨v, hvL, hvN, rfl⟩; rw [hsup1 v]
      have hv0 : 0 ≤ v 0 := by
        have h := (hL_iff _).mp hvL
        simp only [PiLp.add_apply, x, nStep, Matrix.cons_val_zero, zero_add] at h; linarith
      have hv1 : -1 ≤ v 1 := by
        rw [normTwoSeminorm_apply] at hvN
        exact (abs_le.mp (by simpa [Real.norm_eq_abs] using
          (PiLp.norm_apply_le v 1).trans hvN)).1
      linarith
    rw [le_antisymm (csInf_le ⟨-3 / 5, hlb⟩ hmem) (le_csInf ⟨-3 / 5, hmem⟩ hlb)]; norm_num
  have htangMin : IsTangentialMinimizer prob.obj (x + nStep)
      (approxLinearizedFeasibleSet prob.eqCon prob.ineqCon x) (normTwoSeminorm 2) d := by
    rw [isTangentialMinimizer_iff]
    refine ⟨(hL_iff _).mpr (by simp [x, nStep, d]), by rw [normTwoSeminorm_apply, hd_norm], ?_⟩
    rw [hcrit]
    simp only [hfin, Finset.sup'_singleton, hgrad_f, hinner_u, d, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hmax_eval : ∀ w : EuclideanSpace ℝ (Fin 2),
      prob.maxScalar w = (4 / 5 : ℝ) * w 0 + (3 / 5 : ℝ) * w 1 := fun w ↦ by
    rw [prob.maxScalar_def]; simp only [hfin, Finset.sup'_singleton]
    change ⟪u, w⟫_ℝ + 0 = _; rw [hinner_u, add_zero]
  have hx_val : prob.maxScalar x = 0 := by rw [hmax_eval]; simp [x]
  have hxN_val : prob.maxScalar (x + nStep) = 1 / 20 := by
    rw [hmax_eval]; simp [x, nStep]; norm_num
  have hs_val : prob.maxScalar (x + (nStep + (1 / 8 : ℝ) • d)) = -1 / 40 := by
    rw [hmax_eval]; simp [x, nStep, d]; norm_num
  refine ⟨prob, x, nStep, d, isEquivNorm_normTwoSeminorm 2, ?_, ?_, hnormStep, hcomp, htangMin,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l z; rw [Subsingleton.elim l 0]
    exact ⟨(hasGradientAt_inner_add_const u 0 z).differentiableAt, by rw [hgrad_f, hu_norm]⟩
  · intro l; rw [Subsingleton.elim l 0, show gradient (prob.obj 0) = fun _ ↦ u from funext hgrad_f]
    exact (LipschitzWith.const u).weaken (by norm_num)
  · refine ⟨(hL_iff _).mpr (by simp [x, nStep, d]), ?_⟩
    rw [mem_trustRegionBall_iff, normTwoSeminorm_apply, add_sub_cancel_left]
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, nStep, d, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; norm_num
  · simp only [hcrit, modCrit_apply]; norm_num
  · rw [hcrit, hxN_val, hs_val]; norm_num
  · rw [hxN_val, hs_val]; norm_num
  · refine le_min (by norm_num) (le_min ?_ ?_)
    · linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2 * 1 / (1 * (1 / 2 : ℝ) * 1))
        (by norm_num : (0 : ℝ) ≤ 1 / (1 + 1 / 2 : ℝ))]
    · rw [show (1 / 2 : ℝ) * (1 / 2 : ℝ) / (4 * 1 * (1 / 2 : ℝ) * 1) = (1 / 2 : ℝ) ^ (3 : ℝ)
          by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
  · rw [hx_val, hs_val]; norm_num

end SufficientDecreaseWhenCritBounded

/-! ### 3. Ratio Test Succeeds When Criticality Bounded -/

section SuccessWhenCritBounded

variable {n K M P : ℕ}

/-- Radius threshold `δ_ρ` for ratio-test success. -/
noncomputable def deltaRho (C : AlgorithmConstants) (c cUbj H ef ε : ℝ) : ℝ :=
  min (deltaM C c cUbj H ε) ((1 - C.ν₀) * C.cSd * ε / (2 * ef))

/-- Definitional unfolding of `deltaRho`. -/
lemma deltaRho_def (C : AlgorithmConstants) (c cUbj H ef ε : ℝ) :
    deltaRho C c cUbj H ef ε =
      min (deltaM C c cUbj H ε) ((1 - C.ν₀) * C.cSd * ε / (2 * ef)) := by rfl

/-- Evaluation rule for `deltaRho`. -/
@[simp, grind =] lemma deltaRho_apply (C : AlgorithmConstants) (c cUbj H ef ε : ℝ) :
    deltaRho C c cUbj H ef ε =
      min (deltaM C c cUbj H ε) ((1 - C.ν₀) * C.cSd * ε / (2 * ef)) := by rfl

/-- Positivity of `deltaRho` for positive parameters `c, cUbj, H, ef, ε`. -/
theorem deltaRho_pos {C : AlgorithmConstants} {c cUbj H ef ε : ℝ}
    (hc : 0 < c) (hcUbj : 0 < cUbj) (hH : 0 < H) (hef : 0 < ef) (hε : 0 < ε) :
    0 < deltaRho C c cUbj H ef ε := by
  rw [deltaRho_apply]
  exact lt_min (deltaM_pos hc hcUbj hH hε)
    (div_pos (mul_pos (mul_pos C.hone_sub_ν₀_pos C.hcSd_pos) hε) (by positivity))

/-- `deltaRho` is bounded above by `deltaM`. -/
theorem deltaRho_le_deltaM (C : AlgorithmConstants) (c cUbj H ef ε : ℝ) :
    deltaRho C c cUbj H ef ε ≤ deltaM C c cUbj H ε := by
  rw [deltaRho_def C c cUbj H ef ε]
  exact min_le_left _ _

/-- **Ratio test succeeds when criticality bounded**: on a non-restoration iteration `k ∉
run.restoreIndices` with
`ε < χ_{2,k}` and `Δ_k ≤ deltaRho C c cUbj H ef ε`, the ratio test succeeds (`C.ν₀ ≤ run.ρ k`),
the predicted model decrease is strictly positive, and the actual scalarization decrease is at least
`C.ν₀` times the predicted decrease. -/
theorem success_when_crit_bounded [NeZero K] {prob : MultiobjectiveProblem n K M P}
    {C : AlgorithmConstants} (run : TrustRegionFilterRun n K M P prob C)
    {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH H cUbj ε : ℝ} {k : ℕ}
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    (hhess : AssHessNormBounded run.mf run.xSeq run.ΔSeq run.νTr H)
    (hsd : AssSufficientDecrease run.mf run.mg run.mh run.xSeq run.nSeq run.dSeq
      run.σSeq run.ΔSeq run.restoreIndices C.cSd C.W)
    (hgrad : ∀ l : Fin K, ‖gradient (run.mf k l) (run.xSeq k)‖ ≤ cUbj)
    (hcUbj : 0 < cUbj) (hε : 0 < ε) (hkR : k ∉ run.restoreIndices)
    (hLB : ε < run.χTwo k) (hΔ : run.ΔSeq k ≤ deltaRho C c cUbj H ef ε) :
    C.ν₀ ≤ run.ρ k ∧
      0 < run.ΦModel k (run.xSeq k) - run.ΦModel k (run.xTrial k) ∧
      C.ν₀ * (run.ΦModel k (run.xSeq k) - run.ΦModel k (run.xTrial k)) ≤
        run.Φ k - prob.maxScalar (run.xTrial k) := by
  set Δ := run.ΔSeq k
  set D := run.ΦModel k (run.xSeq k) - run.ΦModel k (run.xTrial k)
  have hΔ_pos : 0 < Δ := run.hΔ_pos k
  have hdec : (1 / 2) * C.cSd * ε * Δ ≤ D :=
    sufficient_decrease_when_crit_bounded run hnorms hhess hsd hgrad hcUbj hε hkR hLB
      (hΔ.trans (deltaRho_le_deltaM C c cUbj H ef ε))
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity [C.hcSd_pos]) hdec
  rcases ((isFullyLinearProblemModels_def ..).mp hfl).2.2.2 k with ⟨hmf, -, -, hint_f, -, -⟩
  have hef_pos : 0 < ef := ((isFullyLinearVecOn_def ..).mp hmf).1
  have hinterp : run.ΦModel k (run.xSeq k) = run.Φ k := by
    rw [run.ΦModel_def, run.Φ_def, prob.maxScalar_def, ← maxScalar_def]
    exact maxScalar_eq_of_interpolating hint_f
  have hB : run.xTrial k ∈ trustRegionBall (run.νTr k) (run.xSeq k) Δ := by
    simpa only [run.xTrial_def, run.sSeq_def] using (run.hnonrestore_step_mem k hkR).2.2
  have herr : |prob.maxScalar (run.xTrial k) - run.ΦModel k (run.xTrial k)| ≤ ef * Δ ^ 2 := by
    rw [run.ΦModel_def, prob.maxScalar_def, ← maxScalar_def]
    exact abs_maxScalar_sub_le hmf ⟨hB, run.trustRegionBall_subset_covering k hB⟩
  have hef_le : ef * Δ ^ 2 ≤ (1 - C.ν₀) * D := by
    have hmul : 2 * ef * Δ ≤ (1 - C.ν₀) * C.cSd * ε :=
      (le_div_iff₀ (by positivity)).mp (hΔ.trans (min_le_right _ _)) |> fun h ↦ by linarith
    calc ef * Δ ^ 2 = (2 * ef * Δ) * ((1 / 2) * Δ) := by ring
      _ ≤ ((1 - C.ν₀) * C.cSd * ε) * ((1 / 2) * Δ) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = (1 - C.ν₀) * ((1 / 2) * C.cSd * ε * Δ) := by ring
      _ ≤ (1 - C.ν₀) * D := mul_le_mul_of_nonneg_left hdec C.hone_sub_ν₀_pos.le
  have hact : C.ν₀ * D ≤ run.Φ k - prob.maxScalar (run.xTrial k) := by
    have hdiff := (le_abs_self _).trans (herr.trans hef_le)
    have hD_eq : D = run.Φ k - run.ΦModel k (run.xTrial k) := by rw [← hinterp]
    linarith
  refine ⟨?_, hD_pos, hact⟩
  rw [run.ρ_def, ← run.Φ_def, ← run.ΦModel_def, ← run.ΦModel_def]
  exact (le_div_iff₀ hD_pos).mpr hact

end SuccessWhenCritBounded

/-! ### 4. Model Decrease Test Succeeds -/

section ModelDecTestSucceeds

variable {n K M P : ℕ}

/-- Radius threshold `δ_f` for model-decrease testing. -/
noncomputable def deltaF (C : AlgorithmConstants) (c cUbj H cUbθ ε : ℝ) : ℝ :=
  min (deltaM C c cUbj H ε)
    (min 1 ((C.cSd * ε / (2 * C.κθ * cUbθ ^ C.ψ)) ^ (1 / (C.ψ * (1 + C.μ) - 1))))

/-- Definitional unfolding of `deltaF`. -/
lemma deltaF_def (C : AlgorithmConstants) (c cUbj H cUbθ ε : ℝ) :
    deltaF C c cUbj H cUbθ ε =
      min (deltaM C c cUbj H ε)
        (min 1 ((C.cSd * ε / (2 * C.κθ * cUbθ ^ C.ψ)) ^ (1 / (C.ψ * (1 + C.μ) - 1)))) := by rfl

/-- Evaluation rule for `deltaF`. -/
@[simp, grind =] lemma deltaF_apply (C : AlgorithmConstants) (c cUbj H cUbθ ε : ℝ) :
    deltaF C c cUbj H cUbθ ε =
      min (deltaM C c cUbj H ε)
        (min 1 ((C.cSd * ε / (2 * C.κθ * cUbθ ^ C.ψ)) ^ (1 / (C.ψ * (1 + C.μ) - 1)))) := by rfl

/-- Positivity of `deltaF` for positive parameters `c, cUbj, H, cUbθ, ε`. -/
theorem deltaF_pos {C : AlgorithmConstants} {c cUbj H cUbθ ε : ℝ}
    (hc : 0 < c) (hcUbj : 0 < cUbj) (hH : 0 < H) (hcUbθ : 0 < cUbθ) (hε : 0 < ε) :
    0 < deltaF C c cUbj H cUbθ ε := by
  rw [deltaF_apply]
  exact lt_min (deltaM_pos hc hcUbj hH hε) (lt_min zero_lt_one (Real.rpow_pos_of_pos
    (div_pos (mul_pos C.hcSd_pos hε)
      (mul_pos (mul_pos zero_lt_two C.hκθ_pos) (Real.rpow_pos_of_pos hcUbθ C.ψ))) _))

/-- `deltaF` is bounded above by `deltaM`. -/
theorem deltaF_le_deltaM (C : AlgorithmConstants) (c cUbj H cUbθ ε : ℝ) :
    deltaF C c cUbj H cUbθ ε ≤ deltaM C c cUbj H ε := by
  rw [deltaF_def C c cUbj H cUbθ ε]
  exact min_le_left _ _

/-- `deltaF` is bounded above by `1`. -/
theorem deltaF_le_one (C : AlgorithmConstants) (c cUbj H cUbθ ε : ℝ) :
    deltaF C c cUbj H cUbθ ε ≤ 1 := by
  rw [deltaF_def C c cUbj H cUbθ ε]
  exact (min_le_right _ _).trans (min_le_left _ _)

/-- **Model decrease test succeeds**: on a non-restoration iteration `k ∉ run.restoreIndices`
with `ε < χ_{2,k}` and `Δ_k ≤ deltaF`, the switching condition
`C.κθ * (run.θ k) ^ C.ψ ≤ Φ^k(x^k) - Φ^k(x_+^k)` succeeds. -/
theorem model_dec_test_succeeds [NeZero K] {prob : MultiobjectiveProblem n K M P}
    {C : AlgorithmConstants} (run : TrustRegionFilterRun n K M P prob C)
    {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH H cUbj ε : ℝ} {k : ℕ}
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    (hhess : AssHessNormBounded run.mf run.xSeq run.ΔSeq run.νTr H)
    (hsd : AssSufficientDecrease run.mf run.mg run.mh run.xSeq run.nSeq run.dSeq
      run.σSeq run.ΔSeq run.restoreIndices C.cSd C.W)
    (hgrad_f : ∀ l : Fin K, ‖gradient (run.mf k l) (run.xSeq k)‖ ≤ cUbj)
    (hgrad_h : ∀ i : Fin M, ‖gradient (prob.eqCon i) (run.xSeq k)‖ ≤ cUbj)
    (hgrad_g : ∀ j : Fin P, ‖gradient (prob.ineqCon j) (run.xSeq k)‖ ≤ cUbj)
    (hcUbj : 0 < cUbj) (hε : 0 < ε) (hkR : k ∉ run.restoreIndices)
    (hLB : ε < run.χTwo k)
    (hΔ : run.ΔSeq k ≤ deltaF C c cUbj H (cUbθConst C c Lg Lh edotG edotH cUbj) ε) :
    C.κθ * (run.θ k) ^ C.ψ ≤ run.ΦModel k (run.xSeq k) - run.ΦModel k (run.xTrial k) := by
  set Δ := run.ΔSeq k
  set cUbθ := cUbθConst C c Lg Lh edotG edotH cUbj
  have hΔ_pos : 0 < Δ := run.hΔ_pos k
  have hθ_nn : 0 ≤ run.θ k := by rw [run.θ_def]; exact prob.infeasibility_nonneg (run.xSeq k)
  have hedG_pos : 0 < edotG := ((isFullyLinearVecOn_def ..).mp
    (((isFullyLinearProblemModels_def ..).mp hfl).2.2.2 k).2.1).2.1
  have hcUbθ_pos : 0 < cUbθ := cUbθConst_pos (hnorms.tr k).pos
    (lt_of_lt_of_le hedG_pos (le_max_left edotG edotH)) hcUbj.le
  have hdec := sufficient_decrease_when_crit_bounded run hnorms hhess hsd hgrad_f hcUbj hε hkR hLB
    (hΔ.trans (deltaF_le_deltaM C c cUbj H cUbθ ε))
  have hθ_bd := bound_on_constraint_violation2_finCrit run hnorms hfl hcUbj.le hkR hgrad_h hgrad_g
  have hsq_le : Δ ^ 2 ≤ Δ ^ (1 + C.μ) := by
    rw [← Real.rpow_two Δ]
    exact Real.rpow_le_rpow_of_exponent_ge hΔ_pos (hΔ.trans (deltaF_le_one ..))
      (by linarith [C.hμ_lt_one])
  rw [max_eq_left hsq_le] at hθ_bd
  have hθ_ψ : (run.θ k) ^ C.ψ ≤ cUbθ ^ C.ψ * Δ ^ (C.ψ * (1 + C.μ)) := by
    calc (run.θ k) ^ C.ψ ≤ (cUbθ * Δ ^ (1 + C.μ)) ^ C.ψ :=
          Real.rpow_le_rpow hθ_nn hθ_bd C.hψ_pos.le
      _ = cUbθ ^ C.ψ * Δ ^ (C.ψ * (1 + C.μ)) := by
          rw [Real.mul_rpow hcUbθ_pos.le (Real.rpow_nonneg hΔ_pos.le _),
            ← Real.rpow_mul hΔ_pos.le, mul_comm (1 + C.μ) C.ψ]
  have hden_pos : 0 < 2 * C.κθ * cUbθ ^ C.ψ :=
    mul_pos (mul_pos zero_lt_two C.hκθ_pos) (Real.rpow_pos_of_pos hcUbθ_pos C.ψ)
  have hmul : 2 * C.κθ * cUbθ ^ C.ψ * Δ ^ (C.ψ * (1 + C.μ) - 1) ≤ C.cSd * ε :=
    (le_div_iff₀ hden_pos).mp (rpow_le_of_le_rpow_inv hΔ_pos.le
      (div_nonneg (mul_nonneg C.hcSd_pos.le hε.le) hden_pos.le) C.hψ_mul_sub_one_pos
      (hΔ.trans ((min_le_right _ _).trans (min_le_right _ _)))) |> fun h ↦ by linarith
  have hexp_eq : Δ ^ (C.ψ * (1 + C.μ) - 1) * Δ = Δ ^ (C.ψ * (1 + C.μ)) := by
    calc Δ ^ (C.ψ * (1 + C.μ) - 1) * Δ = Δ ^ (C.ψ * (1 + C.μ) - 1) * Δ ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = Δ ^ (C.ψ * (1 + C.μ)) := by rw [← Real.rpow_add hΔ_pos, sub_add_cancel]
  calc C.κθ * (run.θ k) ^ C.ψ
      ≤ C.κθ * (cUbθ ^ C.ψ * Δ ^ (C.ψ * (1 + C.μ))) :=
        mul_le_mul_of_nonneg_left hθ_ψ C.hκθ_pos.le
    _ = (1 / 2) * (2 * C.κθ * cUbθ ^ C.ψ * Δ ^ (C.ψ * (1 + C.μ) - 1)) * Δ := by
        rw [← hexp_eq]; ring
    _ ≤ (1 / 2) * C.cSd * ε * Δ := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 1 / 2)) hΔ_pos.le
        linarith
    _ ≤ run.ΦModel k (run.xSeq k) - run.ΦModel k (run.xTrial k) := hdec

end ModelDecTestSucceeds

/-! ### 5. Small Radius & Small Constraint Violation Ensure Filter Acceptance -/

section FilterAcceptanceBound

variable {n K M P : ℕ}

/-- Constraint-violation threshold `δ_θ` for filter acceptance. -/
noncomputable def deltaTheta (C : AlgorithmConstants) (cUbθ ε : ℝ) : ℝ :=
  min ((1 / cUbθ) * (C.ν₀ * C.cSd * ε / (2 * C.γθ)) ^ 2)
    ((1 / cUbθ ^ (1 / C.μ)) * (C.ν₀ * C.cSd * ε / (2 * C.γθ)) ^ ((1 + C.μ) / C.μ))

/-- Definitional unfolding of `deltaTheta`. -/
lemma deltaTheta_def (C : AlgorithmConstants) (cUbθ ε : ℝ) :
    deltaTheta C cUbθ ε =
      min ((1 / cUbθ) * (C.ν₀ * C.cSd * ε / (2 * C.γθ)) ^ 2)
        ((1 / cUbθ ^ (1 / C.μ)) * (C.ν₀ * C.cSd * ε / (2 * C.γθ)) ^ ((1 + C.μ) / C.μ)) := by rfl

/-- Evaluation rule for `deltaTheta`. -/
@[simp, grind =] lemma deltaTheta_apply (C : AlgorithmConstants) (cUbθ ε : ℝ) :
    deltaTheta C cUbθ ε =
      min ((1 / cUbθ) * (C.ν₀ * C.cSd * ε / (2 * C.γθ)) ^ 2)
        ((1 / cUbθ ^ (1 / C.μ)) * (C.ν₀ * C.cSd * ε / (2 * C.γθ)) ^ ((1 + C.μ) / C.μ)) := by rfl

/-- Positivity of `deltaTheta` for positive parameters `cUbθ, ε`. -/
theorem deltaTheta_pos {C : AlgorithmConstants} {cUbθ ε : ℝ} (hcUbθ : 0 < cUbθ) (hε : 0 < ε) :
    0 < deltaTheta C cUbθ ε := by
  have hB : 0 < C.ν₀ * C.cSd * ε / (2 * C.γθ) :=
    div_pos (mul_pos (mul_pos C.hν₀_pos C.hcSd_pos) hε) (mul_pos zero_lt_two C.hγθ_pos)
  rw [deltaTheta_apply]
  exact lt_min (mul_pos (one_div_pos.mpr hcUbθ) (sq_pos_of_pos hB))
    (mul_pos (one_div_pos.mpr (Real.rpow_pos_of_pos hcUbθ _)) (Real.rpow_pos_of_pos hB _))

/-- **Small radius and small constraint violation ensure filter acceptance**: on a
non-restoration iteration `k ∉ run.restoreIndices` with
`ε < χ_{2,k}`, `Δ_k ≤ deltaRho`, and `θ_k ≤ deltaTheta`, the actual scalarization decrease ensures
envelope improvement `C.γθ * run.θ k ≤ run.Φ k - prob.maxScalar (run.xTrial k)`. -/
theorem small_radius_small_constraint_ensure_filter_acceptance [NeZero K]
    {prob : MultiobjectiveProblem n K M P} {C : AlgorithmConstants}
    (run : TrustRegionFilterRun n K M P prob C)
    {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH H cUbj ε : ℝ} {k : ℕ}
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    (hhess : AssHessNormBounded run.mf run.xSeq run.ΔSeq run.νTr H)
    (hsd : AssSufficientDecrease run.mf run.mg run.mh run.xSeq run.nSeq run.dSeq
      run.σSeq run.ΔSeq run.restoreIndices C.cSd C.W)
    (hgrad_f : ∀ l : Fin K, ‖gradient (run.mf k l) (run.xSeq k)‖ ≤ cUbj)
    (hgrad_h : ∀ i : Fin M, ‖gradient (prob.eqCon i) (run.xSeq k)‖ ≤ cUbj)
    (hgrad_g : ∀ j : Fin P, ‖gradient (prob.ineqCon j) (run.xSeq k)‖ ≤ cUbj)
    (hcUbj : 0 < cUbj) (hε : 0 < ε) (hkR : k ∉ run.restoreIndices)
    (hLB : ε < run.χTwo k) (hΔ : run.ΔSeq k ≤ deltaRho C c cUbj H ef ε)
    (hθ : run.θ k ≤ deltaTheta C (cUbθConst C c Lg Lh edotG edotH cUbj) ε) :
    C.γθ * run.θ k ≤ run.Φ k - prob.maxScalar (run.xTrial k) := by
  set Δ := run.ΔSeq k
  set θ := run.θ k
  set cUbθ := cUbθConst C c Lg Lh edotG edotH cUbj
  set B := C.ν₀ * C.cSd * ε / (2 * C.γθ)
  have hΔ_pos : 0 < Δ := run.hΔ_pos k
  have hθ_nn : 0 ≤ θ := by
    change 0 ≤ run.θ k; rw [run.θ_def]; exact prob.infeasibility_nonneg (run.xSeq k)
  have hedG_pos : 0 < edotG := ((isFullyLinearVecOn_def ..).mp
    (((isFullyLinearProblemModels_def ..).mp hfl).2.2.2 k).2.1).2.1
  have hcUbθ_pos : 0 < cUbθ := cUbθConst_pos (hnorms.tr k).pos
    (lt_of_lt_of_le hedG_pos (le_max_left edotG edotH)) hcUbj.le
  have hB_pos : 0 < B :=
    div_pos (mul_pos (mul_pos C.hν₀_pos C.hcSd_pos) hε) (mul_pos zero_lt_two C.hγθ_pos)
  have hact : C.γθ * (B * Δ) ≤ run.Φ k - prob.maxScalar (run.xTrial k) := by
    have hdec := sufficient_decrease_when_crit_bounded run hnorms hhess hsd hgrad_f hcUbj hε hkR hLB
      (hΔ.trans (deltaRho_le_deltaM C c cUbj H ef ε))
    have hsucc := (success_when_crit_bounded run hnorms hfl hhess hsd hgrad_f hcUbj hε hkR hLB
      hΔ).2.2
    rw [show C.γθ * (B * Δ) = C.ν₀ * ((1 / 2) * C.cSd * ε * Δ) by
      simp only [B]; field_simp [C.hγθ_pos.ne']]
    exact (mul_le_mul_of_nonneg_left hdec C.hν₀_pos.le).trans hsucc
  have hθ_le_BΔ : θ ≤ B * Δ := by
    rcases eq_or_lt_of_le hθ_nn with hθ0 | hθ_pos
    · rw [← hθ0]; exact (mul_pos hB_pos hΔ_pos).le
    · have hθ_bd : θ / cUbθ ≤ max (Δ ^ (1 + C.μ)) (Δ ^ 2) := (div_le_iff₀ hcUbθ_pos).mpr
        ((bound_on_constraint_violation2_finCrit run hnorms hfl hcUbj.le hkR hgrad_h
          hgrad_g).trans_eq (mul_comm _ _))
      rcases le_max_iff.mp hθ_bd with hpow | hsq
      · have hc_pos : 0 < cUbθ ^ (1 / C.μ) := Real.rpow_pos_of_pos hcUbθ_pos _
        have hmul_c : cUbθ ^ (1 / C.μ) * θ ≤ B ^ ((1 + C.μ) / C.μ) := by
          calc cUbθ ^ (1 / C.μ) * θ
              ≤ cUbθ ^ (1 / C.μ) * ((1 / cUbθ ^ (1 / C.μ)) * B ^ ((1 + C.μ) / C.μ)) :=
                mul_le_mul_of_nonneg_left (hθ.trans (min_le_right _ _)) hc_pos.le
            _ = B ^ ((1 + C.μ) / C.μ) := by
                rw [← mul_assoc, mul_one_div_cancel hc_pos.ne', one_mul]
        have hraise : cUbθ * θ ^ C.μ ≤ B ^ (1 + C.μ) := by
          have h1 := Real.rpow_le_rpow (mul_nonneg hc_pos.le hθ_pos.le) hmul_c C.hμ_pos.le
          rwa [Real.mul_rpow hc_pos.le hθ_pos.le, ← Real.rpow_mul hcUbθ_pos.le,
            one_div_mul_cancel C.hμ_pos.ne', Real.rpow_one, ← Real.rpow_mul hB_pos.le,
            div_mul_cancel₀ _ C.hμ_pos.ne'] at h1
        have hθ_rpow : θ ^ (1 + C.μ) ≤ (B * Δ) ^ (1 + C.μ) := by
          calc θ ^ (1 + C.μ) = (θ / cUbθ) * (cUbθ * θ ^ C.μ) := by
                rw [Real.rpow_add hθ_pos, Real.rpow_one]; field_simp [hcUbθ_pos.ne']
            _ ≤ Δ ^ (1 + C.μ) * B ^ (1 + C.μ) :=
                mul_le_mul hpow hraise (mul_nonneg hcUbθ_pos.le (Real.rpow_nonneg hθ_pos.le _))
                  (Real.rpow_nonneg hΔ_pos.le _)
            _ = (B * Δ) ^ (1 + C.μ) := by rw [Real.mul_rpow hB_pos.le hΔ_pos.le, mul_comm]
        exact (Real.rpow_le_rpow_iff hθ_pos.le (mul_pos hB_pos hΔ_pos).le
          (by linarith [C.hμ_pos])).mp hθ_rpow
      · have hcθ : cUbθ * θ ≤ B ^ 2 := by
          calc cUbθ * θ ≤ cUbθ * ((1 / cUbθ) * B ^ 2) :=
                mul_le_mul_of_nonneg_left (hθ.trans (min_le_left _ _)) hcUbθ_pos.le
            _ = B ^ 2 := by rw [← mul_assoc, mul_one_div_cancel hcUbθ_pos.ne', one_mul]
        have hsq_le : θ ^ 2 ≤ (B * Δ) ^ 2 := by
          calc θ ^ 2 = (θ / cUbθ) * (cUbθ * θ) := by field_simp [hcUbθ_pos.ne']
            _ ≤ Δ ^ 2 * B ^ 2 :=
                mul_le_mul hsq hcθ (mul_nonneg hcUbθ_pos.le hθ_pos.le) (sq_nonneg Δ)
            _ = (B * Δ) ^ 2 := by ring
        exact le_of_sq_le_sq hsq_le (mul_pos hB_pos hΔ_pos).le
  exact (mul_le_mul_of_nonneg_left hθ_le_BΔ C.hγθ_pos.le).trans hact

end FilterAcceptanceBound

/-! ### 6. Non-Restoration Iteration -/

section NonRestoreIteration

variable {n K M P : ℕ}

/-- Filter domination helper: if `(θ₀, f₀)` is acceptable for `F` with `0 ≤ γθ` and `0 ≤ θ₀`,
and `(θ₁, f₁)` achieves objective decrease `γθ * θ₀ ≤ f₀ - f₁` yet fails acceptability for
`insert (θ₀, f₀) F`, then `(1 - γθ) * θ₀ < θ₁`. -/
theorem infeasibility_gt_of_not_acceptable_insert {γθ θ₀ f₀ θ₁ f₁ : ℝ} {F : Finset (ℝ × ℝ)}
    (hγ : 0 ≤ γθ) (hθ₀ : 0 ≤ θ₀) (hacc₀ : IsAcceptablePair γθ F θ₀ f₀)
    (hnot : ¬ IsAcceptablePair γθ (insert (θ₀, f₀) F) θ₁ f₁) (hf : γθ * θ₀ ≤ f₀ - f₁) :
    (1 - γθ) * θ₀ < θ₁ := by
  by_contra hle; push Not at hle; apply hnot; rw [isAcceptablePair_insert_iff]
  refine ⟨Or.inl hle, ?_⟩
  rw [isAcceptablePair_def]
  intro p hp
  have hγθ0 : 0 ≤ γθ * θ₀ := mul_nonneg hγ hθ₀
  rcases (isAcceptablePair_def ..).mp hacc₀ p hp with hθp | hfp
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- Radius threshold `δ_R` for avoiding restoration. -/
noncomputable def deltaRestore (C : AlgorithmConstants) (c cUbj H ef cUbθ ε : ℝ) : ℝ :=
  min (C.γ₀ * deltaRho C c cUbj H ef ε)
    (min ((1 / C.cMu) ^ (1 / C.μ))
      (((1 - C.γθ) * C.γ₀ ^ 2 * C.cDelta * C.cMu / (C.cUbn * cUbθ)) ^ (1 / (1 - C.μ))))

/-- Definitional unfolding of `deltaRestore`. -/
lemma deltaRestore_def (C : AlgorithmConstants) (c cUbj H ef cUbθ ε : ℝ) :
    deltaRestore C c cUbj H ef cUbθ ε =
      min (C.γ₀ * deltaRho C c cUbj H ef ε)
        (min ((1 / C.cMu) ^ (1 / C.μ))
          (((1 - C.γθ) * C.γ₀ ^ 2 * C.cDelta * C.cMu / (C.cUbn * cUbθ)) ^
            (1 / (1 - C.μ)))) := by rfl

/-- Evaluation rule for `deltaRestore`. -/
@[simp, grind =] lemma deltaRestore_apply (C : AlgorithmConstants) (c cUbj H ef cUbθ ε : ℝ) :
    deltaRestore C c cUbj H ef cUbθ ε =
      min (C.γ₀ * deltaRho C c cUbj H ef ε)
        (min ((1 / C.cMu) ^ (1 / C.μ))
          (((1 - C.γθ) * C.γ₀ ^ 2 * C.cDelta * C.cMu / (C.cUbn * cUbθ)) ^
            (1 / (1 - C.μ)))) := by rfl

/-- Positivity of `deltaRestore` for positive parameters `c, cUbj, H, ef, cUbθ, ε`. -/
theorem deltaRestore_pos {C : AlgorithmConstants} {c cUbj H ef cUbθ ε : ℝ}
    (hc : 0 < c) (hcUbj : 0 < cUbj) (hH : 0 < H) (hef : 0 < ef) (hcUbθ : 0 < cUbθ) (hε : 0 < ε) :
    0 < deltaRestore C c cUbj H ef cUbθ ε := by
  rw [deltaRestore_apply]
  exact lt_min (mul_pos C.hγ₀_pos (deltaRho_pos hc hcUbj hH hef hε)) (lt_min
    (Real.rpow_pos_of_pos (one_div_pos.mpr C.hcMu_pos) _)
    (Real.rpow_pos_of_pos (div_pos
      (by positivity [C.hone_sub_γθ_pos, C.hγ₀_pos, C.hcDelta_pos, C.hcMu_pos])
      (mul_pos C.hcUbn_pos hcUbθ)) _))

/-- `deltaRestore` is bounded above by `C.γ₀ * deltaRho`. -/
theorem deltaRestore_le_mul_deltaRho (C : AlgorithmConstants) (c cUbj H ef cUbθ ε : ℝ) :
    deltaRestore C c cUbj H ef cUbθ ε ≤ C.γ₀ * deltaRho C c cUbj H ef ε := by
  rw [deltaRestore_def C c cUbj H ef cUbθ ε]
  exact min_le_left _ _

/-- **Non-restoration guarantee**: for any iteration `k = m + 1 > 0` with
`Δ_{m+1} ≤ deltaRestore` and `θ_{m+1} ≤ min deltaTheta δ_n`, and with `ε < χ_{2,m}` whenever
iteration `m` was not accepted, iteration `m + 1` is not a restoration iteration. -/
theorem non_restore_iteration [NeZero K] {prob : MultiobjectiveProblem n K M P}
    {C : AlgorithmConstants} (run : TrustRegionFilterRun n K M P prob C)
    {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH H cUbj ε : ℝ} {m : ℕ}
    (hsmooth : IsProblemSmoothOn prob.obj prob.ineqCon prob.eqCon run.covering Lf Lg Lh)
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    (hhess : AssHessNormBounded run.mf run.xSeq run.ΔSeq run.νTr H)
    (hsd : AssSufficientDecrease run.mf run.mg run.mh run.xSeq run.nSeq run.dSeq
      run.σSeq run.ΔSeq run.restoreIndices C.cSd C.W)
    (hnorm : run.NormalStepsBounded)
    (hgrad_f : ∀ l : Fin K, ‖gradient (run.mf m l) (run.xSeq m)‖ ≤ cUbj)
    (hgrad_h : ∀ i : Fin M, ‖gradient (prob.eqCon i) (run.xSeq m)‖ ≤ cUbj)
    (hgrad_g : ∀ j : Fin P, ‖gradient (prob.ineqCon j) (run.xSeq m)‖ ≤ cUbj)
    (hcUbj : 0 < cUbj) (hε : 0 < ε)
    (hLB_prev : m ∉ run.acceptIndices → ε < run.χTwo m)
    (hΔ : run.ΔSeq (m + 1) ≤
      deltaRestore C c cUbj H ef (cUbθConst C c Lg Lh edotG edotH cUbj) ε)
    (hθ : run.θ (m + 1) ≤
      min (deltaTheta C (cUbθConst C c Lg Lh edotG edotH cUbj) ε) C.δn) :
    m + 1 ∉ run.restoreIndices := by
  intro hm1R
  set Δ := run.ΔSeq (m + 1)
  set cUbθ := cUbθConst C c Lg Lh edotG edotH cUbj
  have hΔ_pos : 0 < Δ := run.hΔ_pos (m + 1)
  have hθ_nn : ∀ j : ℕ, 0 ≤ run.θ j := fun j ↦ by
    rw [run.θ_def]; exact prob.infeasibility_nonneg (run.xSeq j)
  have hedG_pos : 0 < edotG := ((isFullyLinearVecOn_def ..).mp
    (((isFullyLinearProblemModels_def ..).mp hfl).2.2.2 m).2.1).2.1
  have hcUbθ_pos : 0 < cUbθ := cUbθConst_pos (hnorms.tr m).pos
    (lt_of_lt_of_le hedG_pos (le_max_left edotG edotH)) hcUbj.le
  have hΔ1 : Δ ≤ C.γ₀ * deltaRho C c cUbj H ef ε :=
    hΔ.trans (deltaRestore_le_mul_deltaRho C c cUbj H ef cUbθ ε)
  have hrest1 := run.hrestore_step (m + 1) hm1R
  have hΔ_eq : Δ = run.ΔBarSeq (m + 1) := hrest1.1
  have hθ_δn : prob.infeasibility (run.xSeq (m + 1)) ≤ C.δn := by
    rw [← run.θ_def]; exact hθ.trans (min_le_right _ _)
  obtain ⟨nCand, hnCand, hbd_n⟩ := (assNormalStepExistsBounded_iff ..).mp
    ((run.normalStepsBounded_iff.mp hnorm (m + 1)).1) hθ_δn
  rw [← run.θ_def] at hbd_n
  have hcMu_le : C.cMu * Δ ^ C.μ ≤ 1 := by
    have hpow := rpow_le_of_le_rpow_inv hΔ_pos.le (one_div_nonneg.mpr C.hcMu_pos.le) C.hμ_pos
      (hΔ.trans ((min_le_right _ _).trans (min_le_left _ _)))
    calc C.cMu * Δ ^ C.μ ≤ C.cMu * (1 / C.cMu) := mul_le_mul_of_nonneg_left hpow C.hcMu_pos.le
      _ = 1 := mul_one_div_cancel C.hcMu_pos.ne'
  have hlower : C.cDelta * C.cMu * Δ ^ (1 + C.μ) < C.cUbn * run.θ (m + 1) := by
    have hincomp : C.cDelta * Δ * (C.cMu * Δ ^ C.μ) < run.νTr (m + 1) nCand := by
      have hnot := hrest1.2.2.2.2 nCand hnCand
      rw [isCompatibleNormalStep_iff, ← hΔ_eq, min_eq_right hcMu_le] at hnot
      exact lt_of_not_ge hnot
    have hEq : C.cDelta * C.cMu * Δ ^ (1 + C.μ) = C.cDelta * Δ * (C.cMu * Δ ^ C.μ) := by
      rw [Real.rpow_add hΔ_pos, Real.rpow_one]; ring
    exact lt_of_lt_of_le (hEq ▸ hincomp) hbd_n
  have hmR : m ∉ run.restoreIndices := fun hm ↦ (run.hrestore_step m hm).2.2.2.1 hm1R
  have hΔm_le : run.ΔSeq m ≤ Δ / C.γ₀ := by rw [hΔ_eq]; exact run.Δ_le_ΔBar_next_div_γ₀ hmR
  have hΔm_rho : run.ΔSeq m ≤ deltaRho C c cUbj H ef ε :=
    hΔm_le.trans ((div_le_iff₀ C.hγ₀_pos).mpr (by linarith))
  have hθ_trial : prob.infeasibility (run.xTrial m) ≤ cUbθ * Δ ^ 2 / C.γ₀ ^ 2 := by
    have hsq : (run.ΔSeq m) ^ 2 ≤ Δ ^ 2 / C.γ₀ ^ 2 :=
      (pow_le_pow_left₀ (run.hΔ_pos m).le hΔm_le 2).trans_eq (div_pow Δ C.γ₀ 2)
    calc prob.infeasibility (run.xTrial m) ≤ cUbθ * (run.ΔSeq m) ^ 2 :=
          (bound_on_constraint_violation2 run hsmooth hnorms hfl hcUbj.le hmR hgrad_h hgrad_g).2
      _ ≤ cUbθ * (Δ ^ 2 / C.γ₀ ^ 2) := mul_le_mul_of_nonneg_left hsq hcUbθ_pos.le
      _ = cUbθ * Δ ^ 2 / C.γ₀ ^ 2 := by ring
  have hupper : (1 - C.γθ) * run.θ (m + 1) ≤ cUbθ * Δ ^ 2 / C.γ₀ ^ 2 := by
    by_cases hmA : m ∈ run.acceptIndices
    · have hθ_eq : run.θ (m + 1) = prob.infeasibility (run.xTrial m) := by
        rw [run.θ_def, (run.hnonrestore_accept m hmA).1, run.xTrial_def, run.sSeq_def]
      calc (1 - C.γθ) * run.θ (m + 1) ≤ 1 * run.θ (m + 1) :=
            mul_le_mul_of_nonneg_right C.hone_sub_γθ_lt_one.le (hθ_nn (m + 1))
        _ ≤ cUbθ * Δ ^ 2 / C.γ₀ ^ 2 := by rwa [one_mul, hθ_eq]
    · have hθ_eq : run.θ m = run.θ (m + 1) := by
        rw [run.θ_def, run.θ_def, (run.hnonrestore_reject m hmR hmA).1]
      have hLB : ε < run.χTwo m := hLB_prev hmA
      have hρ₁ : C.ν₁ ≤ run.ρ m := C.hν₁_le_ν₀.trans
        (success_when_crit_bounded run hnorms hfl hhess hsd hgrad_f hcUbj hε hmR hLB hΔm_rho).1
      have hdec_Φ := small_radius_small_constraint_ensure_filter_acceptance run hnorms hfl hhess
        hsd hgrad_f hgrad_h hgrad_g hcUbj hε hmR hLB hΔm_rho
        (hθ_eq.symm ▸ hθ.trans (min_le_left _ _))
      have hnot_acc : ¬ IsAcceptablePair C.γθ (insert (run.θ m, run.Φ m) (run.filterSeq m))
          (prob.infeasibility (run.xTrial m)) (prob.maxScalar (run.xTrial m)) := fun hacc_ins ↦
        hmA ((run.hnonrestore_accept_iff m hmR).mpr
          ⟨by simpa only [run.θ_def, run.Φ_def, run.xTrial_def, run.sSeq_def] using hacc_ins,
            fun _ ↦ by simpa only [run.ρ_def, run.xTrial_def, run.sSeq_def] using hρ₁⟩)
      have hgt := infeasibility_gt_of_not_acceptable_insert C.hγθ_pos.le (hθ_nn m)
        (run.isAcceptablePair_seq m) hnot_acc hdec_Φ
      exact (hθ_eq ▸ hgt).le.trans hθ_trial
  have h1 : (1 - C.γθ) * C.cDelta * C.cMu * Δ ^ (1 + C.μ) <
      C.cUbn * (cUbθ * Δ ^ 2 / C.γ₀ ^ 2) := by
    calc (1 - C.γθ) * C.cDelta * C.cMu * Δ ^ (1 + C.μ)
        < (1 - C.γθ) * (C.cUbn * run.θ (m + 1)) := by
          have := mul_lt_mul_of_pos_left hlower C.hone_sub_γθ_pos; linarith
      _ ≤ C.cUbn * (cUbθ * Δ ^ 2 / C.γ₀ ^ 2) := by
          have := mul_le_mul_of_nonneg_left hupper C.hcUbn_pos.le; linarith
  have h2 : (1 - C.γθ) * C.γ₀ ^ 2 * C.cDelta * C.cMu * Δ ^ (1 + C.μ) <
      C.cUbn * cUbθ * Δ ^ (1 - C.μ) * Δ ^ (1 + C.μ) := by
    have hmul := mul_lt_mul_of_pos_right h1 (sq_pos_of_pos C.hγ₀_pos)
    have hR : C.cUbn * (cUbθ * Δ ^ 2 / C.γ₀ ^ 2) * C.γ₀ ^ 2 = C.cUbn * cUbθ * Δ ^ 2 := by
      field_simp [C.hγ₀_pos.ne']
    have hpow_sq : Δ ^ 2 = Δ ^ (1 - C.μ) * Δ ^ (1 + C.μ) := by
      rw [← Real.rpow_add hΔ_pos, show (1 - C.μ) + (1 + C.μ) = 2 by ring, Real.rpow_two]
    rw [hR, hpow_sq] at hmul
    linarith
  have hstrict := lt_of_mul_lt_mul_right h2 (Real.rpow_nonneg hΔ_pos.le _)
  have hcontra : C.cUbn * cUbθ * Δ ^ (1 - C.μ) ≤ (1 - C.γθ) * C.γ₀ ^ 2 * C.cDelta * C.cMu := by
    have hpow := rpow_le_of_le_rpow_inv hΔ_pos.le
      (div_nonneg (by positivity [C.hone_sub_γθ_pos, C.hγ₀_pos, C.hcDelta_pos, C.hcMu_pos])
        (mul_nonneg C.hcUbn_pos.le hcUbθ_pos.le))
      (sub_pos.mpr C.hμ_lt_one) (hΔ.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith [(le_div_iff₀ (mul_pos C.hcUbn_pos hcUbθ_pos)).mp hpow]
  linarith

end NonRestoreIteration

end Papers.arxiv_2208_12094
