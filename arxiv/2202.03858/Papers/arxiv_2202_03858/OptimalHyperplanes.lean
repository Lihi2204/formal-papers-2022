module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Han Hsieh, "On Solving Robust
   Log-Optimal Portfolio: A Supporting Hyperplane Approximation Approach", arXiv:2202.03858,
   https://arxiv.org/abs/2202.03858, DOI: https://doi.org/10.1016/j.ejor.2023.09.040. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03858.OptimalStepParams

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Algorithm 1 and Optimal Number of Supporting Hyperplanes

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Algorithm 1 for determining the $\varepsilon$-optimal number of supporting hyperplanes, terminal
endpoint clamping, partition-count minimality among endpoint-anchored partitions, and counterexample
witnesses from Section 4.2 of Chung-Han Hsieh, *On Solving Robust Log-Optimal Portfolio: A
Supporting Hyperplane Approximation Approach* (`arXiv:2202.03858v1`,
`main.tex`).

## Main declarations

- `algPartitionSeq`, `algPartitionSeq_eq_geom`, `exists_algPartitionSeq_ge`,
  `existsUnique_optimalSubintervalCount`, `optimalSubintervalCount`, `clampedAlgPartition`,
  `strictMono_clampedAlgPartition`, `Icc_clampedAlgPartition_subset_Icc`,
  `pairApproxError_clampedAlgPartition_le`.
- `forall_Icc_abs_log_sub_hyperplaneEnvelope_le_iff`,
  `abs_log_sub_hyperplaneEnvelope_clampedAlgPartition_le`,
  `abs_log_sub_hyperplaneEnvelope_algPartitionSeq_le`,
  `optimalSubintervalCount_le_of_pairApproxError_le`,
  `optimalSubintervalCount_le_of_anchored_partition`.
- `counterexampleEpsilon`, `algPartitionSeq_overshoot_counterexample`,
  `unanchored_two_hyperplanes_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2202.03858v1`):
  - Section 4.2 (,
    , `lines 1280–1345`):
    `algPartitionSeq`, `optimalSubintervalCount`, `clampedAlgPartition`,
    `abs_log_sub_hyperplaneEnvelope_clampedAlgPartition_le`,
    `optimalSubintervalCount_le_of_anchored_partition`.

## Formalization Notes

- Algorithm 1 (`main.tex:1286–1302`) terminates when $x_M \ge x_{\max}$ rather than $x_M =
  x_{\max}$, so $[x_{M-1}, x_M]$ can overshoot $[x_{\min}, x_{\max}]$
  (`algPartitionSeq_overshoot_counterexample`); `clampedAlgPartition` anchors the terminal node at
  $x_{\max}$.
- Theorem 4.1 (`main.tex:1309–1345`) compares against endpoint-anchored partitions
  $x_{\min} = z_0 < \dots < z_L = x_{\max}$; without endpoint anchoring, fewer interior hyperplanes
  can achieve uniform error $\le \varepsilon$ (`unanchored_two_hyperplanes_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2202_03858

/-! ### Private real-analytic helpers -/

private noncomputable def logResidual (u : ℝ) : ℝ := u - Real.log u - 1

private lemma logResidual_pos_of_ne_one {u : ℝ} (hu : 0 < u) (hne : u ≠ 1) :
    0 < logResidual u := by
  have h := Real.log_lt_sub_one_of_pos hu hne
  linarith [show logResidual u = u - Real.log u - 1 from rfl]

private lemma hasDerivAt_logResidual {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt logResidual (1 - u⁻¹) u := by
  unfold logResidual
  simpa using ((hasDerivAt_id u).sub (Real.hasDerivAt_log hu)).sub_const 1

private lemma continuousOn_logResidual_Ioi : ContinuousOn logResidual (Set.Ioi 0) :=
  fun _ hu ↦ ((hasDerivAt_logResidual (ne_of_gt hu)).continuousAt).continuousWithinAt

private lemma strictAntiOn_logResidual_Ioc : StrictAntiOn logResidual (Set.Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    (continuousOn_logResidual_Ioi.mono Set.Ioc_subset_Ioi_self) fun u hu ↦ ?_
  rw [interior_Ioc] at hu
  rw [(hasDerivAt_logResidual (ne_of_gt hu.1)).deriv]
  linarith [one_lt_inv₀ hu.1 |>.mpr hu.2]

private lemma strictMonoOn_logResidual_Ici : StrictMonoOn logResidual (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    (continuousOn_logResidual_Ioi.mono fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx) fun u hu ↦ ?_
  rw [interior_Ici] at hu
  have hupos : 0 < u := lt_trans zero_lt_one hu
  rw [(hasDerivAt_logResidual (ne_of_gt hupos)).deriv]
  linarith [inv_lt_one_of_one_lt₀ hu]

private lemma div_lt_log_and_log_lt_sub_one {z : ℝ} (hz : 0 < z) (hne : z ≠ 1) :
    (z - 1) / z < Real.log z ∧ Real.log z < z - 1 := by
  refine ⟨?_, Real.log_lt_sub_one_of_pos hz hne⟩
  have hinv : Real.log z⁻¹ < z⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos (inv_pos.mpr hz) (inv_ne_one.mpr hne)
  rw [Real.log_inv] at hinv
  have hrew : z⁻¹ - 1 = -((z - 1) / z) := by field_simp [ne_of_gt hz]; ring
  linarith

private lemma log_two_bounds : (3 : ℝ) / 5 < Real.log 2 ∧ Real.log 2 < 4 / 5 := by
  constructor
  · have h54 : (1 : ℝ) / 5 < Real.log (5 / 4) := by
      linarith [(div_lt_log_and_log_lt_sub_one (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num)).1]
    have h65 : (1 : ℝ) / 6 < Real.log (6 / 5) := by
      linarith [(div_lt_log_and_log_lt_sub_one (by norm_num : (0 : ℝ) < 6 / 5) (by norm_num)).1]
    have h43 : (1 : ℝ) / 4 < Real.log (4 / 3) := by
      linarith [(div_lt_log_and_log_lt_sub_one (by norm_num : (0 : ℝ) < 4 / 3) (by norm_num)).1]
    have hlog : Real.log 2 = Real.log (5 / 4) + Real.log (6 / 5) + Real.log (4 / 3) := by
      rw [show (2 : ℝ) = 5 / 4 * (6 / 5) * (4 / 3) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    linarith
  · have h98 : Real.log (9 / 8) < (1 : ℝ) / 8 := by
      linarith [(div_lt_log_and_log_lt_sub_one (by norm_num : (0 : ℝ) < 9 / 8) (by norm_num)).2]
    have h43 : Real.log (4 / 3) < (1 : ℝ) / 3 := by
      linarith [(div_lt_log_and_log_lt_sub_one (by norm_num : (0 : ℝ) < 4 / 3) (by norm_num)).2]
    have hlog : Real.log 2 = Real.log (9 / 8) + Real.log (4 / 3) + Real.log (4 / 3) := by
      rw [show (2 : ℝ) = 9 / 8 * (4 / 3) * (4 / 3) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    linarith

private lemma logSupportingHyperplane_sub_log_eq_logResidual {z x : ℝ}
    (hz : -1 < z) (hx : -1 < x) :
    logSupportingHyperplane z x - Real.log (1 + x) = logResidual ((1 + x) / (1 + z)) := by
  have hz1 : 0 < 1 + z := by linarith
  have hx1 : 0 < 1 + x := by linarith
  rw [logSupportingHyperplane_eq_div_add_log_sub_one hz]
  unfold logResidual
  rw [Real.log_div (ne_of_gt hx1) (ne_of_gt hz1)]; ring

private lemma two_hyperplane_error_at_intersect {x₀ χ : ℝ} (hx₀ : -1 < x₀) (hχ : x₀ < χ) :
    |Real.log (1 + hyperplaneIntersectX x₀ χ) -
        min (logSupportingHyperplane x₀ (hyperplaneIntersectX x₀ χ))
          (logSupportingHyperplane χ (hyperplaneIntersectX x₀ χ))| =
      pairApproxError x₀ χ := by
  rw [← logSupportingHyperplane_hyperplaneIntersectX_eq hx₀ hχ, min_self,
    abs_sub_comm, ← hyperplaneIntersectY_apply, abs_hyperplaneIntersectY_sub_log_eq hx₀ hχ]

/-! ### Algorithm 1, endpoint clamping, and optimal hyperplane count -/

/-- Unclamped affine partition sequence generated from $x_{\min}$ with step parameter
`optimalAlpha ε`. -/
noncomputable def algPartitionSeq (ε xMin : ℝ) : ℕ → ℝ
  | 0 => xMin
  | k + 1 => (1 + optimalAlpha ε) * algPartitionSeq ε xMin k + optimalAlpha ε

lemma algPartitionSeq_def (ε xMin : ℝ) :
    algPartitionSeq ε xMin =
      Nat.rec xMin (fun _ prev ↦ (1 + optimalAlpha ε) * prev + optimalAlpha ε) := by
  ext k
  induction k with
  | zero => rfl
  | succ k ih => simp [algPartitionSeq, ih]

@[simp, grind =]
lemma algPartitionSeq_zero (ε xMin : ℝ) : algPartitionSeq ε xMin 0 = xMin := by rfl

@[simp, grind =]
lemma algPartitionSeq_succ (ε xMin : ℝ) (k : ℕ) :
    algPartitionSeq ε xMin (k + 1) =
      (1 + optimalAlpha ε) * algPartitionSeq ε xMin k + optimalAlpha ε := by rfl

/-- Closed-form geometric formula $(1 + \alpha^*(\varepsilon))^k (1 + x_{\min}) - 1$ for the
$k$th iterate of `algPartitionSeq`. -/
theorem algPartitionSeq_eq_geom (ε xMin : ℝ) (k : ℕ) :
    algPartitionSeq ε xMin k = (1 + optimalAlpha ε) ^ k * (1 + xMin) - 1 := by
  induction k with
  | zero => simp [algPartitionSeq_zero]
  | succ k ih => rw [algPartitionSeq_succ, ih]; ring

private lemma neg_one_lt_algPartitionSeq {ε xMin : ℝ} (hε : 0 < ε) (hxMin : -1 < xMin) (k : ℕ) :
    -1 < algPartitionSeq ε xMin k := by
  rw [algPartitionSeq_eq_geom]
  have h1 : 0 < 1 + optimalAlpha ε := by linarith [optimalAlpha_pos hε]
  linarith [mul_pos (pow_pos h1 k) (by linarith : 0 < 1 + xMin)]

private lemma strictMono_algPartitionSeq {ε xMin : ℝ} (hε : 0 < ε) (hxMin : -1 < xMin) :
    StrictMono (algPartitionSeq ε xMin) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hgt : -1 < algPartitionSeq ε xMin k := neg_one_lt_algPartitionSeq hε hxMin k
  have hdiff : algPartitionSeq ε xMin (k + 1) - algPartitionSeq ε xMin k =
      optimalAlpha ε * (1 + algPartitionSeq ε xMin k) := by rw [algPartitionSeq_succ]; ring
  linarith [mul_pos (optimalAlpha_pos hε) (by linarith : 0 < 1 + algPartitionSeq ε xMin k)]

private lemma pairApproxError_algPartitionSeq_succ {ε xMin : ℝ} (hε : 0 < ε) (hxMin : -1 < xMin)
    (k : ℕ) :
    pairApproxError (algPartitionSeq ε xMin k) (algPartitionSeq ε xMin (k + 1)) = ε :=
  (pairApproxError_eq_iff_affine hε (neg_one_lt_algPartitionSeq hε hxMin k)
    (strictMono_algPartitionSeq hε hxMin (Nat.lt_succ_self k))).mpr (algPartitionSeq_succ ε xMin k)

/-- For $\varepsilon > 0$ and $x_{\min} > -1$, the partition sequence eventually reaches or exceeds
any target upper endpoint $x_{\max}$. -/
theorem exists_algPartitionSeq_ge {ε xMin : ℝ} (hε : 0 < ε) (hxMin : -1 < xMin) (xMax : ℝ) :
    ∃ M : ℕ, 1 ≤ M ∧ xMax ≤ algPartitionSeq ε xMin M := by
  have hα : 0 < optimalAlpha ε := optimalAlpha_pos hε
  have hxMin1 : 0 < 1 + xMin := by linarith
  have hstep : 0 < optimalAlpha ε * (1 + xMin) := mul_pos hα hxMin1
  obtain ⟨n, hn⟩ := exists_nat_gt ((xMax - xMin) / (optimalAlpha ε * (1 + xMin)))
  refine ⟨max n 1, le_max_right n 1, ?_⟩
  have hn_le : (n : ℝ) ≤ (max n 1 : ℕ) := by exact_mod_cast le_max_left n 1
  have hbern : 1 + (max n 1 : ℕ) * optimalAlpha ε ≤ (1 + optimalAlpha ε) ^ max n 1 :=
    one_add_mul_le_pow (by linarith : -2 ≤ optimalAlpha ε) (max n 1)
  have hmul := mul_le_mul_of_nonneg_right hbern hxMin1.le
  have hlin : xMax - xMin < (n : ℝ) * (optimalAlpha ε * (1 + xMin)) := (div_lt_iff₀ hstep).mp hn
  have hlin2 := mul_le_mul_of_nonneg_right hn_le hstep.le
  rw [algPartitionSeq_eq_geom]; linarith

/-- For $\varepsilon > 0$ and $-1 < x_{\min} < x_{\max}$, there exists a unique positive integer
$M \ge 1$ such that `algPartitionSeq ε xMin (M - 1) < xMax ≤ algPartitionSeq ε xMin M`. -/
theorem existsUnique_optimalSubintervalCount {ε xMin xMax : ℝ}
    (hε : 0 < ε) (hxMin : -1 < xMin) (hxMax : xMin < xMax) :
    ∃! M : ℕ,
      1 ≤ M ∧ algPartitionSeq ε xMin (M - 1) < xMax ∧ xMax ≤ algPartitionSeq ε xMin M := by
  classical
  have hex : ∃ M : ℕ, xMax ≤ algPartitionSeq ε xMin M := by
    obtain ⟨M, _, hM⟩ := exists_algPartitionSeq_ge hε hxMin xMax
    exact ⟨M, hM⟩
  let M₀ : ℕ := Nat.find hex
  have hM₀_ge : xMax ≤ algPartitionSeq ε xMin M₀ := Nat.find_spec hex
  have hM₀_pos : 1 ≤ M₀ := by
    by_contra hlt
    have h0 : M₀ = 0 := by omega
    rw [h0, algPartitionSeq_zero] at hM₀_ge; linarith
  have hM₀_prev : algPartitionSeq ε xMin (M₀ - 1) < xMax :=
    not_le.mp (Nat.find_min hex (by omega : M₀ - 1 < M₀))
  refine ⟨M₀, ⟨hM₀_pos, hM₀_prev, hM₀_ge⟩, ?_⟩
  rintro M' ⟨hM'_pos, hM'_prev, hM'_ge⟩
  have hmono := strictMono_algPartitionSeq hε hxMin
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hmono.monotone (by omega : M' ≤ M₀ - 1)]
  · linarith [hmono.monotone (by omega : M₀ ≤ M' - 1)]

/-- Least positive subinterval count $M \ge 1$ at which `algPartitionSeq ε xMin M` reaches or
exceeds $x_{\max}$ (corresponding to $M + 1$ endpoint-anchored supporting hyperplanes). -/
noncomputable def optimalSubintervalCount (ε xMin xMax : ℝ)
    (hε : 0 < ε) (hxMin : -1 < xMin) (hxMax : xMin < xMax) : ℕ :=
  (existsUnique_optimalSubintervalCount hε hxMin hxMax).choose

private lemma optimalSubintervalCount_choose_spec {ε xMin xMax : ℝ}
    (hε : 0 < ε) (hxMin : -1 < xMin) (hxMax : xMin < xMax) :
    1 ≤ optimalSubintervalCount ε xMin xMax hε hxMin hxMax ∧
      algPartitionSeq ε xMin (optimalSubintervalCount ε xMin xMax hε hxMin hxMax - 1) < xMax ∧
      xMax ≤ algPartitionSeq ε xMin (optimalSubintervalCount ε xMin xMax hε hxMin hxMax) :=
  (existsUnique_optimalSubintervalCount hε hxMin hxMax).choose_spec.1

/-- Specification of `optimalSubintervalCount`: it is positive, its $M$th iterate reaches
$x_{\max}$, and every earlier iterate lies strictly below $x_{\max}$. -/
theorem optimalSubintervalCount_spec {ε xMin xMax : ℝ}
    (hε : 0 < ε) (hxMin : -1 < xMin) (hxMax : xMin < xMax) :
    1 ≤ optimalSubintervalCount ε xMin xMax hε hxMin hxMax ∧
      xMax ≤ algPartitionSeq ε xMin (optimalSubintervalCount ε xMin xMax hε hxMin hxMax) ∧
      ∀ k < optimalSubintervalCount ε xMin xMax hε hxMin hxMax,
        algPartitionSeq ε xMin k < xMax := by
  obtain ⟨hpos, hprev, hge⟩ := optimalSubintervalCount_choose_spec hε hxMin hxMax
  refine ⟨hpos, hge, fun k hk ↦ ?_⟩
  have hle : k ≤ optimalSubintervalCount ε xMin xMax hε hxMin hxMax - 1 := by omega
  exact lt_of_le_of_lt ((strictMono_algPartitionSeq hε hxMin).monotone hle) hprev

/-- Exact characterization of `optimalSubintervalCount ≤ L` via the $L$th iterate reaching
$x_{\max}$. -/
theorem optimalSubintervalCount_le_iff {ε xMin xMax : ℝ}
    (hε : 0 < ε) (hxMin : -1 < xMin) (hxMax : xMin < xMax) (L : ℕ) :
    optimalSubintervalCount ε xMin xMax hε hxMin hxMax ≤ L ↔
      xMax ≤ algPartitionSeq ε xMin L := by
  obtain ⟨_, hge, hlt⟩ := optimalSubintervalCount_spec hε hxMin hxMax
  refine ⟨fun hle ↦ hge.trans ((strictMono_algPartitionSeq hε hxMin).monotone hle), fun hL ↦ ?_⟩
  by_contra hgt; push Not at hgt
  exact (hlt L hgt).not_ge hL

/-- Uniqueness characterization of `optimalSubintervalCount`. -/
theorem optimalSubintervalCount_eq_iff {ε xMin xMax : ℝ}
    (hε : 0 < ε) (hxMin : -1 < xMin) (hxMax : xMin < xMax) (M : ℕ) :
    optimalSubintervalCount ε xMin xMax hε hxMin hxMax = M ↔
      1 ≤ M ∧ algPartitionSeq ε xMin (M - 1) < xMax ∧ xMax ≤ algPartitionSeq ε xMin M :=
  ⟨fun h ↦ h ▸ optimalSubintervalCount_choose_spec hε hxMin hxMax, fun hM ↦
    (existsUnique_optimalSubintervalCount hε hxMin hxMax).unique
      (optimalSubintervalCount_choose_spec hε hxMin hxMax) hM⟩

/-- Endpoint-clamped partition of $[x_{\min}, x_{\max}]$ agreeing with `algPartitionSeq ε xMin`
at indices $0, \dots, M - 1$ and anchored at $x_{\max}$ at the final index $M$. -/
noncomputable def clampedAlgPartition (ε xMin xMax : ℝ)
    (hε : 0 < ε) (hxMin : -1 < xMin) (hxMax : xMin < xMax) :
    Fin (optimalSubintervalCount ε xMin xMax hε hxMin hxMax + 1) → ℝ :=
  fun i ↦ if (i : ℕ) < optimalSubintervalCount ε xMin xMax hε hxMin hxMax
    then algPartitionSeq ε xMin i else xMax

lemma clampedAlgPartition_def (ε xMin xMax : ℝ)
    (hε : 0 < ε) (hxMin : -1 < xMin) (hxMax : xMin < xMax) :
    clampedAlgPartition ε xMin xMax hε hxMin hxMax =
      fun (i : Fin (optimalSubintervalCount ε xMin xMax hε hxMin hxMax + 1)) ↦
        if (i : ℕ) < optimalSubintervalCount ε xMin xMax hε hxMin hxMax
          then algPartitionSeq ε xMin i else xMax := by rfl

@[simp, grind =]
lemma clampedAlgPartition_apply (ε xMin xMax : ℝ)
    (hε : 0 < ε) (hxMin : -1 < xMin) (hxMax : xMin < xMax)
    (i : Fin (optimalSubintervalCount ε xMin xMax hε hxMin hxMax + 1)) :
    clampedAlgPartition ε xMin xMax hε hxMin hxMax i =
      if (i : ℕ) < optimalSubintervalCount ε xMin xMax hε hxMin hxMax
        then algPartitionSeq ε xMin i else xMax := by rfl

/-- The initial point of `clampedAlgPartition` equals $x_{\min}$. -/
theorem clampedAlgPartition_zero {ε xMin xMax : ℝ}
    (hε : 0 < ε) (hxMin : -1 < xMin) (hxMax : xMin < xMax) :
    clampedAlgPartition ε xMin xMax hε hxMin hxMax 0 = xMin := by
  obtain ⟨hpos, _, _⟩ := optimalSubintervalCount_spec hε hxMin hxMax
  have h0 : (0 : ℕ) < optimalSubintervalCount ε xMin xMax hε hxMin hxMax := by omega
  simp [clampedAlgPartition_apply, h0]

/-- The final point of `clampedAlgPartition` equals $x_{\max}$. -/
theorem clampedAlgPartition_last {ε xMin xMax : ℝ}
    (hε : 0 < ε) (hxMin : -1 < xMin) (hxMax : xMin < xMax) :
    clampedAlgPartition ε xMin xMax hε hxMin hxMax
      (Fin.last (optimalSubintervalCount ε xMin xMax hε hxMin hxMax)) = xMax := by
  simp [clampedAlgPartition_apply]

/-- The clamped partition sequence is strictly increasing across all $M + 1$ indices. -/
theorem strictMono_clampedAlgPartition {ε xMin xMax : ℝ}
    (hε : 0 < ε) (hxMin : -1 < xMin) (hxMax : xMin < xMax) :
    StrictMono (clampedAlgPartition ε xMin xMax hε hxMin hxMax) := by
  obtain ⟨_, _, hlt⟩ := optimalSubintervalCount_spec hε hxMin hxMax
  intro i k hik
  have hik_val : (i : ℕ) < (k : ℕ) := Fin.lt_def.mp hik
  have hi_lt : (i : ℕ) < optimalSubintervalCount ε xMin xMax hε hxMin hxMax := by
    have hk_le := Nat.lt_succ_iff.mp k.isLt; omega
  rw [clampedAlgPartition_apply, clampedAlgPartition_apply]
  simp only [hi_lt, ↓reduceIte]
  split_ifs with hk_lt
  · exact strictMono_algPartitionSeq hε hxMin hik_val
  · exact hlt i hi_lt

/-- Every adjacent subinterval of `clampedAlgPartition` is contained in $[x_{\min}, x_{\max}]$. -/
theorem Icc_clampedAlgPartition_subset_Icc {ε xMin xMax : ℝ}
    (hε : 0 < ε) (hxMin : -1 < xMin) (hxMax : xMin < xMax)
    (j : Fin (optimalSubintervalCount ε xMin xMax hε hxMin hxMax)) :
    Set.Icc (clampedAlgPartition ε xMin xMax hε hxMin hxMax j.castSucc)
      (clampedAlgPartition ε xMin xMax hε hxMin hxMax j.succ) ⊆ Set.Icc xMin xMax := by
  have hmono := (strictMono_clampedAlgPartition hε hxMin hxMax).monotone
  exact Set.Icc_subset_Icc
    ((clampedAlgPartition_zero hε hxMin hxMax).symm.trans_le (hmono (Fin.zero_le _)))
    ((hmono (Fin.le_last _)).trans_eq (clampedAlgPartition_last hε hxMin hxMax))

/-- On each half-open subinterval $(z_j, z_{j+1}]$ of `clampedAlgPartition`, the subinterval
error `pairApproxError z_j x` is at most $\varepsilon$. -/
theorem pairApproxError_clampedAlgPartition_le {ε xMin xMax : ℝ}
    (hε : 0 < ε) (hxMin : -1 < xMin) (hxMax : xMin < xMax)
    (j : Fin (optimalSubintervalCount ε xMin xMax hε hxMin hxMax)) {x : ℝ}
    (hx : x ∈ Set.Ioc (clampedAlgPartition ε xMin xMax hε hxMin hxMax j.castSucc)
      (clampedAlgPartition ε xMin xMax hε hxMin hxMax j.succ)) :
    pairApproxError (clampedAlgPartition ε xMin xMax hε hxMin hxMax j.castSucc) x ≤ ε := by
  obtain ⟨_, hge, _⟩ := optimalSubintervalCount_spec hε hxMin hxMax
  have hzj : clampedAlgPartition ε xMin xMax hε hxMin hxMax j.castSucc =
      algPartitionSeq ε xMin j := by simp [clampedAlgPartition_apply, Fin.val_castSucc, j.isLt]
  have hsucc_le : clampedAlgPartition ε xMin xMax hε hxMin hxMax j.succ ≤
      algPartitionSeq ε xMin (j + 1) := by
    rw [clampedAlgPartition_apply]; split_ifs with hs_lt
    · simp [Fin.val_succ]
    · have hj_eq : (j : ℕ) + 1 = optimalSubintervalCount ε xMin xMax hε hxMin hxMax := by
        have h1 : ¬ ((j : ℕ) + 1 < optimalSubintervalCount ε xMin xMax hε hxMin hxMax) := by
          simpa [Fin.val_succ] using hs_lt
        have h2 := j.isLt; omega
      simpa [hj_eq] using hge
  have hx_gt : algPartitionSeq ε xMin j < x := hzj ▸ hx.1
  have hx_le : x ≤ algPartitionSeq ε xMin (j + 1) := hx.2.trans hsucc_le
  rw [hzj]
  exact ((strictMonoOn_pairApproxError (neg_one_lt_algPartitionSeq hε hxMin j)).monotoneOn
    hx_gt (lt_of_lt_of_le hx_gt hx_le) hx_le).trans_eq
    (pairApproxError_algPartitionSeq_succ hε hxMin j)

private lemma exists_mem_adjacent_Icc_of_monotone {L : ℕ} (hL : 1 ≤ L) {z : Fin (L + 1) → ℝ}
    (hz : Monotone z) {x : ℝ} (hx : x ∈ Set.Icc (z 0) (z (Fin.last L))) :
    ∃ j : Fin L, x ∈ Set.Icc (z j.castSucc) (z j.succ) := by
  induction L with
  | zero => omega
  | succ m ih =>
    rcases m with _ | n
    · exact ⟨⟨0, Nat.zero_lt_one⟩, hx⟩
    · let penult : Fin (n + 3) := (Fin.last (n + 1)).castSucc
      by_cases hx_left : x ≤ z penult
      · let zInit : Fin (n + 2) → ℝ := fun i ↦ z i.castSucc
        have hzInit : Monotone zInit := fun _ _ hab ↦ hz (Fin.castSucc_le_castSucc_iff.mpr hab)
        obtain ⟨j, hj⟩ := ih (Nat.succ_pos n) hzInit ⟨hx.1, hx_left⟩
        refine ⟨j.castSucc, ?_⟩
        have hsc : j.castSucc.succ = j.succ.castSucc := by
          ext; simp [Fin.val_succ, Fin.val_castSucc]
        rwa [hsc]
      · push Not at hx_left
        exact ⟨⟨n + 1, by omega⟩, hx_left.le, hx.2⟩

/-- For any strictly increasing sequence $z : \mathrm{Fin}(L + 1) \to \mathbb{R}$ ($L \ge 1$) with
$z_0 > -1$, the supporting hyperplane envelope achieves uniform error at most $\varepsilon$ across
$[z_0, z_L]$ if and only if `pairApproxError (z j.castSucc) (z j.succ) ≤ ε` holds on every
adjacent subinterval. -/
theorem forall_Icc_abs_log_sub_hyperplaneEnvelope_le_iff {L : ℕ} (hL : 1 ≤ L)
    {z : Fin (L + 1) → ℝ} (hz_mono : StrictMono z) (hz₀ : -1 < z 0) (ε : ℝ) :
    (∀ x ∈ Set.Icc (z 0) (z (Fin.last L)),
      |Real.log (1 + x) - hyperplaneEnvelope (Nat.succ_pos L) z x| ≤ ε) ↔
      ∀ j : Fin L, pairApproxError (z j.castSucc) (z j.succ) ≤ ε := by
  have hz_gt : ∀ k : Fin (L + 1), -1 < z k := fun k ↦
    lt_of_lt_of_le hz₀ (hz_mono.monotone (Fin.zero_le k))
  constructor
  · intro herr j
    have hlt : z j.castSucc < z j.succ :=
      hz_mono (Fin.lt_def.mpr (by simp [Fin.val_castSucc, Fin.val_succ]))
    obtain ⟨hx'_gt, hx'_lt⟩ := hyperplaneIntersectX_mem_Ioo (hz_gt j.castSucc) hlt
    have hx'_sub : hyperplaneIntersectX (z j.castSucc) (z j.succ) ∈
        Set.Icc (z j.castSucc) (z j.succ) := ⟨hx'_gt.le, hx'_lt.le⟩
    have hx'_all : hyperplaneIntersectX (z j.castSucc) (z j.succ) ∈
        Set.Icc (z 0) (z (Fin.last L)) :=
      ⟨(hz_mono.monotone (Fin.zero_le _)).trans hx'_sub.1,
        hx'_sub.2.trans (hz_mono.monotone (Fin.le_last _))⟩
    have hval := herr _ hx'_all
    rwa [hyperplaneEnvelope_eq_min_adjacent hz_mono hz₀ j hx'_sub,
      two_hyperplane_error_at_intersect (hz_gt j.castSucc) hlt] at hval
  · intro herr x hx
    obtain ⟨j, hj⟩ := exists_mem_adjacent_Icc_of_monotone hL hz_mono.monotone hx
    have hlt : z j.castSucc < z j.succ :=
      hz_mono (Fin.lt_def.mpr (by simp [Fin.val_castSucc, Fin.val_succ]))
    rw [hyperplaneEnvelope_eq_min_adjacent hz_mono hz₀ j hj]
    exact (abs_log_sub_min_logSupportingHyperplane_le (hz_gt j.castSucc) hlt hj).trans (herr j)

/-- The clamped algorithm partition achieves uniform supporting-hyperplane approximation error at
most $\varepsilon$ over the entire interval $[x_{\min}, x_{\max}]$. -/
theorem abs_log_sub_hyperplaneEnvelope_clampedAlgPartition_le {ε xMin xMax : ℝ}
    (hε : 0 < ε) (hxMin : -1 < xMin) (hxMax : xMin < xMax) :
    ∀ x ∈ Set.Icc xMin xMax,
      |Real.log (1 + x) - hyperplaneEnvelope
        (Nat.succ_pos (optimalSubintervalCount ε xMin xMax hε hxMin hxMax))
        (clampedAlgPartition ε xMin xMax hε hxMin hxMax) x| ≤ ε := by
  obtain ⟨hpos, _, _⟩ := optimalSubintervalCount_spec hε hxMin hxMax
  have hz₀ := hxMin.trans_eq (clampedAlgPartition_zero hε hxMin hxMax).symm
  have hiff := forall_Icc_abs_log_sub_hyperplaneEnvelope_le_iff hpos
    (strictMono_clampedAlgPartition hε hxMin hxMax) hz₀ ε
  rw [clampedAlgPartition_zero hε hxMin hxMax, clampedAlgPartition_last hε hxMin hxMax] at hiff
  refine hiff.mpr fun j ↦ ?_
  have hj_lt : j.castSucc < j.succ := Fin.lt_def.mpr (by simp [Fin.val_castSucc, Fin.val_succ])
  exact pairApproxError_clampedAlgPartition_le hε hxMin hxMax j
    ⟨strictMono_clampedAlgPartition hε hxMin hxMax hj_lt, le_rfl⟩

/-- The unclamped prefix `(fun i : Fin (M + 1) ↦ algPartitionSeq ε xMin i)` also achieves uniform
supporting-hyperplane approximation error at most $\varepsilon$ across $[x_{\min}, x_{\max}]$. -/
theorem abs_log_sub_hyperplaneEnvelope_algPartitionSeq_le {ε xMin xMax : ℝ}
    (hε : 0 < ε) (hxMin : -1 < xMin) (hxMax : xMin < xMax) :
    ∀ x ∈ Set.Icc xMin xMax,
      |Real.log (1 + x) - hyperplaneEnvelope
        (Nat.succ_pos (optimalSubintervalCount ε xMin xMax hε hxMin hxMax))
        (fun i : Fin (optimalSubintervalCount ε xMin xMax hε hxMin hxMax + 1) ↦
          algPartitionSeq ε xMin i) x| ≤ ε := by
  obtain ⟨hpos, hge, _⟩ := optimalSubintervalCount_spec hε hxMin hxMax
  let u : Fin (optimalSubintervalCount ε xMin xMax hε hxMin hxMax + 1) → ℝ :=
    fun i ↦ algPartitionSeq ε xMin i
  have hu_mono : StrictMono u := fun _ _ hab ↦
    strictMono_algPartitionSeq hε hxMin (Fin.lt_def.mp hab)
  have hall := (forall_Icc_abs_log_sub_hyperplaneEnvelope_le_iff hpos hu_mono
    (by simpa [u] using hxMin) ε).mpr fun j ↦ by
    simpa [u, Fin.val_castSucc, Fin.val_succ] using
      (pairApproxError_algPartitionSeq_succ hε hxMin j).le
  exact fun x hx ↦ hall x ⟨by simpa [u] using hx.1, hx.2.trans (by simpa [u] using hge)⟩

/-- Subinterval-error minimality: any strictly increasing endpoint-anchored partition
$x_{\min} = z_0 < z_1 < \dots < z_L = x_{\max}$ whose adjacent subinterval errors satisfy
`pairApproxError (z j.castSucc) (z j.succ) ≤ ε` must have at least
`optimalSubintervalCount ε xMin xMax hε hxMin hxMax` subintervals. -/
theorem optimalSubintervalCount_le_of_pairApproxError_le {ε xMin xMax : ℝ}
    (hε : 0 < ε) (hxMin : -1 < xMin) (hxMax : xMin < xMax) {L : ℕ} {z : Fin (L + 1) → ℝ}
    (hz_mono : StrictMono z) (hz₀ : z 0 = xMin) (hzL : z (Fin.last L) = xMax)
    (herr : ∀ j : Fin L, pairApproxError (z j.castSucc) (z j.succ) ≤ ε) :
    optimalSubintervalCount ε xMin xMax hε hxMin hxMax ≤ L := by
  have hz_gt : ∀ k : Fin (L + 1), -1 < z k := fun k ↦ by
    linarith [show xMin ≤ z k from hz₀ ▸ hz_mono.monotone (Fin.zero_le k)]
  have hdom : ∀ (k : ℕ) (hk : k ≤ L), z ⟨k, Nat.lt_succ_of_le hk⟩ ≤ algPartitionSeq ε xMin k := by
    intro k; induction k with
    | zero => intro _; change z 0 ≤ algPartitionSeq ε xMin 0; rw [hz₀, algPartitionSeq_zero]
    | succ k ih =>
      intro hk
      let j : Fin L := ⟨k, hk⟩
      have hcs : j.castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := rfl
      have hsc : j.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
      have hlt : z j.castSucc < z j.succ :=
        hz_mono (Fin.lt_def.mpr (by simp [Fin.val_castSucc, Fin.val_succ]))
      have hstep := (pairApproxError_le_iff_affine hε (hz_gt j.castSucc) hlt).mp (herr j)
      have hprev : z j.castSucc ≤ algPartitionSeq ε xMin k := hcs ▸ ih (Nat.le_of_succ_le hk)
      rw [← hsc, algPartitionSeq_succ]
      linarith [mul_le_mul_of_nonneg_left hprev
        (by linarith [optimalAlpha_pos hε] : 0 ≤ 1 + optimalAlpha ε)]
  exact (optimalSubintervalCount_le_iff hε hxMin hxMax L).mpr (hzL ▸ hdom L le_rfl)

/-- Uniform-envelope minimality over endpoint-anchored partitions: any strictly increasing
sequence $z : \mathrm{Fin}(L + 1) \to \mathbb{R}$ anchored at $z_0 = x_{\min}$ and
$z_L = x_{\max}$ whose supporting hyperplane envelope approximates $\log(1 + x)$ within
$\varepsilon$ on $[x_{\min}, x_{\max}]$ satisfies
`optimalSubintervalCount ε xMin xMax hε hxMin hxMax ≤ L`. -/
theorem optimalSubintervalCount_le_of_anchored_partition {ε xMin xMax : ℝ}
    (hε : 0 < ε) (hxMin : -1 < xMin) (hxMax : xMin < xMax) {L : ℕ} {z : Fin (L + 1) → ℝ}
    (hz_mono : StrictMono z) (hz₀ : z 0 = xMin) (hzL : z (Fin.last L) = xMax)
    (herr : ∀ x ∈ Set.Icc xMin xMax,
      |Real.log (1 + x) - hyperplaneEnvelope (Nat.succ_pos L) z x| ≤ ε) :
    optimalSubintervalCount ε xMin xMax hε hxMin hxMax ≤ L := by
  have hL : 1 ≤ L := by
    by_contra hlt; have h0 : L = 0 := by omega
    subst h0; linarith [hz₀.symm.trans hzL]
  have herr_Icc : ∀ x ∈ Set.Icc (z 0) (z (Fin.last L)),
      |Real.log (1 + x) - hyperplaneEnvelope (Nat.succ_pos L) z x| ≤ ε := by
    simpa [hz₀, hzL] using herr
  exact optimalSubintervalCount_le_of_pairApproxError_le hε hxMin hxMax hz_mono hz₀ hzL
    ((forall_Icc_abs_log_sub_hyperplaneEnvelope_le_iff hL hz_mono (hz₀ ▸ hxMin) ε).mp herr_Icc)

/-! ### Statement discrepancy witnesses on $[x_{\min}, x_{\max}] = [0, 2]$ -/

/-- Exact tolerance $\varepsilon_0 = 2 \log 2 - \log(2 \log 2) - 1$ corresponding to unit step
multiplier $\alpha^*(\varepsilon_0) = 1$. -/
noncomputable def counterexampleEpsilon : ℝ := 2 * Real.log 2 - Real.log (2 * Real.log 2) - 1

lemma counterexampleEpsilon_def :
    counterexampleEpsilon = 2 * Real.log 2 - Real.log (2 * Real.log 2) - 1 := by rfl

/-- The benchmark tolerance `counterexampleEpsilon` is strictly positive. -/
theorem counterexampleEpsilon_pos : 0 < counterexampleEpsilon := by
  have h2log2 : 1 < 2 * Real.log 2 := by linarith [log_two_bounds.1]
  simpa [counterexampleEpsilon_def, logResidual] using
    logResidual_pos_of_ne_one (by linarith : (0 : ℝ) < 2 * Real.log 2) (ne_of_gt h2log2)

/-- At `counterexampleEpsilon`, the unique auxiliary parameter `optimalBeta` equals $2 \log 2$. -/
theorem optimalBeta_counterexampleEpsilon : optimalBeta counterexampleEpsilon = 2 * Real.log 2 :=
  (optimalBeta_eq_iff counterexampleEpsilon_pos (by linarith [log_two_bounds.1])).mpr rfl

/-- At `counterexampleEpsilon`, the unique step multiplier `optimalAlpha` equals $1$. -/
theorem optimalAlpha_counterexampleEpsilon : optimalAlpha counterexampleEpsilon = 1 := by
  refine (optimalAlpha_eq_iff counterexampleEpsilon_pos one_pos).mpr ?_
  rw [optimalBeta_counterexampleEpsilon]; norm_num

private lemma logResidual_log_two_eq_counterexampleEpsilon :
    logResidual (Real.log 2) = counterexampleEpsilon := by
  unfold logResidual counterexampleEpsilon
  rw [Real.log_mul two_ne_zero (by linarith [log_two_bounds.1])]; ring

/-- **Terminal-node overshoot witness**: on $[x_{\min}, x_{\max}] = [0, 2]$ with
`counterexampleEpsilon > 0` (satisfying $-1 < x_{\min}$, $x_{\min} \le 0 \le x_{\max}$, and
$x_{\min} < x_{\max}$), the algorithm requires `2` subintervals (`3` supporting hyperplanes) and
produces `algPartitionSeq counterexampleEpsilon 0 2 = 3 > 2`, so the final unclamped subinterval
$[x_1, x_2] = [1, 3]$ is not contained in $[0, 2]$. -/
theorem algPartitionSeq_overshoot_counterexample :
    optimalSubintervalCount counterexampleEpsilon 0 2
        counterexampleEpsilon_pos neg_one_lt_zero zero_lt_two = 2 ∧
      algPartitionSeq counterexampleEpsilon 0 2 = 3 ∧
      ¬ (Set.Icc (algPartitionSeq counterexampleEpsilon 0 1)
          (algPartitionSeq counterexampleEpsilon 0 2) ⊆ Set.Icc (0 : ℝ) 2) := by
  have hseq1 : algPartitionSeq counterexampleEpsilon 0 1 = 1 := by
    rw [algPartitionSeq_eq_geom, optimalAlpha_counterexampleEpsilon]; norm_num
  have hseq2 : algPartitionSeq counterexampleEpsilon 0 2 = 3 := by
    rw [algPartitionSeq_eq_geom, optimalAlpha_counterexampleEpsilon]; norm_num
  refine ⟨(optimalSubintervalCount_eq_iff _ _ _ 2).mpr ⟨by decide, ?_, by linarith [hseq2]⟩,
    hseq2, fun hsub ↦ ?_⟩
  · change algPartitionSeq counterexampleEpsilon 0 1 < 2; linarith [hseq1]
  · rw [hseq1, hseq2] at hsub
    linarith [(hsub ⟨by norm_num, le_rfl⟩).2]

/-- **Unanchored two-hyperplane witness**: on $[0, 2]$ with tolerance `counterexampleEpsilon`,
every endpoint-anchored strictly increasing partition with uniform error at most
`counterexampleEpsilon` requires $L \ge 2$ (`3` or more supporting hyperplanes), whereas the
two-point interior tangency tuple `![1 / 4, 3 / 2]` achieves uniform error at most
`counterexampleEpsilon` across $[0, 2]$ using only `2` supporting hyperplanes. -/
theorem unanchored_two_hyperplanes_counterexample :
    (∀ (L : ℕ) (z : Fin (L + 1) → ℝ),
      StrictMono z → z 0 = 0 → z (Fin.last L) = 2 →
      (∀ x ∈ Set.Icc (0 : ℝ) 2,
        |Real.log (1 + x) - hyperplaneEnvelope (Nat.succ_pos L) z x| ≤ counterexampleEpsilon) →
      2 ≤ L) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 2,
      |Real.log (1 + x) - hyperplaneEnvelope Nat.zero_lt_two (![(1 : ℝ) / 4, 3 / 2]) x| ≤
        counterexampleEpsilon) := by
  refine ⟨fun L z hz_mono hz₀ hzL herr ↦ ?_, fun x hx ↦ ?_⟩
  · have hcount := algPartitionSeq_overshoot_counterexample.1
    have hle := optimalSubintervalCount_le_of_anchored_partition
      counterexampleEpsilon_pos neg_one_lt_zero zero_lt_two hz_mono hz₀ hzL herr
    omega
  · have henv : hyperplaneEnvelope Nat.zero_lt_two (![(1 : ℝ) / 4, 3 / 2]) x =
        min (logSupportingHyperplane (1 / 4) x) (logSupportingHyperplane (3 / 2) x) := by
      refine le_antisymm (le_min
        (hyperplaneEnvelope_le_logSupportingHyperplane Nat.zero_lt_two _ 0 x)
        (hyperplaneEnvelope_le_logSupportingHyperplane Nat.zero_lt_two _ 1 x)) ?_
      rw [hyperplaneEnvelope_apply]; refine Finset.le_inf' _ _ fun l _ ↦ ?_
      fin_cases l
      · exact min_le_left _ _
      · exact min_le_right _ _
    rw [henv]
    have hx_gt : -1 < x := by linarith [hx.1]
    have h14_gt : (-1 : ℝ) < 1 / 4 := by norm_num
    have h32_gt : (-1 : ℝ) < 3 / 2 := by norm_num
    have hmin_ge := le_min (log_one_add_le_logSupportingHyperplane h14_gt hx_gt)
      (log_one_add_le_logSupportingHyperplane h32_gt hx_gt)
    by_cases h1 : x ≤ 1 / 4
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmin_ge)]
      refine ((sub_le_sub_right (min_le_left _ _) _).trans_eq
        (logSupportingHyperplane_sub_log_eq_logResidual h14_gt hx_gt)).trans ?_
      rw [← logResidual_log_two_eq_counterexampleEpsilon]
      refine strictAntiOn_logResidual_Ioc.antitoneOn
        ⟨by linarith [log_two_bounds.1], by linarith [log_two_bounds.2]⟩
        ⟨div_pos (by linarith) (by norm_num), (div_le_one (by norm_num)).mpr (by linarith)⟩ ?_
      have hge : (4 : ℝ) / 5 ≤ (1 + x) / (1 + 1 / 4) :=
        (le_div_iff₀ (by norm_num)).mpr (by linarith [hx.1])
      linarith [log_two_bounds.2]
    · push Not at h1
      by_cases h2 : x ≤ 3 / 2
      · have herr_mid : pairApproxError (1 / 4) (3 / 2) = counterexampleEpsilon := by
          refine (pairApproxError_eq_iff_affine counterexampleEpsilon_pos h14_gt
            (by norm_num)).mpr ?_
          rw [optimalAlpha_counterexampleEpsilon]; norm_num
        exact (abs_log_sub_min_logSupportingHyperplane_le h14_gt (by norm_num) ⟨h1.le, h2⟩).trans_eq
          herr_mid
      · push Not at h2
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmin_ge)]
        refine ((sub_le_sub_right (min_le_right _ _) _).trans_eq
          (logSupportingHyperplane_sub_log_eq_logResidual h32_gt hx_gt)).trans ?_
        refine strictMonoOn_logResidual_Ici.monotoneOn
          ((one_le_div (by norm_num)).mpr (by linarith))
          (Set.mem_Ici.mpr (by linarith [log_two_bounds.1])) ?_
        have hle : (1 + x) / (1 + 3 / 2) ≤ (6 : ℝ) / 5 :=
          (div_le_iff₀ (by norm_num)).mpr (by linarith [hx.2])
        linarith [log_two_bounds.1]

end Papers.arxiv_2202_03858
