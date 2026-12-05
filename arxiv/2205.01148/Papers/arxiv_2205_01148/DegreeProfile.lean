module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran R. Bhutani, Ravi Kalpathy, Hosam
   Mahmoud, "Random multi-hooking networks", arXiv:2205.01148 (v1),
   https://arxiv.org/abs/2205.01148v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01148.HarmonicAsymptotics
public import Papers.arxiv_2205_01148.RandomHookingModel

/-!
# Degree Profile of Multi-Hooking Networks

This module formalizes Section 4 of Bhutani, Kalpathy, and Mahmoud,
*Random multi-hooking networks* (`arXiv:2205.01148v1`) under standard Lean axioms:

* the closed-form solution `linear_recurrence_eq_sum_Icc` to the first-order linear recurrence
  $y_n = g_n y_{n-1} + h_n$;
* Section 4.1 (`\label{Theo:deg}`, Remarks 4.1--4.3): exact closed-form expectation and
  Cesàro asymptotic expansion $\frac{h^* a}{(1 - a)(\tau_0 - 1) + a b} (n - j) + o(n - j) + O(1)$
  for the degree of a tracked birth-cohort node, the $a = 0$ sublinear specialization, the three
  positive-$a$ growth phases (early, attenuated linear, and late), and the complete four-phase
  analysis for recursive trees grown from $K_2$ (`k2Seed`);
* Section 4.2 (Theorem 4.2 and Remark 4.4): exact formula and universal asymptotic limit
  $\frac{2 \eta}{\tau_0 - 1}$ for the expected degree of a uniformly chosen vertex in $G_n$,
  compared against the initial seed average degree $\frac{2 \eta}{\tau_0}$;
* Section 4.3 (`\label{Sec:smallestdegree}`, Remarks 4.5--4.8): the
  4-case single-latch transition table, the exact expected count of smallest-degree vertices,
  the auxiliary sequences $c_n$ (`minDegCoeffSeq`) and $r_n$ (`minDegRemSeq`) with contraction
  bound $|c_n - 1 / \tau_0| \le 1 / \tau_n$, universal convergence of the expected proportion
  $\mathbb{E}[X_n / \tau_n] \to (X_0 - \mathbb{I}_{A_0}) / \tau_0$, hook-degree specializations,
  deterministic disappearance when $X_0 = 1$ and $\deg(h) = d^*$, and exact step-by-step
  evaluation for the take-all building sequence (`takeAllSeq`).

## Main declarations

* `linear_recurrence_eq_sum_Icc`: closed-form solution for $y_n = g_n y_{n-1} + h_n$.
* `expected_cohortVert_deg_eq`, `isLittleO_expected_cohortVert_deg_moving`,
  `exists_expected_cohortVert_deg_decomp`, `isLittleO_expected_cohortVert_deg_fixed`:
  exact and asymptotic node-degree evolution.
* `isEquivalent_expected_cohortVert_deg_early`,
  `isEquivalent_expected_cohortVert_deg_attenuated`,
  `isLittleO_expected_cohortVert_deg_late`: positive-$a$ age-phase regimes.
* `expected_cohortVert_deg_k2Seed_eq`, `isEquivalent_expected_cohortVert_deg_k2Seed_fixed`,
  `isEquivalent_expected_cohortVert_deg_k2Seed_early`,
  `tendsto_expected_cohortVert_deg_k2Seed_proportional`,
  `tendsto_expected_cohortVert_deg_k2Seed_late`: exact harmonic formula and four phase regimes
  for recursive trees grown from `k2Seed`.
* `expected_randomNode_deg_eq`, `tendsto_expected_randomNode_deg`,
  `seed_avg_degree_eq`, `seed_avg_degree_lt_limit`: overall average degree.
* `degCount_minDeg_hookStep_singleton`, `expected_minDeg_count_eq`, `minDegCoeffSeq`,
  `abs_minDegCoeffSeq_sub_inv_le`, `tendsto_minDegCoeffSeq`, `minDegRemSeq`,
  `tendsto_minDegRemSeq`, `tendsto_expected_minDeg_proportion`: smallest-degree vertex count and
  asymptotic proportion.
* `degCount_minDeg_hookingGraph_eq_zero`, `expected_minDeg_proportion_takeAllSeq_eq_of_one_le`:
  deterministic disappearance and take-all exact proportion.

## Source correspondence

* Section 4.1: `expected_cohortVert_deg_eq_of_le_hookingOrder`,
  `expected_cohortVert_deg_eq`, `isLittleO_expected_cohortVert_deg_moving`,
  `exists_expected_cohortVert_deg_decomp`, `isLittleO_expected_cohortVert_deg_fixed`.
* Section 4.1, Remark 4.1: `isLittleO_expected_cohortVert_deg_fixed_of_zero`,
  `isLittleO_expected_cohortVert_deg_moving_of_zero`.
* Section 4.1, Remark 4.2: `isEquivalent_expected_cohortVert_deg_early`,
  `isEquivalent_expected_cohortVert_deg_attenuated`, `isLittleO_expected_cohortVert_deg_late`.
* Section 4.1, Remark 4.3: `expected_cohortVert_deg_k2Seed_eq`,
  `isEquivalent_expected_cohortVert_deg_k2Seed_fixed`,
  `isEquivalent_expected_cohortVert_deg_k2Seed_early`,
  `tendsto_expected_cohortVert_deg_k2Seed_proportional`,
  `tendsto_expected_cohortVert_deg_k2Seed_late`, `k2CohortNode`, `isEquivalent_natDiv_two`,
  `tendsto_expected_cohortVert_deg_k2Seed_div_two`,
  `not_isEquivalent_expected_cohortVert_deg_k2Seed_div_two`.
* Section 4.2 (Theorem 4.2 and Remark 4.4): `expected_randomNode_deg_eq`,
  `tendsto_expected_randomNode_deg`, `seed_avg_degree_eq`, `expected_randomNode_deg_zero`,
  `seed_avg_degree_lt_limit`, `seed_avg_degree_lt_limit_of_connected`.
* Section 4.3: `degCount_minDeg_hookStep_singleton`,
  `linear_recurrence_eq_sum_Icc`, `expected_minDeg_count_eq`, `minDegCoeffSeq`,
  `minDegCoeffSeq_succ`, `abs_minDegCoeffSeq_sub_inv_le`, `tendsto_minDegCoeffSeq`,
  `minDegRemSeq`, `tendsto_minDegRemSeq`, `expected_minDeg_proportion_eq`,
  `tendsto_expected_minDeg_proportion`.
* Section 4.3, Remarks 4.5--4.8: `tendsto_expected_minDeg_proportion_of_ne`,
  `tendsto_expected_minDeg_proportion_of_eq`, `minDeg_limit_lt_seed_proportion_of_eq`,
  `tendsto_expected_minDeg_proportion_eq_zero_of_unique`,
  `degCount_minDeg_hookingGraph_eq_zero`, `expected_minDeg_proportion_takeAllSeq_eq_of_one_le`,
  `expected_minDeg_proportion_takeAllSeq_zero_eq_iff`,
  `expected_minDeg_proportion_takeAllSeq_k2Seed_zero_ne`.

## Formalization Notes

* Section 4.1, Remark 4.3 (line 470): in the proportional birth-step regime $j(n) \sim \rho n$
  ($0 < \rho < 1$) for recursive trees grown from $K_2$ (`k2Seed`) with $k_n = 1$,
  $\mathbb{E}[X_{j(n):n}] = H_{n+1} - H_{j(n)+1} + 1$ converges to $\ln(1 / \rho) + 1$ rather
  than $\ln(1 / \rho)$ (`tendsto_expected_cohortVert_deg_k2Seed_proportional`). For $j(n) = n / 2$
  ($\rho = 1 / 2$), $\mathbb{E}[X_{j(n):n}] \to \ln 2 + 1 \ne \ln 2$ and is not asymptotically
  equivalent to $\ln(1 / (1 / 2))$ (`tendsto_expected_cohortVert_deg_k2Seed_div_two`,
  `not_isEquivalent_expected_cohortVert_deg_k2Seed_div_two`).
* Section 4.3, Remark 4.8 (line 686): under the take-all sequence `takeAllSeq`, the identity
  $\mathbb{E}[X_n / \tau_n] = (X_0 - \mathbb{I}_{A_0}) / \tau_0$ holds for every $n \ge 1$
  (`expected_minDeg_proportion_takeAllSeq_eq_of_one_le`), whereas at $n = 0$ we have
  $\mathbb{E}[X_0 / \tau_0] = X_0 / \tau_0$, which equals $(X_0 - \mathbb{I}_{A_0}) / \tau_0$
  if and only if $\deg_{G_0}(h) \ne d^*$ (`expected_minDeg_proportion_takeAllSeq_zero_eq_iff`);
  on `k2Seed` at $n = 0$, the actual proportion is $1$ whereas $(X_0 - \mathbb{I}_{A_0}) / \tau_0$
  equals $1 / 2$ (`expected_minDeg_proportion_takeAllSeq_k2Seed_zero_ne`).
-/

public section

open Filter Finset Set MeasureTheory ProbabilityTheory Asymptotics
open scoped Topology Graph

namespace Papers.arxiv_2205_01148

universe u v

/-! ### Standard first-order linear recurrence solver -/

/-- Closed-form solution to the first-order non-autonomous linear recurrence
`y n = g n * y (n - 1) + h n` (`1 ≤ n`) in terms of prefix products over `Finset.Icc`. -/
theorem linear_recurrence_eq_sum_Icc {y g h : ℕ → ℝ}
    (hy : ∀ n, 1 ≤ n → y n = g n * y (n - 1) + h n) (n : ℕ) :
    y n =
      (∑ i ∈ Finset.Icc 1 n, h i * ∏ j ∈ Finset.Icc (i + 1) n, g j) +
        y 0 * ∏ j ∈ Finset.Icc 1 n, g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hy (n + 1) (Nat.le_add_left 1 n), Nat.add_sub_cancel, ih,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 n),
      Finset.prod_Icc_succ_top (Nat.le_add_left 1 n)]
    have htop : ∏ j ∈ Finset.Icc (n + 1 + 1) (n + 1), g j = 1 := by
      have hempty : Finset.Icc (n + 1 + 1) (n + 1) = ∅ :=
        Finset.Icc_eq_empty_of_lt (by omega)
      rw [hempty, Finset.prod_empty]
    have hsum :
        ∑ i ∈ Finset.Icc 1 n, h i * ∏ j ∈ Finset.Icc (i + 1) (n + 1), g j =
          g (n + 1) * ∑ i ∈ Finset.Icc 1 n, h i * ∏ j ∈ Finset.Icc (i + 1) n, g j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i + 1 ≤ n + 1 := Nat.add_le_add_right (Finset.mem_Icc.mp hi).2 1
      rw [Finset.prod_Icc_succ_top hi_le]
      ring
    rw [htop, hsum]
    ring

/-! ### Evolution of the degree of a specific birth-cohort node -/

section NodeDegreeEvolution

private lemma degree_le_two_mul_ncard_edgeSet {α₀ : Type u} {β₀ : Type v}
    {G₀ : Graph α₀ β₀} (hE₀ : E(G₀).Finite) (u : α₀) :
    G₀.degree u ≤ 2 * E(G₀).ncard := by
  have : Finite E(G₀) := hE₀
  have hinc : (G₀.incidenceSet u).ncard ≤ E(G₀).ncard :=
    Set.ncard_le_ncard (G₀.incidenceSet_subset_edgeSet u) hE₀
  have hloop : (G₀.loopSet u).ncard ≤ E(G₀).ncard :=
    Set.ncard_le_ncard
      ((G₀.loopSet_subset_incidenceSet u).trans (G₀.incidenceSet_subset_edgeSet u)) hE₀
  rw [G₀.degree_eq_ncard_add_ncard_of_finite u]
  omega

private lemma isBigO_seedVert_deg_one {α₀ : Type u} {β₀ : Type v}
    {G₀ : Graph α₀ β₀} {h : α₀} {k : ℕ → ℕ} {j : ℕ → ℕ}
    (hE₀ : E(G₀).Finite) (w : ∀ n, CohortNode G₀ h k (j n)) :
    (fun n ↦ (G₀.degree (w n).seedVert : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨(2 * E(G₀).ncard : ℝ), Filter.Eventually.of_forall fun n ↦ ?_⟩
  have hle : (G₀.degree (w n).seedVert : ℝ) ≤ (2 * E(G₀).ncard : ℝ) := by
    exact_mod_cast degree_le_two_mul_ncard_edgeSet hE₀ (w n).seedVert
  have hnn : (0 : ℝ) ≤ (G₀.degree (w n).seedVert : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, abs_one, mul_one]
  exact hle

private lemma eventually_le_of_isLittleO_nat {j : ℕ → ℕ}
    (hj : (fun n : ℕ ↦ (j n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ))) :
    ∀ᶠ n in atTop, j n ≤ n := by
  filter_upwards [isLittleO_iff.mp hj zero_lt_one] with n hn
  have hj_nn : (0 : ℝ) ≤ (j n : ℝ) := Nat.cast_nonneg _
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hj_nn, abs_of_nonneg hn_nn, one_mul] at hn
  exact Nat.cast_le.mp hn

private lemma eventually_le_of_isEquivalent_mul {j : ℕ → ℕ} {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hj : (fun n : ℕ ↦ (j n : ℝ)) ~[atTop] (fun n : ℕ ↦ ρ * (n : ℝ))) :
    ∀ᶠ n in atTop, j n ≤ n := by
  have hε : 0 < (1 - ρ) / ρ := div_pos (sub_pos.mpr hρ_lt) hρ_pos
  filter_upwards [isLittleO_iff.mp hj hε] with n hn
  have hρn : 0 ≤ ρ * (n : ℝ) := mul_nonneg hρ_pos.le (Nat.cast_nonneg n)
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hρn] at hn
  have hmul : ((1 - ρ) / ρ) * (ρ * (n : ℝ)) = (1 - ρ) * (n : ℝ) := by
    field_simp [hρ_pos.ne']
  rw [hmul] at hn
  have hle : (j n : ℝ) ≤ (n : ℝ) := by linarith [(abs_le.mp hn).2]
  exact Nat.cast_le.mp hle

private lemma isBigO_sub_nat_of_eventually_le {j : ℕ → ℕ} (hj : ∀ᶠ n in atTop, j n ≤ n) :
    (fun n : ℕ ↦ (n : ℝ) - (j n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [hj] with n hjn
  have hj_le : (j n : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hjn
  have hj_nn : 0 ≤ (j n : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg (Nat.cast_nonneg n), one_mul]
  linarith

private lemma isLittleO_one_natCast :
    (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
  (isLittleO_one_left_iff ℝ).mpr
    (tendsto_norm_atTop_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

variable {α₀ : Type u} {β₀ : Type v}
variable {G₀ : Graph α₀ β₀} {h : α₀} {k : ℕ → ℕ} {a b : ℝ}

/-- Exact expected multigraph degree of a birth-cohort node `w` born at step `j ≤ n` under the
stepwise latch-feasibility condition `∀ m, k m ≤ hookingOrder V(G₀).ncard k m`. -/
theorem expected_cohortVert_deg_eq_of_le_hookingOrder {j n : ℕ}
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (hh : h ∈ V(G₀))
    (horder : ∀ m, k m ≤ hookingOrder V(G₀).ncard k m)
    (hj : j ≤ n) (w : CohortNode G₀ h k j) :
    ∫ s, ((stateGraph s).degree (cohortVert s hj w) : ℝ) ∂(hookingMeasure G₀ h k n) =
      (G₀.degree w.seedVert : ℝ) +
        (G₀.degree h : ℝ) *
          ∑ i ∈ Finset.Ico j n, (k i : ℝ) / (hookingOrder V(G₀).ncard k i : ℝ) := by
  induction n, hj using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
    exact integral_cohortVert_deg_self hV₀ hh horder w
  | succ m hjm ih =>
    rw [integral_cohortVert_deg_succ hV₀ hE₀ hh horder hjm w, ih, Finset.sum_Ico_succ_top hjm]
    ring

/-- Exact expected multigraph degree of a birth-cohort node `w` born at step `j ≤ n` for any
building sequence `k`. -/
theorem expected_cohortVert_deg_eq {j n : ℕ}
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (hh : h ∈ V(G₀))
    (hk : IsBuildingSequence V(G₀).ncard k a b)
    (hj : j ≤ n) (w : CohortNode G₀ h k j) :
    ∫ s, ((stateGraph s).degree (cohortVert s hj w) : ℝ) ∂(hookingMeasure G₀ h k n) =
      (G₀.degree w.seedVert : ℝ) +
        (G₀.degree h : ℝ) *
          ∑ i ∈ Finset.Ico j n, (k i : ℝ) / (hookingOrder V(G₀).ncard k i : ℝ) :=
  expected_cohortVert_deg_eq_of_le_hookingOrder hV₀ hE₀ hh hk.le_hookingOrder hj w

/-- Moving birth-step Cesàro `IsLittleO` expansion for the expected degree of a tracked
birth-cohort node after subtracting its initial seed degree. -/
theorem isLittleO_expected_cohortVert_deg_moving
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (hh : h ∈ V(G₀))
    (hk : IsBuildingSequence V(G₀).ncard k a b)
    {j : ℕ → ℕ} (hj : ∀ᶠ n in atTop, j n ≤ n) (w : ∀ n, CohortNode G₀ h k (j n)) :
    (fun n ↦ (if hjn : j n ≤ n then
        ∫ s, ((stateGraph s).degree (cohortVert s hjn (w n)) : ℝ)
          ∂(hookingMeasure G₀ h k n) else 0) -
      (G₀.degree (w n).seedVert : ℝ) -
      ((G₀.degree h : ℝ) * a / ((1 - a) * ((V(G₀).ncard : ℝ) - 1) + a * b)) *
        ((n : ℝ) - (j n : ℝ))) =o[atTop] (fun n ↦ (n : ℝ) - (j n : ℝ)) := by
  have hcesaro :=
    (hk.isLittleO_sum_Ico_seq_div_hookingOrder hj).const_mul_left (G₀.degree h : ℝ)
  refine hcesaro.congr' ?_ EventuallyEq.rfl
  filter_upwards [hj] with n hjn
  simp only [hjn, ↓reduceDIte]
  rw [expected_cohortVert_deg_eq hV₀ hE₀ hh hk hjn (w n)]
  ring

/-- Asymptotic decomposition of the expected degree of a moving birth-cohort node into the linear
age main term, an `o(n - j n)` Cesàro remainder, and an `O(1)` initial-degree term. -/
theorem exists_expected_cohortVert_deg_decomp
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (hh : h ∈ V(G₀))
    (hk : IsBuildingSequence V(G₀).ncard k a b)
    {j : ℕ → ℕ} (hj : ∀ᶠ n in atTop, j n ≤ n) (w : ∀ n, CohortNode G₀ h k (j n)) :
    ∃ r c : ℕ → ℝ,
      r =o[atTop] (fun n ↦ (n : ℝ) - (j n : ℝ)) ∧
      c =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ n (hjn : j n ≤ n),
        ∫ s, ((stateGraph s).degree (cohortVert s hjn (w n)) : ℝ)
            ∂(hookingMeasure G₀ h k n) =
          ((G₀.degree h : ℝ) * a / ((1 - a) * ((V(G₀).ncard : ℝ) - 1) + a * b)) *
            ((n : ℝ) - (j n : ℝ)) + r n + c n := by
  refine ⟨fun n ↦ (G₀.degree h : ℝ) *
      ((∑ i ∈ Finset.Ico (j n) n, (k i : ℝ) / (hookingOrder V(G₀).ncard k i : ℝ)) -
        (a / ((1 - a) * ((V(G₀).ncard : ℝ) - 1) + a * b)) * ((n : ℝ) - (j n : ℝ))),
    fun n ↦ (G₀.degree (w n).seedVert : ℝ),
    (hk.isLittleO_sum_Ico_seq_div_hookingOrder hj).const_mul_left (G₀.degree h : ℝ),
    isBigO_seedVert_deg_one hE₀ w, fun n hjn ↦ ?_⟩
  rw [expected_cohortVert_deg_eq hV₀ hE₀ hh hk hjn (w n)]
  ring

/-- Fixed birth-step asymptotic expansion for the expected degree of a node born at step `j`,
absorbing its constant initial seed degree into the `o(n - j)` error term. -/
theorem isLittleO_expected_cohortVert_deg_fixed
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (hh : h ∈ V(G₀))
    (hk : IsBuildingSequence V(G₀).ncard k a b) (j : ℕ) (w : CohortNode G₀ h k j) :
    (fun n ↦ (if hjn : j ≤ n then
        ∫ s, ((stateGraph s).degree (cohortVert s hjn w) : ℝ)
          ∂(hookingMeasure G₀ h k n) else 0) -
      ((G₀.degree h : ℝ) * a / ((1 - a) * ((V(G₀).ncard : ℝ) - 1) + a * b)) *
        ((n : ℝ) - (j : ℝ))) =o[atTop] (fun n ↦ (n : ℝ) - (j : ℝ)) := by
  have hmov := isLittleO_expected_cohortVert_deg_moving hV₀ hE₀ hh hk
    (j := fun _ ↦ j) (eventually_ge_atTop j) (fun _ ↦ w)
  have hsub_top : Tendsto (fun n : ℕ ↦ (n : ℝ) - (j : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-(j : ℝ)) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hone : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) - (j : ℝ)) :=
    (isLittleO_one_left_iff ℝ).mpr (tendsto_norm_atTop_atTop.comp hsub_top)
  have hconst : (fun _ : ℕ ↦ (G₀.degree w.seedVert : ℝ)) =o[atTop]
      (fun n ↦ (n : ℝ) - (j : ℝ)) := by
    simpa using hone.const_mul_left (G₀.degree w.seedVert : ℝ)
  refine (hmov.add hconst).congr' ?_ EventuallyEq.rfl
  exact Filter.Eventually.of_forall fun n ↦ by ring

/-- Sublinear expected-degree growth `o(n - j)` for a fixed birth-step node when `a = 0`. -/
theorem isLittleO_expected_cohortVert_deg_fixed_of_zero
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (hh : h ∈ V(G₀))
    (hk : IsBuildingSequence V(G₀).ncard k 0 b) (j : ℕ) (w : CohortNode G₀ h k j) :
    (fun n ↦ if hjn : j ≤ n then
        ∫ s, ((stateGraph s).degree (cohortVert s hjn w) : ℝ)
          ∂(hookingMeasure G₀ h k n) else 0) =o[atTop] (fun n ↦ (n : ℝ) - (j : ℝ)) := by
  simpa using isLittleO_expected_cohortVert_deg_fixed hV₀ hE₀ hh hk j w

/-- Sublinear expected-degree increment `o(n - j n)` above the initial seed degree for a moving
birth-cohort node when `a = 0`. -/
theorem isLittleO_expected_cohortVert_deg_moving_of_zero
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (hh : h ∈ V(G₀))
    (hk : IsBuildingSequence V(G₀).ncard k 0 b)
    {j : ℕ → ℕ} (hj : ∀ᶠ n in atTop, j n ≤ n) (w : ∀ n, CohortNode G₀ h k (j n)) :
    (fun n ↦ (if hjn : j n ≤ n then
        ∫ s, ((stateGraph s).degree (cohortVert s hjn (w n)) : ℝ)
          ∂(hookingMeasure G₀ h k n) else 0) -
      (G₀.degree (w n).seedVert : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) - (j n : ℝ)) := by
  simpa using isLittleO_expected_cohortVert_deg_moving hV₀ hE₀ hh hk hj w

/-- Early-phase linear growth when `0 < a` and `j n = o(n)`: the expected degree is asymptotically
equivalent to `((G₀.degree h) * a / ((1 - a) * (τ₀ - 1) + a * b)) * n`. -/
theorem isEquivalent_expected_cohortVert_deg_early
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected)
    (hh : h ∈ V(G₀)) (hk : IsBuildingSequence V(G₀).ncard k a b) (ha : 0 < a)
    {j : ℕ → ℕ} (hj_o : (fun n ↦ (j n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ)))
    (w : ∀ n, CohortNode G₀ h k (j n)) :
    (fun n ↦ if hjn : j n ≤ n then
        ∫ s, ((stateGraph s).degree (cohortVert s hjn (w n)) : ℝ)
          ∂(hookingMeasure G₀ h k n) else 0) ~[atTop]
      (fun n ↦ ((G₀.degree h : ℝ) * a /
          ((1 - a) * ((V(G₀).ncard : ℝ) - 1) + a * b)) * (n : ℝ)) := by
  set C : ℝ := (G₀.degree h : ℝ) * a / ((1 - a) * ((V(G₀).ncard : ℝ) - 1) + a * b)
  have hh_pos : 1 ≤ G₀.degree h :=
    one_le_degree_of_connected hG₀ hk.two_le_seed hV₀ hE₀ hh
  have hC_pos : 0 < C := div_pos (mul_pos (by exact_mod_cast hh_pos) ha) hk.denom_pos
  have hj_le : ∀ᶠ n in atTop, j n ≤ n := eventually_le_of_isLittleO_nat hj_o
  have h1 := (isLittleO_expected_cohortVert_deg_moving hV₀ hE₀ hh hk hj_le w).trans_isBigO
    (isBigO_sub_nat_of_eventually_le hj_le)
  have h2 := (isBigO_seedVert_deg_one hE₀ w).trans_isLittleO isLittleO_one_natCast
  have h3 := hj_o.const_mul_left C
  have hsum : (fun n ↦ (if hjn : j n ≤ n then
      ∫ s, ((stateGraph s).degree (cohortVert s hjn (w n)) : ℝ)
        ∂(hookingMeasure G₀ h k n) else 0) - C * (n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ)) := by
    refine ((h1.add h2).sub h3).congr' ?_ EventuallyEq.rfl
    exact Filter.Eventually.of_forall fun n ↦ by ring
  rw [IsEquivalent]
  exact hsum.const_mul_right hC_pos.ne'

/-- Attenuated linear phase when `0 < a` and `j n ~ ρ * n` with `0 < ρ < 1`: the expected degree
is asymptotically equivalent to `(1 - ρ) * C * n`. -/
theorem isEquivalent_expected_cohortVert_deg_attenuated
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected)
    (hh : h ∈ V(G₀)) (hk : IsBuildingSequence V(G₀).ncard k a b) (ha : 0 < a)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    {j : ℕ → ℕ} (hj_sim : (fun n ↦ (j n : ℝ)) ~[atTop] (fun n ↦ ρ * (n : ℝ)))
    (w : ∀ n, CohortNode G₀ h k (j n)) :
    (fun n ↦ if hjn : j n ≤ n then
        ∫ s, ((stateGraph s).degree (cohortVert s hjn (w n)) : ℝ)
          ∂(hookingMeasure G₀ h k n) else 0) ~[atTop]
      (fun n ↦ (1 - ρ) * ((G₀.degree h : ℝ) * a /
          ((1 - a) * ((V(G₀).ncard : ℝ) - 1) + a * b)) * (n : ℝ)) := by
  set C : ℝ := (G₀.degree h : ℝ) * a / ((1 - a) * ((V(G₀).ncard : ℝ) - 1) + a * b)
  have hh_pos : 1 ≤ G₀.degree h :=
    one_le_degree_of_connected hG₀ hk.two_le_seed hV₀ hE₀ hh
  have hC_pos : 0 < C := div_pos (mul_pos (by exact_mod_cast hh_pos) ha) hk.denom_pos
  have hcoeff_ne : (1 - ρ) * C ≠ 0 := mul_ne_zero (sub_pos.mpr hρ_lt).ne' hC_pos.ne'
  have hj_le : ∀ᶠ n in atTop, j n ≤ n := eventually_le_of_isEquivalent_mul hρ_pos hρ_lt hj_sim
  have h1 := (isLittleO_expected_cohortVert_deg_moving hV₀ hE₀ hh hk hj_le w).trans_isBigO
    (isBigO_sub_nat_of_eventually_le hj_le)
  have h2 := (isBigO_seedVert_deg_one hE₀ w).trans_isLittleO isLittleO_one_natCast
  have hj_err : (fun n ↦ (j n : ℝ) - ρ * (n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ)) :=
    hj_sim.isLittleO.trans_isBigO ((isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).const_mul_left ρ)
  have h3 := hj_err.const_mul_left C
  have hsum : (fun n ↦ (if hjn : j n ≤ n then
      ∫ s, ((stateGraph s).degree (cohortVert s hjn (w n)) : ℝ)
        ∂(hookingMeasure G₀ h k n) else 0) - (1 - ρ) * C * (n : ℝ)) =o[atTop]
      (fun n ↦ (n : ℝ)) := by
    refine ((h1.add h2).sub h3).congr' ?_ EventuallyEq.rfl
    exact Filter.Eventually.of_forall fun n ↦ by ring
  rw [IsEquivalent]
  exact hsum.const_mul_right hcoeff_ne

/-- Late-phase sublinear regime when `j n ≤ n` eventually and `j n ~ n`: the expected degree is
`o(n)`. -/
theorem isLittleO_expected_cohortVert_deg_late
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (hh : h ∈ V(G₀))
    (hk : IsBuildingSequence V(G₀).ncard k a b)
    {j : ℕ → ℕ} (hj_le : ∀ᶠ n in atTop, j n ≤ n)
    (hj_sim : (fun n ↦ (j n : ℝ)) ~[atTop] (fun n ↦ (n : ℝ)))
    (w : ∀ n, CohortNode G₀ h k (j n)) :
    (fun n ↦ if hjn : j n ≤ n then
        ∫ s, ((stateGraph s).degree (cohortVert s hjn (w n)) : ℝ)
          ∂(hookingMeasure G₀ h k n) else 0) =o[atTop] (fun n ↦ (n : ℝ)) := by
  set C : ℝ := (G₀.degree h : ℝ) * a / ((1 - a) * ((V(G₀).ncard : ℝ) - 1) + a * b)
  have hsub_o : (fun n : ℕ ↦ (n : ℝ) - (j n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    simpa [neg_sub] using hj_sim.isLittleO.neg_left
  have h1 := (isLittleO_expected_cohortVert_deg_moving hV₀ hE₀ hh hk hj_le w).trans hsub_o
  have h2 := (isBigO_seedVert_deg_one hE₀ w).trans_isLittleO isLittleO_one_natCast
  have h3 := hsub_o.const_mul_left C
  refine ((h1.add h2).add h3).congr' ?_ EventuallyEq.rfl
  exact Filter.Eventually.of_forall fun n ↦ by ring

end NodeDegreeEvolution

/-! ### Recursive trees grown from $K_2$ and proportional-regime counterexample -/

/-- Exact harmonic formula `harmonic (n + 1) - harmonic (j + 1) + 1` for the expected degree of a
node born at step `j ≤ n` in the recursive tree grown from `k2Seed` with `k = fun _ ↦ 1`. -/
theorem expected_cohortVert_deg_k2Seed_eq {j n : ℕ} (hj : j ≤ n)
    (w : CohortNode k2Seed 0 (fun _ ↦ 1) j) :
    ∫ s, ((stateGraph s).degree (cohortVert s hj w) : ℝ)
        ∂(hookingMeasure k2Seed 0 (fun _ ↦ 1) n) =
      (harmonic (n + 1) : ℝ) - (harmonic (j + 1) : ℝ) + 1 := by
  have hk : IsBuildingSequence V(k2Seed).ncard (fun _ ↦ 1) 0 2 := by
    rw [k2Seed_ncard_vertexSet]
    simpa using isBuildingSequence_one (by norm_num : 2 ≤ 2)
  rw [expected_cohortVert_deg_eq (Set.toFinite _) (Set.toFinite _) (by simp) hk hj w,
    k2Seed_degree, k2Seed_degree, k2Seed_ncard_vertexSet]
  have hsum :
      ∑ i ∈ Finset.Ico j n, (1 : ℝ) / (hookingOrder 2 (fun _ ↦ 1) i : ℝ) =
        ∑ i ∈ Finset.Ico j n, (1 : ℝ) / ((i : ℝ) + 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hookingOrder_const]
    push_cast
    ring
  push_cast
  rw [one_mul, hsum]
  exact one_add_sum_Ico_one_div_add_two hj

/-- Fixed birth-step phase for recursive trees grown from `k2Seed`: the expected degree is
asymptotically equivalent to `Real.log n`. -/
theorem isEquivalent_expected_cohortVert_deg_k2Seed_fixed (j : ℕ)
    (w : CohortNode k2Seed 0 (fun _ ↦ 1) j) :
    (fun n ↦ if hjn : j ≤ n then
        ∫ s, ((stateGraph s).degree (cohortVert s hjn w) : ℝ)
          ∂(hookingMeasure k2Seed 0 (fun _ ↦ 1) n) else 0) ~[atTop]
      (fun n ↦ Real.log (n : ℝ)) := by
  refine (isEquivalent_harmonic_sub_const_add_one_log j).congr_left ?_
  filter_upwards [eventually_ge_atTop j] with n hjn
  simp only [hjn, ↓reduceDIte]
  exact (expected_cohortVert_deg_k2Seed_eq hjn w).symm

/-- Early diverging birth-step phase (`j n → ∞` and `j n = o(n)`) for recursive trees grown from
`k2Seed`: the expected degree is asymptotically equivalent to `Real.log (n / j n)`. -/
theorem isEquivalent_expected_cohortVert_deg_k2Seed_early {j : ℕ → ℕ}
    (hj_top : Tendsto j atTop atTop)
    (hj_little : (fun n : ℕ ↦ (j n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)))
    (w : ∀ n, CohortNode k2Seed 0 (fun _ ↦ 1) (j n)) :
    (fun n ↦ if hjn : j n ≤ n then
        ∫ s, ((stateGraph s).degree (cohortVert s hjn (w n)) : ℝ)
          ∂(hookingMeasure k2Seed 0 (fun _ ↦ 1) n) else 0) ~[atTop]
      (fun n ↦ Real.log ((n : ℝ) / (j n : ℝ))) := by
  refine (isEquivalent_harmonic_sub_add_one_log_div hj_top hj_little).congr_left ?_
  filter_upwards [eventually_le_of_isLittleO_nat hj_little] with n hjn
  simp only [hjn, ↓reduceDIte]
  exact (expected_cohortVert_deg_k2Seed_eq hjn (w n)).symm

/-- Proportional birth-step phase (`j n ~ ρ * n` with `0 < ρ < 1`) for recursive trees grown from
`k2Seed`: the expected degree converges to `Real.log (1 / ρ) + 1`. -/
theorem tendsto_expected_cohortVert_deg_k2Seed_proportional {j : ℕ → ℕ} {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hj_sim : (fun n : ℕ ↦ (j n : ℝ)) ~[atTop] (fun n : ℕ ↦ ρ * (n : ℝ)))
    (w : ∀ n, CohortNode k2Seed 0 (fun _ ↦ 1) (j n)) :
    Tendsto (fun n ↦ if hjn : j n ≤ n then
        ∫ s, ((stateGraph s).degree (cohortVert s hjn (w n)) : ℝ)
          ∂(hookingMeasure k2Seed 0 (fun _ ↦ 1) n) else 0)
      atTop (𝓝 (Real.log (1 / ρ) + 1)) := by
  refine (tendsto_harmonic_sub_add_one_of_isEquivalent_mul hρ_pos hj_sim).congr' ?_
  filter_upwards [eventually_le_of_isEquivalent_mul hρ_pos hρ_lt hj_sim] with n hjn
  simp only [hjn, ↓reduceDIte]
  exact (expected_cohortVert_deg_k2Seed_eq hjn (w n)).symm

/-- Late birth-step phase (`j n ≤ n` eventually and `n - j n = o(n)`) for recursive trees grown
from `k2Seed`: the expected degree converges to `1`. -/
theorem tendsto_expected_cohortVert_deg_k2Seed_late {j : ℕ → ℕ}
    (hj_le : ∀ᶠ n in atTop, j n ≤ n)
    (ho : (fun n : ℕ ↦ (n : ℝ) - (j n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ)))
    (w : ∀ n, CohortNode k2Seed 0 (fun _ ↦ 1) (j n)) :
    Tendsto (fun n ↦ if hjn : j n ≤ n then
        ∫ s, ((stateGraph s).degree (cohortVert s hjn (w n)) : ℝ)
          ∂(hookingMeasure k2Seed 0 (fun _ ↦ 1) n) else 0) atTop (𝓝 1) := by
  refine (tendsto_harmonic_sub_add_one_of_sub_isLittleO ho).congr' ?_
  filter_upwards [hj_le] with n hjn
  simp only [hjn, ↓reduceDIte]
  exact (expected_cohortVert_deg_k2Seed_eq hjn (w n)).symm

/-- Canonical birth-cohort node on `k2Seed` with `k = fun _ ↦ 1` at each birth step `j`, tracking
seed vertex `0` at `j = 0` and the newly attached leaf `1` at `j = m + 1`. -/
def k2CohortNode : ∀ j : ℕ, CohortNode k2Seed 0 (fun _ ↦ 1) j
  | 0 => CohortNode.seed 0 (by simp)
  | _ + 1 => CohortNode.copy ⟨0, Nat.zero_lt_one⟩ 1 (by simp) (by decide)

/-- At birth step `0`, `k2CohortNode 0` selects seed vertex `0`. -/
@[simp, grind =]
theorem k2CohortNode_zero : k2CohortNode 0 = CohortNode.seed 0 (by simp) := by rfl

/-- At birth step `m + 1`, `k2CohortNode (m + 1)` selects the non-hook vertex `1` in copy `0`. -/
@[simp, grind =]
theorem k2CohortNode_succ (m : ℕ) :
    k2CohortNode (m + 1) = CohortNode.copy ⟨0, Nat.zero_lt_one⟩ 1 (by simp) (by decide) := by rfl

/-- Asymptotic equivalence `((n / 2 : ℕ) : ℝ) ~[atTop] (1 / 2) * n`. -/
theorem isEquivalent_natDiv_two :
    (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ)) ~[atTop] (fun n : ℕ ↦ (1 / 2 : ℝ) * (n : ℝ)) := by
  rw [IsEquivalent]
  have hbig : (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) - (1 / 2 : ℝ) * (n : ℝ)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
    rw [isBigO_iff]
    refine ⟨1, Filter.Eventually.of_forall fun n ↦ ?_⟩
    have hreal : 2 * ((n / 2 : ℕ) : ℝ) + ((n % 2 : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.div_add_mod n 2
    have hmod_real : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : n % 2 ≤ 1)
    have hmod_nn : 0 ≤ ((n % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [Real.norm_eq_abs, abs_one, mul_one]
    rw [abs_le]
    constructor <;> linarith
  have hhalf_top : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hone : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] (fun n : ℕ ↦ (1 / 2 : ℝ) * (n : ℝ)) :=
    (isLittleO_one_left_iff ℝ).mpr (tendsto_norm_atTop_atTop.comp hhalf_top)
  exact hbig.trans_isLittleO hone

/-- For `j n = n / 2` (`ρ = 1 / 2`) on `k2Seed` with `k = fun _ ↦ 1`, the expected node degree
converges to `Real.log 2 + 1`. -/
theorem tendsto_expected_cohortVert_deg_k2Seed_div_two :
    Tendsto (fun n : ℕ ↦ ∫ s, ((stateGraph s).degree
        (cohortVert s (Nat.div_le_self n 2) (k2CohortNode (n / 2))) : ℝ)
      ∂(hookingMeasure k2Seed 0 (fun _ ↦ 1) n)) atTop (𝓝 (Real.log 2 + 1)) := by
  have hprop := tendsto_expected_cohortVert_deg_k2Seed_proportional
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    isEquivalent_natDiv_two (fun n ↦ k2CohortNode (n / 2))
  have hval : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
  rw [hval] at hprop
  refine hprop.congr fun n ↦ ?_
  have hle : n / 2 ≤ n := Nat.div_le_self n 2
  simp [hle]

/-- Genuine-carrier counterexample on `k2Seed` (`j n = n / 2`, `ρ = 1 / 2`): the expected degree
is not asymptotically equivalent to the constant `Real.log (1 / (1 / 2))`. -/
theorem not_isEquivalent_expected_cohortVert_deg_k2Seed_div_two :
    ¬ ((fun n : ℕ ↦ ∫ s, ((stateGraph s).degree
            (cohortVert s (Nat.div_le_self n 2) (k2CohortNode (n / 2))) : ℝ)
          ∂(hookingMeasure k2Seed 0 (fun _ ↦ 1) n)) ~[atTop]
        (fun _ : ℕ ↦ Real.log (1 / (1 / 2 : ℝ)))) := by
  intro hbad
  have hharm : (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) - (harmonic (n / 2 + 1) : ℝ) + 1) ~[atTop]
      (fun _ : ℕ ↦ Real.log (1 / (1 / 2 : ℝ))) :=
    hbad.congr_left (Filter.Eventually.of_forall fun n ↦
      expected_cohortVert_deg_k2Seed_eq (Nat.div_le_self n 2) (k2CohortNode (n / 2)))
  exact not_isEquivalent_harmonic_sub_add_one_log_one_div
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    isEquivalent_natDiv_two hharm

/-! ### Overall average degree of a uniformly chosen vertex -/

section AverageDegree

variable {α₀ : Type u} {β₀ : Type v}

/-- Exact overall average multigraph degree
`(∑_{v ∈ V(G₀)} deg(v)) / |V(G₀)| = 2 |E(G₀)| / |V(G₀)|` in the initial seed multigraph `G₀`. -/
theorem seed_avg_degree_eq {G₀ : Graph α₀ β₀} (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) :
    (∑ v ∈ hV₀.toFinset, (G₀.degree v : ℝ)) / (V(G₀).ncard : ℝ) =
      2 * (E(G₀).ncard : ℝ) / (V(G₀).ncard : ℝ) := by
  have : Finite V(G₀) := hV₀
  have : Finite E(G₀) := hE₀
  have hfin_eq : hV₀.toFinset = (Set.toFinite V(G₀)).toFinset := by ext; simp
  rw [← Nat.cast_sum, hfin_eq, G₀.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet]
  push_cast
  rfl

/-- Whenever the seed has at least `2` vertices and at least `1` edge, its initial average degree
`2 η / τ₀` is strictly smaller than the asymptotic network average degree `2 η / (τ₀ - 1)`. -/
theorem seed_avg_degree_lt_limit {G₀ : Graph α₀ β₀}
    (hτ₀ : 2 ≤ V(G₀).ncard) (hη : 1 ≤ E(G₀).ncard) :
    2 * (E(G₀).ncard : ℝ) / (V(G₀).ncard : ℝ) <
      2 * (E(G₀).ncard : ℝ) / ((V(G₀).ncard : ℝ) - 1) := by
  have hτ2 : (2 : ℝ) ≤ (V(G₀).ncard : ℝ) := by exact_mod_cast hτ₀
  have hη1 : (1 : ℝ) ≤ (E(G₀).ncard : ℝ) := by exact_mod_cast hη
  exact div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)

/-- For any connected seed multigraph on at least `2` vertices, the initial average degree
`2 η / τ₀` is strictly smaller than the asymptotic network average degree `2 η / (τ₀ - 1)`. -/
theorem seed_avg_degree_lt_limit_of_connected {G₀ : Graph α₀ β₀}
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected)
    (hτ₀ : 2 ≤ V(G₀).ncard) :
    2 * (E(G₀).ncard : ℝ) / (V(G₀).ncard : ℝ) <
      2 * (E(G₀).ncard : ℝ) / ((V(G₀).ncard : ℝ) - 1) := by
  have : Finite V(G₀) := hV₀
  have : Finite E(G₀) := hE₀
  obtain ⟨⟨v, hv⟩⟩ := hG₀.nonempty
  have hdeg : 1 ≤ G₀.degree v := one_le_degree_of_connected hG₀ hτ₀ hV₀ hE₀ hv
  have hsum : G₀.degree v ≤ ∑ u ∈ (Set.toFinite V(G₀)).toFinset, G₀.degree u :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ((Set.toFinite V(G₀)).mem_toFinset.mpr hv)
  rw [G₀.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet] at hsum
  exact seed_avg_degree_lt_limit hτ₀ (by omega)

section RandomNodeExpectation

variable {G₀ : Graph α₀ β₀} {h : α₀} {k : ℕ → ℕ} {a b : ℝ}

/-- Exact expected degree of a uniformly chosen vertex in the step-`n` network `G_n`:
`(2 * |E(G₀)| / τ_n) * (1 + ∑_{i < n} k_i)`. -/
theorem expected_randomNode_deg_eq
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (hh : h ∈ V(G₀))
    (horder : ∀ m, k m ≤ hookingOrder V(G₀).ncard k m) (n : ℕ) :
    ∫ p, ((stateGraph p.traj).degree p.node : ℝ) ∂(randomNodeMeasure G₀ h k n) =
      (2 * (E(G₀).ncard : ℝ) / (hookingOrder V(G₀).ncard k n : ℝ)) *
        (1 + ∑ i ∈ Finset.range n, (k i : ℝ)) := by
  have : IsProbabilityMeasure (hookingMeasure G₀ h k n) :=
    isProbabilityMeasure_hookingMeasure hV₀ hh horder n
  rw [integral_randomNodeMeasure hV₀ hh n (fun s v ↦ ((stateGraph s).degree v : ℝ))]
  have htraj : ∀ s : HookingState G₀ h k n,
      (∑ v ∈ (finite_vertexSet_stateGraph hV₀ s).toFinset, ((stateGraph s).degree v : ℝ)) =
        2 * (E(G₀).ncard : ℝ) * (1 + ∑ i ∈ Finset.range n, (k i : ℝ)) := fun s ↦ by
    have hVs := finite_vertexSet_stateGraph hV₀ s
    have hEs := finite_edgeSet_stateGraph hV₀ hE₀ s
    have : Finite V(stateGraph s) := hVs
    have : Finite E(stateGraph s) := hEs
    have hfin_eq : hVs.toFinset = (Set.toFinite V(stateGraph s)).toFinset := by ext; simp
    rw [← Nat.cast_sum, hfin_eq,
      (stateGraph s).sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet,
      ncard_edgeSet_stateGraph hV₀ hE₀ s]
    push_cast
    ring
  simp_rw [htraj]
  rw [integral_const, probReal_univ, one_smul]
  ring

/-- At step `0`, the expected degree of a uniformly chosen vertex equals `2 * |E(G₀)| / |V(G₀)|`.
-/
theorem expected_randomNode_deg_zero
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (hh : h ∈ V(G₀))
    (horder : ∀ m, k m ≤ hookingOrder V(G₀).ncard k m) :
    ∫ p, ((stateGraph p.traj).degree p.node : ℝ) ∂(randomNodeMeasure G₀ h k 0) =
      2 * (E(G₀).ncard : ℝ) / (V(G₀).ncard : ℝ) := by
  rw [expected_randomNode_deg_eq hV₀ hE₀ hh horder 0]
  simp

/-- Universal asymptotic limit `2 * |E(G₀)| / (|V(G₀)| - 1)` for the expected degree of a
uniformly chosen vertex in `G_n` across all building sequences `k`. -/
theorem tendsto_expected_randomNode_deg
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (hh : h ∈ V(G₀))
    (hk : IsBuildingSequence V(G₀).ncard k a b) :
    Tendsto
      (fun n ↦ ∫ p, ((stateGraph p.traj).degree p.node : ℝ) ∂(randomNodeMeasure G₀ h k n))
      atTop (𝓝 (2 * (E(G₀).ncard : ℝ) / ((V(G₀).ncard : ℝ) - 1))) := by
  simp_rw [expected_randomNode_deg_eq hV₀ hE₀ hh hk.le_hookingOrder]
  exact hk.tendsto_avg_degree_factor E(G₀).ncard

end RandomNodeExpectation

end AverageDegree

/-! ### Nodes of the smallest degree -/

/-- Four-case transition table for the count of smallest-degree vertices when attaching a single
copy of the seed `G₀` at latch `ℓ ∈ V(G)`, split according to whether `G₀.degree h` and
`G.degree ℓ` equal `minDeg G₀`. -/
theorem degCount_minDeg_hookStep_singleton {α β : Type*} {α₀ : Type u} {β₀ : Type v}
    {G : Graph α β} {G₀ : Graph α₀ β₀} {h : α₀} {ℓ : α}
    (hV : V(G).Finite) (hV₀ : V(G₀).Finite) (hE : E(G).Finite) (hE₀ : E(G₀).Finite)
    (hh : h ∈ V(G₀)) (hh_deg : 1 ≤ G₀.degree h) (hℓ : ℓ ∈ V(G))
    (hd : ∀ v ∈ V(G), minDeg G₀ ≤ G.degree v) :
    degCount (hookStep G G₀ h {ℓ}) (minDeg G₀) =
      if G₀.degree h = minDeg G₀ then
        if G.degree ℓ = minDeg G₀ then
          (degCount G (minDeg G₀) - 1) + (degCount G₀ (minDeg G₀) - 1)
        else
          degCount G (minDeg G₀) + (degCount G₀ (minDeg G₀) - 1)
      else
        if G.degree ℓ = minDeg G₀ then
          (degCount G (minDeg G₀) - 1) + degCount G₀ (minDeg G₀)
        else
          degCount G (minDeg G₀) + degCount G₀ (minDeg G₀) := by
  rw [degCount_hookStep hV hV₀ hE hE₀ hh hh_deg (Set.singleton_subset_iff.mpr hℓ) hd,
    Set.ncard_singleton, one_mul]
  by_cases hℓ_eq : G.degree ℓ = minDeg G₀
  · have hinter : ({ℓ} ∩ degVerts G (minDeg G₀)) = {ℓ} :=
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr (mem_degVerts.mpr ⟨hℓ, hℓ_eq⟩))
    by_cases hh_eq : G₀.degree h = minDeg G₀ <;> simp [hh_eq, hℓ_eq, hinter]
  · have hinter : ({ℓ} ∩ degVerts G (minDeg G₀)) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, mem_degVerts, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro rfl _
      exact hℓ_eq
    by_cases hh_eq : G₀.degree h = minDeg G₀ <;> simp [hh_eq, hℓ_eq, hinter]

/-- Auxiliary coefficient sequence
`c_n = ∑_{i=1}^n (k_{i-1} / τ_n) * ∏_{j=i+1}^n (1 - k_{j-1} / τ_{j-1})` governing the main term
of the expected proportion of smallest-degree vertices. -/
noncomputable def minDegCoeffSeq (τ₀ : ℕ) (k : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n,
    ((k (i - 1) : ℝ) / (hookingOrder τ₀ k n : ℝ)) *
      ∏ j ∈ Finset.Icc (i + 1) n,
        (1 - (k (j - 1) : ℝ) / (hookingOrder τ₀ k (j - 1) : ℝ))

/-- Unfolded sum-product formula for `minDegCoeffSeq`. -/
theorem minDegCoeffSeq_def (τ₀ : ℕ) (k : ℕ → ℕ) (n : ℕ) :
    minDegCoeffSeq τ₀ k n =
      ∑ i ∈ Finset.Icc 1 n,
        ((k (i - 1) : ℝ) / (hookingOrder τ₀ k n : ℝ)) *
          ∏ j ∈ Finset.Icc (i + 1) n,
            (1 - (k (j - 1) : ℝ) / (hookingOrder τ₀ k (j - 1) : ℝ)) := by
  rfl

/-- At `n = 0`, `minDegCoeffSeq τ₀ k 0` vanishes because `Finset.Icc 1 0` is empty. -/
@[simp, grind =]
theorem minDegCoeffSeq_zero (τ₀ : ℕ) (k : ℕ → ℕ) : minDegCoeffSeq τ₀ k 0 = 0 := by
  rw [minDegCoeffSeq_def]
  simp

/-- Stepwise recurrence `c_{n+1} = ((τ_{n+1} - τ₀ * k_n) / τ_{n+1}) * c_n + k_n / τ_{n+1}` for
`minDegCoeffSeq` when `1 ≤ τ₀`. -/
theorem minDegCoeffSeq_succ {τ₀ : ℕ} (hτ₀ : 1 ≤ τ₀) (k : ℕ → ℕ) (n : ℕ) :
    minDegCoeffSeq τ₀ k (n + 1) =
      (((hookingOrder τ₀ k (n + 1) : ℝ) - (τ₀ : ℝ) * (k n : ℝ)) /
          (hookingOrder τ₀ k (n + 1) : ℝ)) *
        minDegCoeffSeq τ₀ k n +
      (k n : ℝ) / (hookingOrder τ₀ k (n + 1) : ℝ) := by
  have hτn : (hookingOrder τ₀ k n : ℝ) ≠ 0 := hookingOrder_cast_ne_zero hτ₀ k n
  have hτn1 : (hookingOrder τ₀ k (n + 1) : ℝ) ≠ 0 := hookingOrder_cast_ne_zero hτ₀ k (n + 1)
  have hord := hookingOrder_cast_succ hτ₀ k n
  have hdiff :
      (hookingOrder τ₀ k (n + 1) : ℝ) - (τ₀ : ℝ) * (k n : ℝ) =
        (hookingOrder τ₀ k n : ℝ) - (k n : ℝ) := by
    linarith
  rw [minDegCoeffSeq_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), Nat.add_sub_cancel]
  have htop :
      ∏ j ∈ Finset.Icc (n + 1 + 1) (n + 1),
          (1 - (k (j - 1) : ℝ) / (hookingOrder τ₀ k (j - 1) : ℝ)) = 1 := by
    have hempty : Finset.Icc (n + 1 + 1) (n + 1) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    rw [hempty, Finset.prod_empty]
  have hsum :
      ∑ i ∈ Finset.Icc 1 n,
          ((k (i - 1) : ℝ) / (hookingOrder τ₀ k (n + 1) : ℝ)) *
            ∏ j ∈ Finset.Icc (i + 1) (n + 1),
              (1 - (k (j - 1) : ℝ) / (hookingOrder τ₀ k (j - 1) : ℝ)) =
        (((hookingOrder τ₀ k n : ℝ) - (k n : ℝ)) / (hookingOrder τ₀ k (n + 1) : ℝ)) *
          minDegCoeffSeq τ₀ k n := by
    rw [minDegCoeffSeq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i + 1 ≤ n + 1 := Nat.add_le_add_right (Finset.mem_Icc.mp hi).2 1
    rw [Finset.prod_Icc_succ_top hi_le, Nat.add_sub_cancel]
    field_simp [hτn, hτn1]
  rw [htop, mul_one, hsum, hdiff]

/-- Centered recurrence identity
`c_{n+1} - 1 / τ₀ = (c_n - 1 / τ₀) * ((τ_{n+1} - τ₀ * k_n) / τ_{n+1})` when `1 ≤ τ₀`. -/
theorem minDegCoeffSeq_succ_sub_inv {τ₀ : ℕ} (hτ₀ : 1 ≤ τ₀) (k : ℕ → ℕ) (n : ℕ) :
    minDegCoeffSeq τ₀ k (n + 1) - 1 / (τ₀ : ℝ) =
      (minDegCoeffSeq τ₀ k n - 1 / (τ₀ : ℝ)) *
        (((hookingOrder τ₀ k (n + 1) : ℝ) - (τ₀ : ℝ) * (k n : ℝ)) /
          (hookingOrder τ₀ k (n + 1) : ℝ)) := by
  have hτ0 : (τ₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hτn1 : (hookingOrder τ₀ k (n + 1) : ℝ) ≠ 0 := hookingOrder_cast_ne_zero hτ₀ k (n + 1)
  rw [minDegCoeffSeq_succ hτ₀ k n]
  field_simp [hτ0, hτn1]
  ring

/-- Sharp contraction bound `|minDegCoeffSeq τ₀ k n - 1 / τ₀| ≤ 1 / τ_n` whenever `1 ≤ τ₀` and
`∀ m, k m ≤ hookingOrder τ₀ k m`. -/
theorem abs_minDegCoeffSeq_sub_inv_le {τ₀ : ℕ} (hτ₀ : 1 ≤ τ₀) {k : ℕ → ℕ}
    (horder : ∀ m, k m ≤ hookingOrder τ₀ k m) (n : ℕ) :
    |minDegCoeffSeq τ₀ k n - 1 / (τ₀ : ℝ)| ≤ 1 / (hookingOrder τ₀ k n : ℝ) := by
  induction n with
  | zero =>
    have hτ0_pos : (0 : ℝ) < (τ₀ : ℝ) := by exact_mod_cast hτ₀
    rw [minDegCoeffSeq_zero, hookingOrder_zero, zero_sub, abs_neg,
      abs_of_pos (one_div_pos.mpr hτ0_pos)]
  | succ n ih =>
    rw [minDegCoeffSeq_succ_sub_inv hτ₀ k n, abs_mul]
    have hτn_pos : (0 : ℝ) < (hookingOrder τ₀ k n : ℝ) := hookingOrder_cast_pos hτ₀ k n
    have hτn1_pos : (0 : ℝ) < (hookingOrder τ₀ k (n + 1) : ℝ) :=
      hookingOrder_cast_pos hτ₀ k (n + 1)
    have hord := hookingOrder_cast_succ hτ₀ k n
    have hdiff_eq :
        (hookingOrder τ₀ k (n + 1) : ℝ) - (τ₀ : ℝ) * (k n : ℝ) =
          (hookingOrder τ₀ k n : ℝ) - (k n : ℝ) := by
      linarith
    have hk_le : (k n : ℝ) ≤ (hookingOrder τ₀ k n : ℝ) := by exact_mod_cast horder n
    have hk_nn : (0 : ℝ) ≤ (k n : ℝ) := Nat.cast_nonneg _
    have hfactor_nn :
        0 ≤ ((hookingOrder τ₀ k (n + 1) : ℝ) - (τ₀ : ℝ) * (k n : ℝ)) /
            (hookingOrder τ₀ k (n + 1) : ℝ) :=
      div_nonneg (by linarith) hτn1_pos.le
    have hfactor_le :
        |((hookingOrder τ₀ k (n + 1) : ℝ) - (τ₀ : ℝ) * (k n : ℝ)) /
            (hookingOrder τ₀ k (n + 1) : ℝ)| ≤
          (hookingOrder τ₀ k n : ℝ) / (hookingOrder τ₀ k (n + 1) : ℝ) := by
      rw [abs_of_nonneg hfactor_nn, hdiff_eq]
      exact div_le_div_of_nonneg_right (by linarith) hτn1_pos.le
    calc
      |minDegCoeffSeq τ₀ k n - 1 / (τ₀ : ℝ)| *
          |((hookingOrder τ₀ k (n + 1) : ℝ) - (τ₀ : ℝ) * (k n : ℝ)) /
              (hookingOrder τ₀ k (n + 1) : ℝ)|
          ≤ (1 / (hookingOrder τ₀ k n : ℝ)) *
              ((hookingOrder τ₀ k n : ℝ) / (hookingOrder τ₀ k (n + 1) : ℝ)) :=
            mul_le_mul ih hfactor_le (abs_nonneg _) (by positivity)
      _ = 1 / (hookingOrder τ₀ k (n + 1) : ℝ) := by
            field_simp [hτn_pos.ne', hτn1_pos.ne']

/-- Universal convergence `minDegCoeffSeq τ₀ k n → 1 / τ₀` as `n → ∞` whenever `2 ≤ τ₀`,
`∀ m, 1 ≤ k m`, and `∀ m, k m ≤ hookingOrder τ₀ k m`. -/
theorem tendsto_minDegCoeffSeq {τ₀ : ℕ} {k : ℕ → ℕ}
    (hτ₀ : 2 ≤ τ₀) (hk_pos : ∀ m, 1 ≤ k m) (horder : ∀ m, k m ≤ hookingOrder τ₀ k m) :
    Tendsto (minDegCoeffSeq τ₀ k) atTop (𝓝 (1 / (τ₀ : ℝ))) := by
  have hzero : Tendsto (fun n ↦ minDegCoeffSeq τ₀ k n - 1 / (τ₀ : ℝ)) atTop (𝓝 0) :=
    squeeze_zero_norm (abs_minDegCoeffSeq_sub_inv_le (by omega) horder)
      (tendsto_one_div_hookingOrder hτ₀ hk_pos)
  simpa using hzero.add_const (1 / (τ₀ : ℝ))

/-- Auxiliary remainder sequence
`r_n = (X₀ / τ_n) * ∏_{j=1}^n (1 - k_{j-1} / τ_{j-1})` in the expected proportion of
smallest-degree vertices. -/
noncomputable def minDegRemSeq (τ₀ X₀ : ℕ) (k : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((X₀ : ℝ) / (hookingOrder τ₀ k n : ℝ)) *
    ∏ j ∈ Finset.Icc 1 n, (1 - (k (j - 1) : ℝ) / (hookingOrder τ₀ k (j - 1) : ℝ))

/-- Unfolded product formula for `minDegRemSeq`. -/
theorem minDegRemSeq_def (τ₀ X₀ : ℕ) (k : ℕ → ℕ) (n : ℕ) :
    minDegRemSeq τ₀ X₀ k n =
      ((X₀ : ℝ) / (hookingOrder τ₀ k n : ℝ)) *
        ∏ j ∈ Finset.Icc 1 n, (1 - (k (j - 1) : ℝ) / (hookingOrder τ₀ k (j - 1) : ℝ)) := by
  rfl

/-- Vanishing of the remainder sequence `minDegRemSeq τ₀ X₀ k n → 0` as `n → ∞`. -/
theorem tendsto_minDegRemSeq {τ₀ : ℕ} (X₀ : ℕ) {k : ℕ → ℕ}
    (hτ₀ : 2 ≤ τ₀) (hk_pos : ∀ m, 1 ≤ k m) (horder : ∀ m, k m ≤ hookingOrder τ₀ k m) :
    Tendsto (minDegRemSeq τ₀ X₀ k) atTop (𝓝 0) := by
  have h1 : 1 ≤ τ₀ := by omega
  have hfactor : ∀ m : ℕ,
      0 ≤ 1 - (k m : ℝ) / (hookingOrder τ₀ k m : ℝ) ∧
        1 - (k m : ℝ) / (hookingOrder τ₀ k m : ℝ) ≤ 1 := fun m ↦ by
    have hpos := hookingOrder_cast_pos h1 k m
    have hle1 : (k m : ℝ) / (hookingOrder τ₀ k m : ℝ) ≤ 1 :=
      (div_le_one hpos).mpr (by exact_mod_cast horder m)
    have hq_nn : 0 ≤ (k m : ℝ) / (hookingOrder τ₀ k m : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) hpos.le
    exact ⟨by linarith, by linarith⟩
  have hprod : ∀ n : ℕ,
      0 ≤ ∏ j ∈ Finset.Icc 1 n, (1 - (k (j - 1) : ℝ) / (hookingOrder τ₀ k (j - 1) : ℝ)) ∧
        ∏ j ∈ Finset.Icc 1 n, (1 - (k (j - 1) : ℝ) / (hookingOrder τ₀ k (j - 1) : ℝ)) ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 n), Nat.add_sub_cancel]
      exact ⟨mul_nonneg ih.1 (hfactor n).1,
        by nlinarith [ih.1, ih.2, (hfactor n).1, (hfactor n).2]⟩
  have hbound :
      ∀ n : ℕ, ‖minDegRemSeq τ₀ X₀ k n‖ ≤ (X₀ : ℝ) * (1 / (hookingOrder τ₀ k n : ℝ)) := by
    intro n
    have hpos := hookingOrder_cast_pos h1 k n
    have hdiv_nn : 0 ≤ (X₀ : ℝ) / (hookingOrder τ₀ k n : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) hpos.le
    have hmul_nn : 0 ≤ (X₀ : ℝ) * (1 / (hookingOrder τ₀ k n : ℝ)) := by positivity
    rw [minDegRemSeq_def, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hdiv_nn (hprod n).1),
      div_eq_mul_one_div]
    exact mul_le_of_le_one_right hmul_nn (hprod n).2
  have hrhs : Tendsto (fun n ↦ (X₀ : ℝ) * (1 / (hookingOrder τ₀ k n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_hookingOrder hτ₀ hk_pos).const_mul (X₀ : ℝ)
  exact squeeze_zero_norm hbound hrhs

/-- Strict reduction of the asymptotic smallest-degree proportion `(X₀ - 1) / τ₀ < X₀ / τ₀`
whenever `1 ≤ V(G₀).ncard`. -/
theorem minDeg_limit_lt_seed_proportion_of_eq {α₀ : Type u} {β₀ : Type v}
    {G₀ : Graph α₀ β₀} (hτ₀ : 1 ≤ V(G₀).ncard) :
    ((degCount G₀ (minDeg G₀) : ℝ) - 1) / (V(G₀).ncard : ℝ) <
      (degCount G₀ (minDeg G₀) : ℝ) / (V(G₀).ncard : ℝ) := by
  have hpos : (0 : ℝ) < (V(G₀).ncard : ℝ) := by exact_mod_cast hτ₀
  exact div_lt_div_of_pos_right (by linarith) hpos

section SmallestDegreeExpectation

variable {α₀ : Type u} {β₀ : Type v}
variable {G₀ : Graph α₀ β₀} {h : α₀} {k : ℕ → ℕ} {a b : ℝ}

/-- Exact closed-form expectation of the number of smallest-degree vertices `degCount G_n d*` at
step `n` for any connected seed multigraph `G₀` and building sequence `k`. -/
theorem expected_minDeg_count_eq
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected)
    (hh : h ∈ V(G₀)) (hk : IsBuildingSequence V(G₀).ncard k a b) (n : ℕ) :
    ∫ s, (degCount (stateGraph s) (minDeg G₀) : ℝ) ∂(hookingMeasure G₀ h k n) =
      ((degCount G₀ (minDeg G₀) : ℝ) - (hookHasMinDeg G₀ h : ℝ)) *
        (∑ i ∈ Finset.Icc 1 n, (k (i - 1) : ℝ) *
          ∏ j ∈ Finset.Icc (i + 1) n,
            (1 - (k (j - 1) : ℝ) / (hookingOrder V(G₀).ncard k (j - 1) : ℝ))) +
      (degCount G₀ (minDeg G₀) : ℝ) *
        ∏ j ∈ Finset.Icc 1 n,
          (1 - (k (j - 1) : ℝ) / (hookingOrder V(G₀).ncard k (j - 1) : ℝ)) := by
  have hh_deg : 1 ≤ G₀.degree h :=
    one_le_degree_of_connected hG₀ hk.two_le_seed hV₀ hE₀ hh
  let y : ℕ → ℝ := fun m ↦
    ∫ s, (degCount (stateGraph s) (minDeg G₀) : ℝ) ∂(hookingMeasure G₀ h k m)
  let g : ℕ → ℝ := fun j ↦
    1 - (k (j - 1) : ℝ) / (hookingOrder V(G₀).ncard k (j - 1) : ℝ)
  let f : ℕ → ℝ := fun i ↦
    ((degCount G₀ (minDeg G₀) : ℝ) - (hookHasMinDeg G₀ h : ℝ)) * (k (i - 1) : ℝ)
  have hy : ∀ m, 1 ≤ m → y m = g m * y (m - 1) + f m := by
    intro m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simpa [y, g, f, Nat.add_sub_cancel] using
      integral_degCount_minDeg_hookingMeasure_succ hV₀ hE₀ hh hh_deg hk.le_hookingOrder r
  have hsol := linear_recurrence_eq_sum_Icc hy n
  have hy0 : y 0 = (degCount G₀ (minDeg G₀) : ℝ) :=
    integral_degCount_hookingMeasure_zero hV₀ (minDeg G₀)
  rw [hy0] at hsol
  dsimp only [y, g, f] at hsol
  rw [hsol, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Decomposition of the expected proportion `𝔼[X_n / τ_n]` into
`(X₀ - 𝕀_{A₀}) * minDegCoeffSeq + minDegRemSeq`. -/
theorem expected_minDeg_proportion_eq
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected)
    (hh : h ∈ V(G₀)) (hk : IsBuildingSequence V(G₀).ncard k a b) (n : ℕ) :
    ∫ s, ((degCount (stateGraph s) (minDeg G₀) : ℝ) / (hookingOrder V(G₀).ncard k n : ℝ))
        ∂(hookingMeasure G₀ h k n) =
      ((degCount G₀ (minDeg G₀) : ℝ) - (hookHasMinDeg G₀ h : ℝ)) *
        minDegCoeffSeq V(G₀).ncard k n +
      minDegRemSeq V(G₀).ncard (degCount G₀ (minDeg G₀)) k n := by
  rw [integral_div, expected_minDeg_count_eq hV₀ hE₀ hG₀ hh hk n, minDegCoeffSeq_def,
    minDegRemSeq_def, add_div, mul_div_assoc, Finset.sum_div]
  congr 2
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · ring

/-- Universal convergence of the expected proportion of smallest-degree vertices to
`((degCount G₀ (minDeg G₀)) - hookHasMinDeg G₀ h) / |V(G₀)|`, independent of `(a, b)`. -/
theorem tendsto_expected_minDeg_proportion
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected)
    (hh : h ∈ V(G₀)) (hk : IsBuildingSequence V(G₀).ncard k a b) :
    Tendsto
      (fun n ↦ ∫ s, ((degCount (stateGraph s) (minDeg G₀) : ℝ) /
          (hookingOrder V(G₀).ncard k n : ℝ)) ∂(hookingMeasure G₀ h k n))
      atTop
      (𝓝 (((degCount G₀ (minDeg G₀) : ℝ) - (hookHasMinDeg G₀ h : ℝ)) / (V(G₀).ncard : ℝ))) := by
  simp_rw [expected_minDeg_proportion_eq hV₀ hE₀ hG₀ hh hk]
  have hc := (tendsto_minDegCoeffSeq hk.two_le_seed hk.one_le_seq hk.le_hookingOrder).const_mul
    ((degCount G₀ (minDeg G₀) : ℝ) - (hookHasMinDeg G₀ h : ℝ))
  have hr := tendsto_minDegRemSeq (degCount G₀ (minDeg G₀))
    hk.two_le_seed hk.one_le_seq hk.le_hookingOrder
  have hlim := hc.add hr
  have htarget :
      ((degCount G₀ (minDeg G₀) : ℝ) - (hookHasMinDeg G₀ h : ℝ)) * (1 / (V(G₀).ncard : ℝ)) + 0 =
        ((degCount G₀ (minDeg G₀) : ℝ) - (hookHasMinDeg G₀ h : ℝ)) / (V(G₀).ncard : ℝ) := by
    ring
  rwa [htarget] at hlim

/-- When the hook does not have minimum degree (`G₀.degree h ≠ minDeg G₀`), the expected
proportion of smallest-degree vertices converges to the initial seed proportion `X₀ / τ₀`. -/
theorem tendsto_expected_minDeg_proportion_of_ne
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected)
    (hh : h ∈ V(G₀)) (hk : IsBuildingSequence V(G₀).ncard k a b)
    (hh_ne : G₀.degree h ≠ minDeg G₀) :
    Tendsto
      (fun n ↦ ∫ s, ((degCount (stateGraph s) (minDeg G₀) : ℝ) /
          (hookingOrder V(G₀).ncard k n : ℝ)) ∂(hookingMeasure G₀ h k n))
      atTop (𝓝 ((degCount G₀ (minDeg G₀) : ℝ) / (V(G₀).ncard : ℝ))) := by
  have h0 : hookHasMinDeg G₀ h = 0 := by
    rw [hookHasMinDeg_def, hookHasDeg_of_ne hh_ne]
  simpa [h0] using tendsto_expected_minDeg_proportion hV₀ hE₀ hG₀ hh hk

/-- When the hook attains the minimum degree (`G₀.degree h = minDeg G₀`), the expected
proportion of smallest-degree vertices converges to `(X₀ - 1) / τ₀`. -/
theorem tendsto_expected_minDeg_proportion_of_eq
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected)
    (hh : h ∈ V(G₀)) (hk : IsBuildingSequence V(G₀).ncard k a b)
    (hh_eq : G₀.degree h = minDeg G₀) :
    Tendsto
      (fun n ↦ ∫ s, ((degCount (stateGraph s) (minDeg G₀) : ℝ) /
          (hookingOrder V(G₀).ncard k n : ℝ)) ∂(hookingMeasure G₀ h k n))
      atTop (𝓝 (((degCount G₀ (minDeg G₀) : ℝ) - 1) / (V(G₀).ncard : ℝ))) := by
  have h1 : hookHasMinDeg G₀ h = 1 := by
    rw [hookHasMinDeg_def, hookHasDeg_of_eq hh_eq]
  simpa [h1] using tendsto_expected_minDeg_proportion hV₀ hE₀ hG₀ hh hk

/-- When the hook is the unique vertex of minimum degree in `G₀` (`degCount G₀ (minDeg G₀) = 1`
and `G₀.degree h = minDeg G₀`), the expected smallest-degree proportion tends to `0`. -/
theorem tendsto_expected_minDeg_proportion_eq_zero_of_unique
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected)
    (hh : h ∈ V(G₀)) (hk : IsBuildingSequence V(G₀).ncard k a b)
    (huniq : degCount G₀ (minDeg G₀) = 1) (hh_eq : G₀.degree h = minDeg G₀) :
    Tendsto
      (fun n ↦ ∫ s, ((degCount (stateGraph s) (minDeg G₀) : ℝ) /
          (hookingOrder V(G₀).ncard k n : ℝ)) ∂(hookingMeasure G₀ h k n))
      atTop (𝓝 0) := by
  simpa [huniq] using tendsto_expected_minDeg_proportion_of_eq hV₀ hE₀ hG₀ hh hk hh_eq

private lemma degVerts_hookingGraph_subset_embedSeedVert
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (hh : h ∈ V(G₀))
    (huniq : degCount G₀ (minDeg G₀) = 1) (hh_eq : G₀.degree h = minDeg G₀)
    (L_seq : ∀ m, Set (HookingVert α₀ m)) (m : ℕ) :
    degVerts (hookingGraph G₀ h L_seq m) (minDeg G₀) ⊆ {embedSeedVert m h} := by
  have hdeg0_eq : degVerts G₀ (minDeg G₀) = {h} := by
    have hsub : ({h} : Set α₀) ⊆ degVerts G₀ (minDeg G₀) :=
      Set.singleton_subset_iff.mpr (mem_degVerts.mpr ⟨hh, hh_eq⟩)
    have hfin : (degVerts G₀ (minDeg G₀)).Finite := hV₀.subset fun _ hm ↦ (mem_degVerts.mp hm).1
    refine (Set.eq_of_subset_of_ncard_le hsub ?_ hfin).symm
    rw [← degCount_def, huniq, Set.ncard_singleton]
  induction m with
  | zero =>
    intro z hz
    simpa [hdeg0_eq] using hz
  | succ m ih =>
    rintro (v | ⟨ℓ, u⟩) hz
    · rw [hookingGraph_succ, mem_degVerts, mem_vertexSet_hookStep_inl,
        degree_hookStep_inl (finite_edgeSet_hookingGraph h L_seq hV₀ hE₀ m) hE₀ v] at hz
      have hmin : minDeg G₀ ≤ (hookingGraph G₀ h L_seq m).degree v :=
        minDeg_le_degree_hookingGraph h L_seq hV₀ hE₀ m v hz.1
      have hv_deg : (hookingGraph G₀ h L_seq m).degree v = minDeg G₀ := by omega
      have hv_eq : v = embedSeedVert m h :=
        Set.mem_singleton_iff.mp (ih (mem_degVerts.mpr ⟨hz.1, hv_deg⟩))
      simp [hv_eq]
    · rw [hookingGraph_succ, mem_degVerts, mem_vertexSet_hookStep_inr] at hz
      rw [degree_hookStep_inr hz.1.1 hz.1.2.2] at hz
      have hu_mem : u ∈ degVerts G₀ (minDeg G₀) := mem_degVerts.mpr ⟨hz.1.2.1, hz.2⟩
      rw [hdeg0_eq, Set.mem_singleton_iff] at hu_mem
      exact absurd hu_mem hz.1.2.2

/-- Deterministic disappearance of minimum-degree vertices: when the hook `h` is the unique vertex
of degree `minDeg G₀` in `G₀` (`1 ≤ G₀.degree h`) and `embedSeedVert m₀ h` is latched at
step `m₀`, no vertex of degree `minDeg G₀` exists in `hookingGraph G₀ h L_seq n` for any
`n ≥ m₀ + 1`. -/
theorem degCount_minDeg_hookingGraph_eq_zero
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (hh : h ∈ V(G₀))
    (hh_deg : 1 ≤ G₀.degree h)
    (huniq : degCount G₀ (minDeg G₀) = 1) (hh_eq : G₀.degree h = minDeg G₀)
    {L_seq : ∀ m, Set (HookingVert α₀ m)} {m₀ n : ℕ}
    (hm₀ : embedSeedVert m₀ h ∈ L_seq m₀) (hn : m₀ + 1 ≤ n) :
    degCount (hookingGraph G₀ h L_seq n) (minDeg G₀) = 0 := by
  suffices hempty : degVerts (hookingGraph G₀ h L_seq n) (minDeg G₀) = ∅ by
    rw [degCount_def, hempty, Set.ncard_empty]
  induction n, hn using Nat.le_induction with
  | base =>
    ext z
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hz
    have hz_eq : z = embedSeedVert (m₀ + 1) h :=
      Set.mem_singleton_iff.mp
        (degVerts_hookingGraph_subset_embedSeedVert hV₀ hE₀ hh huniq hh_eq L_seq (m₀ + 1) hz)
    subst hz_eq
    rw [hookingGraph_succ, embedSeedVert_succ, mem_degVerts,
      degree_hookStep_inl (finite_edgeSet_hookingGraph h L_seq hV₀ hE₀ m₀) hE₀] at hz
    have hmem_inter : embedSeedVert m₀ h ∈ L_seq m₀ ∩ V(hookingGraph G₀ h L_seq m₀) :=
      ⟨hm₀, embedSeedVert_mem_vertexSet h L_seq hh m₀⟩
    have hmin := minDeg_le_degree_hookingGraph h L_seq hV₀ hE₀ m₀ _ hmem_inter.2
    have hdeg_eq := hz.2
    simp only [hmem_inter, ↓reduceIte] at hdeg_eq
    omega
  | succ m _ ih =>
    ext z
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hz
    have hz_eq : z = embedSeedVert (m + 1) h :=
      Set.mem_singleton_iff.mp
        (degVerts_hookingGraph_subset_embedSeedVert hV₀ hE₀ hh huniq hh_eq L_seq (m + 1) hz)
    subst hz_eq
    rw [hookingGraph_succ, embedSeedVert_succ, mem_degVerts, mem_vertexSet_hookStep_inl,
      degree_hookStep_inl (finite_edgeSet_hookingGraph h L_seq hV₀ hE₀ m) hE₀] at hz
    have hmin := minDeg_le_degree_hookingGraph h L_seq hV₀ hE₀ m _ hz.1
    have hv_mem : embedSeedVert m h ∈ degVerts (hookingGraph G₀ h L_seq m) (minDeg G₀) :=
      mem_degVerts.mpr ⟨hz.1, by omega⟩
    rw [ih] at hv_mem
    exact hv_mem

/-- Under the take-all building sequence `takeAllSeq V(G₀).ncard`, the expected smallest-degree
proportion equals `(X₀ - 𝕀_{A₀}) / τ₀` identically at every step `n ≥ 1`. -/
theorem expected_minDeg_proportion_takeAllSeq_eq_of_one_le
    (hV₀ : V(G₀).Finite) (hE₀ : E(G₀).Finite) (hG₀ : G₀.toSimpleGraph.Connected)
    (hh : h ∈ V(G₀)) (hτ₀ : 2 ≤ V(G₀).ncard) {n : ℕ} (hn : 1 ≤ n) :
    ∫ s, ((degCount (stateGraph s) (minDeg G₀) : ℝ) /
        (hookingOrder V(G₀).ncard (takeAllSeq V(G₀).ncard) n : ℝ))
        ∂(hookingMeasure G₀ h (takeAllSeq V(G₀).ncard) n) =
      ((degCount G₀ (minDeg G₀) : ℝ) - (hookHasMinDeg G₀ h : ℝ)) / (V(G₀).ncard : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hh_deg : 1 ≤ G₀.degree h :=
    one_le_degree_of_connected hG₀ hτ₀ hV₀ hE₀ hh
  have hk := isBuildingSequence_takeAllSeq hτ₀
  rw [integral_div,
    integral_degCount_minDeg_hookingMeasure_succ hV₀ hE₀ hh hh_deg hk.le_hookingOrder m]
  have hτm_ne : (hookingOrder V(G₀).ncard (takeAllSeq V(G₀).ncard) m : ℝ) ≠ 0 :=
    hookingOrder_cast_ne_zero (by omega) _ m
  have hratio :
      (takeAllSeq V(G₀).ncard m : ℝ) /
          (hookingOrder V(G₀).ncard (takeAllSeq V(G₀).ncard) m : ℝ) = 1 := by
    rw [takeAllSeq_eq_hookingOrder]
    exact div_self hτm_ne
  have hτ0_ne : (V(G₀).ncard : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_ne : (V(G₀).ncard : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ hτ0_ne
  rw [hratio, sub_self, zero_mul, zero_add, hookingOrder_takeAllSeq, takeAllSeq_def,
    Nat.cast_pow, Nat.cast_pow, pow_succ (V(G₀).ncard : ℝ) (m + 1)]
  field_simp [hτ0_ne, hpow_ne]

/-- At step `n = 0`, the expected smallest-degree proportion under `takeAllSeq V(G₀).ncard` equals
`(X₀ - 𝕀_{A₀}) / τ₀` if and only if the hook does not have minimum degree. -/
theorem expected_minDeg_proportion_takeAllSeq_zero_eq_iff
    (hV₀ : V(G₀).Finite) (hh : h ∈ V(G₀)) :
    ∫ s, ((degCount (stateGraph s) (minDeg G₀) : ℝ) /
        (hookingOrder V(G₀).ncard (takeAllSeq V(G₀).ncard) 0 : ℝ))
        ∂(hookingMeasure G₀ h (takeAllSeq V(G₀).ncard) 0) =
      ((degCount G₀ (minDeg G₀) : ℝ) - (hookHasMinDeg G₀ h : ℝ)) / (V(G₀).ncard : ℝ) ↔
        G₀.degree h ≠ minDeg G₀ := by
  have hτ₀ : 1 ≤ V(G₀).ncard := (Set.ncard_pos hV₀).mpr ⟨h, hh⟩
  have hτ0_ne : (V(G₀).ncard : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_div, integral_degCount_hookingMeasure_zero hV₀ (minDeg G₀), hookingOrder_zero,
    div_left_inj₀ hτ0_ne]
  constructor
  · intro heq
    have hzero : (hookHasMinDeg G₀ h : ℝ) = 0 := by linarith
    intro hh_eq
    have h1 : hookHasMinDeg G₀ h = 1 := by rw [hookHasMinDeg_def, hookHasDeg_of_eq hh_eq]
    rw [h1] at hzero
    norm_num at hzero
  · intro hh_ne
    have h0 : hookHasMinDeg G₀ h = 0 := by rw [hookHasMinDeg_def, hookHasDeg_of_ne hh_ne]
    simp [h0]

end SmallestDegreeExpectation

/-- Genuine-carrier counterexample at `n = 0` on `k2Seed` under `takeAllSeq`: the actual initial
smallest-degree proportion is `1`, whereas `(X₀ - 𝕀_{A₀}) / τ₀` equals `1 / 2`. -/
theorem expected_minDeg_proportion_takeAllSeq_k2Seed_zero_ne :
    ∫ s, ((degCount (stateGraph s) (minDeg k2Seed) : ℝ) /
        (hookingOrder V(k2Seed).ncard (takeAllSeq V(k2Seed).ncard) 0 : ℝ))
        ∂(hookingMeasure k2Seed 0 (takeAllSeq V(k2Seed).ncard) 0) ≠
      ((degCount k2Seed (minDeg k2Seed) : ℝ) - (hookHasMinDeg k2Seed 0 : ℝ)) /
        (V(k2Seed).ncard : ℝ) := by
  rw [ne_eq, expected_minDeg_proportion_takeAllSeq_zero_eq_iff (Set.toFinite _) (by simp)]
  simp

end Papers.arxiv_2205_01148
