module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "On The Memory Complexity of Uniformity Testing", arXiv:2206.09395 (v1),
   https://arxiv.org/abs/2206.09395. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_09395.UnconditionalLowerBound

/-!
# Memory Complexity of Collision-Probability Hypothesis Testing (Section 1, Line 112)

This module formalizes the remark immediately following Theorem 2 in Section 1 of
`uniformity.tex` (`arXiv:2206.09395v1`, line 112): both the
$O((n/\varepsilon)\log(n/\delta))$ upper bound (Theorem 1) and the $\Omega(n + 1/\varepsilon)$
lower bound (Theorem 2) hold for the collision-probability hypothesis testing problem distinguishing
$\mathcal{H}_0 : p = u$ (collision probability $1 / n$) from
$\mathcal{H}_1 : \mathrm{C}_{\mathrm{oll}}(p) > (1 + \varepsilon^2) / n$, proved under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2206.09395».collisionAltHypothesisSet`:
  the collision-probability composite alternative
  $\Theta_{\mathrm{coll}}(n, \varepsilon) = \{q : \mathrm{IsProbDist}(q) \wedge
  (1 + \varepsilon^2) / n < \mathrm{C}_{\mathrm{oll}}(q)\}$.
- `Papers.«arxiv-2206.09395».RandUniformityTester.collisionErrorProbH1`,
  `Papers.«arxiv-2206.09395».DetUniformityTester.collisionErrorProbH1`,
  `Papers.«arxiv-2206.09395».collisionDetMinimaxMemory`,
  `Papers.«arxiv-2206.09395».collisionRandMinimaxMemory`:
  Type-II error and deterministic/randomized minimax memory complexities for collision-probability
  testing.
- `Papers.«arxiv-2206.09395».miniChainTester_collisionErrorProbH1_le_subErrorProb`,
  `Papers.«arxiv-2206.09395».thm_collision_upper_bound`,
  `Papers.«arxiv-2206.09395».collisionMinimaxMemory_upper_bound_all_n`:
  upper bound achieved by `miniChainTester` via `lem_biased_collision`.
- `Papers.«arxiv-2206.09395».thm_collision_lower_bound`,
  `Papers.«arxiv-2206.09395».collisionRandMinimaxMemory_lower_bound`,
  `Papers.«arxiv-2206.09395».collisionDetMinimaxMemory_lower_bound`,
  `Papers.«arxiv-2206.09395».collisionMinimaxMemory_tight_bounds`:
  unconditional $\Omega(n + 1/\varepsilon)$ lower bound and two-sided minimax sandwich.

## Source correspondence

Source file: `uniformity.tex` (`arXiv:2206.09395v1`):
- Section 1 (line 112, following Theorem 2 `\label{thm:lower_bound}`):
  `collisionAltHypothesisSet`, `collisionDetMinimaxMemory`, `collisionRandMinimaxMemory`,
  `thm_collision_upper_bound`, `thm_collision_lower_bound`, `collisionMinimaxMemory_tight_bounds`.
-/

public section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2206_09395

/-! ### 1. Collision-Probability Alternative Set, Error Probabilities, and Minimax Memory -/

/-- The composite alternative set for collision-probability hypothesis testing:
$\Theta_{\mathrm{coll}}(n, \varepsilon) = \{q : \mathrm{IsProbDist}(q) \wedge
\mathrm{C}_{\mathrm{oll}}(q) > (1 + \varepsilon^2) / n\}$. -/
def collisionAltHypothesisSet (n : ℕ) (ε : ℝ) : Set (Fin n → ℝ) :=
  {q | IsProbDist q ∧ (1 + ε ^ 2) / (n : ℝ) < collisionProb q}

/-- Unfolding formula for `collisionAltHypothesisSet`. -/
theorem collisionAltHypothesisSet_def (n : ℕ) (ε : ℝ) :
    collisionAltHypothesisSet n ε =
      {q | IsProbDist q ∧ (1 + ε ^ 2) / (n : ℝ) < collisionProb q} := by rfl

/-- Membership characterization for `collisionAltHypothesisSet`. -/
@[simp, grind =]
theorem mem_collisionAltHypothesisSet_iff {n : ℕ} {ε : ℝ} {q : Fin n → ℝ} :
    q ∈ collisionAltHypothesisSet n ε ↔
      IsProbDist q ∧ (1 + ε ^ 2) / (n : ℝ) < collisionProb q := by rfl

/-- Because $d_{\mathrm{TV}}(q, u) > \varepsilon \ge 0$ implies
$\mathrm{C}_{\mathrm{oll}}(q) > (1 + \varepsilon^2) / n$, the total-variation alternative set is
contained in the collision-probability alternative set. -/
theorem altHypothesisSet_subset_collisionAltHypothesisSet {n : ℕ} [NeZero n] {ε : ℝ}
    (hε : 0 ≤ ε) : altHypothesisSet n ε ⊆ collisionAltHypothesisSet n ε := by
  intro q hq
  rcases mem_altHypothesisSet_iff.mp hq with ⟨hq_prob, htv⟩
  exact mem_collisionAltHypothesisSet_iff.mpr
    ⟨hq_prob, collisionProb_gt_of_tvDistVec_gt hq_prob hε htv⟩

/-- Worst-case Type-II asymptotic error probability of a randomized $S$-state tester over the
collision-probability alternative set $\Theta_{\mathrm{coll}}(n, \varepsilon)$. -/
noncomputable def RandUniformityTester.collisionErrorProbH1 {S n : ℕ}
    (T : RandUniformityTester S n) (ε : ℝ) : ℝ :=
  sSup ((fun p ↦ T.asymptoticDecisionProb p false) '' collisionAltHypothesisSet n ε)

/-- Unfolding formula for `RandUniformityTester.collisionErrorProbH1`. -/
theorem RandUniformityTester.collisionErrorProbH1_def {S n : ℕ} (T : RandUniformityTester S n)
    (ε : ℝ) :
    T.collisionErrorProbH1 ε =
      sSup ((fun p ↦ T.asymptoticDecisionProb p false) '' collisionAltHypothesisSet n ε) := by rfl

/-- Deterministic tester wrapper for `collisionErrorProbH1`. -/
noncomputable def DetUniformityTester.collisionErrorProbH1 {S n : ℕ} (T : DetUniformityTester S n)
    (ε : ℝ) : ℝ := T.toRandTester.collisionErrorProbH1 ε

/-- Unfolding formula for `DetUniformityTester.collisionErrorProbH1`. -/
theorem DetUniformityTester.collisionErrorProbH1_def {S n : ℕ} (T : DetUniformityTester S n)
    (ε : ℝ) : T.collisionErrorProbH1 ε = T.toRandTester.collisionErrorProbH1 ε := by rfl

/-- For every $n \neq 0$ and $\varepsilon \ge 0$, every randomized tester satisfies
`T.errorProbH1 ε ≤ T.collisionErrorProbH1 ε`. -/
theorem RandUniformityTester.errorProbH1_le_collisionErrorProbH1 {S n : ℕ} [NeZero n]
    (T : RandUniformityTester S n) {ε : ℝ} (hε : 0 ≤ ε) :
    T.errorProbH1 ε ≤ T.collisionErrorProbH1 ε := by
  rw [errorProbH1_def, collisionErrorProbH1_def]
  have hbdd : BddAbove
      ((fun p ↦ T.asymptoticDecisionProb p false) '' collisionAltHypothesisSet n ε) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    dsimp only
    have hq_prob := (mem_collisionAltHypothesisSet_iff.mp hq).1
    rw [T.asymptoticDecisionProb_false_eq_cesaroLimitDist hq_prob, stationaryErrorH1_def]
    have hπ := T.isProbDist_cesaroLimitDist hq_prob
    exact (Finset.sum_le_univ_sum_of_nonneg hπ.nonneg).trans_eq hπ.sum_eq_one
  have hnonneg : ∀ y ∈ (fun p ↦ T.asymptoticDecisionProb p false) '' collisionAltHypothesisSet n ε,
      0 ≤ y := by
    rintro _ ⟨q, hq, rfl⟩
    dsimp only
    have hq_prob := (mem_collisionAltHypothesisSet_iff.mp hq).1
    rw [T.asymptoticDecisionProb_false_eq_cesaroLimitDist hq_prob, stationaryErrorH1_def]
    exact Finset.sum_nonneg fun s _ ↦ (T.isProbDist_cesaroLimitDist hq_prob).nonneg s
  rcases (altHypothesisSet n ε).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Set.image_empty, Real.sSup_empty]
    exact Real.sSup_nonneg hnonneg
  · exact csSup_le_csSup hbdd (hne.image _)
      (Set.image_mono (altHypothesisSet_subset_collisionAltHypothesisSet hε))

/-- Minimax memory complexity for deterministic collision-probability testers. -/
noncomputable def collisionDetMinimaxMemory (n : ℕ) (ε δ : ℝ) : ℕ :=
  sInf {S : ℕ | ∃ T : DetUniformityTester S n,
    T.errorProbH0 ≤ δ ∧ T.collisionErrorProbH1 ε ≤ δ}

/-- Unfolding formula for `collisionDetMinimaxMemory`. -/
theorem collisionDetMinimaxMemory_def (n : ℕ) (ε δ : ℝ) :
    collisionDetMinimaxMemory n ε δ =
      sInf {S : ℕ | ∃ T : DetUniformityTester S n,
        T.errorProbH0 ≤ δ ∧ T.collisionErrorProbH1 ε ≤ δ} := by rfl

/-- Minimax memory complexity for randomized collision-probability testers. -/
noncomputable def collisionRandMinimaxMemory (n : ℕ) (ε δ : ℝ) : ℕ :=
  sInf {S : ℕ | ∃ T : RandUniformityTester S n,
    T.errorProbH0 ≤ δ ∧ T.collisionErrorProbH1 ε ≤ δ}

/-- Unfolding formula for `collisionRandMinimaxMemory`. -/
theorem collisionRandMinimaxMemory_def (n : ℕ) (ε δ : ℝ) :
    collisionRandMinimaxMemory n ε δ =
      sInf {S : ℕ | ∃ T : RandUniformityTester S n,
        T.errorProbH0 ≤ δ ∧ T.collisionErrorProbH1 ε ≤ δ} := by rfl

/-- Upper bound on `collisionDetMinimaxMemory` from any valid deterministic $S$-state tester. -/
theorem collisionDetMinimaxMemory_le_of_tester {S n : ℕ} {ε δ : ℝ} (T : DetUniformityTester S n)
    (h0 : T.errorProbH0 ≤ δ) (h1 : T.collisionErrorProbH1 ε ≤ δ) :
    collisionDetMinimaxMemory n ε δ ≤ S := by
  rw [collisionDetMinimaxMemory_def]; exact Nat.sInf_le ⟨T, h0, h1⟩

/-- Upper bound on `collisionRandMinimaxMemory` from any valid randomized $S$-state tester. -/
theorem collisionRandMinimaxMemory_le_of_tester {S n : ℕ} {ε δ : ℝ} (T : RandUniformityTester S n)
    (h0 : T.errorProbH0 ≤ δ) (h1 : T.collisionErrorProbH1 ε ≤ δ) :
    collisionRandMinimaxMemory n ε δ ≤ S := by
  rw [collisionRandMinimaxMemory_def]; exact Nat.sInf_le ⟨T, h0, h1⟩

/-- Randomized collision minimax memory is at most deterministic collision minimax memory whenever a
valid deterministic tester exists. -/
theorem collisionRandMinimaxMemory_le_collisionDetMinimaxMemory {n : ℕ} {ε δ : ℝ}
    (hne : ({S : ℕ | ∃ T : DetUniformityTester S n,
      T.errorProbH0 ≤ δ ∧ T.collisionErrorProbH1 ε ≤ δ}).Nonempty) :
    collisionRandMinimaxMemory n ε δ ≤ collisionDetMinimaxMemory n ε δ := by
  rw [collisionDetMinimaxMemory_def]
  obtain ⟨T, h0, h1⟩ := Nat.sInf_mem hne
  rw [DetUniformityTester.errorProbH0_def] at h0
  rw [DetUniformityTester.collisionErrorProbH1_def] at h1
  exact collisionRandMinimaxMemory_le_of_tester T.toRandTester h0 h1

/-! ### 2. Upper Bound for Collision-Probability Testing via `miniChainTester` -/

private theorem prod_le_apply_of_mem_Icc' {α : Type*} {s : Finset α}
    {f : α → ℝ} {a : α} (ha : a ∈ s) (h0 : ∀ x ∈ s, 0 ≤ f x) (h1 : ∀ x ∈ s, f x ≤ 1) :
    ∏ x ∈ s, f x ≤ f a := by
  classical
  rw [← Finset.mul_prod_erase s f ha]
  have hprod : ∏ x ∈ s.erase a, f x ≤ 1 := Finset.prod_le_one₀
    (fun x hx ↦ h0 x (Finset.mem_of_mem_erase hx)) (fun x hx ↦ h1 x (Finset.mem_of_mem_erase hx))
  exact (mul_le_mul_of_nonneg_left hprod (h0 a ha)).trans_eq (mul_one _)

/-- For $n \ge 1$, $\varepsilon > 0$, $0 < \delta < 1$, and any
$p \in \mathrm{collisionAltHypothesisSet}\ n\ \varepsilon$, the probability that
`miniChainTester n ε δ` falsely accepts $\mathcal{H}_0$ is at most $\mathsf{P_e} < \delta$. -/
theorem miniChainAcceptH0Prob_le_subErrorProb_of_mem_collisionAltHypothesisSet
    {n : ℕ} [NeZero n] {ε δ : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {p : Fin n → ℝ} (hp : p ∈ collisionAltHypothesisSet n ε) :
    miniChainAcceptH0Prob n ε δ p ≤ subErrorProb n δ ∧ miniChainAcceptH0Prob n ε δ p < δ := by
  rcases mem_collisionAltHypothesisSet_iff.mp hp with ⟨hp_prob, hcoll⟩
  obtain ⟨i₀, hi₀_ne, _, hbias⟩ := lem_biased_collision hp_prob hε.le hcoll
  have h1_bounds := firstMiniChainPassProb_bounds hn hδ0 hδ1 hp_prob
  have hpb (a b : Fin n) := pairMiniChainPassProb_bounds hn hε hδ0 hδ1
    (condPairProb_nonneg (hp_prob.nonneg a) (hp_prob.nonneg b))
    (condPairProb_le_one (hp_prob.nonneg a) (hp_prob.nonneg b))
  have hfactor_bounds (i : Fin n) :
      0 ≤ pairMiniChainPassProb n ε δ (condPairProb p 0 (pairPartner i)) *
          pairMiniChainPassProb n ε δ (condPairProb p (pairPartner i) 0) ∧
        pairMiniChainPassProb n ε δ (condPairProb p 0 (pairPartner i)) *
          pairMiniChainPassProb n ε δ (condPairProb p (pairPartner i) 0) ≤ 1 := by
    have hb1 := hpb 0 (pairPartner i); have hb2 := hpb (pairPartner i) 0
    exact ⟨mul_nonneg hb1.1 hb2.1, by nlinarith [hb1.1, hb1.2.1, hb2.1, hb2.2.1]⟩
  have hprod_le_single := prod_le_apply_of_mem_Icc' (Finset.mem_univ i₀)
    (fun i _ ↦ (hfactor_bounds i).1) (fun i _ ↦ (hfactor_bounds i).2)
  rw [pairPartner_of_ne_zero hi₀_ne] at hprod_le_single
  have hb1_i0 := hpb 0 i₀; have hb2_i0 := hpb i₀ 0
  have hsingle_le : pairMiniChainPassProb n ε δ (condPairProb p 0 i₀) *
      pairMiniChainPassProb n ε δ (condPairProb p i₀ 0) ≤ subErrorProb n δ := by
    rcases lt_max_iff.mp hbias with h0 | hi0
    · have hle := pairMiniChainPassProb_le_subErrorProb_of_ge hn hε hδ0 hδ1 h0.le
        (condPairProb_le_one (hp_prob.nonneg 0) (hp_prob.nonneg i₀))
      nlinarith [hb1_i0.1, hb2_i0.2.1]
    · have hle := pairMiniChainPassProb_le_subErrorProb_of_ge hn hε hδ0 hδ1 hi0.le
        (condPairProb_le_one (hp_prob.nonneg i₀) (hp_prob.nonneg 0))
      nlinarith [hb2_i0.1, hb1_i0.2.1]
  have hle : miniChainAcceptH0Prob n ε δ p ≤ subErrorProb n δ := by
    rw [miniChainAcceptH0Prob_def]
    have hprod_nonneg := Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) ↦ (hfactor_bounds i).1
    nlinarith [h1_bounds.2.1, hprod_le_single, hsingle_le]
  exact ⟨hle, hle.trans_lt (subErrorProb_lt_delta hn hδ0)⟩

/-- For $n \ge 2$, $\varepsilon > 0$, and $0 < \delta < 1$, `(miniChainTester n ε δ)` achieves
collision-probability Type-II error at most $\mathsf{P_e} < \delta$. -/
theorem miniChainTester_collisionErrorProbH1_le_subErrorProb
    {n : ℕ} [NeZero n] {ε δ : ℝ} (hn : 2 ≤ n) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (miniChainTester n ε δ).collisionErrorProbH1 ε ≤ subErrorProb n δ ∧
      (miniChainTester n ε δ).collisionErrorProbH1 ε < δ := by
  have hn1 : 1 ≤ n := by omega
  have hle : (miniChainTester n ε δ).collisionErrorProbH1 ε ≤ subErrorProb n δ := by
    rw [DetUniformityTester.collisionErrorProbH1_def, RandUniformityTester.collisionErrorProbH1_def]
    refine Real.sSup_le ?_ (subErrorProb_pos hn1 hδ0).le
    rintro _ ⟨p, hp, rfl⟩
    dsimp only
    have hp_prob := (mem_collisionAltHypothesisSet_iff.mp hp).1
    rw [(miniChainTester_asymptoticDecisionProb_eq hn hε hδ0 hδ1 hp_prob).1]
    exact (miniChainAcceptH0Prob_le_subErrorProb_of_mem_collisionAltHypothesisSet
      hn1 hε hδ0 hδ1 hp).1
  exact ⟨hle, hle.trans_lt (subErrorProb_lt_delta hn1 hδ0)⟩

/-- For $n = 1$ and $\varepsilon \ge 0$, `collisionAltHypothesisSet 1 ε` is empty. -/
theorem collisionAltHypothesisSet_one_eq_empty {ε : ℝ} :
    collisionAltHypothesisSet 1 ε = ∅ := by
  ext q; simp only [mem_collisionAltHypothesisSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hq
  have hq0 : q 0 = 1 := by rw [← hq.sum_eq_one, Fin.sum_univ_one]
  rw [collisionProb_def, Fin.sum_univ_one, hq0]; push_cast; nlinarith [sq_nonneg ε]

/-- Non-emptiness of the deterministic collision-tester state set for all $n \ge 1$,
$\varepsilon > 0$, $0 < \delta < 1 / 2$. -/
theorem collisionDetTesterSet_nonempty {n : ℕ} (hn : 1 ≤ n) {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ({S : ℕ | ∃ T : DetUniformityTester S n,
      T.errorProbH0 ≤ δ ∧ T.collisionErrorProbH1 ε ≤ δ}).Nonempty := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨1, trivialOneStateTester 1,
      by rw [trivialOneStateTester_errorProbH0]; exact hδ0.le, ?_⟩
    rw [DetUniformityTester.collisionErrorProbH1_def, RandUniformityTester.collisionErrorProbH1_def,
      collisionAltHypothesisSet_one_eq_empty, Set.image_empty, Real.sSup_empty]
    exact hδ0.le
  · have : NeZero n := ⟨by omega⟩
    exact ⟨totalMiniChainStates n ε δ, miniChainTester n ε δ,
      miniChainTester_errorProbH0_le_delta hn2 hε hδ0 hδ1,
      (miniChainTester_collisionErrorProbH1_le_subErrorProb hn2 hε hδ0 (by linarith)).2.le⟩

/-- Non-emptiness of the randomized collision-tester state set for all $n \ge 1$,
$\varepsilon > 0$, $0 < \delta < 1 / 2$. -/
theorem collisionRandTesterSet_nonempty {n : ℕ} (hn : 1 ≤ n) {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ({S : ℕ | ∃ T : RandUniformityTester S n,
      T.errorProbH0 ≤ δ ∧ T.collisionErrorProbH1 ε ≤ δ}).Nonempty := by
  obtain ⟨S, T, h0, h1⟩ := collisionDetTesterSet_nonempty hn hε hδ0 hδ1
  rw [DetUniformityTester.errorProbH0_def] at h0
  rw [DetUniformityTester.collisionErrorProbH1_def] at h1
  exact ⟨S, T.toRandTester, h0, h1⟩

/-- **Upper Bound for Collision-Probability Hypothesis Testing (Section 1, line 112)**:
for all $2 \le n$, $0 < \varepsilon \le 1$, and $0 < \delta < 1 / 2$, `miniChainTester n ε δ`
achieves collision-probability testing error $\le \delta$ with at most
$12n + \frac{312n}{\varepsilon}\log\frac{40n}{\delta}$ states. -/
theorem thm_collision_upper_bound {n : ℕ} (hn : 2 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let _ : NeZero n := ⟨by omega⟩
    let S := totalMiniChainStates n ε δ
    (collisionRandMinimaxMemory n ε δ : ℝ) ≤ (collisionDetMinimaxMemory n ε δ : ℝ) ∧
      (collisionDetMinimaxMemory n ε δ : ℝ) ≤ (S : ℝ) ∧
      (collisionDetMinimaxMemory n ε δ : ℝ) ≤
        12 * (n : ℝ) + (13 * 24 * (n : ℝ) / ε) * Real.log (40 * (n : ℝ) / δ) ∧
      (miniChainTester n ε δ).errorProbH0 ≤ δ ∧
      (miniChainTester n ε δ).collisionErrorProbH1 ε < δ := by
  have : NeZero n := ⟨by omega⟩
  have hn1 : 1 ≤ n := by omega
  have h0_le := miniChainTester_errorProbH0_le_delta hn hε0 hδ0 hδ1
  have h1_lt := (miniChainTester_collisionErrorProbH1_le_subErrorProb hn hε0 hδ0 (by linarith)).2
  have hdet_le_S := collisionDetMinimaxMemory_le_of_tester (miniChainTester n ε δ) h0_le h1_lt.le
  have hrand_le_det :=
    collisionRandMinimaxMemory_le_collisionDetMinimaxMemory
      (collisionDetTesterSet_nonempty hn1 hε0 hδ0 hδ1)
  have hS_le := totalMiniChainStates_le_eq16_of_le_one hn1 hε0 hε1 hδ0 hδ1
  have hdet_le_R : (collisionDetMinimaxMemory n ε δ : ℝ) ≤ (totalMiniChainStates n ε δ : ℝ) := by
    exact_mod_cast hdet_le_S
  exact ⟨by exact_mod_cast hrand_le_det, hdet_le_R, hdet_le_R.trans hS_le, h0_le, h1_lt⟩

/-- Upper bound for collision-probability testing valid for all $n \ge 1$,
$0 < \varepsilon \le 1$, $0 < \delta < 1 / 2$. -/
theorem collisionMinimaxMemory_upper_bound_all_n {n : ℕ} (hn : 1 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (collisionRandMinimaxMemory n ε δ : ℝ) ≤ (collisionDetMinimaxMemory n ε δ : ℝ) ∧
      (collisionDetMinimaxMemory n ε δ : ℝ) ≤
        12 * (n : ℝ) + (13 * 24 * (n : ℝ) / ε) * Real.log (40 * (n : ℝ) / δ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hdet1 : (collisionDetMinimaxMemory 1 ε δ : ℝ) ≤ 1 := by
      have h1 : collisionDetMinimaxMemory 1 ε δ ≤ 1 := by
        refine collisionDetMinimaxMemory_le_of_tester (trivialOneStateTester 1)
          (by rw [trivialOneStateTester_errorProbH0]; exact hδ0.le) ?_
        rw [DetUniformityTester.collisionErrorProbH1_def,
          RandUniformityTester.collisionErrorProbH1_def,
          collisionAltHypothesisSet_one_eq_empty, Set.image_empty, Real.sSup_empty]
        exact hδ0.le
      exact_mod_cast h1
    have hrand_le := collisionRandMinimaxMemory_le_collisionDetMinimaxMemory
      (collisionDetTesterSet_nonempty le_rfl hε0 hδ0 hδ1)
    have hlog_pos := Real.log_pos ((one_lt_div hδ0).mpr (by linarith : δ < 40 * (1 : ℝ)))
    have : 0 ≤ (13 * 24 * (1 : ℝ) / ε) * Real.log (40 * (1 : ℝ) / δ) := by positivity
    exact ⟨by exact_mod_cast hrand_le, by push_cast; linarith⟩
  · have h := thm_collision_upper_bound hn2 hε0 hε1 hδ0 hδ1; exact ⟨h.1, h.2.2.1⟩

/-! ### 3. Lower Bound and Two-Sided Sandwich for Collision-Probability Testing -/

/-- **Unconditional Lower Bound for Collision-Probability Testing (Section 1, line 112)**:
every randomized $S$-state tester $T$ distinguishing $p = u$ from
$\mathrm{C}_{\mathrm{oll}}(p) > (1 + \varepsilon^2) / n$ with error $\le \delta$
($n \ge 2$, $\varepsilon \in (0, 1 / 3)$, $\delta \in (0, 1 / 2)$) satisfies the
$\Omega(n + 1/\varepsilon)$ state lower bounds of Theorem 2. -/
theorem thm_collision_lower_bound {S n : ℕ} (hn : 2 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 3) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (T : RandUniformityTester S n)
    (herr0 : T.errorProbH0 ≤ δ) (herr1 : T.collisionErrorProbH1 ε ≤ δ) :
    ((1 - 2 * ε) / 2) * (n : ℝ) - 1 / 2 ≤ (S : ℝ) ∧
      1 + ((1 - 3 * ε) / (6 * ε)) * Real.log ((1 - δ) / δ) ≤ (S : ℝ) ∧
      (1 / 2 : ℝ) * (((1 - 2 * ε) / 2) * (n : ℝ) + 1 / 2 +
        ((1 - 3 * ε) / (6 * ε)) * Real.log ((1 - δ) / δ)) ≤ (S : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  exact thm_lower_bound hn hε0 hε1 hδ0 hδ1 T herr0
    ((T.errorProbH1_le_collisionErrorProbH1 hε0.le).trans herr1)

/-- Minimax lower bound for randomized collision-probability testers. -/
theorem collisionRandMinimaxMemory_lower_bound {n : ℕ} (hn : 2 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 3) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ((1 - 2 * ε) / 2) * (n : ℝ) - 1 / 2 ≤ (collisionRandMinimaxMemory n ε δ : ℝ) ∧
      1 + ((1 - 3 * ε) / (6 * ε)) * Real.log ((1 - δ) / δ) ≤
        (collisionRandMinimaxMemory n ε δ : ℝ) ∧
      (1 / 2 : ℝ) * (((1 - 2 * ε) / 2) * (n : ℝ) + 1 / 2 +
        ((1 - 3 * ε) / (6 * ε)) * Real.log ((1 - δ) / δ)) ≤
          (collisionRandMinimaxMemory n ε δ : ℝ) := by
  have hmem : ∃ T : RandUniformityTester (collisionRandMinimaxMemory n ε δ) n,
      T.errorProbH0 ≤ δ ∧ T.collisionErrorProbH1 ε ≤ δ := by
    rw [collisionRandMinimaxMemory_def]
    exact Nat.sInf_mem (collisionRandTesterSet_nonempty (by omega : 1 ≤ n) hε0 hδ0 hδ1)
  obtain ⟨T, h0, h1⟩ := hmem
  exact thm_collision_lower_bound hn hε0 hε1 hδ0 hδ1 T h0 h1

/-- Minimax lower bound for deterministic collision-probability testers. -/
theorem collisionDetMinimaxMemory_lower_bound {n : ℕ} (hn : 2 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 3) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ((1 - 2 * ε) / 2) * (n : ℝ) - 1 / 2 ≤ (collisionDetMinimaxMemory n ε δ : ℝ) ∧
      1 + ((1 - 3 * ε) / (6 * ε)) * Real.log ((1 - δ) / δ) ≤
        (collisionDetMinimaxMemory n ε δ : ℝ) ∧
      (1 / 2 : ℝ) * (((1 - 2 * ε) / 2) * (n : ℝ) + 1 / 2 +
        ((1 - 3 * ε) / (6 * ε)) * Real.log ((1 - δ) / δ)) ≤
          (collisionDetMinimaxMemory n ε δ : ℝ) := by
  have hmem : ∃ T : DetUniformityTester (collisionDetMinimaxMemory n ε δ) n,
      T.errorProbH0 ≤ δ ∧ T.collisionErrorProbH1 ε ≤ δ := by
    rw [collisionDetMinimaxMemory_def]
    exact Nat.sInf_mem (collisionDetTesterSet_nonempty (by omega : 1 ≤ n) hε0 hδ0 hδ1)
  obtain ⟨T, h0, h1⟩ := hmem
  rw [DetUniformityTester.errorProbH0_def] at h0
  rw [DetUniformityTester.collisionErrorProbH1_def] at h1
  exact thm_collision_lower_bound hn hε0 hε1 hδ0 hδ1 T.toRandTester h0 h1

/-- **Two-Sided Minimax Memory Sandwich for Collision-Probability Testing (Section 1, line 112)**:
for all $n \ge 2$, $\varepsilon \in (0, 1 / 3)$, and $\delta \in (0, 1 / 2)$,
$$\Omega(n + 1/\varepsilon) \le S^*_{\mathrm{coll,rand}}(n, \varepsilon) \le
  S^*_{\mathrm{coll,det}}(n, \varepsilon) \le
  12n + \frac{312n}{\varepsilon}\log\frac{40n}{\delta}.$$ -/
theorem collisionMinimaxMemory_tight_bounds {n : ℕ} (hn : 2 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 3) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (1 / 2 : ℝ) * (((1 - 2 * ε) / 2) * (n : ℝ) + 1 / 2 +
        ((1 - 3 * ε) / (6 * ε)) * Real.log ((1 - δ) / δ)) ≤
        (collisionRandMinimaxMemory n ε δ : ℝ) ∧
      (collisionRandMinimaxMemory n ε δ : ℝ) ≤ (collisionDetMinimaxMemory n ε δ : ℝ) ∧
      (collisionDetMinimaxMemory n ε δ : ℝ) ≤
        12 * (n : ℝ) + (13 * 24 * (n : ℝ) / ε) * Real.log (40 * (n : ℝ) / δ) := by
  have hlb := (collisionRandMinimaxMemory_lower_bound hn hε0 hε1 hδ0 hδ1).2.2
  have hub := collisionMinimaxMemory_upper_bound_all_n (by omega : 1 ≤ n) hε0 (by linarith) hδ0 hδ1
  exact ⟨hlb, hub.1, hub.2⟩

end Papers.arxiv_2206_09395
